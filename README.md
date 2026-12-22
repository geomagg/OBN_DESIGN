# OBN Design 1.3

Aplicativo desktop em **PyQt5 + PyQGIS** para desenho e QC de aquisição sísmica OBN (Ocean Bottom Node): plotagem de nodes, shots, sail lines, polígonos de área, geração de grid de nodes, cálculo de mapas de fold, azimute e diagramas de rosa offset-azimute, geração de relatório de survey (Survey Report), e preview da disposição de linhas de tiro/navegação (Shooting Diagram).

## Requisitos

- **QGIS** com bindings Python (`qgis.core`, `qgis.gui`) — o app roda como aplicação standalone do QGIS, não como plugin.
- **PyQt5**
- **matplotlib** (opcional, necessário para o Fold Rose e o Shooting Diagram — ambos diagramas gerados com matplotlib). Sem ele, o resto do app funciona normal; esses dois avisam que a lib não está disponível.

## Como rodar

```bash
./design
```
ou
```bash
python3 map
```

O executável `map` chama `Map.py`, que inicializa o ambiente QGIS (`app.initQgis()`) e abre a janela principal (`MainWindow`, em `mapMenu.py`).

## Estrutura de arquivos

| Arquivo | O que é |
|---|---|
| `design` | Script de entrada (chama `Map.py`) |
| `Map.py` | Inicializa QGIS e abre a `MainWindow` |
| `mapMenu.py` | Arquivo principal — toda a UI, menus, cálculos (fold, azimute, fold rose, design de nodes/shots, shooting diagram, survey report) |
| `assistente_claude.py` | Janela do assistente Claude (botão **Claude** da toolbar) — ver "Assistente Claude" abaixo |
| `map_tool.py` | Ferramentas de mapa customizadas: `ConnectTool` (distância/azimute), `infoTool` (identificar feição — destaca a linha em amarelo e o ponto clicado em branco), `RectSelectTool` (seleção de área) |
| `info_tool.py` | Versão antiga/duplicada do `infoTool` — não é usada (o app importa de `map_tool.py`); pode ser removida |
| `icons.py` / `icons.qrc` | Recursos Qt compilados: TODOS os ícones da toolbar/menus ficam listados em `icons.qrc` e são acessados como `:/icons/<nome>.png`. Depois de adicionar ou trocar um PNG, listar no `icons.qrc` e rodar `./icon.sh` (`pyrcc5 icons.qrc -o icons.py`) |
| `map.spec` | Spec do PyInstaller, se for gerar um executável empacotado |
| `ICONS/logo.png` | Logo neutro do OBN Design, usado quando o projeto não tem logo próprio (o logo e o ícone de cada cliente vêm da pasta do projeto: imagem com "logo" no nome, ou a única imagem, e imagem com "icon" no nome) — usado como overlay no canto **inferior esquerdo** do canvas do mapa (reposicionado automaticamente ao redimensionar a janela ou abrir/fechar a legenda de fold/azimuth), no Shooting Diagram e embutido automaticamente (base64) no cabeçalho do Survey Report. Pode ser trocado por projeto pela chave `"logo"` do JSON (caminho absoluto ou relativo à pasta do programa). Sem ele, usa `ICONS/gisis_logo.png` |
| `ICONS/logo_icon.png` | Ícone quadrado da janela e do lançador `.desktop` (barra de tarefas do GNOME). Pode ser trocado por projeto pela chave `"icon"` do JSON; o programa atualiza o `Icon=` do lançador, e a mudança aparece na próxima abertura |
| `colorbar.png` | Ícone (gradiente jet) usado nos botões de escala de cor/legenda do Fold Map (Layer Preferences e toolbar) |
| `nodes.txt`, `shots.txt`, `sail.txt`, `grid.txt`, `pol2.txt`, `polshot.txt`/`pol3.txt` | Arquivos de dados (ver formato abaixo) |
| `cmp_cache.cmp` | Cache binário dos pares fonte-receptor (gerado automaticamente, ver seção Arquivo CMP) |

## Formato dos arquivos de dados

Arquivos texto delimitados por espaço, com cabeçalho `x y s l`:
```
x y s l
300000.00 500000.00 25 25
300400.00 500000.00 25 26
...
```
- `x`, `y`: coordenadas (CRS fixo no código como **EPSG:31983**)
- `s`, `l`: station/line (usados como atributos, ex. no popup do `infoTool` e no rótulo de linha/elemento da barra de status)

`pol2.txt` e `polshot.txt`/`pol3.txt` seguem o mesmo formato, mas representam os **vértices, em ordem, de um polígono** (ex. contorno da área de nodes/shots) — o app conecta os pontos automaticamente e fecha o polígono.

## O que carrega automaticamente ao abrir

No startup, o app carrega e já **exibe**: `pol2.txt` e `polshot.txt` (com fallback para `pol3.txt` se `polshot.txt` não existir), se estiverem na pasta de onde o app foi executado e forem válidos. `nodes.txt`, `shots.txt`, `sail.txt` e `grid.txt` **não** são carregados automaticamente no startup — use os menus `Layers > GeoPackage` (formato GeoPackage/.gpkg via OGR — antigo `Load Shapefiles`) ou `Layers > ascii files` (formato .txt delimitado — antigo `Load txt files`) para carregá-los manualmente quando precisar. Nesse segundo menu, o diálogo de abrir arquivo já sugere um nome padrão por camada: `nodes.txt` (Nodes), `shot.txt` (Shots), `pol2.txt` (Node Polygon) e `pol3.txt` (Shot Polygon). Ao carregar nodes/shots/sail por esses menus, o app pergunta a geometria da linha (azimute e dx/dy, quando não for possível estimar automaticamente a partir dos dados); ao carregar **shots** especificamente, também pergunta o **número de fontes** (flip-flop/flip-flap-flop) usado na aquisição dessa camada, para o Survey Report. Também procura um `cmp_cache.cmp` já existente na pasta de dados e o adota automaticamente, se encontrar.

Recarregar qualquer camada (nodes, shots, sail, grid, polígonos) **substitui** a versão anterior — não fica uma camada antiga "escondida" por baixo.

## Menus

- **Layers** — carregar nodes/shots/sail/grid/polígonos, via `GeoPackage` (formato GeoPackage/.gpkg via OGR) ou `ascii files` (formato .txt delimitado, com nome de arquivo padrão sugerido por camada — ver seção acima), ou `raster files` (batimetria). Em `Design output (GPKG_out)`, o último item, **`Manage GPKG_out...`**, lista tudo o que está em `GPKG_out` (subpastas de cada projeto e `cmp_cache.cmp` incluídos, com tamanho e data) e apaga do disco os arquivos selecionados, após confirmação; camadas carregadas a partir deles saem do mapa antes, e subpastas que ficarem vazias são removidas
- **View** — checkboxes para mostrar/esconder cada camada (nodes, shots, sail, grid, polígonos, raster de batimetria, fold map, azimuth map); e **`Layer Order...`** (`Ctrl+Shift+L`, também na toolbar) — uma lista com todas as camadas, onde dá pra: arrastar para reordenar (o item no topo fica desenhado por cima dos demais no mapa), marcar/desmarcar para mostrar/esconder cada camada carregada (mesmo efeito do checkbox dela aqui no View), e selecionar uma camada e clicar em `Delete (descarregar)` para removê-la da memória (o arquivo original no disco não é apagado). A ordem escolhida também fica gravada em `obn_design_params.json`
- **Layer Preferences** — para nodes/shots/sail: cor, tamanho e **transparência**; para os polígonos (pol2/polshot/halo): cor, espessura do contorno e **transparência**; para o Fold Map: transparência, **escala de cor** (5 opções prontas — Jet/Espectral/Viridis/Vermelho-Amarelo-Verde/Escala de cinza — atalho `Ctrl+B`, **não** persistida entre sessões), contorno das células (grid) liga/desliga, e legenda de cor (aparece automaticamente ao calcular um novo Fold Map; também disponível como botão na toolbar ao lado de "Fold Map", atalho `Ctrl+Shift+B`); para o Azimuth Map: transparência e legenda de cor. Todos esses ajustes (exceto a escala de cor do Fold Map) ficam gravados em `obn_design_params.json` e voltam automaticamente na próxima abertura
- **Preferences** — cor de fundo do canvas, e **diretório de dados** (pasta padrão dos diálogos "Open file")
- **Design**:
  - **Gerar Nodes (grid no Polígono)** — cria um grid regular de nodes dentro do polígono `pol2`, a partir do espaçamento X (entre nodes na linha), espaçamento Y (entre linhas), direção das linhas (azimute), com opção de incluir nodes na borda do polígono e de escalonar (alternar) as linhas em padrão "tijolo". Salva como `nodes.txt` e já carrega a camada.
  - **Gerar Shots (grid no Polígono)** — mesma lógica dentro do polígono `polshot` (ou do **Halo**, se configurado), com suporte a 1 (sem flip-flop), 2 (flip-flop), 3 (flip-flap-flop), 4 ou 6 fontes. **As Sail Lines são calculadas e salvas junto, automaticamente**, a partir dos shots reais já gerados (sem pergunta extra): espaçamento entre sail lines = nº de fontes × espaçamento entre linhas de tiro, cada sail line centrada no seu grupo de linhas de fonte, espaçamento entre pontos na linha = "pop" (intervalo de tiro / nº de fontes). Roda inteiramente **em segundo plano** (QThread) — o programa não trava, uma barra de progresso na barra de status acompanha cada etapa (grid, salvar shots.txt, sail lines, salvar sail.txt, carregar as camadas) — e **nem shots nem sail são exibidos automaticamente no mapa** ao terminar: marque o checkbox correspondente em `View` quando quiser vê-los (já ficam carregados e utilizáveis em Edit/CMP/Survey Report antes disso).
  - **Shooting Diagram (Disposição de linhas)** — abre uma janela com um diagrama (matplotlib) das camadas `nodes` e `shots` **já carregadas** (e `sail`, se também estiver carregada), em coordenadas reais — não pede nenhum parâmetro. O item só fica habilitado quando nodes e shots estiverem ambos carregados. As linhas de tiro (agrupadas pelo atributo `L` dos shots) aparecem numa gradação de vermelho a verde, ordenadas pela posição X média de cada linha; os pops (pontos de tiro) têm a mesma cor da sua linha; os nodes aparecem como pontos cinza pequenos, só de contexto; e a linha de navegação (sail), se carregada, aparece em azul com um triângulo marcando o navio. Se as sail lines ainda não tiverem sido geradas, o diagrama mostra normalmente, só sem a camada azul.
- **Computations**:
  - **Fold Map** — mapa de fold (cobertura CMP) por bin, com faixa de offset configurável e **Bin X / Bin Y independentes** (mesmo cálculo do NODESQC; sugeridos como dx/2 × dy/2 dos shots na primeira vez, depois ficam os últimos valores usados, gravados em `fold_bin_x`/`fold_bin_y`). Mostra barra de progresso durante o cálculo, inclusive ao reaproveitar um `cmp_cache.cmp` já existente (levantamentos grandes podem levar um tempo pra ler o cache inteiro). A legenda de cores aparece automaticamente ao terminar
  - **Azimuth Map** — azimute médio (circular) por bin
  - **Fold Rose (Azimute)** — diagrama polar offset × azimute (requer matplotlib)
  - **Survey Report (PDF)** (`Ctrl+R`, também na toolbar) — relatório com estatísticas de linhas por camada (nodes/shots/sail), calculadas por agrupamento geométrico dos pontos (não pelo atributo `l` do arquivo): número de linhas, densidade, mínimo/máximo de elementos por linha, e a **direção (azimute)** da linha de tiro (shots) e da linha de receptores (nodes) -- "informado" quando foi digitado ao carregar a camada (ou é conhecido exatamente de uma camada gerada pelo Design), "estimado" quando calculado geometricamente a partir dos pontos. A seção de shots também mostra o **número de fontes** (flip-flop/flip-flap-flop) usado: o valor informado/gerado para a camada carregada, ou o padrão de Design (Computations) quando esse valor não é conhecido. Exibido em janela (com opção de exportar como PDF) e inclui o logo (`ICONS/logo.png`, ou o da chave `"logo"` do JSON) no cabeçalho. Algumas estatísticas exigem que o azimute da camada tenha sido informado ao carregá-la.
  - **Arquivo CMP** — gera/salva/carrega manualmente o cache binário de pares fonte-receptor (ver seção própria abaixo)

## Toolbar

- Pan, Zoom in/out/full extent
- **Connect** — clique em dois pontos, mostra distância (km) e azimute entre eles
- **Select Area** — selecione uma área no mapa: **botão direito no botão** escolhe **Retângulo** (arrastar), **Círculo** (centro + raio) ou **Polígono** desenhado (cliques nos vértices; botão direito/duplo clique/Enter fecha, Backspace desfaz, Esc cancela) — a escolha fica em `area_select_mode` no JSON; mostra também a área selecionada (km²); um combo ao lado do botão escolhe **qual camada** é reportada: **Nodes**/**Shots** (contagem de pontos dentro do retângulo) ou **Fold Map** (número de bins e fold mínimo/máximo/médio na área)
- **Info tool** — clique numa feição pra ver seus atributos (linha/estação, X/Y); ao identificar, destaca no mapa a linha inteira em **amarelo** e o node/shot clicado em **branco**
- **Select** / **Deselect** / **Undo** — ferramentas de edição (ver seção do menu Edit no manual embutido, `Help > Manual / Help`); a forma de seleção (Point/Rectangle/Circle) escolhida no diálogo do Select fica gravada como padrão para a próxima vez
- **Layer Order** — mesmo botão de `View > Layer Order...` (`Ctrl+Shift+L`), reordenar/mostrar-esconder/descarregar camadas
- À direita: **Calculate Nodes** / **Calculate Shots** / **Shooting Diagram** / **Fold Map** / **Survey Report** (`Ctrl+R`) — atalhos de um clique para as ações equivalentes de Design/Computations, mais um botão extra ao lado de **Fold Map** que liga/desliga a legenda de cores do fold (atalho `Ctrl+Shift+B`)

## Assistente Claude (botão na toolbar)

O botão **Claude** (capacete amarelo, depois dos snapshots) abre uma
janela de conversa. O pedido é enviado ao **Claude Code** instalado na
máquina (`claude --print`, com o login de quem roda o app, sem chave de API),
junto com o desenho aberto: JSON do projeto, Input/Output directory, CRS,
área visível e camadas no mapa, com os atributos das feições selecionadas
(até 20 por camada). Ctrl+Enter envia.

- **Pasta de trabalho:** o Output directory (ou `~/OBN_DESIGN_CLAUDE` se não
  houver). O Claude também lê o Input directory e o código/README do app.
- **Mapa:** os vetores (`.gpkg`, `.shp`, `.geojson`) que o Claude gravar em
  `<Output directory>/CLAUDE/` entram no mapa no fim do pedido, como camadas
  `claude:<arquivo>` no topo do Layer Order (reprojetadas para o CRS do
  projeto). Para tirar, use Delete no Layer Order.
- **Conversa:** os pedidos seguintes continuam a mesma conversa; **Nova
  conversa** recomeça e **Parar** interrompe.
- **Pode executar comandos:** ligado, o Claude roda comandos (python, gdal...);
  desligado, só lê e grava arquivos.
- Sem o Claude Code instalado, o botão não aparece.

## Barra de status

Ao mover o mouse sobre o mapa, a barra de status mostra as coordenadas (X | Y, arredondadas a **1 casa decimal**) e, quando o cursor está perto o suficiente de um node/shot/sail já carregado, a linha e o elemento (estação) mais próximos.

## Arquivo CMP (cache de fold/azimute)

Fold Map, Azimuth Map e Fold Rose compartilham a mesma busca espacial (pares fonte-receptor dentro de uma faixa de offset). Para não refazer essa busca a cada cálculo:

- O **primeiro** cálculo que precisar de uma faixa de offset ainda não coberta gera automaticamente um cache em disco: `<diretório de dados>/cmp_cache.cmp`.
- Formato **binário** (assinatura `CMP1` + cabeçalho de extensão/offset máximo + registros fixos de 32 bytes por par) — rápido de ler/escrever e compacto, sem parsing de texto.
- Os pares são **transmitidos direto para o disco** conforme são calculados (nunca ficam todos na memória de uma vez), então funciona mesmo em levantamentos muito grandes sem estourar RAM.
- Cálculos seguintes com offset máximo **menor ou igual** ao já coberto reaproveitam o cache automaticamente (rápido). Pedir um offset maior força um recálculo, que expande o cache.
- O cache é **reconhecido entre sessões**: fechar e abrir o programa de novo não perde o cache, desde que o arquivo `cmp_cache.cmp` continue na pasta de dados.
- Recarregar `nodes` ou `shots` **invalida** o cache automaticamente (evita usar dados desatualizados).
- O submenu `Computations > Arquivo CMP` (Gerar/Salvar/Carregar) é opcional — serve para controlar manualmente onde o cache fica salvo, fazer cópias, ou levar pra outro computador.

## Notas técnicas / limitações conhecidas

- O CRS está fixo em **EPSG:31983** no código (URIs de carregamento e camadas de memória) — para outra zona UTM, seria necessário trocar essas strings.
- `layer.setOpacity()` é usado para transparência em todas as camadas com controle em Layer Preferences (nodes/shots/sail, polígonos, fold/azimuth map), compatível com QGIS 3.x; versões muito antigas do QGIS podem não ter esse método.
- A seleção por retângulo/círculo em camadas grandes (shots, 100k+ pontos) usa um `QgsSpatialIndex` próprio (R-tree em memória), reconstruído automaticamente quando a camada é trocada/recarregada — evita varrer a camada inteira a cada seleção.
- Os diálogos de "Open file" usam `QFileDialog.DontUseNativeDialog` para respeitar corretamente o "diretório de dados" configurado — o visual do diálogo é o genérico do Qt, não o nativo do sistema operacional.
- A convenção de azimute usada em todo o app é 0° = Norte, aumentando no sentido horário (mesma convenção do `Connect`, do Azimuth Map e do Design de nodes).
- A busca de atributos de linha/estação (`L`/`S`) nas camadas é feita ignorando maiúsculas/minúsculas, já que os arquivos `.txt` são gravados com cabeçalho em minúsculas.
- O Shooting Diagram plota as camadas `nodes`/`shots`/`sail` já carregadas, em coordenadas reais de mapa — não é mais uma prévia esquemática/paramétrica.
- Gerar Nodes/Shots usa um "geometry engine" preparado do GEOS pra testar quais pontos caem dentro do polígono, reaproveitado para todos os pontos candidatos (bem mais rápido que testar cada ponto contra o polígono do zero), e processa eventos do Qt periodicamente durante o cálculo para a interface não travar em grids grandes; se o engine preparado não estiver disponível nessa instalação do QGIS, cai automaticamente no método antigo (mais lento, mas com o mesmo resultado).
- A lentidão ao selecionar (retângulo/círculo/clique) em camadas grandes (shots, 100k+ pontos) na aba Edit não vinha do `QgsFeatureRequest.setFilterRect` nem do índice espacial declarado na URI (`spatialIndex=yes`) — na prática, com o provider `delimitedtext`, isso ainda custava ~O(total de features). A correção foi construir um `QgsSpatialIndex` próprio (R-tree em memória, ver nota acima) por cima da camada. Outras duas otimizações menores no mesmo processo: os `QgsRubberBand.addPoint()` da prévia de seleção passaram a usar `doUpdate=False` em todos os pontos menos o último (evita um repaint por ponto), e um Point Cluster renderer chegou a ser testado para os shots, mas foi revertido — não reduzia o tempo de leitura/plotagem (só o número de símbolos desenhados) e trocava a estrela por bolotas coloridas. O símbolo de shots continua sendo uma estrela.

## Licença

MIT — ver [`LICENSE`](LICENSE). Copyright (c) 2026 Marcos Antonio Gallotti Guimarães.
Uso livre, inclusive comercial, com modificação e redistribuição, desde que o aviso de
copyright e a licença acompanhem as cópias. Sem garantia.
