""" Assistente Claude do OBN Design.

Botao "Claude" na barra de ferramentas: abre uma janela de conversa que
roda o Claude Code instalado nesta maquina (modo nao interativo,
saida em JSON por linha), com o desenho aberto como contexto. Ao fim de
cada pedido, os arquivos vetoriais novos na pasta CLAUDE do Output
directory sao entregues ao app para entrar no mapa.

Nao usa chave de API: vale o login do Claude Code de quem roda o app.
Sem o Claude Code instalado, localizarClaude() devolve None e o botao
nao e criado.
"""
import os
import re
import json
import time
import shutil

from PyQt5.QtCore import Qt, QProcess, QProcessEnvironment
from PyQt5.QtGui import QKeySequence, QTextCursor
from PyQt5.QtWidgets import (QDialog, QVBoxLayout, QHBoxLayout, QTextBrowser,
                             QPlainTextEdit, QPushButton, QLabel, QCheckBox,
                             QShortcut)

EXTENSOES_MAPA = ('.gpkg', '.shp', '.geojson', '.kml')

INSTRUCOES = (
    "Voce esta dentro do OBN Design, app de desenho de aquisicao OBN (grids de nodes e "
    "tiros, multiplas fontes, halo, sail lines, fold, azimute, simulacao das operacoes). "
    "Quem pede e um geofisico experiente: responda em portugues, curto e direto. "
    "Codigo e README do app: {app} (consulte, mas nao altere o programa). "
    "Os parametros do desenho estao no JSON do projeto indicado no contexto. "
    "Para algo aparecer no mapa, grave um vetor (.gpkg, .shp ou .geojson) no CRS {crs} "
    "dentro de {pasta}; o app carrega esses arquivos quando voce terminar. "
    "Nao apague nem sobrescreva arquivos do usuario sem ele pedir.")


def localizarClaude():
    """ Caminho do executavel do Claude Code, ou None. """
    achado = shutil.which('claude')
    if achado:
        return achado
    for cand in ('~/.local/bin/claude', '~/.claude/local/claude'):
        cand = os.path.expanduser(cand)
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return None


class AssistenteClaude(QDialog):
    """ Janela de conversa.

    contexto() -> dict(pasta, app, crs, texto, leitura=[pastas extras])
    carregar(lista_de_arquivos) -> poe os arquivos no mapa
    """

    def __init__(self, janela, executavel, contexto, carregar):
        super().__init__(janela)
        self.setWindowTitle('Claude - OBN Design')
        self.setWindowFlags(self.windowFlags() | Qt.WindowMinMaxButtonsHint)
        self.resize(780, 620)
        self.executavel = executavel
        self.contexto = contexto
        self.carregar = carregar
        self.sessao = None          # id da conversa, para continuar
        self.processo = None
        self.pendente = b''
        self.inicio = 0.0
        self.pastaSaida = None

        v = QVBoxLayout(self)
        self.historico = QTextBrowser()
        self.historico.setOpenExternalLinks(True)
        v.addWidget(self.historico, 1)

        self.pedido = QPlainTextEdit()
        self.pedido.setPlaceholderText('Pedido para o Claude (Ctrl+Enter envia)')
        self.pedido.setFixedHeight(88)
        v.addWidget(self.pedido)

        h = QHBoxLayout()
        self.comandos = QCheckBox('Pode executar comandos')
        self.comandos.setChecked(True)
        self.comandos.setToolTip('Desligado: o Claude apenas le e grava arquivos.')
        h.addWidget(self.comandos)
        self.situacao = QLabel('')
        h.addWidget(self.situacao, 1)
        self.bNova = QPushButton('Nova conversa')
        self.bParar = QPushButton('Parar')
        self.bEnviar = QPushButton('Enviar')
        self.bNova.clicked.connect(self.novaConversa)
        self.bParar.clicked.connect(self.parar)
        self.bEnviar.clicked.connect(self.enviar)
        self.bParar.setEnabled(False)
        self.bEnviar.setDefault(True)
        for b in (self.bNova, self.bParar, self.bEnviar):
            h.addWidget(b)
        v.addLayout(h)
        QShortcut(QKeySequence('Ctrl+Return'), self, activated=self.enviar)

        self._escrever('<p style="color:#666">O pedido vai junto com o desenho aberto '
                       '(projeto, CRS, camadas e selecao). Vetores gravados na pasta '
                       '<b>CLAUDE</b> do Output directory entram no mapa no fim.</p>')

    # ---------------------------------------------------------- historico
    def _escrever(self, html):
        self.historico.moveCursor(QTextCursor.End)
        self.historico.insertHtml(html + '<br>')
        self.historico.moveCursor(QTextCursor.End)

    @staticmethod
    def _seguro(txt):
        txt = txt.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')
        return txt.replace('\n', '<br>')

    def _formatar(self, txt):
        txt = self._seguro(txt)
        txt = re.sub(r'\*\*(.+?)\*\*', r'<b>\1</b>', txt)
        return re.sub(r'`([^`]+?)`', r'<code>\1</code>', txt)

    def _ocupado(self, sim):
        self.bEnviar.setEnabled(not sim)
        self.bNova.setEnabled(not sim)
        self.bParar.setEnabled(sim)

    # ------------------------------------------------------------ acoes
    def novaConversa(self):
        if self.processo is None:
            self.sessao = None
            self.historico.clear()
            self.situacao.setText('Nova conversa')

    def parar(self):
        if self.processo is not None:
            self.processo.terminate()
            if not self.processo.waitForFinished(3000):
                self.processo.kill()

    def enviar(self):
        texto = self.pedido.toPlainText().strip()
        if not texto or self.processo is not None:
            return
        c = self.contexto()
        self.pastaSaida = os.path.join(c['pasta'], 'CLAUDE')
        os.makedirs(self.pastaSaida, exist_ok=True)

        mensagem = texto
        if c.get('texto'):
            mensagem = '[Desenho aberto no OBN Design]\n%s\n\n[Pedido]\n%s' % (c['texto'], texto)
        ferramentas = ['Read', 'Glob', 'Grep', 'Write', 'Edit']
        if self.comandos.isChecked():
            ferramentas.append('Bash')
        args = ['--print', mensagem,
                '--output-format', 'stream-json', '--verbose',
                '--allowedTools', ','.join(ferramentas),
                '--append-system-prompt',
                INSTRUCOES.format(app=c['app'], crs=c.get('crs') or '?', pasta=self.pastaSaida)]
        for d in [c['app']] + list(c.get('leitura') or []):
            args += ['--add-dir', d]
        if self.sessao:
            args += ['--resume', self.sessao]

        self._escrever('<p style="background:#eaf0f6;padding:4px"><b>Pedido:</b> %s</p>'
                       % self._seguro(texto))
        self.pedido.clear()
        self.pendente = b''
        self.inicio = time.time()

        p = QProcess(self)
        p.setWorkingDirectory(c['pasta'])
        amb = QProcessEnvironment.systemEnvironment()
        amb.insert('PATH', os.path.dirname(self.executavel) + os.pathsep + amb.value('PATH'))
        p.setProcessEnvironment(amb)
        p.readyReadStandardOutput.connect(self._saida)
        p.readyReadStandardError.connect(self._erro)
        p.finished.connect(self._fim)
        self.processo = p
        p.start(self.executavel, args)
        self._ocupado(True)
        self.situacao.setText('Trabalhando em %s ...' % c['pasta'])

    # ---------------------------------------------------------- processo
    def _erro(self):
        txt = bytes(self.processo.readAllStandardError()).decode('utf-8', 'replace').strip()
        if txt:
            self._escrever('<span style="color:#a00">%s</span>' % self._seguro(txt[-800:]))

    def _saida(self):
        self.pendente += bytes(self.processo.readAllStandardOutput())
        linhas = self.pendente.split(b'\n')
        self.pendente = linhas.pop()
        for linha in linhas:
            try:
                ev = json.loads(linha.decode('utf-8', 'replace'))
            except ValueError:
                continue
            self._evento(ev)

    def _evento(self, ev):
        tipo = ev.get('type')
        if ev.get('session_id'):
            self.sessao = ev['session_id']
        if tipo == 'assistant':
            for bloco in ev.get('message', {}).get('content', []):
                if bloco.get('type') == 'text' and bloco.get('text', '').strip():
                    self._escrever('<p>%s</p>' % self._formatar(bloco['text']))
                elif bloco.get('type') == 'tool_use':
                    e = bloco.get('input') or {}
                    alvo = (e.get('description') or e.get('command') or e.get('file_path')
                            or e.get('pattern') or '')
                    self._escrever('<span style="color:#888">&rarr; %s: %s</span>'
                                   % (bloco.get('name'), self._seguro(str(alvo)[:160])))
        elif tipo == 'result' and (ev.get('is_error') or ev.get('subtype') != 'success'):
            self._escrever('<p style="color:#a00">Erro: %s</p>'
                           % self._seguro(str(ev.get('result') or ev.get('subtype'))))

    def _fim(self, codigo, _estado):
        if self.pendente.strip():
            self.pendente += b'\n'
            self._saida()
        self.processo = None
        self._ocupado(False)
        seg = time.time() - self.inicio
        self.situacao.setText('Concluido em %.0f s' % seg if codigo == 0
                              else 'Interrompido (codigo %d)' % codigo)
        novos = []
        if self.pastaSaida and os.path.isdir(self.pastaSaida):
            for nome in sorted(os.listdir(self.pastaSaida)):
                arq = os.path.join(self.pastaSaida, nome)
                if (nome.lower().endswith(EXTENSOES_MAPA) and os.path.isfile(arq)
                        and os.path.getmtime(arq) >= self.inicio - 1):
                    novos.append(arq)
        if novos:
            self._escrever('<span style="color:#070">No mapa: %s</span>'
                           % self._seguro(', '.join(os.path.basename(a) for a in novos)))
            try:
                self.carregar(novos)
            except Exception as e:
                self._escrever('<span style="color:#a00">Nao carregou: %s</span>'
                               % self._seguro(str(e)))
