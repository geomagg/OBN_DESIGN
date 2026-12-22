import sys,os,shutil,struct,statistics,sqlite3
from PyQt5.QtWidgets import (QMainWindow,QAction, QMenu, QHBoxLayout, QVBoxLayout,
                             qApp, QApplication, QLabel, QPushButton,QLCDNumber, QSlider,
                             QGridLayout,QFileDialog, QTextEdit, QFrame, QActionGroup,
                             QMessageBox, QColorDialog, QStatusBar, QInputDialog,
                             QDockWidget, QWidget, QProgressDialog, QDialog, QSizePolicy,
                             QTableWidget, QTableWidgetItem, QProgressBar, QComboBox, QTextBrowser,
                             QListWidget, QListWidgetItem, QAbstractItemView, QDialogButtonBox,
                             QFormLayout, QDoubleSpinBox, QToolButton, QSpinBox, QCheckBox, QLineEdit, QStyleOptionButton, QStyle)
from PyQt5.QtGui import (QIcon, QColor, QFont, QPalette, QTextDocument, QPixmap, QImage,
                          QPainter, QPen, QBrush, QPolygonF, QDoubleValidator, QIntValidator,
                          QFontMetrics)
from PyQt5.QtCore import (Qt, QUrl, QFile, QDateTime, QThread, pyqtSignal, QTimer, QSize, QPointF,
                          QPoint, QEvent, QVariant, QObject, QRect)
from PyQt5.QtPrintSupport import QPrinter
from qgis.gui import (QgsMapCanvas, QgsMapToolZoom,QgsMapToolPan,QgsMapToolIdentify,
                      QgisInterface,QgsMapToolIdentify, QgsRubberBand,
                      QgsProjectionSelectionDialog, QgsMapToolEmitPoint)
from qgis.core import (QgsProject, QgsVectorLayer, QgsPoint, QgsPointXY, QgsRasterLayer, QgsRaster,
                       QgsDistanceArea,QgsColorRampShader,QgsRasterShader,
                       QgsMarkerSymbol,QgsSingleSymbolRenderer,QgsSingleBandPseudoColorRenderer,
                       QgsSpatialIndex,QgsRectangle,QgsFeature,QgsGeometry,QgsFeatureRequest,
                       QgsFillSymbol,QgsRendererRange,QgsGraduatedSymbolRenderer,
                       QgsSimpleFillSymbolLayer,QgsLineSymbol,
                       QgsCoordinateReferenceSystem, QgsCoordinateTransform, QgsField,
                       QgsVectorFileWriter,
                       QgsWkbTypes)
from map_tool import ConnectTool
from map_tool import infoTool
from map_tool import RectSelectTool
from map_tool import PointPickTool
from map_tool import MoveSelectionTool
from map_tool import CircleSelectTool
from map_tool import PolygonDrawTool
from assistente_claude import AssistenteClaude, localizarClaude
import math
import re
import bisect
import time
import urllib.parse
import json
import icons

# Binary format for the CMP cache file: 4-byte magic + a fixed header
# (extent + max offset, as 5 doubles) + one 32-byte record (mx,my,offset,
# azimuth as 4 doubles) per source-receiver pair. Reading/writing raw
# bytes like this is much faster than parsing a CSV line by line, and the
# file is smaller on disk too.

def _numericEdit(value, minimum, maximum, decimals=1, unit=None, parent=None):
    """Editable numeric field without spin-box +/- controls. Unit is shown outside the box."""
    container = QWidget(parent)
    row = QHBoxLayout(container)
    row.setContentsMargins(0, 0, 0, 0)
    row.setSpacing(6)
    edit = QLineEdit(container)
    edit.setAlignment(Qt.AlignRight)
    # width from the font (room for ~10 digits) -- a fixed 105 px box in
    # a fixed 125 px container left ~14 px for the unit, so with a
    # bigger screen font the unit was drawn over the box
    fm = edit.fontMetrics()
    edit.setFixedWidth(max(105, fm.horizontalAdvance('0') * 10 + 16))
    if decimals == 0:
        edit.setValidator(QIntValidator(int(minimum), int(maximum), edit))
        edit.setText(str(int(value)))
    else:
        edit.setValidator(QDoubleValidator(float(minimum), float(maximum), decimals, edit))
        edit.setText(("%.*f" % (decimals, float(value))).rstrip("0").rstrip("."))
    row.addWidget(edit, 0)
    if unit:
        unit_label = QLabel(unit, container)
        unit_label.setFixedWidth(unit_label.fontMetrics().horizontalAdvance(unit) + 4)
        row.addWidget(unit_label, 0)
    # natural size (box + unit), never stretched or squeezed by the form
    container.setSizePolicy(QSizePolicy.Fixed, QSizePolicy.Fixed)
    container.setFixedWidth(container.sizeHint().width())
    return container, edit

def _readNumericEdit(edit, minimum, maximum, integer=False):
    text = edit.text().strip().replace(',', '.')
    if not text:
        raise ValueError("Campo numerico vazio.")
    value = int(text) if integer else float(text)
    if value < minimum or value > maximum:
        raise ValueError("Valor fora da faixa permitida.")
    return value

CMP_MAGIC = b'CMP1'
CMP_HEADER_FMT = '<5d'   # xmin, xmax, ymin, ymax, max_offset
CMP_HEADER_SIZE = struct.calcsize(CMP_HEADER_FMT)
CMP_RECORD_FMT = '<4d'   # mx, my, offset, azimuth
CMP_RECORD_SIZE = struct.calcsize(CMP_RECORD_FMT)

APP_VERSION = "1.3"
APP_PROJECT = "UFF / SHELL"

# Layers > GeoPackage (was "Shapefiles") -- file dialog filter shared by
# every ogr*Input loader below. GeoPackage is a single-file OGR format
# (.gpkg) that replaces the old multi-file Shapefile (.shp/.dbf/.shx/...)
# as the vector format this app reads via QgsVectorLayer(path, name, 'ogr')
# -- that call is format-agnostic, so only the filter/labels change here.
GEOPACKAGE_FILE_FILTER = "GeoPackage (*.gpkg);;All files (*)"

# Project subfolders (under the working directory) separating the
# GeoPackages the app READS (inputs: bathymetry, nodes/shots received
# from outside, polygons...) from the ones it WRITES (Design-generated
# nodes/shots/sail). GPKG is the pre-split single folder, still read as
# a fallback for older projects (see _designGpkgPath).
GPKG_IN_SUBDIR = "GPKG_in"
GPKG_OUT_SUBDIR = "GPKG_out"
GPKG_LEGACY_SUBDIR = "GPKG"
ASCII_FILE_FILTER = "ASCII / txt (*.txt);;All files (*)"

# Layers > ascii files (was "txtfiles") -- default filename suggested in
# the Open dialog for each loader, matching this app's own on-disk
# convention (see the pol2.txt/polshot.txt startup auto-load above, and
# nodes.txt/shots.txt as typically named by the user).
ASCII_DEFAULT_FILENAMES = {
    'nodes': 'nodes.txt',
    'shots': 'shot.txt',
    'pol2': 'pol2.txt',
    'polshot': 'pol3.txt',
}

# View > Layer Order... -- every layer key this app can load, in the
# default top-to-bottom drawing order (topmost/first = drawn on top of
# the others on the map, matching QgsMapCanvas.setLayers' own
# convention). self.layerOrder (persisted, see _applyParams/
# _buildParamsDict) starts as a copy of this list and can be reordered
# by the user via the dialog; LAYER_ORDER_LABELS is the friendly name
# shown there, and LAYER_ORDER_VIEW_ACTIONS maps each key to the
# attribute name of its View-menu checkable QAction (self.actShowXLayer),
# used by both the "remove from map view" checkbox and Delete button in
# that same dialog.
LAYER_ORDER_KEYS = ['nodes', 'shots', 'sail', 'grid', 'bloco', 'pol2', 'polshot', 'halo',
                     'ringfence', 'obs_surf', 'obs_subsurf',
                     'bathymetry', 'fold_map', 'azimuth_map']
LAYER_ORDER_LABELS = {
    'nodes': 'Nodes',
    'shots': 'Shots',
    'sail': 'Sail',
    'grid': 'Grid',
    'bloco': 'Bloco',
    'pol2': 'Node Polygon',
    'polshot': 'Shot Polygon',
    'halo': 'Halo',
    'ringfence': 'Ring Fence',
    'obs_surf': 'Obstrucoes Superficie',
    'obs_subsurf': 'Obstrucoes Subsuperficie',
    'bathymetry': 'Bathymetry (raster)',
    'fold_map': 'Fold Map',
    'azimuth_map': 'Azimuth Map',
}
LAYER_ORDER_VIEW_ACTIONS = {
    'nodes': 'actShowNodesLayer',
    'shots': 'actShowShotsLayer',
    'sail': 'actShowSailLayer',
    'grid': 'actShowGridLayer',
    'bloco': 'actShowBlocoLayer',
    'pol2': 'actShowPolNodeLayer',
    'polshot': 'actShowPolShotLayer',
    'halo': 'actShowHaloLayer',
    'ringfence': 'actShowRingFenceLayer',
    'obs_surf': 'actShowObsSurfLayer',
    'obs_subsurf': 'actShowObsSubsurfLayer',
    'bathymetry': 'actShowRasterBathyLayer',
    'fold_map': 'actShowFoldLayer',
    'azimuth_map': 'actShowAzimuthLayer',
}

# Named color ramps offered for the Fold Map (Layer Preferences > Fold Map
# Layer > Color scale). Each is a low-to-high list of QColor -- the fold
# map is split into as many graduated classes as colors in the chosen ramp.
FOLD_COLOR_SCALES = {
    'Jet (azul-vermelho)': [
        QColor(0, 0, 255), QColor(0, 255, 255), QColor(0, 255, 0),
        QColor(255, 255, 0), QColor(255, 0, 0)],
    'Espectral (azul-verde-vermelho)': [
        QColor(50, 80, 168), QColor(70, 160, 200), QColor(130, 210, 140),
        QColor(240, 220, 100), QColor(230, 140, 60), QColor(210, 50, 50)],
    'Viridis (roxo-amarelo)': [
        QColor(68, 1, 84), QColor(59, 82, 139), QColor(33, 145, 140),
        QColor(94, 201, 98), QColor(253, 231, 37)],
    'Vermelho-Amarelo-Verde': [
        QColor(215, 25, 28), QColor(253, 174, 97), QColor(255, 255, 191),
        QColor(166, 217, 106), QColor(26, 150, 65)],
    'Escala de cinza': [
        QColor(235, 235, 235), QColor(180, 180, 180), QColor(120, 120, 120),
        QColor(70, 70, 70), QColor(10, 10, 10)],
    # The scales below are anchor colors -- the actual number of classes
    # comes from min/max/interval (Layer Preferences > Fold Map Layer >
    # Color scale) and the colors are interpolated between these anchors.
    'Turbo (azul-vermelho, suave)': [
        QColor(48, 18, 59), QColor(70, 117, 237), QColor(27, 207, 212),
        QColor(97, 252, 108), QColor(210, 233, 53), QColor(254, 155, 45),
        QColor(217, 56, 6), QColor(122, 4, 3)],
    'Verdes (claro-escuro)': [
        QColor(247, 252, 245), QColor(199, 233, 192), QColor(161, 217, 155),
        QColor(116, 196, 118), QColor(65, 171, 93), QColor(35, 139, 69),
        QColor(0, 90, 50), QColor(0, 60, 30)],
    'Azul-Verde (claro-escuro)': [
        QColor(247, 252, 240), QColor(204, 235, 197), QColor(123, 204, 196),
        QColor(67, 162, 202), QColor(8, 104, 172), QColor(8, 64, 129)],
    'Amarelo-Verde-Azul': [
        QColor(255, 255, 204), QColor(194, 230, 153), QColor(120, 198, 121),
        QColor(49, 163, 84), QColor(0, 104, 55), QColor(0, 69, 41)],
    'Azuis (claro-escuro)': [
        QColor(247, 251, 255), QColor(198, 219, 239), QColor(107, 174, 214),
        QColor(33, 113, 181), QColor(8, 48, 107)],
    'Plasma (azul-amarelo)': [
        QColor(13, 8, 135), QColor(126, 3, 168), QColor(204, 71, 120),
        QColor(248, 149, 64), QColor(240, 249, 33)],
    'Inferno (preto-amarelo)': [
        QColor(0, 0, 4), QColor(87, 16, 110), QColor(188, 55, 84),
        QColor(249, 142, 9), QColor(252, 255, 164)],
    'Magma (preto-branco)': [
        QColor(0, 0, 4), QColor(81, 18, 124), QColor(183, 55, 121),
        QColor(252, 137, 97), QColor(252, 253, 191)],
    'Cividis (azul-amarelo)': [
        QColor(0, 34, 78), QColor(65, 77, 107), QColor(124, 123, 120),
        QColor(188, 175, 111), QColor(253, 234, 69)],
    'Hot (preto-vermelho-branco)': [
        QColor(10, 0, 0), QColor(180, 0, 0), QColor(255, 90, 0),
        QColor(255, 210, 0), QColor(255, 255, 255)],
    'Terreno': [
        QColor(51, 51, 153), QColor(0, 153, 255), QColor(0, 204, 102),
        QColor(255, 255, 153), QColor(153, 102, 51), QColor(255, 255, 255)],
}

# Fold Map color range modes (Layer Preferences > Fold Map Layer > Color
# scale): 'theoretical' = 0 .. maximum theoretical fold of the survey,
# pi * (Xmax^2 - Xmin^2) / (4 * node_dx * node_dy) -- for Xmin = 0 that's
# (Xmax / (2*d))^2 * pi with a square node grid d x d; 'data' = min/max of
# the computed map; 'manual' = min/max/interval typed by the user.
FOLD_RANGE_MODES = [
    ('theoretical', 'Fold maximo teorico do levantamento'),
    ('data', 'Minimo/maximo do mapa calculado'),
    ('manual', 'Manual (minimo, maximo e intervalo)'),
]
FOLD_MAX_CLASSES = 60


# Logo chosen by the params/project JSON ("logo" key), if any -- takes
# precedence over LOGO_FILENAMES. Set via _setLogoFile().
_LOGO_OVERRIDE = [None]


def _resolveAppFile(name):
    """ A path from the JSON (absolute, or relative to the folder of
    mapMenu.py) as an absolute path, or None if it doesn't exist. """
    if not isinstance(name, str) or not name.strip():
        return None
    name = os.path.expanduser(name.strip())
    if not os.path.isabs(name):
        name = os.path.join(os.path.dirname(os.path.realpath(__file__)), name)
    return name if os.path.isfile(name) else None


def _setLogoFile(path):
    """ Use this logo file from now on (None = back to LOGO_FILENAMES),
    dropping the cached QImage so every place picks up the change. """
    _LOGO_OVERRIDE[0] = path
    del _LOGO_IMAGE_CACHE[:]


def _logoFilePath():
    """ Absolute path of the logo: the JSON's "logo" if set, else the
    first of LOGO_FILENAMES found next to mapMenu.py, or None if none
    is there -- printed to the terminal so a missing logo is easy to
    diagnose. """
    if _LOGO_OVERRIDE[0] and os.path.isfile(_LOGO_OVERRIDE[0]):
        return _LOGO_OVERRIDE[0]
    base = os.path.dirname(os.path.realpath(__file__))
    for name in LOGO_FILENAMES:
        path = os.path.join(base, name)
        if os.path.exists(path):
            return path
    print("[logo] nenhum arquivo encontrado em %s: %s" % (base, ", ".join(LOGO_FILENAMES)))
    return None


_LOGO_IMAGE_CACHE = []


def _logoImage():
    """ The logo as a QImage (cached), or None. """
    if _LOGO_IMAGE_CACHE:
        return _LOGO_IMAGE_CACHE[0]
    path = _logoFilePath()
    img = QImage(path) if path else QImage()
    if img.isNull():
        if path:
            print("[logo] nao foi possivel ler a imagem: %s" % path)
        return None
    _LOGO_IMAGE_CACHE.append(img)
    return img


class _ReportDocument(QTextDocument):
    """ QTextDocument that serves the logo for REPORT_LOGO_URL itself
    (setHtml() wipes resources added with addResource(), so the image
    has to be provided on demand instead). Used for the PDF. """
    def loadResource(self, rtype, url):
        if rtype == QTextDocument.ImageResource and url.toString().endswith(REPORT_LOGO_URL):
            img = _logoImage()
            if img is not None:
                return img
        return super().loadResource(rtype, url)


class _ReportBrowser(QTextBrowser):
    """ Same as _ReportDocument, for the on-screen report window. """
    def loadResource(self, rtype, url):
        if rtype == QTextDocument.ImageResource and url.toString().endswith(REPORT_LOGO_URL):
            img = _logoImage()
            if img is not None:
                return img
        return super().loadResource(rtype, url)


def _reportLineTable(key, caption, lengths_km, points=None):
    """ Per-line table of the Survey Report wrapped in collapse
    markers (<!--COLLAPSE:key:caption--> ... <!--/COLLAPSE:key-->):
    the report window shows it collapsed with a click-to-expand link
    (see _renderReportCollapsed); the PDF and an external browser show
    it in full. """
    has_pts = bool(points) and len(points) == len(lengths_km)
    head = "<tr><th>Line</th><th>Km</th>%s</tr>" % ("<th>Points</th>" if has_pts else "")
    body = "".join(
        "<tr><td>%d</td><td>%.2f</td>%s</tr>"
        % (i + 1, km, ("<td>%d</td>" % points[i]) if has_pts else "")
        for i, km in enumerate(lengths_km))
    cap = "%s (%d linhas)" % (caption, len(lengths_km))
    return ("<!--COLLAPSE:%s:%s-->"
            "<table border='1' cellspacing='0' cellpadding='4'>%s%s</table>"
            "<!--/COLLAPSE:%s-->" % (key, cap, head, body, key))


_REPORT_COLLAPSE_RE = re.compile(r"<!--COLLAPSE:(\w+):(.*?)-->(.*?)<!--/COLLAPSE:\1-->", re.S)


def _reportAddToc(html):
    """ Give every <h2> chapter an anchor and put a linked table of
    contents (Indice) right after the report header. Each chapter also
    gets a small 'topo' link back to the index. """
    titles = []

    def _anchor(m):
        i = len(titles) + 1
        titles.append(m.group(1))
        return ('<a name="sec%d"></a><h2>%s <small><a href="#toc">&#8593; indice</a></small></h2>'
                % (i, m.group(1)))

    body = re.sub(r"<h2>(.*?)</h2>", _anchor, html)
    if not titles:
        return html
    toc = ('<a name="toc"></a><p><b>Indice</b><br/>'
           + "<br/>".join('&nbsp;&nbsp;%d. <a href="#sec%d">%s</a>' % (i + 1, i + 1, t)
                          for i, t in enumerate(titles))
           + "</p>")
    first = body.find('<a name="sec1">')
    return body[:first] + toc + body[first:]


def _renderReportCollapsed(html, expanded):
    """ Report HTML for the on-screen window: each COLLAPSE block is
    shown as a clickable header (link 'toggle:<key>') and its table only
    when its key is in `expanded`. """
    def _sub(m):
        key, cap, inner = m.group(1), m.group(2), m.group(3)
        if key in expanded:
            return ('<p><a href="toggle:%s"><b>&#9660; %s</b></a> '
                    '<small>(clique para recolher)</small></p>%s' % (key, cap, inner))
        return ('<p><a href="toggle:%s"><b>&#9654; %s</b></a> '
                '<small>(clique para expandir)</small></p>' % (key, cap))
    return _REPORT_COLLAPSE_RE.sub(_sub, html)


def _resIcon(name):
    """ QIcon for `name` from the compiled resource (:/icons/<name>,
    icons.qrc -> icons.py); if icons.py hasn't been rebuilt yet with that
    file, fall back to the PNG next to mapMenu.py so the button still
    shows its image (looks in ICONS/ first, then next to mapMenu.py). """
    res = ':/icons/%s' % name
    if QFile.exists(res):
        return QIcon(res)
    here = os.path.dirname(os.path.realpath(__file__))
    local = os.path.join(here, 'ICONS', name)
    if not os.path.exists(local):
        local = os.path.join(here, name)
    if os.path.exists(local):
        print("Aviso: '%s' nao esta compilado em icons.py -- usando o arquivo %s "
              "(rode ./icon.sh)" % (name, local))
        return QIcon(local)
    print("Aviso: icone '%s' nao encontrado (nem em icons.py nem na pasta)" % name)
    return QIcon()


def _niceStep(span, target_classes=10):
    """ A 'round' class interval (1/2/2.5/5 x 10^n) giving roughly
    target_classes classes over `span`. """
    if span <= 0:
        return 1.0
    raw = span / float(target_classes)
    mag = 10 ** math.floor(math.log10(raw))
    cands = [m * mag for m in (1.0, 2.0, 2.5, 5.0, 10.0)]
    # the round interval whose class count is closest to the target
    return min(cands, key=lambda st: abs(span / st - target_classes))


def _interpRamp(anchors, t):
    """ Color at position t (0..1) linearly interpolated between the
    anchor QColors of a FOLD_COLOR_SCALES ramp. """
    if len(anchors) == 1:
        return QColor(anchors[0])
    t = min(max(t, 0.0), 1.0)
    pos = t * (len(anchors) - 1)
    i = min(int(pos), len(anchors) - 2)
    f = pos - i
    a, b = anchors[i], anchors[i + 1]
    return QColor(int(round(a.red() + (b.red() - a.red()) * f)),
                  int(round(a.green() + (b.green() - a.green()) * f)),
                  int(round(a.blue() + (b.blue() - a.blue()) * f)))
FOLD_COLOR_SCALE_DEFAULT = 'Jet (azul-vermelho)'

# Small JSON file, next to mapMenu.py, holding persisted app settings --
# currently just input_dir/output_dir (see _loadParams/_saveParams). Kept
# next to the script itself (not inside input_dir/output_dir) so it isn't
# affected by changing either of those.
PARAMS_FILENAME = "obn_design_params.json"

# Logo image, in the ICONS folder next to mapMenu.py -- used as the
# window/taskbar icon, as a corner overlay on the map canvas, in the
# Shooting Diagram and in the Survey Report. The first file of
# LOGO_FILENAMES that exists wins (ICONS/logo.png -- the app's own neutral
# OBN Design logo; each client's logo comes from the project folder,
# see _workDirLogoIcon -- falling back to GISIS). If
# none exists, the app runs normally with no logo shown (see
# __init__/initUI). The square taskbar icon used by the .desktop
# launcher is ICONS/logo_icon.png.
LOGO_FILENAMES = ("ICONS/logo.png", "ICONS/gisis_logo.png")
# Default square taskbar icon. Both can be overridden per project by the
# "logo" and "icon" keys of the params/project JSON (see
# MainWindow._applyLogoSettings).
ICON_FILENAME = "ICONS/logo_icon.png"
# Name the logo is registered under in report QTextDocuments
# (see _ReportDocument / _ReportBrowser).
REPORT_LOGO_URL = "gisislogo.png"
# Max height/width (px) of the logo overlay in the bottom-left corner of
# the map -- the logo is scaled to fit inside this box keeping its aspect
# ratio, so a wide logo doesn't cover half the canvas.
LOGO_HEIGHT_PX = 110
LOGO_MAX_WIDTH_PX = 480
# Icon size (px) of the Nodes/Shots/Diagram/Fold/Simulation/Report
# buttons on the right side of the toolbar (the rest uses the default)
TOOLBAR_BIG_ICON_PX = 40

HELP_HTML = """
<h2>OBN Design -- Manual rapido</h2>
<p>Ferramenta para desenho e QC de aquisicao sismica OBN: plotagem de nodes,
shots, sail lines e poligonos de area, alem de calculo de fold, azimute e
diagramas offset-azimute. O logo fica sobreposto no <b>canto inferior
esquerdo</b> do mapa e da animacao da Vessel Operations Simulation. Ele
vem da chave <code>"logo"</code> do JSON do projeto (padrao
<code>ICONS/logo.png</code>), e o icone da barra de tarefas da chave
<code>"icon"</code> (padrao <code>ICONS/logo_icon.png</code>); caminhos
relativos sao a partir da pasta do programa. O logo se reposiciona
sozinho quando a janela ou a legenda do fold/azimuth map muda de
tamanho.</p>

<h3>Barra de ferramentas</h3>
<ul>
<li><b>Pan / Zoom in / Zoom out / Full extent</b> -- navegacao basica no mapa.</li>
<li><b>Connect</b> -- clique em dois pontos no mapa; mostra distancia (km) e
azimute (graus) entre eles.</li>
<li><b>Select Area</b> -- selecione uma area no mapa; <b>botao direito no
botao</b> escolhe o formato: <i>Retangulo</i> (arraste), <i>Circulo</i>
(clique no centro e arraste ate o raio) ou <i>Poligono</i> (clique os
vertices; botao direito, duplo clique ou Enter fecha; Backspace desfaz o
ultimo vertice; Esc cancela). Mostra a area selecionada e a contagem
(ou, para Fold Map, o minimo/maximo/medio) da camada que estiver
DESENHADA NO TOPO no momento -- ou seja, a primeira da lista em
<i>View > Layer Order...</i> entre as que estao carregadas/visiveis.
Sem combo pra escolher: mude qual camada e analisada subindo-a no
Layer Order.</li>
<li><b>Info tool</b> -- clique numa feicao pra ver seus atributos
(linha/estacao, X/Y).</li>
<li><b>Select</b> -- ferramenta interativa de selecao (tambem no menu
<b>Select</b>; ver secao do menu Edit abaixo): pergunta se e por
<b>Point</b>, <b>Rectangle</b> ou <b>Circle</b>, e ativa a ferramenta
correspondente pra selecionar pontos da camada ativa (<i>Edit > Active
Layer</i> -- essa escolha e persistente: uma vez definida, vale pra
quantos Select forem usados depois, sem perguntar de novo). Mover a
selecao arrastando no mapa (<i>Move Selected</i>) fica no menu de botao
direito, depois de ja ter alguma coisa selecionada.</li>
<li><b>Deselect</b> -- limpa a selecao atual do Edit (mesma coisa que
Edit > Clear Selection).</li>
<li><b>Undo</b> (tambem no menu <b>Select</b>) -- desfaz a ultima edicao
(Delete ou Move) feita pelo Edit, restaurando o arquivo da camada pra
como estava antes. So um nivel: desfaz so a edicao mais recente. Logo
apos um Delete/Move, um popup com <b>Save</b>/<b>Discard</b> ja oferece
essa mesma opcao na hora (ver secao do menu Edit).</li>
<li><b>Calculate Nodes</b> / <b>Calculate Shots</b> / <b>Shooting
Diagram</b> / <b>Fold Map</b> / <b>Survey Report</b> -- no canto direito
da barra, sao atalhos de um clique pros mesmos <i>Design > Generate
Nodes</i>, <i>Design > Generate Shots</i>, <i>Design > Shooting
Diagram</i>, <i>Computations > Fold Map</i> e <i>Computations > Survey
Report (PDF)</i> (usam os parametros ja configurados em <i>Nodes Grid
(Design)</i> / <i>Shots Grid (Design)</i> / <i>Survey Report
(Parameters)</i>, sem abrir dialogo nenhum -- exceto o Shooting Diagram,
que continua pedindo os parametros a cada vez (nao ficam gravados quando
voce muda um valor so ali), mas agora ja vem preenchido com o intervalo de
tiro, numero de fontes e espacamento entre linhas de <i>Shots Grid
(Design)</i> -- que, por sua vez, sao atualizados automaticamente sempre
que uma camada de shots e lida (Layers) ou gerada (Design > Generate
Shots), entao o diagrama comeca sempre a partir da configuracao real de
shots em uso. Logo ao lado do botao <b>Fold Map</b>, um segundo botao
(mesmo icone da barra de cores, atalho <b>Ctrl+Shift+B</b>) liga/desliga
a legenda de cores do fold com um clique -- ver <i>Layer Preferences >
Fold Map Layer</i> abaixo.</li>
</ul>
<p>As coordenadas X/Y do cursor no mapa aparecem continuamente na
<b>barra de status</b> (embaixo da janela), arredondadas pra uma casa
decimal.</p>

<h3>Menu File</h3>
<ul>
<li><b>Working directory</b> -- UMA unica pasta usada tanto pra
entrada quanto pra saida de arquivos: e a pasta padrao aberta pelos
dialogos "Open file" do menu <i>Layers</i>, usada pra carregar
automaticamente pol2.txt/polshot.txt quando o programa abre, E TAMBEM
onde vao os arquivos gerados pelo programa -- os grids de <i>Design >
Generate Nodes/Shots</i> (incluindo o sail.txt automatico e as copias
GeoPackage em GPKG_out/), o cache <i>CMP File</i>, o PDF do <i>Survey
Report</i> e as subpastas RASTER/SNAPS/GPKG_out. As camadas de
ENTRADA em GeoPackage (batimetria, nodes, shots, poligonos...) ficam
em GPKG_in/, onde os dialogos de <i>Load layers > GeoPackage</i> ja
abrem. E perguntada (ou
confirmada) toda vez que o programa abre, alem de poder ser trocada
aqui a qualquer momento.</li>
<li><b>Set Project CRS</b> -- escolhe o sistema de referencia de
coordenadas deste projeto (o padrao e SIRGAS 2000 / UTM 23S,
EPSG:31983). NAO reprojeta nada -- as coordenadas dos arquivos
shapefile/txt sao lidas exatamente como estao, so passam a ser
rotuladas com o CRS escolhido. Vale para as camadas carregadas/geradas
DAQUI EM DIANTE; uma camada ja carregada mantem o CRS que tinha.</li>
<li><b>Save Project</b> (<b>Ctrl+Shift+S</b>) / <b>Save Project As...</b> /
<b>Open Project</b> -- salva (ou recarrega) num arquivo .json os
parametros deste projeto. <b>Save Project</b> grava direto no arquivo
do projeto ja aberto, sem perguntar nada -- util pra garantir que
nada se perde antes de sair (se ainda nao tem projeto aberto, se
comporta como Save Project As). <b>Save Project As...</b> sempre
pergunta um arquivo (novo ou outro), sem mexer no projeto atual.
Ambas salvam:
CRS, pastas de entrada/saida, os defaults de <i>Nodes/Shots Grid
(Design)</i>, os parametros de <i>Survey Report</i>, as cores/tamanhos
de <i>Layer Preferences</i> e o que esta marcado no menu <i>View</i>.
Util pra manter um arquivo de configuracao por projeto/levantamento,
em vez de um unico conjunto de preferencias compartilhado entre todos.
NAO salva as camadas em si (nodes/shots/sail/...) -- carregue-as
normalmente (menu Layers ou botoes OUT) depois de abrir o projeto.
<b>Open Project substitui o projeto atual no mapa</b>: todas as camadas
do projeto anterior saem do mapa e entram so os <b>poligonos de nodes e
de tiro</b> deste projeto (os arquivos de onde foram carregados, gravados
no projeto; ou pol2.txt / polshot.txt da pasta do projeto). O projeto
tambem lembra o <b>seu</b> ultimo Fold Map calculado: o botao Fold OUT
carrega esse, e nunca o fold de outro projeto que esteja na mesma pasta
RASTER.
Do mesmo jeito, com um projeto aberto, os Nodes/Shots/Sail gerados no
Design sao gravados em <i>GPKG_out/&lt;nome do projeto&gt;/</i> e o
projeto guarda esses arquivos <b>e a geometria com que foram gerados</b>
(azimute, espacamentos, numero de fontes). Os botoes OUT e o menu
<i>Design output</i> carregam sempre os do projeto aberto. Projeto antigo
sem esse registro: gere de novo, ou carregue o arquivo certo uma vez por
<i>Load layers > Design output > Nodes/Shots/Sail Lines...</i>. Depois de abrir um
projeto, carregar Nodes/Shots pelo Layers usa a direcao/espacamento/
numero de fontes que ja estao no projeto direto, sem perguntar (ver
Menu Layers acima). O nome do projeto aberto/salvo aparece sempre no
canto superior esquerdo do mapa ("Project: nome"); antes de abrir ou
salvar algum projeto, esse canto mostra "No project loaded". Enquanto
um projeto estiver aberto, qualquer alteracao feita depois (Design,
CRS, pastas, Survey Report, Layer Preferences, View) e salva
automaticamente TAMBEM no arquivo desse projeto -- nao so nas
preferencias padrao do programa -- para o projeto nunca ficar
desatualizado.</li>
<li><b>Show Project Info...</b> -- lista TUDO que esta valendo agora:
qual arquivo de projeto (se algum) esta aberto, CRS, pastas, os
defaults de <i>Nodes/Shots Grid (Design)</i>, os parametros de
<i>Survey Report</i>, as cores/tamanhos de <i>Layer Preferences</i>,
o que esta marcado em <i>View</i>, e tambem (so pra conferencia --
isso NAO fica salvo no projeto) a direcao/espacamento/numero de
fontes de qualquer Nodes/Shots/Sail que estejam carregados no
momento. Util logo depois de um <b>Open Project</b> pra confirmar que
tudo veio certo, sem precisar abrir cada dialogo de Design/Preferences
um por um.</li>
<li><b>Exit</b> -- fecha o programa.</li>
</ul>

<h3>Menu Layers</h3>
<p>Carregar camadas manualmente, por GeoPackage (<i>GeoPackage</i>, .gpkg --
antigo <i>Shape_files</i>/shapefile) ou por arquivo texto delimitado
(<i>ascii files</i>, .txt -- antigo <i>txtfiles</i>): Nodes, Shots, Sail,
Grid, Node Polygon, Shot Polygon. Os poligonos (pol2/polshot) sao montados
automaticamente a partir de uma lista ordenada de vertices. Recarregar
qualquer uma dessas camadas <b>substitui</b> a anterior (nao fica a antiga
"escondida" por baixo) e ja exibe a nova automaticamente.</p>
<p><b>Entrada x saida.</b> Dentro da pasta de trabalho ha duas subpastas
de GeoPackage: <i>GPKG_in</i>, para as camadas de <b>entrada</b>
(batimetria, nodes/shots recebidos, poligonos, bloco, ring fence,
obstrucoes), e <i>GPKG_out</i>, onde o programa grava o que ele mesmo
<b>gera</b> em <i>Design</i> (nodes.gpkg, shots.gpkg, sail.gpkg). O
submenu <i>GeoPackage (input - GPKG_in)</i> e o raster de batimetria ja
abrem em GPKG_in; o submenu <i>Design output (GPKG_out)</i> carrega as
camadas geradas (todas de uma vez, ou uma a uma), e o seu ultimo item,
<i>Manage GPKG_out...</i>, lista tudo o que esta em GPKG_out (subpastas
de cada projeto e o cache CMP incluidos) e apaga os arquivos
selecionados, descarregando antes do mapa as camadas que vem deles. Na janela <i>Layer
Order</i>, cada camada mostra de onde veio: <i>[GPKG_in]</i> ou
<i>[GPKG_out]</i>. Projetos antigos que ainda tem a pasta <i>GPKG</i>
continuam carregando dela enquanto nao houver o arquivo em GPKG_out.</p>
<p><b>Carregamento rapido.</b> Na barra de ferramentas ha botoes com
o selo verde <i>OUT</i> (Nodes, Shots, Sail Lines): um clique carrega
direto o nodes.gpkg / shots.gpkg / sail.gpkg de GPKG_out, sem dialogo
nem perguntas. Um quarto botao OUT, com o icone do Fold, carrega o
<b>ultimo Fold Map calculado</b> (o fold_map_*.gpkg mais recente da pasta
RASTER), ja com a escala de cores e a legenda. Para tirar tudo do mapa de uma vez: <i>View > Unload All
Layers</i>, o botao <i>Unload all</i> na caixa ACTIVE LAYERS, ou
<i>Remove All</i> na janela Layer Order (os arquivos no disco nao sao
apagados). Mostrar/esconder ou reordenar camadas nao muda mais o zoom:
o mapa so volta para a extensao total quando uma camada nova aparece
pela primeira vez.</p>
<p>No submenu <i>ascii files</i>, o dialogo de abrir arquivo ja vem com um
nome de arquivo sugerido por camada: <i>nodes.txt</i> (Nodes), <i>shot.txt</i>
(Shots), <i>pol2.txt</i> (Node Polygon) e <i>pol3.txt</i> (Shot Polygon) --
basta trocar de pasta/nome se o seu arquivo for diferente.</p>
<p><i>pol2.txt</i> e <i>polshot.txt</i>/<i>pol3.txt</i> sao carregados e
exibidos automaticamente ao abrir o programa, se estiverem na pasta de
dados (se algum desses arquivos nao existir ou for invalido, o programa
abre normalmente sem ele). <i>Nodes/Shots/Sail/Grid</i> precisam ser
carregados manualmente pelo menu Layers.</p>
<p>Ao carregar Nodes, Shots ou Sail manualmente (shapefile ou txt), o
programa pergunta <b>"Quer entrar com o azimute e o espacamento X/Y das
linhas?"</b>. Respondendo <i>Sim</i>, voce informa diretamente a direcao
real das linhas (azimute, 0 = Norte, sentido horario) e os espacamentos X
(ao longo da linha) e Y (entre linhas) -- esses valores passam a ser
usados tal e qual no <b>Survey Report</b>, em vez de o programa tentar
medi-los a partir da geometria carregada (o que e menos confiavel com
dados reais: uma estacao faltando, ruido de coordenadas ou efeitos de
borda perto de um poligono irregular podem distorcer a medida). Cancelar
qualquer um dos campos individualmente volta a medir/estimar so aquele
valor a partir da geometria; respondendo <i>Nao</i> à pergunta inicial,
tudo e medido/estimado automaticamente, como antes. Ao carregar
especificamente a camada <b>Shots</b> (e so ela), o programa tambem
pergunta o <b>numero de fontes</b> (flip-flop/flip-flap-flop) usado na
aquisicao dessa camada -- esse valor e o que aparece como "Numero de
fontes" na secao Shots do <b>Survey Report</b>; se voce nao informar,
o relatorio usa o padrao configurado em <i>Shots Grid (Design)</i>.
Camadas geradas pelo <b>Design > Generate Nodes/Shots</b> ja guardam
azimute, espacamento e (no caso de Shots) numero de fontes usados
automaticamente, sem perguntar de novo. O que voce informa aqui pra
Nodes/Shots tambem fica salvo nos defaults de <i>Nodes/Shots Grid
(Design)</i> (mesmo lugar que <i>Save Project</i> grava) -- entao, se
voce ja tiver aberto um projeto nesta sessao (<b>File > Open
Project</b>), carregar Nodes ou Shots pelo menu Layers <b>nao pergunta
mais nada</b>: usa direto a direcao/espacamento/numero de fontes que ja
estao no projeto aberto. Essa pergunta so volta a aparecer numa sessao
nova, antes de qualquer projeto ser aberto.</p>

<h3>Menu Edit</h3>
<p>Selecionar, deletar, mover e listar pontos de qualquer camada de
pontos carregada (<i>nodes</i>, <i>shots</i>, <i>sail</i>, <i>grid</i>,
etc.) -- diretamente no mapa. Fluxo de uso:</p>
<ol>
<li><b>Active Layer</b> (Edit > Active Layer): escolhe <b>de qual camada</b>
Select/Delete/Move/List vao atuar -- a lista e montada na hora, com
qualquer camada de pontos que estiver carregada naquele momento (nodes,
shots, sail, grid, etc.), nao so 3 fixas. <b>Essa escolha e
persistente</b> (fica valendo ate voce trocar aqui de novo) -- e o UNICO
lugar onde a camada e escolhida; o Select (proximo item) nao pergunta
mais isso toda vez. Trocar de camada aqui limpa a selecao atual.
<b>Fold Map</b> tambem aparece nessa lista quando esta carregado, mas e
uma camada de poligonos, entao Select/Delete/Move/List (que so entendem
pontos) mostram um aviso e nao fazem nada se voce escolhe-lo aqui; pra
inspecionar bins de fold, use o <i>Select Area</i> (com o Fold Map no
topo do Layer Order).</li>
<li><b>Select</b> (barra de ferramentas <b>e</b> menu <b>Select</b>):
pergunta se a selecao vai ser por <b>Point</b> (clique perto de um ponto,
alternando ele dentro/fora da selecao), <b>Rectangle</b> (arraste um
retangulo -- todo ponto da camada ativa dentro dele entra na selecao) ou
<b>Circle</b> (arraste do centro pro raio desejado -- todo ponto dentro
do circulo entra na selecao), e ativa a ferramenta escolhida. A caixa de
dialogo continua aparecendo toda vez, mas <b>lembra a ultima opcao
escolhida</b> como padrao (gravada no arquivo de parametros -- veja
"Arquivo de parametros" mais abaixo), em vez de sempre voltar pra
Rectangle. <b>Uma selecao (um clique, um retangulo ou um circulo) ja
desativa a ferramenta</b> (volta pro Pan) -- pra continuar selecionando
mais em seguida sem precisar clicar em Select de novo (e escolher o
formato outra vez), <b>segure Ctrl</b> durante o clique/arrasto.</li>
<li>Os pontos selecionados ficam destacados no mapa com um marcador
amarelo, e a barra de status mostra quantos estao selecionados.</li>
<li><b>Move Selected</b> (menu de <b>botao direito do mouse</b>, ver
abaixo -- nao tem botao proprio na barra/menu Select, so faz sentido
depois de ja ter uma selecao): arraste em qualquer lugar do mapa (nao
precisa comecar exatamente em cima de um ponto selecionado) -- o
deslocamento do arrasto e aplicado a <b>todos</b> os pontos selecionados
ao soltar o botao. Uma previa (marcadores laranja) e mostrada durante o
arrasto. Ao soltar, abre o mesmo popup de <b>Save</b>/<b>Discard</b> que o
Delete Selected (ver abaixo).</li>
<li><b>Delete Selected</b> (menu Edit): apaga os pontos selecionados,
depois de confirmar -- e, logo em seguida, abre um popup com
<b>Save</b>/<b>Discard</b> (ver abaixo) pra manter ou descartar a
edicao.</li>
<li><b>List Selected...</b> (menu Edit): abre uma janela com uma tabela
(Linha, Estacao, X, Y) dos pontos selecionados, ordenada por
Linha/Estacao.</li>
<li><b>Clear Selection</b> (menu Edit, menu Select <b>e</b> barra de
ferramentas -- botao <b>Deselect</b>): limpa a selecao atual sem alterar
nada nos dados.</li>
<li><b>Undo</b> (barra de ferramentas <b>e</b> menu <b>Select</b>):
desfaz o Delete ou Move mais recente, restaurando o arquivo da camada
afetada pra como estava logo antes -- so um nivel (a proxima edicao
substitui o que dava pra desfazer). Faz a mesma coisa que clicar em
<b>Discard</b> no popup de Save/Discard (proximo item), mas pode ser
usado depois, a qualquer momento antes da proxima edicao -- nao so no
instante em que o popup aparece.</li>
<li><b>Save / Discard</b> (popup que aparece logo apos um Delete ou Move
bem sucedido): <b>Save</b> so fecha o popup e mantem a edicao (o arquivo
ja foi reescrito); <b>Discard</b> desfaz a edicao na hora, restaurando o
arquivo da camada pra como estava antes -- e o mesmo que usar o Undo
logo em seguida. So aparece quando ha um arquivo original pra restaurar
(veja a nota sobre "Salvar como" no fim desta secao); quando nao ha, o
popup vira uma mensagem informativa simples, sem Save/Discard.</li>
<li>Enquanto houver pontos selecionados, <b>clique com o botao direito do
mouse</b> em <b>qualquer lugar do mapa</b> (nao so nas barras/menus --
funciona em cima do mapa mesmo, onde a selecao realmente esta) pra abrir
um menu rapido com <b>Move Selected</b>, <b>Delete Selected</b>,
<b>Info</b> (numero de pontos selecionados) e <b>Deselect All</b> --
atalho pras mesmas acoes, sem precisar ir ate o menu/barra de
ferramentas. Sem nenhuma selecao ativa, o botao direito mostra o menu
padrao da janela (New/Open/Quit).</li>
</ol>
<p>Delete e Move <b>reescrevem o arquivo .txt</b> que esta por tras da
camada (o mesmo formato "x y s l" usado por <i>Design > Generate
Nodes/Shots</i>) e recarregam a camada automaticamente -- sem pedir
confirmacao de "Salvar como", exceto quando esse arquivo de origem nao
pode ser identificado com seguranca (por exemplo, uma camada carregada de
um shapefile), caso em que um dialogo normal de "Salvar como" e aberto
pra nao sobrescrever um arquivo em formato diferente (e nesse caso o
<b>Undo</b> tambem nao fica disponivel pra essa edicao especifica, ja que
nao ha um arquivo original pra restaurar). Depois de qualquer Delete/Move
bem sucedido a selecao e limpa automaticamente (a camada recarregada tem
pontos "novos" pro QGIS) -- selecione de novo se precisar continuar
editando.</p>

<h3>Menu View</h3>
<p>Checkboxes pra mostrar/esconder cada camada carregada: nodes, shots,
sail, grid, Node Polygon (pol2), Shot Polygon (polshot), <b>Halo (poligono
expandido)</b>, raster de batimetria, fold map e azimuth map -- alem do
checkbox <i>Statusbar</i>. <b>O estado de todos esses checkboxes fica
gravado no arquivo de parametros</b> (veja "Arquivo de parametros" mais
abaixo) e e restaurado automaticamente na proxima vez que o programa
abrir -- nao precisa reconfigurar toda vez quais camadas ficam visiveis.</p>
<p><b>Layer Order...</b> (Ctrl+Shift+L, tambem na toolbar) -- abre uma lista
com todas as camadas que o programa sabe carregar. Nela voce pode: arrastar
para reordenar (o item no topo da lista fica desenhado por cima dos demais
no mapa); marcar/desmarcar cada camada carregada para mostrar/esconder no
mapa (mesmo efeito do checkbox dela aqui no menu View); e selecionar uma
camada e clicar em <i>Delete (descarregar)</i> para remove-la da memoria --
o arquivo original no disco nao e apagado, so precisa ser recarregado (ou
recalculado, no caso de Fold Map/Azimuth Map) se for usar de novo. A ordem
tambem fica gravada no arquivo de parametros.</p>

<h3>Menu Layer Preferences</h3>
<ul>
<li><b>Nodes / Shots / Sail Layer</b> -- <i>Color</i>, <i>Size</i> e
<b>Transparency</b> (0-100%) de cada uma.</li>
<li><b>Nodes / Shots Polygon Layer</b> e <b>Halo Polygon Layer</b> --
<i>Color</i>, <i>Line width</i> e <b>Transparency</b> de cada poligono.</li>
<li><b>Fold Map Layer</b>:
  <ul>
  <li><i>Transparency</i> -- opacidade da camada.</li>
  <li><b>Color scale</b> (<b>Ctrl+B</b>) -- uma janela so com: a
  <i>escala</i> (Jet, Turbo, Espectral, Viridis, Plasma, Inferno, Magma,
  Cividis, Verdes, Azul-Verde, Amarelo-Verde-Azul, Azuis,
  Vermelho-Amarelo-Verde, Hot, Terreno, Cinza; com opcao de inverter) e a
  <i>faixa</i> das classes: <b>Fold maximo teorico</b> (padrao: de 0 ate
  &pi;&middot;(Xmax&sup2;&minus;Xmin&sup2;)/(4&middot;dx&middot;dy), com
  Xmax/Xmin = offsets usados no calculo do fold e dx/dy = espacamento dos
  nodes -- ex.: 8000 m e nodes 400x400 m da (8000/800)&sup2;&middot;&pi;
  = 314), <b>minimo/maximo do mapa</b>, ou <b>Manual</b> com minimo,
  maximo e intervalo. O numero de classes sai de (max&minus;min)/intervalo
  (ate 60) e as cores sao interpoladas na escala. Valores abaixo do
  minimo ou acima do maximo entram na primeira/ultima classe
  (&lt; x / &gt;= x). A faixa e o intervalo ficam gravados; o nome da
  escala continua voltando pra <i>Jet</i> quando o programa abre.</li>
  <li><i>Show bin grid lines</i> (checkbox) -- liga/desliga o contorno
  preto em volta de cada celula (bin) do fold map: marcado, fica com
  aparencia de grade; desmarcado, uma superficie de cor mais continua.</li>
  <li><i>Show color legend</i> (checkbox) -- mostra/esconde o painel
  lateral com a legenda de cores. <b>Aparece automaticamente</b> toda vez
  que um novo Fold Map e calculado (Computations > Fold Map), sem
  precisar marcar na mao. Tambem disponivel como botao na barra de
  ferramentas, ao lado do botao <b>Fold Map</b>, com atalho
  <b>Ctrl+Shift+B</b>.</li>
  </ul>
</li>
<li><b>Azimuth Map Layer</b> -- <i>Transparency</i> e <i>Show color
legend</i> (mesma ideia do Fold Map, mas sem escolha de escala de cor
nem grid lines).</li>
</ul>
<p><b>Todos os ajustes acima, exceto a Color scale do Fold Map, sao
gravados no arquivo de parametros</b> e recarregados automaticamente na
proxima abertura do programa.</p>

<h3>Menu Preferences</h3>
<ul>
<li><b>Background color</b> -- cor de fundo do canvas.</li>
</ul>
<p><b>Data directory (input)</b> e <b>Output directory (calculated
files)</b> moraram aqui antes -- depois viraram dois itens separados no
<b>menu File</b>, e agora sao um unico <b>Working directory</b>, tambem
no <b>menu File</b> (veja acima).</p>

<h3>Menu Design</h3>
<p><b>Generate Nodes</b> e <b>Generate Shots</b> sao acoes de <b>um clique</b>:
nao abrem mais dialogos perguntando parametro por parametro a cada
execucao. Todos os parametros de cada um ficam fixados nos submenus
<i>Nodes Grid (Design)</i> / <i>Shots Grid (Design)</i>, logo abaixo de
cada acao no proprio menu Design -- ajuste-os uma vez (cada item abre uma
caixa pequena, ou funciona como um checkbox) e eles ficam valendo, ja
gravados automaticamente no arquivo de parametros, para todas as proximas
vezes que voce clicar em Generate Nodes/Generate Shots.</p>
<p><b>Generate Nodes / Generate Shots so CALCULAM e GRAVAM</b> (txt +
GeoPackage do projeto em GPKG_out) -- <b>nao plotam</b> nada no mapa, porque
plotar uma camada grande e o que mais demora. No fim aparece o resumo e o
tempo; para ver as camadas use os botoes <b>Nodes OUT</b>, <b>Shots OUT</b>
e <b>Sail OUT</b> da barra de ferramentas. Nodes/Shots/Sail antigos que
estivessem no mapa sao retirados, ja que deixaram de corresponder ao
desenho novo.</p>
<ul>
<li><b>Generate Nodes (grid in Polygon)</b> -- cria um grid regular de nodes
dentro do poligono <i>pol2</i> (Node Polygon), usando os parametros
configurados em <i>Nodes Grid (Design)</i>, e salva direto no arquivo de
saida configurado (sem pedir confirmacao), ja carregando a camada.
<p><b>Nodes Grid (Design)</b> (submenu):</p>
  <ul>
  <li><i>Line spacing X (dx)</i> -- espacamento entre nodes ao longo da
  linha (padrao 50 m).</li>
  <li><i>Line spacing Y (dy)</i> -- espacamento entre linhas (padrao
  50 m).</li>
  <li><i>Line direction (azimuth)</i> -- 0 = Norte, sentido horario.</li>
  <li><i>Starting line number (L)</i> e <i>Starting node number
  (S)</i> -- numeracao inicial dos pontos gerados.</li>
  <li><i>Stagger nodes between lines</i> (checkbox) -- linhas
  pares deslocadas em dx/2, padrao "tijolo".</li>
  <li><i>Include polygon boundary</i> (checkbox) -- inclui pontos exatamente
  na borda do poligono.</li>
  <li><i>Output filename</i> -- nome do arquivo gerado dentro da
  pasta de saida (padrao <i>nodes_design.txt</i>).</li>
  </ul>
</li>
<li><b>Generate Shots (grid in Polygon)</b> -- mesma logica, dentro do
poligono <i>polshot</i> (Shot Polygon) ou do <b>Halo</b> (veja abaixo),
usando os parametros configurados em <i>Shots Grid (Design)</i>, e salva
direto no arquivo de saida configurado. <b>Roda em segundo plano</b>
(o programa nao trava enquanto calcula -- uma barra de progresso
aparece no canto direito da barra de status, junto com uma mensagem de
texto do que esta sendo feito no momento, cobrindo cada etapa: gerar o
grid, salvar o .txt, calcular as sail lines, salvar o .txt delas, e por
fim carregar as camadas) e avisa com uma janela quando tudo estiver
pronto e carregado. <b>Nem shots nem as Sail Lines calculadas junto (veja
abaixo) sao exibidas automaticamente no mapa</b> -- marque o checkbox
correspondente em <i>View</i> quando quiser ve-las; ate la elas ja
estao carregadas e utilizaveis em tudo (Edit, CMP, Survey Report),
so nao aparecem desenhadas.
<p><b>Shots Grid (Design)</b> (submenu):</p>
  <ul>
  <li><i>Shot spacing (dx)</i>, <i>Line spacing
  (dy)</i>, <i>Line direction (azimuth)</i>, <i>Starting line number
  (L)</i>, <i>Starting shot number (S)</i> -- mesmo sentido que em
  Nodes.</li>
  <li><i>Number of sources (flip-flop)</i> -- de 1 a 6, simula o padrao de
  disparo flip-flop/flip-flap-flop: cada fonte dispara em rodizio a um
  intervalo fixo -- o "pop" (intervalo real entre disparos de uma mesma
  fonte) = intervalo de tiro / numero de fontes.</li>
  <li><i>Stagger shots between source lines</i> (checkbox, padrao
  <b>desmarcado</b>) -- marcado, cada linha de fonte e deslocada ao longo
  do rumo por `(indice da linha mod numero de fontes) x pop`; desmarcado,
  as fontes ficam separadas so lateralmente (dy), todas as linhas
  comecando na mesma posicao ao longo do rumo. Com 1 fonte nao ha
  escalonamento de qualquer forma.</li>
  <li><i>Include polygon boundary</i> (checkbox) -- mesmo sentido que em
  Nodes.</li>
  <li><i>Use expanded polygon (halo)</i> (checkbox) -- quando marcado,
  o grid de shots e gerado dentro do poligono <b>Halo</b> (veja
  "Computations > Nodes Halo" abaixo) em vez do <i>polshot</i> original;
  util pra cobrir a area de fold completo alem da borda dos nodes.</li>
  <li><i>Output filename</i> -- nome do arquivo gerado dentro da
  pasta de saida (padrao <i>shots_design.txt</i>).</li>
  </ul>
<p><b>Alem disso, ao gerar Shots, as Sail Lines (linhas de navegacao) sao
calculadas e salvas automaticamente</b> -- nao existe um item de menu
separado pra isso, e nenhuma pergunta extra e feita. A logica: uma sail
line nao e independente das linhas de tiro, ela e definida por elas.
Reaproveitando os mesmos parametros configurados pra Shots:
  <ul>
  <li><b>espacamento entre sail lines</b> = numero de fontes x espacamento
  entre linhas de tiro (ex.: 2 fontes com linhas de tiro a cada 50 m ->
  sail lines a cada 100 m);</li>
  <li>cada sail line fica <b>centrada</b> entre seu grupo de linhas de
  fonte (com 2 fontes: entre as linhas de tiro 1 e 2, depois entre 3 e 4,
  e assim por diante);</li>
  <li><b>espacamento entre pontos ao longo da sail line</b> = "pop"
  (intervalo de tiro / numero de fontes).</li>
  </ul>
A numeracao das sail lines (L/S) e independente da numeracao das linhas
de tiro -- sempre comeca em 1. O resultado e salvo <b>sem pedir
confirmacao</b>, sempre como <i>sail.txt</i> na pasta de saida
(sobrescrevendo a versao anterior), e ja carregado como a camada
<i>sail</i>.</p></li>
<li><b>Shooting Diagram</b> -- diagrama parametrico e rapido do padrao de
disparo (linhas de fonte, linha de navegacao/vessel e os pops), desenhado
so a partir de valores digitados na hora (numero de fontes, espacamento
de tiro, espacamento entre linhas, numero de passadas do navio a mostrar,
extensao ao longo da linha, velocidade do navio) -- <b>nao le as camadas
reais</b> de nodes/shots/sail, entao fica instantaneo independente do
tamanho do levantamento real. Mostra tambem SI (shot interval), PI (pop
interval), separacao lateral entre fontes, intervalo entre sail lines e o
Blending (tempo entre disparos consecutivos, calculado a partir da
velocidade do navio). Requer a biblioteca <i>matplotlib</i> instalada no
Python do QGIS.</li>
</ul>

<h3>Arquivo de parametros</h3>
<p>Todas as preferencias acima -- diretorios de entrada/saida, os
parametros e nomes de arquivo de saida de <i>Nodes Grid (Design)</i> e
<i>Shots Grid (Design)</i>, os parametros de <b>Survey Report
(Parameters)</b> (velocidade do navio, tempo de mudanca de linha, offset
maximo do levantamento, tempo de registro, amostragem e nome do arquivo
de saida), todos os itens
de <b>Layer Preferences</b> (cores, tamanhos, espessuras e
<b>transparencias</b> de todas as camadas, incluindo Fold/Azimuth Map --
exceto a <i>Color scale</i> do Fold Map, que nunca e gravada, veja acima),
todos os checkboxes do <b>menu View</b> (incluindo Statusbar), e a
<b>ultima forma escolhida no Select</b> (Point/Rectangle/Circle, veja
menu Edit acima) -- ficam gravados automaticamente, a cada alteracao,
num arquivo
<code>obn_design_params.json</code> guardado na mesma pasta do programa
(<i>mapMenu.py</i>). Voce nao precisa mexer nesse arquivo diretamente: ele
e lido sozinho quando o programa abre e reescrito sozinho sempre que voce
muda algo pelos menus. Se preferir, pode editar o arquivo a mao (e um JSON
simples, com um valor por linha) com o programa fechado -- por exemplo pra
copiar as mesmas preferencias pra outra instalacao; se o arquivo estiver
ausente ou corrompido, o programa simplesmente usa os valores padrao,
sem travar.</p>

<h3>Menu Help</h3>
<p>Este manual (<b>Manual / Help</b>) e a caixa <b>About</b> (versao do app
e projeto associado).</p>

<h3>Menu Computations</h3>
<ul>
<li><b>Fold Map</b> -- mapa de fold (cobertura CMP) por bin, numa faixa de
offset escolhida (minimo e maximo), com <b>Bin X</b> e <b>Bin Y</b>
independentes (mesmo calculo do NODESQC: cada ponto medio fonte-receptor
vai para o bin mais proximo). Na primeira vez o bin e sugerido como
dx/2 x dy/2 dos shots; depois ficam os ultimos valores usados. Mostra uma barra de progresso durante
o calculo, mesmo quando reaproveita o <i>CMP File</i> ja existente (veja
abaixo) -- levantamentos grandes podem levar um tempo pra ler o cache
inteiro, e a barra evita que o programa pareca travado nesse meio tempo.
A escala de cor, o contorno das celulas (grid) e a legenda sao
configuraveis em <i>Layer Preferences > Fold Map Layer</i> (veja acima);
a legenda de cores aparece automaticamente assim que o calculo termina.</li>
<li><b>Azimuth Map</b> -- azimute medio (circular) por bin, na mesma logica
de bins do Fold Map.</li>
<li><b>Fold Rose (Azimuth)</b> -- diagrama polar offset x azimute: angulo =
azimute (0 = Norte, sentido horario), raio = offset (aneis), cor = fold.
Requer a biblioteca <i>matplotlib</i> instalada no Python do QGIS.</li>
<li><b>Cache CMP (automatico)</b> -- cache em disco (formato binario .cmp, compacto e
rapido de ler/escrever) dos pares fonte-receptor (midpoint, offset,
azimute). Gerado e atualizado automaticamente na primeira vez que voce
calcula Fold/Azimuth/Rose; calculos seguintes com offset menor ou igual ao
ja calculado reaproveitam o arquivo, sem refazer a busca espacial nem
estourar memoria em levantamentos grandes (os pares sao gravados direto no
disco conforme sao calculados, nunca ficam todos na RAM de uma vez). O
cache fica em GPKG_out/&lt;projeto&gt;/ (um por projeto), e reaproveitado
sozinho quando voce recarrega os MESMOS arquivos de nodes/shots do projeto
(inclusive depois de fechar e reabrir o programa) e e descartado sozinho se
eles mudarem. Nao ha nada para fazer manualmente -- por isso nao existe
mais um submenu para ele.</li>
<li><b>Nodes Halo (Expand Polygon)</b> -- expande (buffer pra fora) o
poligono <i>pol2</i> (Node Polygon) por uma distancia fixa que voce
informa (em metros), de modo que todo ponto da nova borda fique exatamente
aquela distancia do poligono original. Salva o resultado como uma nova
camada de poligono <b>halo</b> (com seu proprio checkbox no menu View e
submenu de cor/espessura em Layer Preferences), util como area de
cobertura extra pra gerar shots alem da borda dos nodes -- veja o checkbox
<i>Use expanded polygon (halo)</i> em <i>Design > Shots Grid
(Design)</i>.</li>
<li><b>Survey Report (PDF)</b> (Ctrl+R, tambem na toolbar) -- gera um
relatorio (com o logo da GISIS no topo) resumindo as camadas <i>nodes</i>,
<i>shots</i> e <i>sail</i> que estiverem carregadas no momento (cada secao
e pulada, com um aviso, se a camada correspondente nao estiver carregada).
E uma acao de <b>um clique</b> -- os parametros usados (velocidade do
navio, tempo de mudanca de linha, offset maximo do levantamento, tempo de
registro e amostragem) vem de <b>Survey Operation Parameters</b> e de
<b>Design > Check Design Parameters</b>, sem
nenhum dialogo perguntado na hora de gerar -- inclusive o PDF e salvo
direto no arquivo configurado, sem pedir onde salvar. Abre numa
<b>janela</b> assim que e calculado, alem de ser salvo em <b>PDF</b> (a
janela aparece mesmo que o PDF nao seja salvo por algum erro).
<p><b>O Survey Report nao tem parametros proprios</b> -- ele usa:</p>
  <ul>
  <li><b>Computations > Survey Operation Parameters...</b> (a mesma janela
  da Vessel Operations Simulation): velocidade do navio fonte (tempo das
  sail lines e tempo de contaminacao dos shots), tempo de mudanca de linha,
  standby dos tiros (% somado ao total), velocidades/tempos do navio OBN.</li>
  <li><b>Design > Check Design Parameters...</b>: grids de nodes e shots,
  numero de fontes, e a secao <i>Acquisition</i> -- offset maximo, record
  length e sample rate.</li>
  <li>O PDF e salvo como <i>&lt;projeto&gt;_survey_report.pdf</i> na pasta de
  trabalho (com uma copia .html para <i>Open Last Survey Report</i>).</li>
  </ul>
<p>A secao <b>Survey Design</b> tambem mostra o <b>Blending time</b> ("pop"
-- intervalo de tiro dividido pelo numero de fontes, configurado em
<i>Shots Grid (Design)</i> -- dividido pela velocidade do navio). E um
valor de projeto, calculado a partir dos parametros configurados (nao
depende de ter uma camada de shots carregada); a secao Sources (Shots)
mais abaixo mostra o equivalente "Contamination time" medido na camada
de shots real, quando ela estiver carregada.</p>
<p>Logo apos a secao <b>Sources (Shots)</b>, uma nova secao <b>Fold</b>
lista o fold nominal estimado em faixas de offset de 1000 em 1000 m
(0-1000, 0-2000, ... ate 0-<i>offset maximo do levantamento</i>
configurado em Design > Check Design Parameters -- a ultima linha da tabela
sempre bate exatamente com esse valor, mesmo que nao seja multiplo de
1000). Formula: <b>Fold = PI &times; Foldx &times; Foldy</b>, onde
<b>Foldx = offset / (2 &times; espacamento X dos nodes)</b> e <b>Foldy =
offset / (2 &times; espacamento Y dos nodes)</b> -- o espacamento X/Y
usado e o mesmo da secao Nodes (informado ou medido). So calculado se a
camada
<i>nodes</i> estiver carregada e o espacamento X/Y for conhecido.</p>
<p>A secao <b>Sail Lines</b> tambem lista, numa tabela, o <b>comprimento
de cada linha individual (Km)</b> -- e ha uma secao separada <b>OBN
Lines</b> (apos Sail Lines) com a mesma tabela pras linhas de nodes/OBN,
usando a camada <i>nodes</i>. Em ambas, o <b>numero da linha</b> mostrado
e apenas a posicao sequencial (1, 2, 3...) na ordem geometrica de
clusterizacao (ver abaixo) -- nao o atributo "l" do arquivo.</p>
<p>O <b>numero de linhas</b> (nodes/shots/sail) NAO e contado pelo
atributo "l" do arquivo -- e determinado <b>geometricamente</b>,
agrupando os pontos pela posicao deles na direcao perpendicular ao
azimute (real ou estimado). Isso evita contar errado quando o atributo
"l" do arquivo nao corresponde de fato as linhas fisicas alinhadas com o
azimute informado (por exemplo, valores repetidos, fora de ordem, ou uma
linha fisica dividida em varios valores de "l"). O espacamento X (ao
longo da linha) e Y (entre linhas) usa, por padrao, o valor
<b>informado</b> ao carregar a camada (Design, ou a pergunta de
azimute/espacamento do menu Layers) -- e so tenta <b>medir</b> a partir
da geometria quando nenhum valor foi informado, projetando cada
distancia na direcao real do azimute (e na sua perpendicular, pra Y) e
usando a <b>mediana</b> dos espacamentos individuais (nao a media),
robusta a estacoes faltando ou ruido de coordenadas. O relatorio marca,
pra cada camada, se o azimute e o espacamento X/Y usados foram
"informados" ou "medidos/estimados".</p>
Para nodes: area do poligono (<i>pol2</i>), numero de nodes,
<b>densidade de nodes (nodes/km&sup2;)</b>, a <b>direcao da linha de
receptores (azimute)</b> -- "informado" ou "estimado", igual as demais
secoes -- espacamento X/Y, numero de linhas, <b>numero maximo e minimo de
nodes por linha</b>, km total e comprimento medio das linhas. Para Fontes
(shots): os mesmos itens (poligono <i>polshot</i>, densidade em
shots/km&sup2;, a <b>direcao da linha de tiro (azimute)</b>, maximo/minimo
de shots por linha), mais o <b>numero de fontes</b> (flip-flop/
flip-flap-flop) -- o valor informado ao carregar a camada Shots pelo menu
Layers, ou ja conhecido de uma camada gerada pelo <i>Design > Generate
Shots</i>; quando nenhum dos dois esta disponivel, usa o padrao
configurado em <i>Shots Grid (Design)</i>, e o relatorio indica qual das
duas origens foi usada -- mais o <b>tempo de contaminacao</b> (= "pop",
intervalo real entre disparos, dividido pela velocidade do navio) -- sem o
tempo estimado de navegacao (que fica concentrado na secao de Sail Lines,
ja que e o navio que efetivamente navega). Para Sail Lines: numero de
pontos, espacamento X/Y, numero de linhas, km total e comprimento medio
(sem area de poligono, ja que reaproveita o poligono de Shots), mais o
tempo total navegando as sail lines, o numero de mudancas de linha, o
tempo total de mudanca de linha/virada (numero de mudancas x tempo medio
por mudanca) e o tempo total estimado (soma dos dois), mais o standby
(% do total) e o total com standby -- todos os tempos
em horas, com os dias equivalentes entre parenteses (1 dia = 24 h).</li>
</ul>
<p><b>Vessel Operations Simulation -- mudancas de linha.</b> Cada troca
de linha vira um trecho "MUDANDO DE LINHA" que dura o MAIOR entre o tempo
de mudanca de linha configurado e o transito em linha reta ate o inicio
da proxima linha. Navio Fonte: <i>Line-change time</i> do Survey Report;
navio OBN (entre passadas de lancamento e entre linhas recolhidas):
<i>Line change -- OBN vessel</i>. Com <i>Alternar sentido das linhas</i>
marcado (padrao), as linhas sao feitas em vai-e-volta; desmarcado, toda
linha comeca pela mesma ponta (o navio volta o comprimento inteiro). O
<i>standby</i> e somado por cima do tempo total simulado (nao para os
navios na animacao).</p>

<h3>Dica de fluxo de trabalho</h3>
<ol>
<li>Confirme (ou troque) o <b>Working directory</b> quando o programa
perguntar ao abrir -- ou ajuste depois pelo menu File a qualquer
momento. Ajuste o <b>Set Project CRS</b> (menu File) tambem, se
necessario.</li>
<li>Carregue Nodes, Shots e Sail (ou Grid, se precisar) pelo menu Layers --
ou ajuste os parametros em <b>Design > Nodes Grid (Design)</b> / <b>Shots
Grid (Design)</b> uma vez e clique em <b>Generate Nodes</b> / <b>Generate
Shots</b> pra criar um grid novo dentro do poligono, sem nenhum dialogo
extra (Generate Shots ja gera as Sail Lines junto, automaticamente). Se
quiser cobrir alem da borda dos nodes, calcule antes o <b>Nodes Halo</b>
(Computations) e marque <i>Use expanded polygon (halo)</i> em Shots
Grid (Design).</li>
<li>Ajuste cores/tamanhos em Layer Preferences e visibilidade das camadas
em View, se quiser -- essas escolhas ficam salvas pra proxima vez.</li>
<li>Confira o padrao de disparo com o <b>Shooting Diagram</b> (Design),
se quiser visualizar rapido antes de gerar os dados reais.</li>
<li>Calcule Fold Map, Azimuth Map ou Fold Rose em Computations -- o cache

CMP cuida de deixar os calculos seguintes rapidos.</li>
<li>Ajuste, se precisar, <b>Survey Operation Parameters</b> (velocidades,
mudanca de linha, standby) e <b>Check Design Parameters</b> (offset maximo,
tempo de registro, amostragem) e gere o <b>Survey Report
(PDF)</b> pra um resumo final -- tambem um clique so, sem dialogos.</li>
</ol>
"""

def _gridDims(poly_geom, dx, dy, azimuth, l_phase_offset=0.0):
    """ Pure geometry math (no Qt calls -- safe to call from a
    background thread) shared by the Nodes grid generation (still
    synchronous, unchanged) and the background Shots/Sail generation
    (ShotsSailGenWorker below): works out the along-track/perpendicular
    axes (u, v) for `azimuth`, the polygon's bounding-box center, and
    the grid's starting corner (l0, s0) plus candidate line/station
    counts. Returns None if the polygon has no vertices. """
    theta = math.radians(azimuth)
    u = (math.sin(theta), math.cos(theta))     # along the line (station direction, spaced by dx)
    v = (math.cos(theta), -math.sin(theta))    # perpendicular (line direction, spaced by dy)

    verts = list(poly_geom.vertices())
    if not verts:
        return None

    bbox = poly_geom.boundingBox()
    cx = (bbox.xMinimum() + bbox.xMaximum()) / 2.0
    cy = (bbox.yMinimum() + bbox.yMaximum()) / 2.0

    s_vals = []
    l_vals = []
    for pt in verts:
        rx = pt.x() - cx
        ry = pt.y() - cy
        s_vals.append(rx * u[0] + ry * u[1])
        l_vals.append(rx * v[0] + ry * v[1])

    s_min, s_max = min(s_vals), max(s_vals)
    l_min, l_max = min(l_vals), max(l_vals)

    l0 = math.floor((l_min - l_phase_offset) / dy) * dy + l_phase_offset
    s0 = math.floor(s_min / dx) * dx
    n_lines = int(math.floor((l_max - l0) / dy)) + 2
    n_stations = int(math.floor((s_max - s0) / dx)) + 2

    return {
        'u': u, 'v': v, 'cx': cx, 'cy': cy,
        'l0': l0, 's0': s0, 'l_max': l_max, 's_max': s_max,
        'n_lines': n_lines, 'n_stations': n_stations,
        'total_candidates': n_lines * n_stations,
    }

def _gridRowsPure(poly_geom, dims, dx, dy, start_line, start_station, include_boundary,
                   stagger_positions=1, progress_cb=None):
    """ The candidate-point loop itself, using dims from _gridDims --
    no QProgressDialog/QMessageBox here (unlike the Nodes path), so
    this can run in a background QThread: progress_cb(li, n_lines), if
    given, is called every iteration instead of updating a dialog
    directly (the caller decides how often to actually act on it, e.g.
    throttling before emitting a Qt signal). QgsGeometry read-only
    calls (vertices/boundingBox/intersects/contains) are safe off the
    main thread as long as nothing else touches poly_geom
    concurrently, which holds here since the main thread just waits
    for this to finish. Returns rows (a list of (x, y, station, line)
    tuples). """
    pop = dx / stagger_positions
    u, v = dims['u'], dims['v']
    cx, cy = dims['cx'], dims['cy']
    l0, s0 = dims['l0'], dims['s0']
    l_max, s_max = dims['l_max'], dims['s_max']
    n_lines, n_stations = dims['n_lines'], dims['n_stations']

    rows = []
    line_num = start_line
    for li in range(n_lines):
        if progress_cb:
            progress_cb(li, n_lines)
        l_coord = l0 + li * dy
        if l_coord > l_max + dy:
            break
        s_offset = (li % stagger_positions) * pop if stagger_positions > 1 else 0.0
        station_num = start_station
        any_in_line = False
        for si in range(n_stations):
            s_coord = s0 + s_offset + si * dx
            if s_coord > s_max + dx:
                break
            x = cx + s_coord * u[0] + l_coord * v[0]
            y = cy + s_coord * u[1] + l_coord * v[1]
            pt_geom = QgsGeometry.fromPointXY(QgsPointXY(x, y))
            is_inside = poly_geom.intersects(pt_geom) if include_boundary else poly_geom.contains(pt_geom)
            if is_inside:
                rows.append((x, y, station_num, line_num))
                station_num += 1
                any_in_line = True
        if any_in_line:
            line_num += 1
    if progress_cb:
        progress_cb(n_lines, n_lines)
    return rows

def _sailLinesPure(shot_rows, azimuth, n_sources, pop, progress_cb=None):
    """ Pure version of the Sail Lines derivation (no Qt widgets, safe
    for a background thread -- see ShotsSailGenWorker). Same math as
    the app's original sail-line calculation: shot lines are grouped
    into consecutive blocks of n_sources lines, each sail line centered
    on its own block's real geometry. Raises ValueError if there
    aren't at least n_sources real shot lines to group. Returns a list
    of (x, y, station, line) rows, or None if nothing could be
    computed. """
    theta = math.radians(azimuth)
    u = (math.sin(theta), math.cos(theta))
    v = (math.cos(theta), -math.sin(theta))

    lines = {}
    for x, y, s, l in shot_rows:
        lines.setdefault(l, []).append((s, x, y))
    line_nums = sorted(lines.keys())
    for l in line_nums:
        lines[l].sort(key=lambda p: p[0])

    if len(line_nums) < n_sources:
        raise ValueError(
            "So %d linha(s) de tiro gerada(s) -- sao necessarias pelo menos %d "
            "(numero de fontes) para calcular as sail lines." % (len(line_nums), n_sources))

    block_starts = list(range(0, len(line_nums), n_sources))
    sail_rows = []
    sail_line_num = 1
    for bi, block_start in enumerate(block_starts):
        if progress_cb:
            progress_cb(bi, len(block_starts))
        block_lines = line_nums[block_start:block_start + n_sources]
        pts = []
        for l in block_lines:
            pts.extend(lines[l])
        if not pts:
            continue

        xs = [p[1] for p in pts]
        ys = [p[2] for p in pts]
        cx = sum(xs) / len(xs)
        cy = sum(ys) / len(ys)

        s_vals = [(p[1] - cx) * u[0] + (p[2] - cy) * u[1] for p in pts]
        l_vals = [(p[1] - cx) * v[0] + (p[2] - cy) * v[1] for p in pts]
        s_min, s_max = min(s_vals), max(s_vals)
        l_avg = sum(l_vals) / len(l_vals)

        n_pts = int(math.floor((s_max - s_min) / pop)) + 1 if pop > 0 else 0
        station_num = 1
        for i in range(n_pts + 1):
            s_coord = s_min + i * pop
            if s_coord > s_max + 1e-6:
                break
            x = cx + s_coord * u[0] + l_avg * v[0]
            y = cy + s_coord * u[1] + l_avg * v[1]
            sail_rows.append((x, y, station_num, sail_line_num))
            station_num += 1
        sail_line_num += 1
    return sail_rows or None

def _writeGridRowsFile(path, rows, progress_cb=None):
    """ Writes rows (x, y, station, line tuples) to `path` in this
    app's own "x y s l" grid text format -- same format as
    _saveGridLayer, factored out so the background shots/sail
    generation worker can write files with plain file I/O only,
    nothing Qt-related. progress_cb(i, n), if given, is called every
    5000 rows (and once more at the end) so a big file's write shows
    incremental progress instead of just a "saving..." message that
    doesn't move until the whole thing is done. """
    n = len(rows)
    with open(path, 'w') as f:
        f.write("x y s l\n")
        for i, (x, y, s, l) in enumerate(rows):
            f.write("%.2f %.2f %d %d\n" % (x, y, s, l))
            if progress_cb and (i % 5000 == 0):
                progress_cb(i, n)
    if progress_cb:
        progress_cb(n, n)

def _writeGridRowsGpkg(path, rows, crs_authid, layer_name, progress_cb=None):
    """ Writes rows (x, y, station, line) as a point GeoPackage with
    fields x, y, s, l -- plain GDAL/OGR, no QGIS layer objects, so it's
    safe in the background worker (moves the slow GeoPackage export
    off the main thread). Overwrites `path`. Returns True on success,
    False if GDAL's Python bindings aren't available or anything fails
    (the caller then falls back to the main-thread export). """
    try:
        from osgeo import ogr, osr
    except Exception:
        return False
    try:
        drv = ogr.GetDriverByName('GPKG')
        if drv is None:
            return False
        if os.path.exists(path):
            drv.DeleteDataSource(path)
        ds = drv.CreateDataSource(path)
        if ds is None:
            return False
        srs = osr.SpatialReference()
        if not crs_authid or srs.SetFromUserInput(str(crs_authid)) != 0:
            srs = None
        try:
            srs.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
        except Exception:
            pass
        layer = ds.CreateLayer(layer_name, srs, ogr.wkbPoint)
        for name, ftype in (('x', ogr.OFTReal), ('y', ogr.OFTReal),
                            ('s', ogr.OFTInteger), ('l', ogr.OFTInteger)):
            layer.CreateField(ogr.FieldDefn(name, ftype))
        defn = layer.GetLayerDefn()
        n = len(rows)
        layer.StartTransaction()
        for i, (x, y, st, ln) in enumerate(rows):
            feat = ogr.Feature(defn)
            feat.SetField('x', float(x))
            feat.SetField('y', float(y))
            feat.SetField('s', int(st))
            feat.SetField('l', int(ln))
            pt = ogr.Geometry(ogr.wkbPoint)
            pt.AddPoint_2D(float(x), float(y))
            feat.SetGeometry(pt)
            layer.CreateFeature(feat)
            feat = None
            if progress_cb and i % 5000 == 0:
                progress_cb(i, n)
        layer.CommitTransaction()
        ds = None
        if progress_cb:
            progress_cb(n, n)
        return True
    except Exception:
        return False


class ShotsSailGenWorker(QThread):
    """ Runs Shots grid generation + the derived Sail Lines calculation
    off the main thread (Gallotti asked for Generate Shots/Sail to run
    in the background instead of freezing the app): only pure math
    (_gridRowsPure/_sailLinesPure) and plain text file writes
    (_writeGridRowsFile) happen in run(), nothing here touches a
    QWidget or a QGIS layer/provider object -- those aren't safe to
    create/manipulate off the main thread. The main thread picks the
    result back up once finished_ok fires (see designShotsGrid /
    _onShotsSailGenFinished) to actually load the .txt files as QGIS
    layers, same as before, just not blocking the UI while getting
    there. """

    progress = pyqtSignal(str)
    progress_pct = pyqtSignal(int)
    finished_ok = pyqtSignal(dict)
    failed = pyqtSignal(str)

    # rough stage weights for progress_pct, so the bar moves through
    # roughly the same relative amount of time in each stage --
    # generating the grid dominates for a big shots layer, so it gets
    # most of the range; writing each file and the sail-line calc get
    # a smaller slice each. Loading the layers back on the main thread
    # (see _onShotsSailGenFinished) takes it from PCT_DONE to 100.
    PCT_GRID_START, PCT_GRID_END = 0, 45
    PCT_WRITE_SHOTS_START, PCT_WRITE_SHOTS_END = 45, 50
    PCT_GPKG_SHOTS_START, PCT_GPKG_SHOTS_END = 50, 65
    PCT_SAIL_START, PCT_SAIL_END = 65, 74
    PCT_WRITE_SAIL_START, PCT_WRITE_SAIL_END = 74, 77
    PCT_GPKG_SAIL_START, PCT_GPKG_SAIL_END = 77, 85
    # 85 -> 100: recording/reporting on the main thread (layers are NOT
    # loaded on the map anymore -- see _onShotsSailGenFinished)
    PCT_DONE = 85

    def __init__(self, poly_geom, dims, dx, dy, azimuth, start_line, start_station,
                 include_boundary, n_sources, shots_path, sail_path, parent=None,
                 stagger=False, shots_gpkg_path=None, sail_gpkg_path=None, crs_authid=None):
        super().__init__(parent)
        self.shots_gpkg_path = shots_gpkg_path
        self.sail_gpkg_path = sail_gpkg_path
        self.crs_authid = crs_authid
        self.poly_geom = poly_geom
        self.dims = dims
        self.dx = dx
        self.dy = dy
        self.azimuth = azimuth
        self.start_line = start_line
        self.start_station = start_station
        self.include_boundary = include_boundary
        self.n_sources = n_sources
        self.stagger = bool(stagger)
        self.shots_path = shots_path
        self.sail_path = sail_path

    def _emitGridProgress(self, li, n):
        if li % 200 != 0 and li != n:
            return
        self.progress.emit("Gerando grid de shots... linha %d/%d" % (li, n))
        pct = self.PCT_GRID_START
        if n:
            pct += int((self.PCT_GRID_END - self.PCT_GRID_START) * li / n)
        self.progress_pct.emit(pct)

    def _emitSailProgress(self, bi, n):
        if bi % 50 != 0 and bi != n:
            return
        self.progress.emit("Calculando sail lines... %d/%d" % (bi, n))
        pct = self.PCT_SAIL_START
        if n:
            pct += int((self.PCT_SAIL_END - self.PCT_SAIL_START) * bi / n)
        self.progress_pct.emit(pct)

    def _emitWriteProgress(self, filename, pct_start, pct_end, i, n):
        self.progress.emit("Salvando %s... %d/%d" % (filename, i, n))
        pct = pct_start
        if n:
            pct += int((pct_end - pct_start) * i / n)
        self.progress_pct.emit(pct)

    def run(self):
        try:
            self.progress.emit("Gerando grid de shots...")
            self.progress_pct.emit(self.PCT_GRID_START)
            rows = _gridRowsPure(
                self.poly_geom, self.dims, self.dx, self.dy,
                self.start_line, self.start_station, self.include_boundary,
                stagger_positions=(self.n_sources if self.stagger else 1),
                progress_cb=self._emitGridProgress)
            if not rows:
                self.failed.emit("Nenhum ponto caiu dentro do poligono com esses parametros.")
                return

            self.progress.emit("Salvando shots.txt...")
            _writeGridRowsFile(self.shots_path, rows,
                progress_cb=lambda i, n: self._emitWriteProgress(
                    "shots.txt", self.PCT_WRITE_SHOTS_START, self.PCT_WRITE_SHOTS_END, i, n))

            shots_gpkg_ok = False
            if self.shots_gpkg_path:
                self.progress.emit("Salvando shots.gpkg (GPKG_out)...")
                shots_gpkg_ok = _writeGridRowsGpkg(
                    self.shots_gpkg_path, rows, self.crs_authid, 'shots',
                    progress_cb=lambda i, n: self._emitWriteProgress(
                        "shots.gpkg", self.PCT_GPKG_SHOTS_START, self.PCT_GPKG_SHOTS_END, i, n))

            pop = self.dx / self.n_sources
            sail_gpkg_ok = False
            sail_rows = None
            sail_path_written = None
            sail_error = None
            try:
                self.progress.emit("Calculando sail lines...")
                sail_rows = _sailLinesPure(
                    rows, self.azimuth, self.n_sources, pop,
                    progress_cb=self._emitSailProgress)
                if sail_rows:
                    self.progress.emit("Salvando sail.txt...")
                    _writeGridRowsFile(self.sail_path, sail_rows,
                        progress_cb=lambda i, n: self._emitWriteProgress(
                            "sail.txt", self.PCT_WRITE_SAIL_START, self.PCT_WRITE_SAIL_END, i, n))
                    sail_path_written = self.sail_path
                    if self.sail_gpkg_path:
                        self.progress.emit("Salvando sail.gpkg (GPKG_out)...")
                        sail_gpkg_ok = _writeGridRowsGpkg(
                            self.sail_gpkg_path, sail_rows, self.crs_authid, 'sail',
                            progress_cb=lambda i, n: self._emitWriteProgress(
                                "sail.gpkg", self.PCT_GPKG_SAIL_START, self.PCT_GPKG_SAIL_END, i, n))
            except ValueError as e:
                # Not enough shot lines to derive sail lines from -- the
                # shots themselves are still fine, so this doesn't fail
                # the whole job, just leaves sail_rows/sail_path empty
                # and reports why in the final result.
                sail_error = str(e)

            self.progress_pct.emit(self.PCT_DONE)
            self.finished_ok.emit({
                'rows': rows, 'shots_path': self.shots_path,
                'sail_rows': sail_rows, 'sail_path': sail_path_written,
                'shots_gpkg': self.shots_gpkg_path if shots_gpkg_ok else None,
                'sail_gpkg': self.sail_gpkg_path if sail_gpkg_ok else None,
                'sail_error': sail_error, 'pop': pop,
            })
        except Exception as e:
            self.failed.emit(str(e))

KNOTS_TO_MS = 0.514444

# Vessel Operations Simulation -- when the OBN vessel may start
# recovering nodes (see VesselSimEngine._buildRecoveryLegs):
#   'offset'         -- a node line may only be recovered once EVERY
#                       shot within max_offset of EVERY node of that
#                       line has been fired -- full max-offset coverage
#                       in all directions, not just "the source is far
#                       away right now" (see _computeNodeReleaseTimes)
#   'after_shooting' -- only after the source vessel has fired its very
#                       last shot (whole survey shot first)
SIM_RECOVERY_MODES = [
    ('offset', 'Quando o no tiver todos os tiros ate o offset de recolhimento (todas as direcoes)'),
    ('after_shooting', 'Somente apos terminar todos os tiros'),
]
SIM_RECOVERY_MODE_DEFAULT = 'offset'

# Polar maps (offset x azimuth per OBN, see MainWindow.computePolarMaps):
# computed after every Vessel Operations Simulation, saved under
# <output_dir>/POLAR/<project>/ -- one .npz per OBN plus index.json.
POLAR_OFFSET_BINS = 60        # rings from 0 to the max offset
POLAR_AZ_BIN_DEG = 10.0       # azimuth sectors
POLAR_INDEX_FILENAME = "index.json"

class VesselSimEngine(object):
    """ Computations > Vessel Operations Simulation... -- precomputes a
    full deterministic timeline for the OBN deployment/recovery vessel
    and the source (shooting) vessel, given the already-loaded 'nodes'
    and 'sail' line geometry (see MainWindow._extractSimLines), so the
    animation dialog (VesselSimulationDialog) only has to interpolate
    positions/marker visibility at a given simulated time `t` -- no
    per-tick decision logic while playing. The source vessel follows
    the Sail Lines, not the raw shot lines: Sail Lines already fold in
    the vessel's number of sources (e.g. 3 sources -> each sail covers
    3 shot lines), so a sail line IS the source vessel's real path --
    the underlying shot lines are a derived product, not something it
    physically sails.

    Rules modeled (from the original request):
    - The OBN vessel lays each nodes LINE in station order, one
      straight leg per station-to-station segment, dropping an OBN
      marker at every station. Between lines it repositions in a
      straight line at the same speed (a "simple turn": no separate
      turn time/radius modeled).
    - Once `lines_before_shoot` nodes lines are fully laid AND the OBN
      vessel is farther than max_offset from the source vessel's
      starting point (found by sampling the OBN vessel's own
      precomputed deploy timeline -- see _findShootStart, the mirror
      of _findRecoveryStart below), the source vessel starts shooting
      along its own sail lines, at its own (usually faster) speed.
      The OBN vessel keeps laying its remaining lines at the same
      time.
    - Once ALL nodes lines are laid, the OBN vessel starts RECOVERING
      them, in the order they were laid (oldest first): for each line
      it can only start recovering once the source vessel's position
      is farther than max_offset from EVERY point of that line (found
      by sampling the source vessel's own precomputed timeline -- see
      _findRecoveryStart) -- otherwise it waits in place. Recovery of
      a line starts from whichever end (first or last station) is
      closer to the OBN vessel's current position, to minimize transit.
    - Total simulated duration is whichever of the two vessels
      finishes last.

    This is a simplified operational model built for VISUALIZATION,
    not a certified ops plan: inter-line turns are a plain straight-
    line leg at cruise speed, and the recovery-clearance check samples
    the source vessel's path at a fixed resolution (400 steps) rather
    than solving it in closed form -- both are reasonable
    approximations for what this is (a "movie" of how the two vessels
    coordinate), not exact enough for real planning. """

    def __init__(self, obn_lines, source_lines, obn_speed_kn, source_speed_kn,
                 max_offset_m, lines_before_shoot, max_soak_hours=None,
                 obn_lines_per_pass=1, recovery_mode=SIM_RECOVERY_MODE_DEFAULT,
                 recovery_speed_kn=None, pickup_min_per_node=0.0,
                 source_turn_min=0.0, obn_turn_min=0.0, alternate_lines=True,
                 standby_pct=0.0, deploy_offset_m=None, recovery_offset_m=None):
        self.obn_lines = obn_lines
        self.source_lines = source_lines
        # Two operational offsets (replace the old "lines before shoot"):
        # deploy_offset -- a shot may only be fired once EVERY node within
        #   this distance of the shot point is already on the seafloor
        #   (start of shooting and every shot after it: the source waits
        #   if it catches up with the deployment front);
        # recovery_offset -- a node may only be recovered once every shot
        #   within this distance of it has been fired, and the OBN vessel
        #   keeps this distance from the source while recovering.
        # max_offset stays the Design offset (report / polar maps).
        self.deploy_offset = float(deploy_offset_m) if deploy_offset_m else float(max_offset_m)
        self.recovery_offset = float(recovery_offset_m) if recovery_offset_m else float(max_offset_m)
        self.obn_speed = max(obn_speed_kn, 0.01) * KNOTS_TO_MS
        self.source_speed = max(source_speed_kn, 0.01) * KNOTS_TO_MS
        self.max_offset = max_offset_m
        self.lines_before_shoot = max(1, int(lines_before_shoot))
        self.max_soak_hours = max_soak_hours
        # how many adjacent nodes lines the OBN vessel lays in a single
        # pass (1 or 2, typically -- the vessel can run more than one
        # deployment line at once, the same way the source vessel runs
        # n_sources at once for its sail lines): grouped into blocks of
        # this size, in order, each block laid together along one
        # combined (centerline) pass instead of line by line
        self.obn_lines_per_pass = max(1, int(obn_lines_per_pass))
        # see SIM_RECOVERY_MODES
        self.recovery_mode = (recovery_mode if recovery_mode in dict(SIM_RECOVERY_MODES)
                              else SIM_RECOVERY_MODE_DEFAULT)
        # Recovery is usually much slower than deployment: the vessel
        # sails between nodes at its own recovery speed (along the line),
        # and additionally stops for pickup_min_per_node at each node
        # (ROV/rope handling). None/0 keep the old behavior (recovery at
        # obn_speed, no handling time). Repositioning between lines still
        # uses obn_speed (transit).
        rec_kn = recovery_speed_kn if (recovery_speed_kn and recovery_speed_kn > 0) else obn_speed_kn
        self.recovery_speed = max(rec_kn, 0.01) * KNOTS_TO_MS
        self.pickup_s = max(float(pickup_min_per_node or 0.0), 0.0) * 60.0
        # Line change: minimum time from the end of one line to the
        # start of the next (turn + run-in), per vessel. The 'turn' leg
        # takes max(turn time, straight transit at cruise speed), so a
        # long transit is never shortened by a short turn time.
        self.source_turn_s = max(float(source_turn_min or 0.0), 0.0) * 60.0
        self.obn_turn_s = max(float(obn_turn_min or 0.0), 0.0) * 60.0
        # alternate line direction (line 1 forward, line 2 backward, ...)
        # for the source vessel and the OBN deployment passes -- the
        # normal "vai-e-volta" pattern, instead of sailing back the whole
        # line length before every line
        self.alternate_lines = bool(alternate_lines)
        # shooting standby (weather, equipment, fishing, ...) as a
        # percentage of the total simulated time -- reported on top of
        # the simulated timeline, not inserted into it
        self.standby_pct = max(float(standby_pct or 0.0), 0.0)
        self.n_source_turns = 0
        self.n_obn_turns = 0

        self.obn_legs = []          # [{t0,t1,x0,y0,x1,y1,kind,line}]
        self.source_legs = []
        self.obn_points = []        # [{x,y,line,station,deposit_t,pickup_t}]
        self.shot_points = []       # [{x,y,line,station,fired_t}]
        self.shoot_start_t = 0.0
        self.deploy_end_t = 0.0
        self.source_end_t = 0.0
        self.recovery_end_t = 0.0
        self.total_t = 0.0
        self.soak_warnings = []     # [(line, station, hours)] over max_soak_hours
        self.error = None
        self._obn_deploy_end_pos = None

        # per-line completion times, for the "lines laid/shot/recovered"
        # counters in VesselSimulationDialog -- a line counts as done
        # once the simulated time reaches the value recorded here
        self.obn_line_deploy_end = {}    # {line_num: t}
        self.obn_line_recover_end = {}   # {line_num: t}
        self.source_line_end = {}        # {line_num: t}

        self._progress_cb = None
        self._obn_starts = []      # bisect-able sorted leg-start times, see _posAtLegsIndexed
        self._source_starts = []

    def _progress(self, stage, frac):
        if self._progress_cb is not None:
            self._progress_cb(stage, frac)

    def build(self, progress_cb=None):
        """ progress_cb(stage, frac), if given, is called periodically
        during each of the three build stages (frac in [0.0, 1.0]) so
        a caller can show real progress instead of freezing with no
        feedback -- see VesselSimulationDialog._rebuildEngine, which
        runs this BEFORE Play is ever enabled, so the entire timeline
        (including every offset-clearance check) is fully precomputed
        up front: nothing is calculated during playback itself, and
        the two vessels' speeds during the movie only ever change
        because of a genuine wait leg (offset rule), never because of
        the app doing work in the background. """
        if not self.obn_lines:
            self.error = "Nenhuma linha de Nodes encontrada (campos 'l'/'s')."
            return False
        if not self.source_lines:
            self.error = "Nenhuma Sail Line encontrada (campos 'l'/'s')."
            return False

        self._progress_cb = progress_cb
        self._progress("obn", 0.0)
        self._buildObnDeployLegs()   # also builds self._obn_starts, see there
        self._progress("obn", 1.0)

        self._progress("source", 0.0)
        self._buildSourceLegs()   # also builds self._source_starts, see there
        self._progress("source", 1.0)

        self._progress("recovery", 0.0)
        self._buildRecoveryLegs()
        self._progress("recovery", 1.0)

        self.total_t = max(self.recovery_end_t, self.source_end_t)

        if self.max_soak_hours:
            for p in self.obn_points:
                if p['pickup_t'] is not None:
                    soak_h = (p['pickup_t'] - p['deposit_t']) / 3600.0
                    if soak_h > self.max_soak_hours:
                        self.soak_warnings.append((p['line'], p['station'], soak_h))
        return True

    # ---- deployment (OBN vessel, lines 1..N) ----

    def _buildObnDeployLegs(self):
        t = 0.0
        pos = self.obn_lines[0][1][0]
        block_size = self.obn_lines_per_pass
        blocks = [self.obn_lines[i:i + block_size]
                  for i in range(0, len(self.obn_lines), block_size)]

        n_blocks = max(1, len(blocks))
        for bi, block in enumerate(blocks):
            if bi % 20 == 0:
                self._progress("obn", bi / n_blocks)
            block_label = "+".join(str(ln) for ln, _ in block)
            max_len = max(len(pts) for _, pts in block)
            # centerline: at each station index, the average position
            # across every line in the block that reaches that index --
            # this is the OBN vessel's own track for a multi-line pass,
            # same idea as the sail-line centerline for multiple sources
            center = []
            for i in range(max_len):
                xs = [pts[i][0] for _, pts in block if i < len(pts)]
                ys = [pts[i][1] for _, pts in block if i < len(pts)]
                center.append((sum(xs) / len(xs), sum(ys) / len(ys)))

            # station-index order of this pass: forward, or backward on
            # every other pass when alternating direction
            order = list(range(max_len))
            if self.alternate_lines and bi % 2 == 1:
                order.reverse()
            first = center[order[0]]

            if (pos[0], pos[1]) != (first[0], first[1]):
                dist = math.hypot(first[0] - pos[0], first[1] - pos[1])
                dur = dist / self.obn_speed
                kind = 'reposition'
                if bi > 0:
                    dur = max(dur, self.obn_turn_s)
                    kind = 'turn'
                    self.n_obn_turns += 1
                self.obn_legs.append({'t0': t, 't1': t + dur,
                    'x0': pos[0], 'y0': pos[1], 'x1': first[0], 'y1': first[1],
                    'kind': kind, 'line': block_label})
                t += dur
                pos = first

            i0 = order[0]
            for line_num, pts in block:
                if i0 < len(pts):
                    self.obn_points.append({'x': pts[i0][0], 'y': pts[i0][1],
                        'line': line_num, 'station': i0, 'deposit_t': t, 'pickup_t': None})

            for k in range(1, max_len):
                i = order[k]
                x0, y0 = center[order[k - 1]]
                x1, y1 = center[i]
                dist = math.hypot(x1 - x0, y1 - y0)
                dur = dist / self.obn_speed if dist > 0 else 0.0
                self.obn_legs.append({'t0': t, 't1': t + dur,
                    'x0': x0, 'y0': y0, 'x1': x1, 'y1': y1,
                    'kind': 'deploy', 'line': block_label})
                t += dur
                for line_num, pts in block:
                    if i < len(pts):
                        self.obn_points.append({'x': pts[i][0], 'y': pts[i][1],
                            'line': line_num, 'station': i, 'deposit_t': t, 'pickup_t': None})

            pos = center[order[-1]]
            for line_num, _ in block:
                self.obn_line_deploy_end[line_num] = t

        self.deploy_end_t = t
        self._obn_deploy_end_pos = pos
        # bisect-able index of obn_legs' start times, built now (deploy
        # legs are complete) so _waitForObnClearance below, and every
        # later call to it from _buildSourceLegs, can look up the OBN
        # vessel's position in O(log n) instead of a linear scan -- see
        # _posAtLegsIndexed
        self._obn_starts = [leg['t0'] for leg in self.obn_legs]

        # shooting starts when every node within deploy_offset of the
        # first shot point is on the seafloor (see _shotReadyTime)
        self._prepareShotReady()
        source_start_pt = self.source_lines[0][1][0] if self.source_lines else None
        self.shoot_start_t = (self._shotReadyTime(source_start_pt)
                              if source_start_pt is not None else self.deploy_end_t)

    def _prepareShotReady(self):
        """ Nodes sorted by x (with their deposit times) for
        _shotReadyTime's range lookups. """
        import numpy as np
        pts = sorted(((p['x'], p['y'], p['deposit_t']) for p in self.obn_points))
        self._nx = np.array([q[0] for q in pts], dtype=float)
        self._ny = np.array([q[1] for q in pts], dtype=float)
        self._nt = np.array([q[2] for q in pts], dtype=float)
        self._ready_cache = {}

    def _shotReadyTime(self, pt):
        """ Earliest time a shot at `pt` may be fired: the deposit time
        of the LAST node within deploy_offset of it (0 if none) -- only
        then are all nodes that should record it already on the
        seafloor. """
        key = (pt[0], pt[1])
        v = self._ready_cache.get(key)
        if v is not None:
            return v
        import numpy as np
        R = self.deploy_offset
        i0 = np.searchsorted(self._nx, pt[0] - R, 'left')
        i1 = np.searchsorted(self._nx, pt[0] + R, 'right')
        v = 0.0
        if i1 > i0:
            dx = self._nx[i0:i1] - pt[0]
            dy = self._ny[i0:i1] - pt[1]
            m = dx * dx + dy * dy <= R * R
            if m.any():
                v = float(self._nt[i0:i1][m].max())
        self._ready_cache[key] = v
        return v

    def _waitForObnClearance(self, pos, lower_bound):
        """ Earliest time >= lower_bound at which the OBN vessel's
        interpolated position is farther than max_offset from `pos` (a
        fixed point -- the source vessel's position while it waits) --
        same 400-step sampling approach as _findRecoveryStart, applied
        the other way around: the source vessel must never be inside
        the OBN vessel's max-offset circle, so it re-checks this at
        every leg of its own run (see _buildSourceLegs), not just once
        at the very start of shooting. Never returns later than
        self.deploy_end_t -- honoring lines_before_shoot takes
        priority over an offset that never clears (e.g. a starting
        point placed inside the survey). """
        def _clear(t):
            if t >= self.deploy_end_t:
                return True
            ox, oy = self._posAtLegsIndexed(self.obn_legs, self._obn_starts, t)
            return math.hypot(ox - pos[0], oy - pos[1]) >= self.max_offset

        if _clear(lower_bound):
            return lower_bound
        span = max(self.deploy_end_t - lower_bound, 1.0)
        n_steps = 400
        step = span / n_steps
        t = lower_bound
        for _ in range(n_steps):
            t += step
            if t >= self.deploy_end_t:
                return self.deploy_end_t
            if _clear(t):
                return t
        return self.deploy_end_t

    # ---- shooting (source vessel, starts at shoot_start_t) ----

    def _appendSourceWait(self, pos, t, line_num, ready_t=0.0):
        """ Deployment offset rule: if the next shot can't be fired yet
        (some node within deploy_offset of it is not on the seafloor --
        `ready_t`, see _shotReadyTime), appends an idle leg at `pos`
        until it can and returns the new (later) time; otherwise
        returns t unchanged. """
        wait_t = max(t, ready_t)
        if wait_t > t:
            self.source_legs.append({'t0': t, 't1': wait_t,
                'x0': pos[0], 'y0': pos[1], 'x1': pos[0], 'y1': pos[1],
                'kind': 'idle_wait_offset', 'line': line_num})
        return wait_t

    def _buildSourceLegs(self):
        t = self.shoot_start_t
        pos = self.source_lines[0][1][0]
        n_lines = max(1, len(self.source_lines))
        for li, (line_num, pts) in enumerate(self.source_lines):
            if li % 10 == 0:
                self._progress("source", li / n_lines)
            if self.alternate_lines and li % 2 == 1:
                pts = list(reversed(pts))
            if (pos[0], pos[1]) != (pts[0][0], pts[0][1]):
                dist = math.hypot(pts[0][0] - pos[0], pts[0][1] - pos[1])
                dur = dist / self.source_speed
                kind = 'reposition'
                if li > 0:
                    dur = max(dur, self.source_turn_s)
                    kind = 'turn'
                    self.n_source_turns += 1
                self.source_legs.append({'t0': t, 't1': t + dur,
                    'x0': pos[0], 'y0': pos[1], 'x1': pts[0][0], 'y1': pts[0][1],
                    'kind': kind, 'line': line_num})
                t += dur
                pos = pts[0]

            # first shot of the line: wait at the line start if needed
            t = self._appendSourceWait(pts[0], t, line_num, self._shotReadyTime(pts[0]))
            self.shot_points.append({'x': pts[0][0], 'y': pts[0][1],
                'line': line_num, 'station': 0, 'fired_t': t})
            for si in range(1, len(pts)):
                x0, y0 = pts[si - 1]
                x1, y1 = pts[si]
                dist = math.hypot(x1 - x0, y1 - y0)
                dur = dist / self.source_speed if dist > 0 else 0.0
                # the shot at (x1, y1) fires at the end of this leg
                t = self._appendSourceWait((x0, y0), t, line_num,
                                           self._shotReadyTime((x1, y1)) - dur)
                self.source_legs.append({'t0': t, 't1': t + dur,
                    'x0': x0, 'y0': y0, 'x1': x1, 'y1': y1,
                    'kind': 'shoot', 'line': line_num})
                t += dur
                self.shot_points.append({'x': x1, 'y': y1,
                    'line': line_num, 'station': si, 'fired_t': t})
            pos = pts[-1]
            self.source_line_end[line_num] = t

        self.source_end_t = t
        # leading idle leg so pos_at()/status text before shoot_start_t
        # resolve to the source vessel's starting point/state, instead
        # of nothing being there yet
        start_pt = self.source_lines[0][1][0]
        self.source_legs.insert(0, {'t0': 0.0, 't1': self.shoot_start_t,
            'x0': start_pt[0], 'y0': start_pt[1], 'x1': start_pt[0], 'y1': start_pt[1],
            'kind': 'idle_wait_shoot_start', 'line': None})

        # bisect-able index of source_legs' start times -- source_legs
        # is now complete and won't change again, used by
        # _clearOfLine/_clearOfSourcePos during _buildRecoveryLegs
        # (see _posAtLegsIndexed)
        self._source_starts = [leg['t0'] for leg in self.source_legs]

    # ---- recovery (OBN vessel, after ALL nodes lines are laid) ----

    @staticmethod
    def _posAtLegs(legs, t):
        if not legs:
            return (0.0, 0.0)
        if t <= legs[0]['t0']:
            return (legs[0]['x0'], legs[0]['y0'])
        for leg in legs:
            if leg['t0'] <= t <= leg['t1']:
                if leg['t1'] <= leg['t0']:
                    frac = 0.0
                else:
                    frac = (t - leg['t0']) / (leg['t1'] - leg['t0'])
                return (leg['x0'] + frac * (leg['x1'] - leg['x0']),
                        leg['y0'] + frac * (leg['y1'] - leg['y0']))
        last = legs[-1]
        return (last['x1'], last['y1'])

    @staticmethod
    def _posAtLegsIndexed(legs, starts, t):
        """ Same result as _posAtLegs, but using `starts` (legs' own
        't0' values, already sorted -- see e.g. self._obn_starts) to
        bisect straight to the right leg instead of scanning the whole
        list. build()'s offset-clearance checks call this (through
        _waitForObnClearance/_clearOfLine/_clearOfSourcePos) up to a
        few hundred times PER STATION of a real survey, so this turns
        what would be an O(n^2)-ish build() into something that scales
        to a real, large survey without taking noticeably long -- the
        whole point of finishing the build before Play is ever
        enabled (see VesselSimulationDialog._rebuildEngine) is that a
        slow build must not become a slow, freeze-prone UI. `legs`
        must be exactly the list `starts` was built from (not a copy,
        not appended to since), or the two get out of sync. """
        if not legs:
            return (0.0, 0.0)
        if t <= legs[0]['t0']:
            return (legs[0]['x0'], legs[0]['y0'])
        idx = bisect.bisect_right(starts, t) - 1
        if idx < 0:
            idx = 0
        elif idx >= len(legs):
            idx = len(legs) - 1
        leg = legs[idx]
        if not (leg['t0'] <= t <= leg['t1']) and idx + 1 < len(legs):
            nxt = legs[idx + 1]
            if nxt['t0'] <= t <= nxt['t1']:
                leg = nxt
        if leg['t1'] <= leg['t0']:
            frac = 0.0
        else:
            frac = max(0.0, min(1.0, (t - leg['t0']) / (leg['t1'] - leg['t0'])))
        return (leg['x0'] + frac * (leg['x1'] - leg['x0']),
                leg['y0'] + frac * (leg['y1'] - leg['y0']))

    def _clearOfLine(self, line_pts, t):
        """ True if the source vessel's position at time t is farther
        than max_offset from EVERY point of line_pts -- t at or beyond
        the source vessel's own last leg always counts as clear (it's
        done shooting by then). """
        if t >= self.source_end_t:
            return True
        sx, sy = self._posAtLegsIndexed(self.source_legs, self._source_starts, t)
        for (x, y) in line_pts:
            if math.hypot(x - sx, y - sy) < self.recovery_offset:
                return False
        return True

    def _findRecoveryStart(self, line_pts, lower_bound):
        """ Earliest time >= lower_bound at which the source vessel is
        clear of line_pts (see _clearOfLine) -- found by sampling (400
        steps across the remaining source-vessel schedule), not solved
        in closed form; fine for a visualization. """
        if self._clearOfLine(line_pts, lower_bound):
            return lower_bound
        span = max(self.source_end_t - lower_bound, 1.0)
        n_steps = 400
        step = span / n_steps
        t = lower_bound
        for _ in range(n_steps):
            t += step
            if t >= self.source_end_t:
                return self.source_end_t
            if self._clearOfLine(line_pts, t):
                return t
        return self.source_end_t

    def _clearOfSourcePos(self, pos, t):
        """ True if the source vessel's interpolated position at time t
        is farther than max_offset from `pos` (a fixed point) -- the
        mirror of _clearOfLine, but vessel-to-vessel: used while the
        OBN vessel is actively recovering, so it never physically
        drives itself into the source vessel's own max-offset circle,
        on top of the (stricter) _clearOfLine/_findRecoveryStart check
        already gating when each line is allowed to start recovering. """
        if t >= self.source_end_t:
            return True
        sx, sy = self._posAtLegsIndexed(self.source_legs, self._source_starts, t)
        return math.hypot(sx - pos[0], sy - pos[1]) >= self.recovery_offset

    def _waitForSourceClearance(self, pos, lower_bound):
        """ Earliest time >= lower_bound at which the source vessel is
        farther than max_offset from `pos` -- same 400-step sampling as
        _waitForObnClearance, used the other way around during
        recovery. Never returns later than self.source_end_t. """
        if self._clearOfSourcePos(pos, lower_bound):
            return lower_bound
        span = max(self.source_end_t - lower_bound, 1.0)
        n_steps = 400
        step = span / n_steps
        t = lower_bound
        for _ in range(n_steps):
            t += step
            if t >= self.source_end_t:
                return self.source_end_t
            if self._clearOfSourcePos(pos, t):
                return t
        return self.source_end_t

    def _appendObnWait(self, pos, t, line_num):
        """ If the source vessel's max-offset circle currently covers
        `pos`, appends an idle leg there until it clears and returns
        the new (possibly later) time; otherwise returns t unchanged.
        Called before every leg of the OBN vessel's recovery run, the
        mirror of _appendSourceWait. """
        wait_t = self._waitForSourceClearance(pos, t)
        if wait_t > t:
            self.obn_legs.append({'t0': t, 't1': wait_t,
                'x0': pos[0], 'y0': pos[1], 'x1': pos[0], 'y1': pos[1],
                'kind': 'idle_wait_recovery', 'line': line_num})
        return wait_t

    def _appendPickup(self, pos, t, line_num):
        """ Time spent stopped on a node to pick it up (self.pickup_s,
        see __init__) -- an idle leg at the node's position; the node is
        counted as recovered at the END of it. Returns the new time. """
        if self.pickup_s <= 0:
            return t
        self.obn_legs.append({'t0': t, 't1': t + self.pickup_s,
            'x0': pos[0], 'y0': pos[1], 'x1': pos[0], 'y1': pos[1],
            'kind': 'pickup', 'line': line_num})
        return t + self.pickup_s

    def _computeNodeReleaseTimes(self):
        """ For every deployed node, the time of the LAST shot fired
        within max_offset of it -- i.e. the moment that node has
        recorded its full max-offset coverage in ALL directions and may
        be recovered. A node the source never comes within max_offset
        of is released right away (0). Stored as p['release_t'] on each
        self.obn_points entry.

        Uses the fired sail points (self.shot_points), which are the
        source vessel's real firing positions along its path. Sail
        lines are fired one after another in time, so for each node the
        sail lines are scanned from the LAST fired backwards and the
        scan stops at the first one that passes within max_offset --
        cheap bounding-box rejection keeps this fast on large surveys.
        Radius: recovery_offset. """
        R = self.recovery_offset
        R2 = R * R

        # sail lines in firing order, each with its points and bbox
        lines = []
        by_line = {}
        order = []
        for sp in self.shot_points:
            key = sp['line']
            if key not in by_line:
                by_line[key] = []
                order.append(key)
            by_line[key].append((sp['x'], sp['y'], sp['fired_t']))
        for key in order:
            pts = by_line[key]
            xs = [q[0] for q in pts]
            ys = [q[1] for q in pts]
            lines.append((min(xs) - R, max(xs) + R, min(ys) - R, max(ys) + R, pts))

        n = max(1, len(self.obn_points))
        for i, node in enumerate(self.obn_points):
            if i % 200 == 0:
                self._progress("recovery", 0.5 * i / n)
            nx, ny = node['x'], node['y']
            release = 0.0
            for xmin, xmax, ymin, ymax, pts in reversed(lines):
                if nx < xmin or nx > xmax or ny < ymin or ny > ymax:
                    continue
                last = None
                for (x, y, ft) in pts:
                    dx = x - nx
                    dy = y - ny
                    if dx * dx + dy * dy <= R2:
                        if last is None or ft > last:
                            last = ft
                if last is not None:
                    release = last
                    break
            node['release_t'] = release

    def _buildRecoveryLegs(self):
        t = self.deploy_end_t
        pos = self._obn_deploy_end_pos

        if self.recovery_mode == 'after_shooting' and self.source_end_t > t:
            # recovery only starts once the source vessel has finished
            # shooting the whole survey -- the OBN vessel just waits
            # where it finished deploying.
            self.obn_legs.append({'t0': t, 't1': self.source_end_t,
                'x0': pos[0], 'y0': pos[1], 'x1': pos[0], 'y1': pos[1],
                'kind': 'idle_wait_end_of_shooting', 'line': None})
            t = self.source_end_t

        self._computeNodeReleaseTimes()

        points_by_line = {}
        for p in self.obn_points:
            points_by_line.setdefault(p['line'], []).append(p)
        for p_list in points_by_line.values():
            p_list.sort(key=lambda p: p['station'])

        # a line is released once ALL of its nodes are (see
        # _computeNodeReleaseTimes) -- then the source never shoots
        # within max_offset of any node of that line again, so the OBN
        # vessel can recover it without waiting mid-line inside the
        # source's coverage area
        line_release = {}
        for line_num, pts in self.obn_lines:
            infos = points_by_line.get(line_num, [])
            line_release[line_num] = max([p['release_t'] for p in infos] or [0.0])

        # Recover the lines in the order they become available (earliest
        # possible start first, counting the transit to reach them; ties
        # -> nearest), not necessarily in the order they were laid: with
        # full-coverage release, the shooting pattern decides which lines
        # free up first.
        remaining = list(self.obn_lines)
        n_lines = max(1, len(remaining))
        done = 0
        while remaining:
            if done % 10 == 0:
                self._progress("recovery", 0.5 + 0.5 * done / n_lines)
            best = None
            for idx, (line_num, pts) in enumerate(remaining):
                d = min(math.hypot(pts[0][0] - pos[0], pts[0][1] - pos[1]),
                        math.hypot(pts[-1][0] - pos[0], pts[-1][1] - pos[1]))
                start = max(line_release[line_num], t + d / self.obn_speed)
                key = (start, d)
                if best is None or key < best[0]:
                    best = (key, idx)
            line_num, pts = remaining.pop(best[1])
            done += 1

            rel = line_release[line_num]
            if rel > t:
                # idle leg -- OBN vessel waits in place until every node
                # of this line has its full max-offset coverage
                self.obn_legs.append({'t0': t, 't1': rel,
                    'x0': pos[0], 'y0': pos[1], 'x1': pos[0], 'y1': pos[1],
                    'kind': 'idle_wait_recovery', 'line': line_num})
                t = rel

            # pick up from whichever end is closer, to minimize transit
            d_first = math.hypot(pts[0][0] - pos[0], pts[0][1] - pos[1])
            d_last = math.hypot(pts[-1][0] - pos[0], pts[-1][1] - pos[1])
            reverse = d_last < d_first
            ordered = list(reversed(pts)) if reverse else pts
            ordered_info = list(reversed(points_by_line[line_num])) if reverse else points_by_line[line_num]

            if (pos[0], pos[1]) != (ordered[0][0], ordered[0][1]):
                t = self._appendObnWait(pos, t, line_num)
                dist = math.hypot(ordered[0][0] - pos[0], ordered[0][1] - pos[1])
                dur = max(dist / self.obn_speed, self.obn_turn_s)
                self.n_obn_turns += 1
                self.obn_legs.append({'t0': t, 't1': t + dur,
                    'x0': pos[0], 'y0': pos[1], 'x1': ordered[0][0], 'y1': ordered[0][1],
                    'kind': 'turn', 'line': line_num})
                t += dur
                pos = ordered[0]

            t = self._appendPickup(ordered[0], t, line_num)
            ordered_info[0]['pickup_t'] = t
            for si in range(1, len(ordered)):
                x0, y0 = ordered[si - 1]
                x1, y1 = ordered[si]
                t = self._appendObnWait((x0, y0), t, line_num)
                dist = math.hypot(x1 - x0, y1 - y0)
                dur = dist / self.recovery_speed if dist > 0 else 0.0
                self.obn_legs.append({'t0': t, 't1': t + dur,
                    'x0': x0, 'y0': y0, 'x1': x1, 'y1': y1,
                    'kind': 'recover', 'line': line_num})
                t += dur
                t = self._appendPickup((x1, y1), t, line_num)
                ordered_info[si]['pickup_t'] = t
            pos = ordered[-1]
            self.obn_line_recover_end[line_num] = t

        self.recovery_end_t = t


class VesselSimCanvas(QWidget):
    """ Custom-painted mini-map for VesselSimulationDialog -- draws the
    background polygons (pol2/polshot/halo, if loaded), the OBN lines
    as a thin reference network, the deposited OBN markers, the fired
    sail lines as faint dotted lines (not solid dots -- they'd pile up
    and obstruct the view), the max-offset exclusion circle (around
    the OBN vessel while deploying/shooting, around the source vessel
    once recovery starts -- see setState's recovery_mode), and the two
    ship icons, all in one QPainter pass per frame. Uses a simple fit-
    to-widget linear transform (survey X/Y -> pixels, north up,
    aspect-ratio preserved/letterboxed) instead of a real QgsMapCanvas
    -- this needs to redraw fast and often (animation) and never needs
    panning/zooming/real basemap layers. """

    def __init__(self, obn_lines, source_lines, polygons, max_offset, parent=None):
        super().__init__(parent)
        self.obn_lines = obn_lines
        self.source_lines = source_lines
        self.polygons = polygons
        self.max_offset = max_offset
        self.setMinimumSize(500, 420)
        # GISIS logo, bottom-left corner of the animation (same file as
        # the main map's overlay); silently skipped if missing
        self._logoPix = None
        img = _logoImage()
        if img is not None:
            self._logoPix = QPixmap.fromImage(img).scaledToHeight(80, Qt.SmoothTransformation)
            print("[logo] animacao dos navios: usando %s" % _logoFilePath())
        self.setStyleSheet("background-color: #dce9f0;")

        self.obn_pos = None
        self.source_pos = None
        self.obn_visible_points = []
        self.shot_visible_lines = []   # [[(x,y), ...], ...] -- one list per sail line fired so far
        self.recovery_mode = False     # True once the OBN vessel is recovering -- moves the offset circle to the source vessel

        self._computeExtent()

    def _computeExtent(self):
        xs, ys = [], []
        for _, pts in self.obn_lines:
            for (x, y) in pts:
                xs.append(x); ys.append(y)
        for _, pts in self.source_lines:
            for (x, y) in pts:
                xs.append(x); ys.append(y)
        for ring, _ in self.polygons:
            for (x, y) in ring:
                xs.append(x); ys.append(y)
        if not xs:
            xs, ys = [0.0, 1.0], [0.0, 1.0]
        xmin, xmax = min(xs), max(xs)
        ymin, ymax = min(ys), max(ys)
        pad = max((xmax - xmin), (ymax - ymin), 1.0) * 0.08
        pad = max(pad, self.max_offset * 0.15)
        self.xmin, self.xmax = xmin - pad, xmax + pad
        self.ymin, self.ymax = ymin - pad, ymax + pad

    def _toPx(self, x, y):
        w, h = self.width(), self.height()
        dx = max(self.xmax - self.xmin, 1e-6)
        dy = max(self.ymax - self.ymin, 1e-6)
        scale = min(w / dx, h / dy)
        ox = (w - dx * scale) / 2.0
        oy = (h - dy * scale) / 2.0
        px = ox + (x - self.xmin) * scale
        py = h - (oy + (y - self.ymin) * scale)   # flip Y (north up)
        return px, py, scale

    def setState(self, obn_pos, source_pos, obn_visible_points, shot_visible_lines, recovery_mode):
        self.obn_pos = obn_pos
        self.source_pos = source_pos
        self.obn_visible_points = obn_visible_points
        self.shot_visible_lines = shot_visible_lines
        self.recovery_mode = recovery_mode
        self.update()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)

        for ring, color in self.polygons:
            if len(ring) < 3:
                continue
            poly = QPolygonF()
            for (x, y) in ring:
                px, py, _ = self._toPx(x, y)
                poly.append(QPointF(px, py))
            # outline only -- no fill, so it never covers the ships/
            # points moving inside it
            painter.setPen(QPen(color, 2))
            painter.setBrush(Qt.NoBrush)
            painter.drawPolygon(poly)

        # only the OBN lines are drawn as a faint reference network --
        # the sail lines are dense enough (every source pass) that
        # drawing all of them at once just paints the whole survey
        # area blue; the fired-shot dots and the polygon outline
        # already show where the source vessel has been/is going
        painter.setBrush(Qt.NoBrush)
        for _, pts in self.obn_lines:
            self._drawPath(painter, pts, QColor(255, 140, 0, 70))

        painter.setPen(Qt.NoPen)
        painter.setBrush(QBrush(QColor(255, 140, 0)))
        for (x, y) in self.obn_visible_points:
            px, py, _ = self._toPx(x, y)
            painter.drawEllipse(QPointF(px, py), 3.0, 3.0)

        # sails already fired: a very faint, thin, DOTTED line per sail
        # line instead of accumulating filled dots -- opaque/semi-
        # opaque dots pile up over the whole run and end up burying the
        # OBN vessel/offset circle right when recovery is happening,
        # which is exactly when they matter most to see clearly
        painter.setBrush(Qt.NoBrush)
        dot_pen = QPen(QColor(0, 90, 255, 55), 1, Qt.DotLine)
        for line_pts in self.shot_visible_lines:
            if len(line_pts) < 2:
                continue
            painter.setPen(dot_pen)
            path_pts = [QPointF(*self._toPx(x, y)[:2]) for (x, y) in line_pts]
            for i in range(1, len(path_pts)):
                painter.drawLine(path_pts[i - 1], path_pts[i])

        # offset circle drawn AFTER the sail lines (and before the
        # ships) so it always stays visible on top of them instead of
        # getting painted over -- around the OBN vessel while it's
        # still deploying/shooting hasn't started recovering yet, and
        # around the SOURCE vessel once recovery begins (that's the
        # vessel the OBN vessel itself must then stay clear of, see
        # VesselSimEngine._waitForSourceClearance)
        # always around the SOURCE vessel: deployment offset while the
        # OBN vessel is still laying (nodes inside must be on the
        # seafloor before it fires), recovery offset afterwards
        circle_pos = self.source_pos
        if circle_pos is not None:
            cx, cy, scale = self._toPx(*circle_pos)
            radius = (getattr(self, 'recovery_offset', None) if self.recovery_mode
                      else getattr(self, 'deploy_offset', None)) or self.max_offset
            r = radius * scale
            painter.setPen(QPen(QColor(220, 30, 30, 230), 2, Qt.DashLine))
            painter.setBrush(Qt.NoBrush)
            painter.drawEllipse(QPointF(cx, cy), r, r)

        if self.obn_pos is not None:
            self._drawShip(painter, self.obn_pos, QColor(200, 90, 0))
        if self.source_pos is not None:
            self._drawShip(painter, self.source_pos, QColor(0, 60, 200))

        if self._logoPix is not None:
            painter.drawPixmap(10, self.height() - self._logoPix.height() - 10, self._logoPix)

        painter.end()

    def _drawPath(self, painter, pts, color):
        if len(pts) < 2:
            return
        painter.setPen(QPen(color, 1))
        path_pts = [QPointF(self._toPx(x, y)[0], self._toPx(x, y)[1]) for (x, y) in pts]
        for i in range(1, len(path_pts)):
            painter.drawLine(path_pts[i - 1], path_pts[i])

    def _drawShip(self, painter, pos, color):
        px, py, _ = self._toPx(*pos)
        size = 8.0
        tri = QPolygonF([QPointF(px, py - size), QPointF(px - size * 0.7, py + size * 0.6),
                          QPointF(px + size * 0.7, py + size * 0.6)])
        painter.setPen(QPen(Qt.black, 1))
        painter.setBrush(QBrush(color))
        painter.drawPolygon(tri)


class VesselSimulationDialog(QDialog):
    """ Computations > Vessel Operations Simulation... -- animated,
    play/pause/speed/scrub-controlled visualization of the OBN
    deployment/recovery vessel and the source (shooting) vessel
    operating together, built from a VesselSimEngine timeline (see its
    docstring for the rules modeled). OBN/Source vessel speed, the
    number of lines before shooting starts, how many nodes lines the
    OBN vessel lays per pass, and the max offset are all live-editable
    here (Recalcular button) -- e.g. if the source vessel looks too
    slow relative to the OBN vessel, bump "Fonte (nos)" up and
    recalculate, without having to close this and dig through the
    Computations menus. """

    TICK_MS = 50   # ~20 fps

    def __init__(self, parent, obn_lines, source_lines, polygons,
                 obn_speed_kn, source_speed_kn, max_offset_m,
                 lines_before_shoot, max_soak_hours, obn_lines_per_pass=1,
                 recovery_mode=SIM_RECOVERY_MODE_DEFAULT,
                 recovery_speed_kn=None, pickup_min_per_node=0.0,
                 source_turn_min=0.0, obn_turn_min=0.0, alternate_lines=True,
                 standby_pct=0.0, n_sources=None, deploy_offset_m=None,
                 recovery_offset_m=None):
        super().__init__(parent)
        self.obn_lines = obn_lines
        self.source_lines = source_lines
        self.max_soak_hours = max_soak_hours
        self.engine = None
        self.setWindowTitle("Vessel Operations Simulation")
        # opens big (~90% of the screen, centered) so the animation has
        # room -- the old fixed 860x720 left the map area very short
        self.resize(860, 720)
        try:
            scr = (parent.screen() if parent is not None and hasattr(parent, 'screen')
                   else QApplication.primaryScreen())
            avail = scr.availableGeometry()
            w = max(860, int(avail.width() * 0.90))
            h = max(720, int(avail.height() * 0.90))
            self.resize(min(w, avail.width()), min(h, avail.height()))
            self.move(avail.x() + (avail.width() - self.width()) // 2,
                      avail.y() + (avail.height() - self.height()) // 2)
        except Exception:
            pass

        self.simTime = 0.0
        self.playing = False
        self._speedSpinInitialized = False

        vbox = QVBoxLayout(self)

        legendLabel = QLabel(
            '<span style="color: rgb(200,90,0);">&#9650;</span> Navio OBN &nbsp;&nbsp; '
            '<span style="color: rgb(0,60,200);">&#9650;</span> Navio Fonte &nbsp;&nbsp; '
            '<span style="color: rgb(255,140,0);">&#9679;</span> OBN lancado &nbsp;&nbsp; '
            '<span style="color: rgb(0,90,255);">&#9679;</span> Sail (tiro) &nbsp;&nbsp; '
            'Circulo tracejado no navio Fonte = offset de lancamento (depois, de recolhimento)')
        vbox.addWidget(legendLabel)

        # Survey geometry actually being simulated: sail-line interval
        # MEASURED on the loaded Sail Lines (not taken from the Design
        # parameters), plus the number of sources -- so it's obvious
        # right away if the sail layer on the map doesn't match the
        # number of sources you think you're using.
        sail_dy = self._medianLineSpacing(source_lines)
        node_dy = self._medianLineSpacing(obn_lines)
        geo = ["Sail lines: <b>%d</b>" % len(source_lines),
               "intervalo entre sail lines: <b>%s</b>"
               % (("%.1f m" % sail_dy) if sail_dy else "--")]
        if n_sources:
            geo.append("fontes: <b>%d</b>" % n_sources)
            if sail_dy:
                geo.append("intervalo entre linhas de tiro: <b>%.1f m</b>" % (sail_dy / n_sources))
        geo.append("linhas de nodes: <b>%d</b> (intervalo %s)"
                   % (len(obn_lines), ("%.1f m" % node_dy) if node_dy else "--"))
        self.geometryLabel = QLabel(" &nbsp;|&nbsp; ".join(geo))
        self.geometryLabel.setTextFormat(Qt.RichText)
        self.geometryLabel.setStyleSheet("background: #eef4fb; padding: 3px 6px; border-radius: 4px;")
        vbox.addWidget(self.geometryLabel)

        self.canvas = VesselSimCanvas(obn_lines, source_lines, polygons, max_offset_m, self)
        vbox.addWidget(self.canvas, 1)

        self.statusLabel = QLabel()
        self.statusLabel.setTextFormat(Qt.RichText)
        self.statusLabel.setStyleSheet("font-weight: bold;")
        vbox.addWidget(self.statusLabel)

        self.countersLabel = QLabel()
        self.countersLabel.setTextFormat(Qt.RichText)
        vbox.addWidget(self.countersLabel)

        self.warnLabel = QLabel()
        self.warnLabel.setStyleSheet("color: #a04000;")
        self.warnLabel.hide()
        vbox.addWidget(self.warnLabel)

        self.progressSlider = QSlider(Qt.Horizontal)
        self.progressSlider.setRange(0, 1000)
        self.progressSlider.sliderMoved.connect(self._onScrub)
        vbox.addWidget(self.progressSlider)

        # Simulation parameters -- editable directly, without +/- spin
        # controls. Collapsible (hidden by default) so the animation gets
        # the room: the "Parametros da simulacao" button shows/hides them.
        self.paramToggle = QToolButton(self)
        self.paramToggle.setText("Parametros da simulacao")
        self.paramToggle.setCheckable(True)
        self.paramToggle.setChecked(False)
        self.paramToggle.setToolButtonStyle(Qt.ToolButtonTextBesideIcon)
        self.paramToggle.setArrowType(Qt.RightArrow)
        self.paramToggle.setAutoRaise(True)
        self.paramToggle.setToolTip("Mostrar/esconder os parametros da simulacao")
        vbox.addWidget(self.paramToggle)
        self.paramPanel = QWidget(self)
        paramGrid = QGridLayout(self.paramPanel)
        paramGrid.setContentsMargins(0, 2, 0, 2)
        paramGrid.setHorizontalSpacing(8)
        paramGrid.setVerticalSpacing(4)

        paramGrid.addWidget(QLabel("OBN:"), 0, 0)
        obn_box, self.obnSpeedEdit = _numericEdit(obn_speed_kn, 0.1, 30.0, 2, "kn", self)
        paramGrid.addWidget(obn_box, 0, 1)

        paramGrid.addWidget(QLabel("Fonte:"), 0, 2)
        source_box, self.sourceSpeedEdit = _numericEdit(source_speed_kn, 0.1, 60.0, 2, "kn", self)
        paramGrid.addWidget(source_box, 0, 3)

        paramGrid.addWidget(QLabel("Offset lancamento:"), 1, 0)
        dep_box, self.deployOffsetEdit = _numericEdit(
            deploy_offset_m or max_offset_m, 1.0, 1000000.0, 0, "m", self)
        self.deployOffsetEdit.setToolTip("So atira quando todos os OBNs ate esta distancia "
                                         "do tiro ja estao no fundo")
        paramGrid.addWidget(dep_box, 1, 1)

        paramGrid.addWidget(QLabel("Linhas nodes/passada:"), 1, 2)
        pass_box, self.linesPerPassEdit = _numericEdit(obn_lines_per_pass, 1, 10, 0, None, self)
        paramGrid.addWidget(pass_box, 1, 3)

        paramGrid.addWidget(QLabel("Offset recolhimento:"), 2, 0)
        recoff_box, self.recoveryOffsetEdit = _numericEdit(
            recovery_offset_m or max_offset_m, 1.0, 1000000.0, 0, "m", self)
        self.recoveryOffsetEdit.setToolTip("So recolhe o no quando todos os tiros ate esta "
                                           "distancia dele ja foram dados")
        paramGrid.addWidget(recoff_box, 2, 1)
        paramGrid.addWidget(QLabel("Offset max (Design):"), 2, 2)
        offset_box, self.maxOffsetEdit = _numericEdit(max_offset_m, 1.0, 1000000.0, 0, "m", self)
        self.maxOffsetEdit.setToolTip("Offset do Design -- raio do Mapa Polar")
        paramGrid.addWidget(offset_box, 2, 3)

        paramGrid.addWidget(QLabel("Recolhimento:"), 3, 0)
        self.recoveryModeCombo = QComboBox(self)
        for key, label in SIM_RECOVERY_MODES:
            self.recoveryModeCombo.addItem(label, key)
        idx = self.recoveryModeCombo.findData(recovery_mode)
        self.recoveryModeCombo.setCurrentIndex(idx if idx >= 0 else 0)
        paramGrid.addWidget(self.recoveryModeCombo, 3, 1, 1, 3)

        paramGrid.addWidget(QLabel("Vel. recolhimento:"), 4, 0)
        rec_box, self.recoverySpeedEdit = _numericEdit(
            recovery_speed_kn if recovery_speed_kn else obn_speed_kn, 0.1, 30.0, 2, "kn", self)
        paramGrid.addWidget(rec_box, 4, 1)
        paramGrid.addWidget(QLabel("Tempo por no:"), 4, 2)
        pick_box, self.pickupMinEdit = _numericEdit(pickup_min_per_node or 0.0, 0.0, 600.0, 1, "min", self)
        paramGrid.addWidget(pick_box, 4, 3)

        paramGrid.addWidget(QLabel("Mud. linha Fonte:"), 5, 0)
        sturn_box, self.sourceTurnEdit = _numericEdit(source_turn_min or 0.0, 0.0, 1440.0, 1, "min", self)
        paramGrid.addWidget(sturn_box, 5, 1)
        paramGrid.addWidget(QLabel("Mud. linha OBN:"), 5, 2)
        oturn_box, self.obnTurnEdit = _numericEdit(obn_turn_min or 0.0, 0.0, 1440.0, 1, "min", self)
        paramGrid.addWidget(oturn_box, 5, 3)

        self.alternateChk = QCheckBox("Alternar sentido das linhas (vai-e-volta)", self)
        self.alternateChk.setChecked(bool(alternate_lines))
        paramGrid.addWidget(self.alternateChk, 6, 0, 1, 2)
        paramGrid.addWidget(QLabel("Standby:"), 6, 2)
        sb_box, self.standbyEdit = _numericEdit(standby_pct or 0.0, 0.0, 500.0, 1, "%", self)
        paramGrid.addWidget(sb_box, 6, 3)

        recalcBtn = QPushButton("Recalcular")
        recalcBtn.clicked.connect(self._rebuildEngine)
        paramGrid.addWidget(recalcBtn, 7, 3)
        # labels/fields stay compact on the left; the spare width goes
        # to an empty last column instead of spreading the fields apart
        paramGrid.setColumnStretch(4, 1)
        vbox.addWidget(self.paramPanel)
        self.paramPanel.setVisible(False)

        def _toggleParams(checked):
            self.paramPanel.setVisible(checked)
            self.paramToggle.setArrowType(Qt.DownArrow if checked else Qt.RightArrow)
        self.paramToggle.toggled.connect(_toggleParams)

        # live readout of the source (Fonte) vessel's own instantaneous
        # speed -- computed straight from the current leg's real
        # distance/duration (see _render), so it's a direct check on
        # whether the vessel is actually moving at a constant speed or
        # not, not just an assumption
        speedDisplayRow = QHBoxLayout()
        speedDisplayRow.addWidget(QLabel("Velocidade atual do navio Fonte:"))
        self.sourceSpeedDisplay = QLabel("-- nos")
        self.sourceSpeedDisplay.setStyleSheet("font-weight: bold;")
        speedDisplayRow.addWidget(self.sourceSpeedDisplay)
        speedDisplayRow.addWidget(QLabel("  Navio OBN:"))
        self.obnSpeedDisplay = QLabel("-- nos")
        self.obnSpeedDisplay.setStyleSheet("font-weight: bold;")
        speedDisplayRow.addWidget(self.obnSpeedDisplay)
        # live distance between the two vessels vs. the max-offset in
        # use -- lets you check directly, in numbers, whenever the
        # speed above drops to 0 that it's really the offset rule
        # pausing the vessel (distance <= offset) and not some other
        # bug, instead of having to judge it by eye on the small map
        speedDisplayRow.addWidget(QLabel("  Distancia OBN-Fonte:"))
        self.vesselDistanceDisplay = QLabel("--")
        speedDisplayRow.addWidget(self.vesselDistanceDisplay)
        speedDisplayRow.addStretch()
        vbox.addLayout(speedDisplayRow)

        controlRow = QHBoxLayout()
        self.playBtn = QPushButton("Play")
        self.playBtn.clicked.connect(self._togglePlay)
        controlRow.addWidget(self.playBtn)

        resetBtn = QPushButton("Reset")
        resetBtn.clicked.connect(self._reset)
        controlRow.addWidget(resetBtn)

        # velocidade do levantamento -- how fast simulated time advances
        # per real second (playback speed, NOT any vessel's own speed);
        # slider + spinbox kept in sync both ways, slider just faster
        # to drag
        controlRow.addWidget(QLabel("Velocidade do levantamento:"))
        self.speedSlider = QSlider(Qt.Horizontal)
        self.speedSlider.setRange(1, 200000)
        self.speedSlider.setFixedWidth(160)
        controlRow.addWidget(self.speedSlider)
        self.speedSpin = QDoubleSpinBox()
        self.speedSpin.setRange(1.0, 200000.0)
        self.speedSpin.setDecimals(0)
        self.speedSpin.setSuffix(" x")
        controlRow.addWidget(self.speedSpin)
        controlRow.addStretch()

        self.speedSlider.valueChanged.connect(self._onPlaybackSpeedSliderChanged)
        self.speedSpin.valueChanged.connect(self._onPlaybackSpeedSpinChanged)

        closeBtn = QPushButton("Fechar")
        closeBtn.clicked.connect(self.close)
        controlRow.addWidget(closeBtn)

        vbox.addLayout(controlRow)

        self.timer = QTimer(self)
        self.timer.setInterval(self.TICK_MS)
        self.timer.timeout.connect(self._tick)

        self._rebuildEngine()

    def _onPlaybackSpeedSliderChanged(self, v):
        if abs(self.speedSpin.value() - v) > 1e-6:
            self.speedSpin.blockSignals(True)
            self.speedSpin.setValue(v)
            self.speedSpin.blockSignals(False)

    def _onPlaybackSpeedSpinChanged(self, val):
        v = int(round(val))
        if self.speedSlider.value() != v:
            self.speedSlider.blockSignals(True)
            self.speedSlider.setValue(v)
            self.speedSlider.blockSignals(False)

    def _rebuildEngine(self):
        """ (Re)builds the VesselSimEngine from whatever is currently
        in the parameter spinboxes above, resets playback to t=0, and
        refreshes the canvas' extent/max-offset circle (geometry
        itself -- obn_lines/source_lines -- never changes here, only
        speeds/offset/lines-before-shoot). Also runs once at startup,
        with the values this dialog was opened with. """
        self.playing = False
        self.timer.stop()
        self.playBtn.setText("Play")

        try:
            obn_speed = _readNumericEdit(self.obnSpeedEdit, 0.1, 30.0)
            source_speed = _readNumericEdit(self.sourceSpeedEdit, 0.1, 60.0)
            lines_before = 1    # replaced by the deployment offset
            deploy_offset = _readNumericEdit(self.deployOffsetEdit, 1.0, 1000000.0)
            recovery_offset = _readNumericEdit(self.recoveryOffsetEdit, 1.0, 1000000.0)
            lines_per_pass = _readNumericEdit(self.linesPerPassEdit, 1, 10, integer=True)
            max_offset = _readNumericEdit(self.maxOffsetEdit, 1.0, 1000000.0)
            recovery_speed = _readNumericEdit(self.recoverySpeedEdit, 0.1, 30.0)
            pickup_min = _readNumericEdit(self.pickupMinEdit, 0.0, 600.0)
            source_turn = _readNumericEdit(self.sourceTurnEdit, 0.0, 1440.0)
            obn_turn = _readNumericEdit(self.obnTurnEdit, 0.0, 1440.0)
            standby = _readNumericEdit(self.standbyEdit, 0.0, 500.0)
        except ValueError as exc:
            QMessageBox.warning(self, "Parametros da simulacao", str(exc))
            return

        engine = VesselSimEngine(self.obn_lines, self.source_lines,
            obn_speed, source_speed, max_offset, lines_before,
            self.max_soak_hours, lines_per_pass,
            recovery_mode=self.recoveryModeCombo.currentData(),
            recovery_speed_kn=recovery_speed, pickup_min_per_node=pickup_min,
            source_turn_min=source_turn, obn_turn_min=obn_turn,
            alternate_lines=self.alternateChk.isChecked(), standby_pct=standby,
            deploy_offset_m=deploy_offset, recovery_offset_m=recovery_offset)

        # the ENTIRE timeline (every leg, every offset-clearance check)
        # is computed here, in full, before Play is ever enabled --
        # nothing is calculated during playback itself, so once the
        # movie starts the two vessels' speeds only ever change because
        # of a genuine offset wait, never because the app is busy
        # computing. This can take a moment for a large survey, so it
        # shows real progress instead of freezing with no feedback.
        progress = QProgressDialog("Calculando o levantamento completo...", None, 0, 300, self)
        progress.setWindowTitle("Vessel Operations Simulation")
        progress.setWindowModality(Qt.WindowModal)
        progress.setMinimumDuration(300)
        stage_base = {"obn": 0, "source": 100, "recovery": 200}
        stage_label = {"obn": "Lancamento dos Nodes (navio OBN)...",
            "source": "Tiro (navio Fonte)...", "recovery": "Recolhimento dos OBNs..."}

        def _onProgress(stage, frac):
            progress.setLabelText(stage_label.get(stage, "Calculando..."))
            progress.setValue(stage_base.get(stage, 0) + int(100 * frac))
            QApplication.processEvents()

        try:
            ok = engine.build(progress_cb=_onProgress)
        finally:
            progress.setValue(300)
            progress.close()

        if not ok:
            QMessageBox.warning(self, "Vessel Operations Simulation",
                engine.error or "Falha ao montar a simulacao.")
            return

        self.engine = engine
        self.simTime = 0.0
        self.canvas.max_offset = engine.max_offset
        self.canvas.deploy_offset = engine.deploy_offset
        self.canvas.recovery_offset = engine.recovery_offset
        self.canvas._computeExtent()

        # Polar maps: the offsets/azimuths each OBN REALLY records with
        # this deployment/shooting/pickup timeline -- saved per OBN in
        # the project's POLAR folder (see MainWindow.computePolarMaps),
        # shown by the "P" map tool
        mw = self.parent()
        if mw is not None and hasattr(mw, 'computePolarMaps'):
            mw.computePolarMaps(engine, self)

        # shot_points is built in strictly non-decreasing fired_t order
        # (t only ever advances while _buildSourceLegs runs) -- caching
        # that as a plain list here lets _render bisect straight to
        # "everything fired so far" every frame, instead of scanning
        # every shot point in the whole survey on every single frame
        # regardless of where playback is (see _render)
        self._shot_fired_ts = [p['fired_t'] for p in engine.shot_points]
        self._obn_deposit_ts = [p['deposit_t'] for p in engine.obn_points]

        if engine.soak_warnings:
            n = len(engine.soak_warnings)
            self.warnLabel.setText("Aviso: %d OBN(s) ficariam na agua mais tempo que o "
                "maximo configurado (%.0f h)." % (n, engine.max_soak_hours))
            self.warnLabel.show()
        else:
            self.warnLabel.hide()

        # only set the PLAYBACK speed's default the first time (so it
        # finishes in ~45 real seconds) -- afterward, Recalcular never
        # overrides whatever playback speed the user already chose
        if not self._speedSpinInitialized:
            default_speed = max(engine.total_t / 45.0, 1.0) if engine.total_t > 0 else 1.0
            self.speedSpin.setValue(default_speed)
            self._speedSpinInitialized = True

        self._render()

    def _togglePlay(self):
        self.playing = not self.playing
        if self.playing:
            if self.simTime >= self.engine.total_t:
                self.simTime = 0.0
            self.playBtn.setText("Pause")
            self.timer.start()
        else:
            self.playBtn.setText("Play")
            self.timer.stop()

    def _reset(self):
        self.playing = False
        self.timer.stop()
        self.playBtn.setText("Play")
        self.simTime = 0.0
        self._render()

    def _onScrub(self, value):
        self.playing = False
        self.timer.stop()
        self.playBtn.setText("Play")
        total = max(self.engine.total_t, 1e-6)
        self.simTime = (value / 1000.0) * total
        self._render()

    def _tick(self):
        dt = (self.TICK_MS / 1000.0) * self.speedSpin.value()
        self.simTime += dt
        if self.simTime >= self.engine.total_t:
            self.simTime = self.engine.total_t
            self.playing = False
            self.timer.stop()
            self.playBtn.setText("Play")
        self._render()

    def _render(self):
        if self.engine is None:
            return
        t = self.simTime
        engine = self.engine

        obn_pos = VesselSimEngine._posAtLegs(engine.obn_legs, t)
        source_pos = VesselSimEngine._posAtLegs(engine.source_legs, t)

        obn_cutoff = bisect.bisect_right(self._obn_deposit_ts, t)
        obn_visible = [(p['x'], p['y']) for p in engine.obn_points[:obn_cutoff]
            if p['pickup_t'] is None or t < p['pickup_t']]

        # group fired shot points into one polyline per sail line, in
        # firing order, so the canvas can draw a faint dotted line per
        # line instead of a pile of dots (see VesselSimCanvas.paintEvent).
        # bisect straight to "everything fired so far" (self._shot_fired_ts
        # is sorted, see _rebuildEngine) instead of scanning every shot
        # point in the whole survey every single frame -- and cap how
        # many points actually get grouped/drawn, so painting the trail
        # stays a constant, bounded cost per frame no matter how far
        # into a large survey the movie has progressed (otherwise the
        # ever-growing trail redraw is real per-frame work that piles
        # up over the run and can visibly slow the movie down, which
        # looks like the ships themselves are losing speed)
        cutoff = bisect.bisect_right(self._shot_fired_ts, t)
        visible_pts = engine.shot_points[:cutoff]
        MAX_TRAIL_PTS = 4000
        if len(visible_pts) > MAX_TRAIL_PTS:
            stride = max(1, len(visible_pts) // MAX_TRAIL_PTS)
            visible_pts = visible_pts[::stride]
        shot_lines = {}
        for p in visible_pts:
            shot_lines.setdefault(p['line'], []).append((p['x'], p['y']))
        shot_visible_lines = list(shot_lines.values())

        recovery_mode = t >= engine.deploy_end_t

        self.canvas.setState(obn_pos, source_pos, obn_visible, shot_visible_lines, recovery_mode)

        if engine.total_t > 0:
            self.progressSlider.blockSignals(True)
            self.progressSlider.setValue(int(1000 * t / engine.total_t))
            self.progressSlider.blockSignals(False)

        self.statusLabel.setText(self._statusText(t))
        self.countersLabel.setText(self._countersText(t))

        source_leg = self._legAt(engine.source_legs, t)
        obn_leg = self._legAt(engine.obn_legs, t)
        source_kn = self._legSpeedFromLeg(source_leg)
        obn_kn = self._legSpeedFromLeg(obn_leg)

        source_waiting = source_leg is not None and source_leg['kind'].startswith('idle_wait')
        self.sourceSpeedDisplay.setText(
            ("%.2f nos (PARADO -- offset)" % source_kn) if (source_waiting and source_kn == 0.0)
            else ("MUDANDO DE LINHA") if (source_leg is not None and source_leg['kind'] == 'turn')
            else ("%.2f nos" % source_kn) if source_kn is not None else "-- nos")
        self.sourceSpeedDisplay.setStyleSheet(
            "font-weight: bold; color: #a04000;" if source_waiting else "font-weight: bold;")

        obn_waiting = obn_leg is not None and obn_leg['kind'].startswith('idle_wait')
        obn_picking = obn_leg is not None and obn_leg['kind'] == 'pickup'
        self.obnSpeedDisplay.setText(
            ("%.2f nos (PARADO -- offset)" % obn_kn) if (obn_waiting and obn_kn == 0.0)
            else ("%.2f nos (RECOLHENDO NO)" % obn_kn) if obn_picking
            else ("MUDANDO DE LINHA") if (obn_leg is not None and obn_leg['kind'] == 'turn')
            else ("%.2f nos" % obn_kn) if obn_kn is not None else "-- nos")
        self.obnSpeedDisplay.setStyleSheet(
            "font-weight: bold; color: #a04000;" if obn_waiting else "font-weight: bold;")

        if obn_pos is not None and source_pos is not None:
            d = math.hypot(obn_pos[0] - source_pos[0], obn_pos[1] - source_pos[1])
            self.vesselDistanceDisplay.setText("%.0f m (offset lancamento %.0f m / recolhimento %.0f m)"
                                               % (d, engine.deploy_offset, engine.recovery_offset))
        else:
            self.vesselDistanceDisplay.setText("--")

    @staticmethod
    def _medianLineSpacing(lines):
        """ Median perpendicular distance (m) between consecutive lines
        of a [(line_num, [(x, y), ...]), ...] list: line direction from
        the longest line's end points, each line's centroid projected on
        the perpendicular, sorted, median of the gaps. None if it can't
        be measured. """
        lines = [pts for _, pts in lines if len(pts) >= 1]
        if len(lines) < 2:
            return None
        longest = max(lines, key=lambda pts: math.hypot(pts[-1][0] - pts[0][0], pts[-1][1] - pts[0][1]))
        dx = longest[-1][0] - longest[0][0]
        dy = longest[-1][1] - longest[0][1]
        n = math.hypot(dx, dy)
        if n <= 0:
            return None
        vx, vy = -dy / n, dx / n
        proj = sorted(sum(p[0] for p in pts) / len(pts) * vx + sum(p[1] for p in pts) / len(pts) * vy
                      for pts in lines)
        gaps = sorted(b - a for a, b in zip(proj, proj[1:]) if b - a > 1e-6)
        if not gaps:
            return None
        return gaps[len(gaps) // 2]

    @staticmethod
    def _legSpeedFromLeg(leg):
        """ A given leg's own actual speed (knots), straight from its
        real distance/duration (dist/(t1-t0)), not the configured
        speed parameter -- a direct check on whether the vessel is
        really moving at a constant speed while underway (every
        'deploy'/'shoot'/'recover'/'reposition' leg is built at a
        single constant speed by construction; only idle/wait legs are
        genuinely 0). Returns None if there's no leg (nothing built
        yet, or t is out of range). """
        if leg is None:
            return None
        dur = leg['t1'] - leg['t0']
        if dur <= 0:
            return 0.0
        dist = math.hypot(leg['x1'] - leg['x0'], leg['y1'] - leg['y0'])
        return (dist / dur) / KNOTS_TO_MS

    def _countersText(self, t):
        engine = self.engine
        n_obn = len(self.obn_lines)
        n_source = len(self.source_lines)
        laid = sum(1 for lt in engine.obn_line_deploy_end.values() if lt <= t)
        recovered = sum(1 for lt in engine.obn_line_recover_end.values() if lt <= t)
        shot = sum(1 for lt in engine.source_line_end.values() if lt <= t)
        return ("Linhas de Nodes lancadas: <b>%d/%d</b> (recolhidas: <b>%d/%d</b>) "
            "&nbsp;&nbsp;|&nbsp;&nbsp; Sail Lines: <b>%d/%d</b>"
            "&nbsp;&nbsp;|&nbsp;&nbsp; Mudancas de linha: Fonte %d x %.0f min, OBN %d x %.0f min"
            % (laid, n_obn, recovered, n_obn, shot, n_source,
               engine.n_source_turns, engine.source_turn_s / 60.0,
               engine.n_obn_turns, engine.obn_turn_s / 60.0))

    def _statusText(self, t):
        # Per user request, this line shows only the elapsed simulated
        # time -- the OBN:/Fonte: leg descriptions used to be prepended
        # here but were removed (they're still visible via the
        # sourceSpeedDisplay/obnSpeedDisplay/vesselDistanceDisplay row).
        elapsed_h = t / 3600.0
        txt = "Tempo simulado: %.1f h (%.1f dias)" % (elapsed_h, elapsed_h / 24.0)
        engine = self.engine
        if engine is not None and engine.total_t > 0:
            total_h = engine.total_t / 3600.0
            sb_h = total_h * engine.standby_pct / 100.0
            txt += (" &nbsp;|&nbsp; Total operacao: %.1f h + standby %.0f%% (%.1f h) = "
                    "<span style='color:#004a99'>%.1f h (%.1f dias)</span>"
                    % (total_h, engine.standby_pct, sb_h, total_h + sb_h, (total_h + sb_h) / 24.0))
        return txt

    @staticmethod
    def _legAt(legs, t):
        for leg in legs:
            if leg['t0'] <= t <= leg['t1']:
                return leg
        return None

    def closeEvent(self, event):
        self.timer.stop()
        super().closeEvent(event)


def _qgisIcon(svg_name, fallback):
    """ QGIS's own theme icon (SVG, sharp at any toolbar size -- e.g.
    'mActionPan.svg'), else the app's own icon `fallback` (':/icons/...').
    The old pan/zoom/info PNGs are only 24x24 px with wide margins, and
    Qt never scales an icon UP past its pixmap size, so they looked tiny
    next to the bigger toolbar icons. """
    try:
        from qgis.core import QgsApplication
        icon = QgsApplication.getThemeIcon('/' + svg_name)
        if not icon.isNull():
            return icon
    except Exception:
        pass
    return QIcon(fallback)


class _CloseButtonPlacer(QObject):
    """ Keeps the x button in the top-right corner of its widget
    (repositioned when the widget changes size) -- same as NODESQC. """
    def __init__(self, btn, parent):
        QObject.__init__(self, parent)
        self.btn = btn

    def eventFilter(self, obj, event):
        if event.type() in (QEvent.Resize, QEvent.Show):
            self.btn.move(max(obj.width() - self.btn.width() - 1, 0), 1)
            self.btn.raise_()
        return False


def _addCloseButton(widget, on_close, tip="Fechar"):
    """ Small x in the top-right corner of `widget` (a legend over the
    map); clicking it calls on_close() -- same as NODESQC. """
    btn = QToolButton(widget)
    btn.setText("\u00d7")
    btn.setToolTip(tip)
    btn.setCursor(Qt.PointingHandCursor)
    btn.setFixedSize(18, 18)
    btn.setStyleSheet("QToolButton { border: none; color: #444; background: rgba(255,255,255,170);"
                      " border-radius: 9px; font-weight: bold; font-size: 13px; }"
                      " QToolButton:hover { background: #c62828; color: white; }")
    btn.clicked.connect(lambda checked=False: on_close())
    placer = _CloseButtonPlacer(btn, widget)
    widget.installEventFilter(placer)
    widget._closePlacer = placer
    btn.move(max(widget.width() - btn.width() - 1, 0), 1)
    btn.show()
    return btn


class _DraggableLegend(QLabel):
    """ Legend over the map that can be dragged with the mouse (double
    click goes back to the top-right corner) -- same as NODESQC. """
    def __init__(self, parent, owner):
        QLabel.__init__(self, parent)
        self.owner = owner
        self._drag = None
        self.setCursor(Qt.OpenHandCursor)
        self.setToolTip("Arraste para mover a legenda; duplo clique volta ao canto")

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self._drag = e.pos()
            self.setCursor(Qt.ClosedHandCursor)
        e.accept()

    def mouseMoveEvent(self, e):
        if self._drag is not None:
            self.owner._foldLegendDragged(self.mapToParent(e.pos() - self._drag))
        e.accept()

    def mouseReleaseEvent(self, e):
        if self._drag is not None:
            self._drag = None
            self.setCursor(Qt.OpenHandCursor)
        e.accept()

    def mouseDoubleClickEvent(self, e):
        self.owner._foldLegendPos = None
        self.owner._positionFoldLegend()
        e.accept()


class MainWindow(QMainWindow):
    def loadUKOOA(self, record_type=None):
        """Load an SPS/UKOOA file.

        The receiver file supplied for development is SPS2.1 and uses R
        records in the form::

            R line station point_id  ... elevation X Y residual

        For R records the fixed SPS2.1 fields used by this application are
        preserved as attributes (line, sequence/station, point_id, static,
        code, elevation, X, Y and residual).  S records are also accepted;
        their tokens are preserved and a coordinate triplet is taken from
        the final numeric coordinate fields when possible.  No line number
        or sequence information is thrown away.
        """
        path, _ = QFileDialog.getOpenFileName(
            self, 'Open UKOOA / SPS file', self.input_dir,
            'UKOOA / SPS files (*.rps *.sps *.ukooa *.ukn *.txt);;All files (*)',
            options=QFileDialog.DontUseNativeDialog)
        if not path:
            return

        receiver_rows = []
        source_rows = []
        header = []

        # Resolve the destination CRS before parsing records.  G-record
        # coordinates are transformed from WGS84 into the project's CRS
        # while the file is being read; resolving `crs` afterwards causes
        # an UnboundLocalError for G records.
        # Default only if the UKOOA header does not identify a CRS.
        # When it does, the layer receives the UKOOA CRS; the project CRS
        # itself is never changed.
        crs = self._crsParam()
        layer_crs = crs
        layer_crs_label = self.projectCRS

        def _detect_ukooa_crs(headers):
            import re
            text = ' '.join(headers).upper()
            m = re.search(r'\bUTM\s*(?:ZONE\s*)?(\d{1,2})\s*([NS])\b', text)
            if not m:
                return None, None
            zone = int(m.group(1)); hemi = m.group(2)
            if 'WGS 84' in text or 'WGS84' in text or 'WGS-84' in text:
                epsg = (32600 if hemi == 'N' else 32700) + zone
                return 'EPSG:%d' % epsg, 'WGS 84 / UTM zone %d%s' % (zone, hemi)
            return None, None

        try:
            with open(path, 'r', encoding='latin-1', errors='replace') as f:
                for raw in f:
                    line = raw.rstrip('\r\n')
                    if not line:
                        continue
                    if line.startswith('H'):
                        header.append(line)
                        continue
                    rec = line[:1].upper()
                    if rec not in ('R', 'G', 'S'):
                        continue
                    if record_type == 'NODE':
                        if rec not in ('R', 'G'):
                            continue
                    elif record_type is not None and rec != record_type:
                        continue
                    parts = line.split()
                    if rec == 'G':
                        # UKOOA receiver format used by the FRADE file.
                        # The G record is fixed-width and contains:
                        # G + receiver id + group + line + latitude + longitude
                        # + a projected-coordinate field + depth + receiver code.
                        # The projected Y field is compressed in this file, so
                        # use the authoritative lat/lon together with the
                        # header CRS (UTM 24S) to build map coordinates.
                        try:
                            def _dmsh_to_decimal(value):
                                value = value.strip()
                                if not value or value[-1].upper() not in ('N', 'S', 'E', 'W'):
                                    raise ValueError
                                hemi = value[-1].upper()
                                body = value[:-1]
                                deg_digits = 2 if hemi in ('N', 'S') else 3
                                deg = float(body[:deg_digits])
                                minutes = float(body[deg_digits:deg_digits + 2])
                                seconds = float(body[deg_digits + 2:])
                                out = deg + minutes / 60.0 + seconds / 3600.0
                                if hemi in ('S', 'W'):
                                    out = -out
                                return out

                            receiver_id = line[1:9].strip()
                            group_no = line[17:18].strip()
                            line_no = line[21:25].strip()
                            lat_text = line[25:35].strip()
                            lon_text = line[35:46].strip()
                            depth_text = line[65:71].strip()
                            code_text = line[71:79].strip()
                            lat = _dmsh_to_decimal(lat_text)
                            lon = _dmsh_to_decimal(lon_text)
                            src_crs = QgsCoordinateReferenceSystem('EPSG:4326')
                            dst_crs = QgsCoordinateReferenceSystem(layer_crs)
                            transform = QgsCoordinateTransform(src_crs, dst_crs, self.project)
                            pt = transform.transform(QgsPointXY(lon, lat))
                            x = float(pt.x())
                            y = float(pt.y())
                            depth = float(depth_text) if depth_text else 0.0
                            receiver_rows.append({
                                'record': 'G',
                                'line': float(line_no) if line_no else 0.0,
                                'sequence': float(group_no) if group_no else 0.0,
                                'point_id': receiver_id,
                                'static': 0.0,
                                'code': code_text,
                                'elev': depth,
                                'x': x,
                                'y': y,
                                'residual': 0.0,
                                'lat': lat,
                                'lon': lon,
                                'receiver_id': receiver_id,
                                'group': group_no,
                                'raw': line,
                            })
                        except (ValueError, IndexError, TypeError):
                            continue
                    elif rec == 'R' and len(parts) >= 10:
                        # SPS2.1 R record as present in the supplied file:
                        # R, receiver line, receiver sequence, point id,
                        # static, code, elevation, X, Y, residual.
                        try:
                            row = {
                                'record': 'R',
                                'line': float(parts[1]),
                                'sequence': float(parts[2]),
                                'point_id': parts[3],
                                'static': float(parts[4]),
                                'code': parts[5],
                                'elev': float(parts[6]),
                                'x': float(parts[7]),
                                'y': float(parts[8]),
                                'residual': float(parts[9]),
                                'raw': line,
                            }
                            receiver_rows.append(row)
                        except (ValueError, IndexError):
                            continue
                    elif rec == 'S':
                        # UKOOA P1/90 S record used by the supplied Frade
                        # file.  It is fixed-width, so split() must NOT be
                        # used to locate the fields: the latitude, longitude
                        # and projected coordinates run together.
                        #
                        # Layout observed in the file (80 columns):
                        #   01      = record type S
                        #   02-05   = line
                        #   06-10   = source / point identifier (P1007)
                        #   11-17   = source number
                        #   18-20   = source group
                        #   21-26   = shotpoint
                        #   27-35   = latitude DDMMSS.ssH
                        #   36-46   = longitude DDDMMSS.ssH
                        #   48-55   = easting (metres)
                        #   57-64   = northing (metres)
                        #   66-70   = source depth/elevation
                        #   72-79   = time / identifier
                        try:
                            line_no = float(line[1:5].strip())
                            source_id = line[5:10].strip()
                            source_number = line[10:17].strip()
                            source_group = line[17:20].strip()
                            shotpoint = float(line[20:26].strip())
                            lat_text = line[26:35].strip()
                            lon_text = line[35:46].strip()
                            x_ukooa = float(line[47:56].strip())
                            # The supplied P1/90 S records place the first
                            # digit of Northing one column earlier than the
                            # previous parser assumed.  Keep the full Y value
                            # instead of dropping its leading digit.
                            y_ukooa = float(line[55:64].strip())
                            depth = float(line[64:71].strip())
                            time_id = line[71:79].strip()

                            def _dmsh_to_decimal(value):
                                value = value.strip()
                                if not value or value[-1].upper() not in ('N', 'S', 'E', 'W'):
                                    raise ValueError
                                hemi = value[-1].upper()
                                body = value[:-1]
                                deg_digits = 2 if hemi in ('N', 'S') else 3
                                deg = float(body[:deg_digits])
                                minutes = float(body[deg_digits:deg_digits + 2])
                                seconds = float(body[deg_digits + 2:])
                                out = deg + minutes / 60.0 + seconds / 3600.0
                                if hemi in ('S', 'W'):
                                    out = -out
                                return out

                            lat = _dmsh_to_decimal(lat_text)
                            lon = _dmsh_to_decimal(lon_text)

                            # X/Y are already expressed in the UKOOA CRS;
                            # use them directly and assign that CRS to the layer.
                            x_map = x_ukooa
                            y_map = y_ukooa

                            source_rows.append({
                                'record': 'S',
                                'line': line_no,
                                'sequence': shotpoint,
                                'point_id': source_id,
                                'source_id': source_id,
                                'source_number': source_number,
                                'group': source_group,
                                'shotpoint': shotpoint,
                                'lat': lat,
                                'lon': lon,
                                'x_ukooa': x_ukooa,
                                'y_ukooa': y_ukooa,
                                'x': x_map,
                                'y': y_map,
                                'z': depth,
                                'time_id': time_id,
                                'raw': line,
                            })
                        except (ValueError, IndexError, TypeError):
                            continue
        except OSError as exc:
            QMessageBox.critical(self, 'UKOOA', 'Could not read file:\n{}'.format(exc))
            return

        detected_crs, detected_label = _detect_ukooa_crs(header)
        if detected_crs:
            layer_crs = detected_crs
            layer_crs_label = detected_label

        if not receiver_rows and not source_rows:
            QMessageBox.warning(self, 'UKOOA',
                'No valid R/G (Receiver/Node) or S (Source/Shot) records were found.')
            return

        def make_receiver_layer():
            layer = QgsVectorLayer('Point?crs={}&field=line:double&field=sequence:double&field=point_id:string&field=static:double&field=code:string&field=elev:double&field=x_ukooa:double&field=y_ukooa:double&field=residual:double&field=record:string&field=receiver_id:string&field=group:string&field=lat:double&field=lon:double&field=raw:string'.format(layer_crs), 'nodes', 'memory')
            if not layer.isValid():
                return None
            provider = layer.dataProvider()
            feats = []
            for r in receiver_rows:
                feat = QgsFeature(layer.fields())
                feat.setGeometry(QgsGeometry.fromPointXY(QgsPointXY(r['x'], r['y'])))
                feat.setAttributes([r['line'], r['sequence'], r['point_id'], r.get('static', 0.0), r.get('code', ''), r.get('elev', 0.0), r['x'], r['y'], r.get('residual', 0.0), r['record'], r.get('receiver_id', ''), r.get('group', ''), r.get('lat', 0.0), r.get('lon', 0.0), r['raw']])
                feats.append(feat)
            provider.addFeatures(feats)
            layer.updateExtents()
            layer.setCustomProperty('obn_ukooa_source', path)
            layer.setCustomProperty('obn_ukooa_format', 'UKOOA G / SPS2.1')
            layer.setCustomProperty('obn_ukooa_record', 'R')
            return layer

        def make_source_layer():
            # Generic S layer.  The complete original SPS record is kept in
            # `raw`, so later refinement of optional S fields never loses
            # information from the source file.
            layer = QgsVectorLayer('Point?crs={}&field=line:double&field=sequence:double&field=point_id:string&field=source_id:string&field=source_number:string&field=group:string&field=shotpoint:double&field=lat:double&field=lon:double&field=x_ukooa:double&field=y_ukooa:double&field=z_ukooa:double&field=time_id:string&field=record:string&field=raw:string'.format(layer_crs), 'shots', 'memory')
            if not layer.isValid():
                return None
            provider = layer.dataProvider()
            feats = []
            for r in source_rows:
                feat = QgsFeature(layer.fields())
                feat.setGeometry(QgsGeometry.fromPointXY(QgsPointXY(r['x'], r['y'])))
                feat.setAttributes([r['line'], r['sequence'], r['point_id'], r.get('source_id', ''), r.get('source_number', ''), r.get('group', ''), r.get('shotpoint', r['sequence']), r.get('lat', 0.0), r.get('lon', 0.0), r.get('x_ukooa', r['x']), r.get('y_ukooa', r['y']), r['z'], r.get('time_id', ''), r['record'], r['raw']])
                feats.append(feat)
            provider.addFeatures(feats)
            layer.updateExtents()
            layer.setCustomProperty('obn_ukooa_source', path)
            layer.setCustomProperty('obn_ukooa_format', 'SPS')
            layer.setCustomProperty('obn_ukooa_record', 'S')
            return layer

        loaded = []
        if receiver_rows:
            layer = make_receiver_layer()
            if layer:
                self.replaceLayerInLay('nodes', layer)
                self.actShowNodesLayer.setChecked(True)
                self._resolveNodesGeometry('UKOOA / SPS R RECORDS LOADED')
                loaded.append('Nodes: {}'.format(len(receiver_rows)))

        if source_rows:
            layer = make_source_layer()
            if layer:
                self.replaceLayerInLay('shots', layer)
                self.actShowShotsLayer.setChecked(True)
                self._resolveShotsGeometry('UKOOA / SPS S RECORDS LOADED')
                loaded.append('Shots: {}'.format(len(source_rows)))

        self.input_dir = os.path.dirname(path)
        self.showVisibleMapLayers()
        self._saveParams()

        hdr = '\n'.join(header)
        crs_info = 'CRS da camada: {}'.format(layer_crs_label)
        if detected_crs:
            crs_info += ' (lido do cabeçalho UKOOA)'
        else:
            crs_info += ' (CRS UKOOA não identificado; usado o CRS do projeto)'
        QMessageBox.information(self, 'UKOOA / SPS carregado',
            '{}\n\n{}\n\nLine/sequence e os demais campos lidos foram preservados como atributos.\n\n{}'.format(
                '\n'.join(loaded), crs_info, os.path.basename(path)))

    def __init__(self):
        QMainWindow.__init__(self)
        self.setWindowTitle("OBN Design v%s" % APP_VERSION)
        self.setGeometry(500, 500, 1400, 800)
        self.project = QgsProject()
        # layer key ('nodes', 'shots', ...) -> 'GPKG_in' / 'GPKG_out' / ''
        # (where the currently loaded layer came from; shown in Layer Order)
        self.layerOrigin = {}
        # layer key -> file it was loaded from (before any reprojection),
        # used to tell whether the CMP cache still matches nodes/shots
        self.layerSourceFile = {}
        # render-speed caches for showVisibleMapLayers (see _styleChanged)
        self._styleCache = {}
        self._zoomedLayerIds = set()
        self._lineCountCache = {}
        self._restyledKeys = set()
        global curr_dir
        curr_dir = os.path.dirname(os.path.realpath(__file__))

        # Logo -- window/taskbar icon, plus a corner overlay on the map
        # canvas set up in initUI(). The image ships next to mapMenu.py
        # (LOGO_FILENAMES); if it's missing, the app runs normally with
        # no logo shown.
        # "logo"/"icon" from the params/project JSON (as written there,
        # absolute or relative to this folder); _applyParams fills them
        # and calls _applyLogoSettings, which also sets the window icon.
        self.logoSetting = LOGO_FILENAMES[0]
        self.iconSetting = ICON_FILENAME
        self.logoLabel = None
        self.logo_path = _logoFilePath() or ''
        self._applyLogoSettings()

        # Line azimuth/spacing known for each layer, used by
        # _layerLineStats/Survey Report to report line-to-line spacing
        # precisely instead of guessing it from the geometry. Set
        # automatically when a layer is generated by Design > Gerar
        # Nodes/Shots (already known exactly then), or asked explicitly
        # when a nodes/shots/sail layer is loaded manually via the
        # Layers menu (see _askLineGeometry). None means "measure/
        # estimate automatically from the geometry", same as before this
        # feature existed.
        self.nodesAzimuth = None
        self.nodesDx = None
        self.nodesDy = None
        self.shotsAzimuth = None
        self.shotsDx = None
        self.shotsDy = None
        # Number of sources (flip-flop/flip-flap-flop) actually used by
        # the currently loaded 'shots' layer -- session-only, like the
        # azimuth/dx/dy above. Set either when the layer is generated
        # (Design > Generate Shots, which already knows this exactly) or
        # when it's loaded manually via the Layers menu and the user
        # answers _askLineGeometry's "number of sources" question. Falls
        # back to the Design default (self.shotsDesignNSources) in the
        # Survey Report when still None.
        self.shotsNSources = None
        self.sailAzimuth = None
        self.sailDx = None
        self.sailDy = None

        # input_dir: default folder shown by the "Open file" dialogs (Layers
        # menu) and used to auto-load pol2.txt/polshot.txt at startup.
        # output_dir: default folder where generated/computed files are
        # saved (design grids, sail.txt, cmp_cache.cmp, survey_report.pdf).
        # nodesIncludeBoundary/shotsIncludeBoundary: whether Design > Gerar
        # Nodes/Shots includes points that fall exactly on the polygon's
        # boundary line (True) or only strictly inside it (False) --
        # previously asked every single time via a Yes/No dialog; now a
        # persisted default, changeable via Preferences, so it's not
        # asked on every run.
        # nodesDesign*/shotsDesign*: the dx/dy/azimuth/start_line/
        # start_station/stagger (nodes) or n_sources/use_halo (shots)
        # parameters used by Design > Generate Nodes/Generate Shots --
        # previously asked every run via a series of dialogs; now
        # persisted defaults, used directly with no dialogs at all
        # (change them via Design > Nodes Grid (Design) / Shots Grid
        # (Design)). nodesOutputFilename/shotsOutputFilename: the output
        # file name each one is saved to (under output_dir), also no
        # longer asked via a "Save as" dialog.
        # All of these are persisted in a small params file (see
        # _loadParams/_saveParams) so they survive across restarts;
        # change them via the Preferences/Design menus.
        self.input_dir = curr_dir
        self.output_dir = curr_dir
        # snapsDir: <output_dir>/SNAPS, recomputed fresh from output_dir
        # every time by _snapsDir() -- same convention as RASTER for the
        # calculated Fold Map (see _rasterDir). Just tracks the last
        # resolved value so it can be written out to the project JSON
        # (_buildParamsDict) -- it is NOT read back in as an override on
        # load (see _applyParams), on purpose: an earlier version did
        # that, and it meant snapshots kept going to a stale folder from
        # a previous session no matter what output_dir was changed to
        # afterward, since the app's own auto-saved settings file
        # round-trips every param, including this one.
        self.snapsDir = None
        # Project CRS -- used for every layer this app creates or reads
        # as a delimited-text file (nodes/shots/sail/grid/pol2/polshot,
        # the halo/fold_map/azimuth_map memory layers): the coordinate
        # system data is assumed to already be in, not a reprojection
        # target. Change it via File > Set Project CRS; persisted like
        # input_dir/output_dir above. Stored as an authid string (e.g.
        # "EPSG:31983") -- see _crsParam() for how it's turned into the
        # lowercase "epsg:NNNN" text QGIS's delimitedtext/memory
        # providers expect in their URI/string.
        self.projectCRS = "EPSG:31983"
        self.nodesIncludeBoundary = True
        self.shotsIncludeBoundary = True
        self.nodesDesignDx = 50.0
        self.nodesDesignDy = 50.0
        self.nodesDesignAzimuth = 0.0
        self.nodesDesignStartLine = 1
        self.nodesDesignStartStation = 1
        self.nodesDesignStagger = False
        self.nodesOutputFilename = "nodes_design.txt"
        self.shotsDesignDx = 50.0
        self.shotsDesignDy = 50.0
        self.shotsDesignAzimuth = 0.0
        self.shotsDesignStartLine = 1
        self.shotsDesignStartStation = 1
        self.shotsDesignNSources = 2
        self.shotsDesignUseHalo = False
        # Along-track stagger between source lines (flip-flop jog of
        # (line mod n_sources) x pop). Default OFF: sources are separated
        # only crossline (dy), every source line starts at the same
        # along-track position.
        self.shotsDesignStagger = False
        self.shotsOutputFilename = "shots_design.txt"

        # Survey Report parameters -- vessel speed and line-change time
        # (previously asked every single run via dialogs when generating
        # the report), plus max offset/record length/sample rate (design
        # specs shown in the report, not asked anywhere before). All
        # persisted defaults now, changeable via Computations > Survey
        # Report (Parameters), no dialogs asked when generating the report.
        self.surveyVesselSpeed = 4.5        # nos
        self.surveyTurnTime = 60.0          # minutos, mudanca de linha
        self.surveyMaxOffset = 6000.0       # m, offset maximo do levantamento
        self.surveyRecordLength = 6.0       # s, tempo de registro
        self.surveySampleRate = 2.0         # ms, intervalo de amostragem
        self.surveyReportFilename = "survey_report.pdf"

        # Vessel Operations Simulation (Computations > Vessel Operations
        # Simulation..., see VesselSimEngine/VesselSimulationDialog) --
        # simObnSpeed: OBN deployment/recovery vessel speed (source
        # vessel speed reuses self.surveyVesselSpeed above, same
        # real-world quantity). simLinesBeforeShoot: how many OBN lines
        # must be laid before the source vessel starts shooting.
        # simMaxSoakHours: informational only -- the simulation flags
        # (doesn't prevent) any node recovered later than this after
        # being deployed. simObnLinesPerPass: how many adjacent nodes
        # lines the OBN vessel lays in a single pass (1 or 2).
        self.simObnSpeed = 5.0          # nos
        self.simLinesBeforeShoot = 4    # legacy, replaced by simDeployOffset
        # operational offsets (see VesselSimEngine): None = surveyMaxOffset
        self.simDeployOffset = None     # m -- shoot only when nodes within it are laid
        self.simRecoveryOffset = None   # m -- recover only when shots within it are fired
        self.simMaxSoakHours = 240.0    # h (10 dias)
        self.simObnLinesPerPass = 1
        self.simRecoveryMode = SIM_RECOVERY_MODE_DEFAULT   # see SIM_RECOVERY_MODES
        # OBN recovery pace -- slower than deployment in practice.
        # simRecoverySpeed: vessel speed while recovering along a line
        # (None = same as simObnSpeed); simPickupMinPerNode: minutes
        # stopped on each node to pick it up.
        self.simRecoverySpeed = None     # nos
        self.simPickupMinPerNode = 0.0   # min/no
        # line change of the OBN vessel (between deployment passes and
        # between recovered lines); the source vessel's line change is
        # surveyTurnTime (Survey Report parameters), shared with the report
        self.simObnTurnMin = 30.0        # min
        # where this project's polygons came from ({'path', 'kind':
        # 'txt'|'ogr'}), and its last calculated Fold Map file -- both
        # saved in the project .json so File > Open Project brings back
        # exactly this project's polygons and fold, never another's
        self.polygonSources = {'pol2': None, 'polshot': None}
        self.lastFoldPath = None
        # this project's own generated Design layers: {'nodes'|'shots'|
        # 'sail': {'path', 'azimuth', 'dx', 'dy', 'n_sources'}} -- the
        # OUT buttons / Design output loaders use these, never another
        # project's files sitting in the same GPKG_out
        self.designLayerPaths = {}
        self.lastReportPath = None   # this project's last Survey Report (.html)
        # this project's CMP cache and the exact nodes/shots files it was
        # built from: {'path', 'max_offset', 'nodes': [file, mtime, size],
        # 'shots': [...]} -- reused automatically whenever those same
        # files are loaded again (see _tryAdoptProjectCmpCache)
        self.cmpCacheMeta = None
        self.simAlternateLines = True    # vai-e-volta
        # shooting standby as % of total operation time (simulation and
        # Survey Report)
        self.surveyStandbyPct = 0.0

        # default layer styling (color/size/transparency/legend
        # visibility), can be changed via Layer Preferences menu -- also
        # persisted in the params file (see _loadParams/_saveParams
        # below), so set BEFORE calling _loadParams() so a saved value
        # properly overrides the hardcoded default here, not the other
        # way around.
        self.nodesColor = QColor(255, 0, 0)
        self.nodesSize = 3
        self.nodesOpacity = 1.0
        self.shotsColor = QColor(0, 0, 255)
        self.shotsSize = 2
        self.shotsOpacity = 1.0
        self.sailColor = QColor(0, 100, 0)
        self.sailSize = 1
        self.sailOpacity = 1.0
        self.polNodeColor = QColor(4, 126, 14)
        self.polNodeOutlineWidth = 0.5
        self.polNodeOpacity = 1.0
        self.polShotColor = QColor(128, 128, 255)
        self.polShotOutlineWidth = 0.5
        self.polShotOpacity = 1.0
        self.haloColor = QColor(255, 140, 0)
        self.haloOutlineWidth = 0.5
        self.haloOpacity = 1.0
        self.ringFenceColor = QColor(200, 0, 0)
        self.ringFenceOutlineWidth = 0.8
        self.ringFenceOpacity = 1.0
        self.obsSurfColor = QColor(255, 165, 0)
        self.obsSurfSize = 3
        self.obsSurfOpacity = 1.0
        self.obsSubsurfColor = QColor(139, 69, 19)
        self.obsSubsurfSize = 3
        self.obsSubsurfWidth = 0.8
        self.obsSubsurfOpacity = 1.0
        self.foldOpacity = 0.6
        self.foldRanges = []
        self.foldLegendVisible = False
        self.foldShowGrid = True   # outline each fold bin cell (the "grid" look) or not
        # Fold Map color range (see FOLD_RANGE_MODES / setFoldColorScale)
        self.foldRangeMode = 'theoretical'
        self.foldRangeMin = 0.0
        self.foldRangeMax = 100.0
        self.foldRangeStep = 10.0
        self.foldScaleReverse = False
        # offsets used by the last Fold Map computation (feed the
        # theoretical maximum fold); None -> Survey Report max offset
        self.foldLastMinOffset = None
        self.foldLastMaxOffset = None
        # Fold Map bin size, X and Y separately (same as NODESQC's
        # foldBinX/foldBinY) -- last values used; None = suggest from the
        # Shots spacing (dx/2 x dy/2). Saved as fold_bin_x/fold_bin_y.
        self.foldBinX = None
        self.foldBinY = None
        # Select Area shape: 'rect' | 'circle' | 'polygon' (right-click
        # on the Select Area button) -- saved as area_select_mode
        self.areaSelectMode = 'rect'
        self.foldColorScale = FOLD_COLOR_SCALE_DEFAULT
        self.azimuthOpacity = 0.6
        self.azimuthRanges = []
        self.azimuthLegendVisible = False
        self.cmp_file = None        # path to the on-disk CMP cache (mx,my,offset,azimuth), or None
        self.cmp_max_offset = None  # max offset covered by self.cmp_file
        self.cmp_extent = None      # (xmin, xmax, ymin, ymax) of nodes+shots, for stable binning
        self.pairs_error = None
        self.pairs_canceled = False
        self.pairs_from_cache = False

        # View menu checkboxes -- whether each layer/the statusbar is
        # shown -- also persisted, so the app reopens with the same
        # layers checked as when it was closed. Note: viewPolNodeLayer/
        # viewPolShotLayer are only the STARTING default here -- right
        # after initUI() runs, the pol2.txt/polshot.txt auto-load block
        # below still overrides them based on whether that file was
        # actually found on disk this time (file presence wins over a
        # stale remembered checkbox state for those two).
        self.viewStatusbar = True
        self.viewNodesLayer = False
        self.viewShotsLayer = False
        self.viewSailLayer = False
        self.viewGridLayer = False
        self.viewBlocoLayer = False
        self.viewPolNodeLayer = False
        self.viewPolShotLayer = False
        self.viewHaloLayer = False
        self.viewRingFenceLayer = False
        self.viewObsSurfLayer = False
        self.viewObsSubsurfLayer = False
        self.viewRasterBathyLayer = False
        self.viewFoldLayer = False
        self.viewAzimuthLayer = False

        # View > Layer Order... -- top-to-bottom drawing order of every
        # layer key this app can load (see LAYER_ORDER_KEYS above);
        # persisted (see _applyParams/_buildParamsDict) so a reordering
        # survives across restarts and Open Project. Changed only via
        # that dialog; showVisibleMapLayers reads it to decide the
        # z-order it hands to QgsMapCanvas.setLayers.
        self.layerOrder = list(LAYER_ORDER_KEYS)

        # NOT persisted (session-only): whether File > Open Project has
        # been used this session. While False, loading nodes/shots via
        # the Layers menu still asks for azimuth/dx/dy/n_sources as
        # always (_askLineGeometry); once a project has been opened,
        # its own Nodes/Shots Grid (Design) defaults are trusted
        # outright and that question is skipped -- see
        # _resolveNodesGeometry/_resolveShotsGeometry.
        self._projectOpened = False

        # NOT persisted (session-only): full path of the project .json
        # currently open/saved (File > Open Project / Save Project As),
        # or None if no project has been loaded/saved yet this session.
        # Shown on the map canvas overlay -- see _updateProjectNameLabel.
        self.currentProjectPath = None

        # Edit tab state -- NOT persisted (session-only): which layer
        # Select/Delete/Move/List act on, and the running selection
        # (feature ids of the active layer). editSelectionRubberband is
        # created lazily on first use (needs self.map_canvas, which
        # doesn't exist yet at this point in __init__).
        self.editActiveLayer = 'nodes'
        self.editSelectedFids = set()
        # Edit > Select shape (Point/Rectangle/Circle) -- IS persisted
        # (see _loadParams/_saveParams): editSelectMode() below still
        # asks every time, but defaults to whichever shape was picked
        # last, instead of always defaulting back to Rectangle.
        self.editSelectShape = 'Rectangle'
        # Select Area (toolbar) no longer has its own layer combo -- it
        # just reports on whichever layer is currently drawn on top of
        # the map (map_canvas.layers()[0], which follows View > Layer
        # Order...) -- see countInArea.
        self.editSelectionRubberband = None
        self._editListWindow = None
        # single-level undo: {'layer_name', 'path', 'content'} snapshot
        # of a layer's .txt file taken right before the last in-place
        # Delete/Move rewrite, or None if there's nothing to undo (e.g.
        # nothing edited yet, or the last edit went through a "Save as"
        # dialog instead of an in-place rewrite -- see _captureUndoState)
        self.editUndoState = None
        # Cache of a QgsSpatialIndex (proper in-memory R-tree, same tool
        # already used by the CMP/pairs calculation elsewhere in this
        # app) built over the active layer's features, so Rect/Circle
        # select on a big layer (shots) don't pay an O(total features)
        # cost on every single drag -- only once per layer object. Keyed
        # by object identity (editSpatialIndexLayer), so it stays valid
        # across repeated selections and is automatically rebuilt (not
        # reused) whenever the layer is swapped for a new object, which
        # is exactly what happens on Delete/Move/Undo/reload or when
        # Active Layer is changed -- see _getEditSpatialIndex.
        self.editSpatialIndex = None
        self.editSpatialIndexLayer = None

        # Background Shots/Sail generation (designShotsGrid) -- see
        # ShotsSailGenWorker. _shotsSailGenWorker holds the running
        # QThread (None when idle; also keeps it alive/referenced while
        # running, since PyQt drops an unreferenced QThread). _shotsGenContext
        # stashes the title/dx/dy/azimuth/n_sources that
        # _onShotsSailGenFinished needs once the background job
        # completes, since that happens well after designShotsGrid
        # itself has already returned.
        self._shotsSailGenWorker = None
        self._shotsGenContext = None

        self._loadParams()

        self.initUI()

        # Use the last saved Working directory automatically at startup.
        # The directory can still be changed later from File > Working directory...
        # so startup no longer pauses on a confirmation dialog.

### ---- READING  the file shots.txt, nodes.txt, sail.txt, pol2.txt, pol3.txt, grid.txt

        global lay
        lay=[]

        # pol2.txt/polshot.txt (below) are auto-loaded from input_dir --
        # previously this used the process' current working directory
        # (os.curdir), which could silently differ from input_dir/
        # data_dir depending on how the app was launched; now both use
        # the same, explicitly configured folder.
        curr_d = self.input_dir
        print ('input_dir', curr_d)

        # nodes.txt, shots.txt, sail.txt e grid.txt NAO sao carregados
        # automaticamente no startup por escolha do usuario -- use os menus
        # Layers > GeoPackage ou Layers > ascii files para carrega-los
        # manualmente quando precisar (carregar nodes/shots/sail assim
        # tambem pergunta o azimute/espacamento das linhas, ver
        # _askLineGeometry).

        # Node/shot polygons of the current project (the ones recorded
        # in the settings/project file, else pol2.txt and polshot.txt/
        # pol3.txt in the input folder) -- same routine as File > Open
        # Project, see _loadProjectPolygons. Silently skipped if absent.
        self._loadProjectPolygons()
        # silent=True: any other "View" checkbox restored as checked from
        # a previous session (nodes/shots/sail/grid/...) but whose layer
        # isn't actually loaded yet (none of those auto-load at startup)
        # should just get quietly unchecked here, not pop up a "shapefile
        # NOT loaded" warning the user didn't ask for.
        self.showVisibleMapLayers(silent=True)

        # reuse a CMP cache left over from a previous run, if one exists
        # in the data folder (silent -- no popup at startup)
        self._tryAutoLoadCMPCache(notify=False)

        # reopen the last project (see _openLastProject) once the window
        # is up and the event loop is running
        QTimer.singleShot(0, self._openLastProject)

###-----------------------------------------------------------------------------------------

    def initUI(self):

        # status bar

        self.statusbar = self.statusBar()
        self.statusbar.showMessage('Ready')

        # Progress bar for background jobs (currently: Generate Shots/
        # Sail -- see ShotsSailGenWorker) -- lives permanently docked at
        # the right of the status bar, hidden except while a background
        # job is running, so there's a visual (not just text) sense of
        # how far along it is.
        self.genProgressBar = QProgressBar()
        self.genProgressBar.setRange(0, 100)
        self.genProgressBar.setMaximumWidth(200)
        self.genProgressBar.setVisible(False)
        self.statusbar.addPermanentWidget(self.genProgressBar)

        # Canvas
        frame = QFrame(self)
        self.mapFrame = frame
        self.setCentralWidget(frame)
        self.grid_layout = QGridLayout(frame)
        self.map_canvas = QgsMapCanvas()
        self.grid_layout.addWidget(self.map_canvas)
        self.map_canvas.setCanvasColor(QColor(200, 200,200))
        # performance: cache each layer's rendered image and reuse it across
        # zoom/pan when the data hasn't changed, and render layers in parallel
        # -- helps a lot with layers that have many points (like shots)
        self.map_canvas.setCachingEnabled(True)
        self.map_canvas.setParallelRenderingEnabled(True)

        # Right-click context menu: QgsMapCanvas handles right-clicks
        # itself and doesn't let them bubble up to the main window's own
        # contextMenuEvent (below) the way a plain QWidget would -- so
        # right-clicking directly on the map never reached it. Wiring
        # the canvas's own CustomContextMenu policy fixes that: this is
        # what actually fires on a right-click anywhere on the map,
        # while contextMenuEvent (still there, unchanged) keeps handling
        # right-clicks elsewhere in the window. Both call the same
        # _execEditSelectionMenu/_execDefaultContextMenu helpers so the
        # menu is identical either way.
        self.map_canvas.setContextMenuPolicy(Qt.CustomContextMenu)
        self.map_canvas.customContextMenuRequested.connect(self.showMapContextMenu)
#
#
        # Current project name overlay -- top-left corner of the map
        # canvas, so it's always visible which project (if any) is
        # loaded. Updated by openProjectFile/saveProjectAs -- see
        # _updateProjectNameLabel. Repositioned on resize, same pattern
        # as the GISIS logo below.
        self.projectNameLabel = QLabel(self.map_canvas)
        self.projectNameLabel.setAttribute(Qt.WA_TransparentForMouseEvents, True)
        self.projectNameLabel.setStyleSheet(
            "QLabel { background-color: rgba(0, 0, 0, 140); color: white; "
            "font-weight: bold; padding: 3px 8px; border-radius: 4px; }")
        self._updateProjectNameLabel()
        self.projectNameLabel.raise_()
#
#
        # Active layers control overlay -- top-left corner of the map
        # canvas, stacked just below the project-name label above. Unlike
        # the old passive QLabel legend, this widget is interactive: each
        # loaded layer has a checkbox (visible/active) and the rows can be
        # dragged up/down to change the drawing order directly on the map.
        # The first row is the TOP layer, matching View > Layer Order...
        self.layersLegendLabel = QFrame(getattr(self, 'mapFrame', self))
        self.layersLegendLabel.setObjectName("layersLegendLabel")
        self.layersLegendLabel.setAutoFillBackground(True)
        self.layersLegendLabel.setStyleSheet(
            "QFrame#layersLegendLabel { "
            "background-color: #f2f2f2; border: 1px solid #c8c8c8; "
            "border-radius: 10px; } "
            "QLabel { color: #333333; background-color: transparent; } "
            "QListWidget#layersLegendList { "
            "background-color: #f2f2f2; color: #333333; border: none; "
            "padding: 4px; outline: none; } "
            "QListWidget#layersLegendList::viewport { "
            "background-color: #f2f2f2; border: none; } "
            "QListWidget::item { "
            "color: #333333; background-color: transparent; "
            "padding: 7px 8px; margin: 1px 0px; border-radius: 6px; } "
            "QListWidget::item:hover { background-color: #e5e5e5; } "
            "QListWidget::item:selected { "
            "color: #222222; background-color: #d9d9d9; } "
            "QCheckBox { color: #333333; background-color: transparent; } "
            "QPushButton { border: none; border-radius: 5px; padding: 3px 7px; "
            "background-color: #e3e3e3; color: #444444; } "
            "QPushButton:hover { background-color: #d2d2d2; } ")
        legendLayout = QVBoxLayout(self.layersLegendLabel)
        legendLayout.setContentsMargins(10, 9, 10, 10)
        legendLayout.setSpacing(5)
        legendTitle = QLabel("ACTIVE LAYERS")
        # same font size as the layer rows (the app's font), bold -- a
        # fixed 12px looked much smaller than the rest on this screen
        legendTitle.setStyleSheet(
            "QLabel { color: #333333; padding: 2px 4px 5px 4px; } ")
        titleFont = QFont(self.font())
        titleFont.setBold(True)
        legendTitle.setFont(titleFont)
        # never take the extra height when the box is enlarged -- that
        # goes to the layer list (stretch 1 below)
        legendTitle.setSizePolicy(QSizePolicy.Preferred, QSizePolicy.Fixed)
        legendTitle.setCursor(Qt.OpenHandCursor)
        legendTitle.setToolTip("Arraste este título para reposicionar a caixa no mapa")
        self.layersLegendTitle = legendTitle
        self._layersLegendDragging = False
        self._layersLegendDragOffset = QPoint(0, 0)
        legendTitle.installEventFilter(self)
        legendLayout.addWidget(legendTitle)
        legendSeparator = QFrame()
        legendSeparator.setObjectName("layersLegendSeparator")
        legendSeparator.setFrameShape(QFrame.HLine)
        legendSeparator.setFrameShadow(QFrame.Plain)
        legendSeparator.setFixedHeight(1)
        legendSeparator.setStyleSheet(
            "QFrame#layersLegendSeparator { color: #c8c8c8; "
            "background-color: #c8c8c8; border: none; } ")
        self.layersLegendSeparator = legendSeparator
        legendLayout.addWidget(legendSeparator)
        self.layersLegendList = QListWidget()
        self.layersLegendList.setObjectName("layersLegendList")
        self.layersLegendList.setParent(self.layersLegendLabel)
        self.layersLegendList.setDragDropMode(QAbstractItemView.InternalMove)
        self.layersLegendList.setDefaultDropAction(Qt.MoveAction)
        self.layersLegendList.setDragEnabled(True)
        self.layersLegendList.setAcceptDrops(True)
        self.layersLegendList.setDropIndicatorShown(True)
        self.layersLegendList.setSelectionMode(QAbstractItemView.SingleSelection)
        self.layersLegendList.setAlternatingRowColors(False)
        self.layersLegendList.setMinimumWidth(250)
        self.layersLegendList.setMinimumHeight(105)
        self.layersLegendList.setMaximumHeight(360)
        legendLayout.addWidget(self.layersLegendList, 1)
        unloadAllBtn = QPushButton("Unload all")
        unloadAllBtn.setToolTip("Descarregar todas as camadas do mapa (arquivos no disco nao sao apagados)")
        unloadAllBtn.clicked.connect(self.unloadAllLayers)
        # resize handle (bottom-right): drag to enlarge/shrink the box,
        # double-click to go back to the automatic size. QSizeGrip can't
        # be used here -- it resizes the top-level window, not a child
        # overlay -- so the drag is handled in eventFilter.
        legendGrip = QLabel("\u25E2")
        legendGrip.setObjectName("layersLegendGrip")
        legendGrip.setStyleSheet("QLabel#layersLegendGrip { color: #9a9a9a; font-size: 14px; padding: 0px 0px 0px 6px; }")
        legendGrip.setCursor(Qt.SizeFDiagCursor)
        legendGrip.setToolTip("Arraste para redimensionar a caixa (duplo clique: tamanho automatico)")
        legendGrip.installEventFilter(self)
        self.layersLegendGrip = legendGrip
        self._layersLegendResizing = False
        self._layersLegendUserSize = None
        legendBottom = QHBoxLayout()
        legendBottom.setContentsMargins(0, 0, 0, 0)
        legendBottom.addWidget(unloadAllBtn, 1)
        legendBottom.addWidget(legendGrip, 0, Qt.AlignBottom | Qt.AlignRight)
        legendLayout.addLayout(legendBottom)
        self.layersLegendList.itemChanged.connect(self._onCanvasLegendVisibilityChanged)
        self.layersLegendList.model().rowsMoved.connect(self._onCanvasLegendOrderChanged)

        # Right-click on a layer in the ACTIVE LAYERS overlay. Reuse the
        # same Layer Preferences menus used by View > Layer Order and the
        # same safe removal routine as the X button.
        # keep each row's x button on the right edge when the box is
        # resized (grip) -- see eventFilter
        self.layersLegendList.viewport().installEventFilter(self)
        self.layersLegendList.setContextMenuPolicy(Qt.CustomContextMenu)
        self.layersLegendList.customContextMenuRequested.connect(
            self._canvasLayersLegendContextMenu)
        self._updatingLayersLegend = False
        self._layersLegendUserPositioned = False
        self.layersLegendLabel.hide()
        self._positionLayersLegend()
        # showVisibleMapLayers() can run during application startup before
        # initUI() creates this overlay. Refresh it once now so layers that
        # were already loaded at startup immediately appear in the canvas
        # control instead of leaving the old legend blank.
        self._updateLayersLegend(self.map_canvas.layers())
#
#
        # GISIS logo overlay -- bottom-left corner of the map canvas,
        # repositioned on resize (see resizeEvent/_positionLogo below).
        # Mouse-transparent so it never blocks map interaction.
        self.logoLabel = None
        self._refreshLogoOverlay()
#
        # Fold map legend -- overlay widget inside the map canvas itself
        # (top-right corner), not a separate dock, so it stays with the
        # map wherever the window is arranged; repositioned on resize
        # (see resizeEvent/_positionFoldLegend below).
        # Same look as NODESQC's raster legend: a painted color bar with
        # title and tick values, plus a "Mapa de Fold" panel (bin and
        # offset range) right below; draggable, x in the top-right
        # corner to turn it off (back on: right-click on the Fold Map in
        # ACTIVE LAYERS, or the legend button/Ctrl+Shift+B).
        self.foldLegendWidget = _DraggableLegend(self.map_canvas, self)
        self._foldLegendPos = None   # (fx, fy) fraction of the canvas once dragged
        _addCloseButton(self.foldLegendWidget, lambda: self.setFoldLegendVisible(False),
                        "Esconder a legenda do Fold Map (religar: botao direito no Fold Map em ACTIVE LAYERS)")
        self.foldLegendWidget.hide()
        self.foldLegendWidget.raise_()

        # Survey info legend -- overlay widget inside the map canvas
        # itself (bottom-right corner), showing a quick summary of the
        # loaded/generated Nodes and Sail Lines (see
        # _updateSurveyInfoLegend, called from showVisibleMapLayers
        # right alongside the active-layers legend above -- so it
        # refreshes whenever nodes/shots/sail are loaded, generated, or
        # hidden). Hidden until there's a nodes or sail layer to
        # summarize.
        self.surveyInfoLabel = QLabel(self.map_canvas)
        self.surveyInfoLabel.setAttribute(Qt.WA_TransparentForMouseEvents, True)
        self.surveyInfoLabel.setStyleSheet(
            "QLabel { background-color: rgba(0, 0, 0, 140); color: white; "
            "padding: 4px 8px; border-radius: 4px; }")
        self.surveyInfoLabel.hide()
        self.surveyInfoLabel.raise_()

        # Azimuth map legend dock (hidden by default)
        self.azimuthLegendDock = QDockWidget("Azimuth Map - Legenda", self)
        self.azimuthLegendWidget = QWidget()
        self.azimuthLegendLayout = QVBoxLayout()
        self.azimuthLegendWidget.setLayout(self.azimuthLegendLayout)
        self.azimuthLegendDock.setWidget(self.azimuthLegendWidget)
        self.addDockWidget(Qt.RightDockWidgetArea, self.azimuthLegendDock)
        self.azimuthLegendDock.hide()

        # Docking/undocking the azimuth legend resizes map_canvas without
        # resizing the main window itself, so our resizeEvent() override
        # (which repositions the GISIS logo overlay) never fires and the
        # logo is left wherever it was. visibilityChanged catches every
        # way the dock's visibility can change -- the toggle action/
        # toolbar button, AND the dock's own close button ("x") -- and
        # the actual layout change only takes effect after that happens,
        # so defer the reposition to the next event loop tick. (The fold
        # legend no longer needs this: it's an overlay inside map_canvas
        # now, not a separate dock, so showing/hiding it never resizes
        # the canvas.)
        self.azimuthLegendDock.visibilityChanged.connect(
            lambda _visible: QTimer.singleShot(0, self._positionLogo))

        # coordinates bar
        self.lblXY = QLabel()
        self.lblXY.setFrameStyle(QFrame.Box )
        self.lblXY.setMinimumWidth( 170 )
        self.lblXY.setAlignment( Qt.AlignCenter )
        self.statusbar.setSizeGripEnabled( False )
        self.statusbar.addPermanentWidget( self.lblXY, 0)
        self.map_canvas.xyCoordinates.connect(self.showXY)

        # Project CRS -- right next to the X/Y coordinates, so it's
        # always clear which coordinate system those numbers are in.
        # Updated by _updateCrsLabel (called here, and again whenever
        # self.projectCRS changes -- see setProjectCRS/openProjectFile/
        # _applyParams).
        self.lblCRS = QLabel()
        self.lblCRS.setFrameStyle(QFrame.StyledPanel)
        self.lblCRS.setMinimumWidth(110)
        self.lblCRS.setAlignment(Qt.AlignCenter)
        self.lblCRS.setToolTip("Project CRS (File > Set Project CRS...)")
        self.statusbar.addPermanentWidget(self.lblCRS, 0)
        self._updateCrsLabel()

        # Water depth  bar
        self.lblDep = QLabel()
        self.lblDep.setFrameStyle( QFrame.StyledPanel )
        self.lblDep.setMinimumWidth( 100 )
        self.statusbar.addPermanentWidget( self.lblDep, 0)
        self.map_canvas.xyCoordinates.connect(self.showDEP)

        # Scale bar 
        self.lblScale = QLabel()
        self.lblScale.setFrameStyle( QFrame.StyledPanel )
        self.lblScale.setMinimumWidth( 140 )
        self.statusbar.addPermanentWidget( self.lblScale, 0 )
        self.map_canvas.scaleChanged.connect(self.showScale)

#  Menu bar
        menubar = self.menuBar()

        #  File
        fileMenu = menubar.addMenu('&File')

        # Working directory -- single folder used for BOTH input (default
        # location for the "Open file" dialogs (Layers menu), and used
        # to auto-load pol2/polshot when the program starts) and output
        # (generated files: design grids, sail.txt, CMP cache, survey
        # report, plus the RASTER/SNAPS/GPKG_in/GPKG_out subfolders). Used to be two
        # separate menu items/folders (Data directory (input) / Output
        # directory) -- merged into one at the user's request, since
        # this app always uses the same folder for both anyway.
        # self.input_dir/self.output_dir are still two separate
        # attributes internally (used all over the rest of the app),
        # but from here on are always set together, kept equal -- see
        # setWorkDir.
        workDirAct = QAction('Working directory...', self)
        workDirAct.setStatusTip('Folder used for both input (Open file dialogs, pol2/polshot '
            'auto-load at startup) and output (generated files: grids, sail, CMP, report, '
            'RASTER/SNAPS/GPKG_in/GPKG_out)')
        workDirAct.triggered.connect(self.setWorkDir)
        fileMenu.addAction(workDirAct)

        setCrsAct = QAction('Set Project CRS...', self)
        setCrsAct.setStatusTip('Choose the coordinate reference system this project\'s layers are in')
        setCrsAct.triggered.connect(self.setProjectCRS)
        fileMenu.addAction(setCrsAct)

        fileMenu.addSeparator()

        newProjectAct = QAction('New Project', self)
        newProjectAct.setStatusTip('Unload every layer on the map and detach from the currently '
            'open project file, to start a blank project (asks for confirmation first)')
        newProjectAct.triggered.connect(self.newProject)
        fileMenu.addAction(newProjectAct)

        # NOTE: Ctrl+S is already used by Layers > Shapefiles > Sail
        # (readAct2, below) -- Ctrl+Shift+S is used here instead to
        # avoid an ambiguous-shortcut clash between the two.
        saveProjectAct = QAction('Save Project', self)
        saveProjectAct.setShortcut('Ctrl+Shift+S')
        saveProjectAct.setStatusTip('Save the current settings (CRS, folders, Design defaults, '
            'Survey Report parameters, Layer Preferences) to the open project file -- asks for '
            'a file first if no project is open yet')
        saveProjectAct.triggered.connect(self.saveProject)
        fileMenu.addAction(saveProjectAct)

        saveProjectAsAct = QAction('Save Project As...', self)
        saveProjectAsAct.setStatusTip('Save the current settings to a new (or different) project '
            '.json file, without touching the one currently open, if any')
        saveProjectAsAct.triggered.connect(self.saveProjectAs)
        fileMenu.addAction(saveProjectAsAct)

        openProjectAct = QAction('Open Project...', self)
        openProjectAct.setStatusTip('Load settings from a project .json file previously saved with '
            'Save Project As')
        openProjectAct.triggered.connect(self.openProjectFile)
        fileMenu.addAction(openProjectAct)

        showProjectInfoAct = QAction('Show Project Info...', self)
        showProjectInfoAct.setStatusTip('List every current value: which project file (if any) is '
            'open, CRS, folders, Nodes/Shots Grid (Design) defaults, Survey Report parameters, '
            'Layer Preferences and View -- to check everything came through correctly after '
            'Open Project')
        showProjectInfoAct.triggered.connect(self.showProjectInfo)
        fileMenu.addAction(showProjectInfoAct)

        fileMenu.addSeparator()

        exitAct = QAction(QIcon(":/icons/quit.png"), '&Exit', self)
        exitAct.setShortcut('Ctrl+Q')
        exitAct.setStatusTip('Exit application')
        exitAct.triggered.connect(qApp.quit)
        fileMenu.addAction(exitAct)

        #  Layers

        # Shapefiles
        layerMenu = menubar.addMenu('Load layers')
        typeMenu = QMenu('GeoPackage (input - GPKG_in)', self)
        typeMenu1 = QMenu('ascii files', self)
        typeMenu2 = QMenu('raster files', self)

        readAct = QAction(QIcon(":/icons/nodes.png"), 'Nodes', self)
        readAct.setShortcut('Ctrl+t')
        readAct.setStatusTip('Read Nodes file')
        readAct1 = QAction(QIcon(":/icons/shot.png"),'Shots', self)
        readAct1.setShortcut('Ctrl+n')
        readAct1.setStatusTip('Read Shots file')
        readAct2 = QAction(QIcon(":/icons/sail.png"),'Sail', self)
        readAct2.setShortcut('Ctrl+s')
        readAct2.setStatusTip('Read Sail file')
        readAct3 = QAction(QIcon(":/icons/polygon.png"),'Node Polygon', self)
        readAct3.setShortcut('Ctrl+p')
        readAct3.setStatusTip('Read pol2 file')
        readAct4 = QAction(QIcon(":/icons/polygon.png"),'Shot Polygon', self)
        # no shortcut: Ctrl+Q is Exit (File menu)
        readAct4.setStatusTip('Read polshot file')
        readAct11 = QAction(QIcon(":/icons/sail.png"),'Grid', self)
        readAct11.setShortcut('Ctrl+a')
        readAct11.setStatusTip('Read Grid file')
        readAct16 = QAction(QIcon(":/icons/polygon.png"), 'Bloco', self)
        readAct16.setStatusTip('Read Bloco layer from GeoPackage')

        # No keyboard shortcut on these three -- every Ctrl+letter is
        # already spoken for elsewhere in this menu/File/View, and
        # picking one that collides silently disables both actions (see
        # the Ctrl+Q/Ctrl+K duplicates already in this file).
        readAct13 = QAction(QIcon(":/icons/polygon.png"), 'Ring Fence', self)
        readAct13.setStatusTip('Read Ring Fence polygon file (GeoPackage)')
        readAct14 = QAction(QIcon(":/icons/nodes.png"), 'Obstrucoes Superficie', self)
        readAct14.setStatusTip('Read surface obstructions file (GeoPackage, points)')
        readAct15 = QAction(QIcon(":/icons/nodes.png"), 'Obstrucoes Subsuperficie', self)
        readAct15.setStatusTip('Read subsurface obstructions file (GeoPackage, points or lines)')

        typeMenu.addAction(readAct)
        typeMenu.addAction(readAct1)
        typeMenu.addAction(readAct2)
        typeMenu.addAction(readAct3)
        typeMenu.addAction(readAct4)
        typeMenu.addAction(readAct11)
        typeMenu.addAction(readAct16)
        typeMenu.addSeparator()
        typeMenu.addAction(readAct13)
        typeMenu.addAction(readAct14)
        typeMenu.addAction(readAct15)

        layerMenu.addMenu(typeMenu)

        # Layers the app itself generated in Design (nodes/shots/sail),
        # saved to <working dir>/GPKG_out -- kept as a separate submenu
        # from the GeoPackage INPUT one above (GPKG_in), so it's always
        # clear which is which. Same actions as Design > Load Design
        # Layer (GPKG_out).
        outMenu = QMenu('Design output (GPKG_out)', self)
        outAllAct = QAction('All (Nodes + Shots + Sail)', self)
        outAllAct.setStatusTip('Load Nodes, Shots and Sail Lines generated in Design, from GPKG_out')
        outAllAct.triggered.connect(self.loadAllDesignLayersFromGpkg)
        outMenu.addAction(outAllAct)
        outMenu.addSeparator()
        for _key, _label, _icon in (('nodes', 'Nodes', ':/icons/nodes.png'),
                                    ('shots', 'Shots', ':/icons/shot.png'),
                                    ('sail', 'Sail Lines', ':/icons/sail.png')):
            _act = QAction(QIcon(_icon), _label + '...', self)
            _act.setStatusTip('Load a Design-generated %s GeoPackage from GPKG_out' % _label)
            _act.triggered.connect(
                lambda checked=False, k=_key, l=_label: self.loadDesignLayerFromGpkg(k, l))
            outMenu.addAction(_act)
        outMenu.addSeparator()
        manageGpkgOutAct = QAction('Manage GPKG_out...', self)
        manageGpkgOutAct.setStatusTip('Apagar arquivos gerados em GPKG_out (GeoPackages, cache CMP...)')
        manageGpkgOutAct.triggered.connect(self.manageGpkgOut)
        outMenu.addAction(manageGpkgOutAct)
        layerMenu.addMenu(outMenu)

        readAct.triggered.connect(self.ogrNodesInput)
        readAct1.triggered.connect(self.ogrShotsInput)
        readAct2.triggered.connect(self.ogrSailInput)
        readAct3.triggered.connect(self.ogrPol2Input)
        readAct4.triggered.connect(self.ogrPol3Input)
        readAct11.triggered.connect(self.ogrGridInput)
        readAct16.triggered.connect(self.ogrBlocoInput)
        readAct13.triggered.connect(self.ogrRingFenceInput)
        readAct14.triggered.connect(self.ogrObsSurfInput)
        readAct15.triggered.connect(self.ogrObsSubsurfInput)


        # txt files
        readAct5 = QAction(QIcon(":/icons/nodes.png"), 'Nodes', self)
        readAct5.setShortcut('Ctrl+i')
        readAct5.setStatusTip('Read Nodes file')
        readAct6 = QAction(QIcon(":/icons/shot.png"),'Shots', self)
        readAct6.setShortcut('Ctrl+j')
        readAct6.setStatusTip('Read Shots file')
        readAct7 = QAction(QIcon(":/icons/sail.png"),'Sail', self)
        readAct7.setShortcut('Ctrl+k')
        readAct7.setStatusTip('Read Sail file')
        readAct8 = QAction(QIcon(":/icons/polygon.png"),'Node Polygon', self)
        readAct8.setShortcut('Ctrl+l')
        readAct8.setStatusTip('Read pol2 file')
        readAct9 = QAction(QIcon(":/icons/polygon.png"),'Shot Polygon', self)
        readAct9.setShortcut('Ctrl+m')
        readAct9.setStatusTip('Read polshot file')

        readAct12 = QAction(QIcon(":/icons/sail.png"),'Grid', self)
        # no shortcut: Ctrl+K is already Layers > ascii files > Sail
        readAct12.setStatusTip('Read Grid file')


        typeMenu1.addAction(readAct5)
        typeMenu1.addAction(readAct6)
        typeMenu1.addAction(readAct7)
        typeMenu1.addAction(readAct8)
        typeMenu1.addAction(readAct9)
        typeMenu1.addAction(readAct12)

        layerMenu.addMenu(typeMenu1)
        readAct5.triggered.connect(self.txtNodesInput)
        readAct6.triggered.connect(self.txtShotsInput)
        readAct7.triggered.connect(self.txtSailInput)
        readAct8.triggered.connect(self.txtPol2Input)
        readAct9.triggered.connect(self.txtPol3Input)
        readAct12.triggered.connect(self.txtGridInput)

        readAct10 = QAction(QIcon(":/icons/polygon.png"),'Bathymetry raster', self)
        readAct10.setShortcut('Ctrl+e')
        readAct10.setStatusTip('Read bathymetry raster file')

        typeMenu2.addAction(readAct10)

        typeMenu2.addSeparator()

        loadFoldRasterAct = QAction(QIcon(":/icons/polygon.png"), 'Load Fold Raster...', self)
        loadFoldRasterAct.setStatusTip('Load a previously calculated Fold Map (.gpkg) back onto '
            'the map, from the project\'s RASTER subfolder (output_dir/RASTER)')
        typeMenu2.addAction(loadFoldRasterAct)
        loadFoldRasterAct.triggered.connect(self.loadFoldRaster)

        manageRastersAct = QAction('Manage Rasters...', self)
        manageRastersAct.setStatusTip('Delete calculated Fold Map files saved to the project\'s '
            'RASTER subfolder (output_dir/RASTER), so it doesn\'t keep filling up with old ones')
        typeMenu2.addAction(manageRastersAct)
        manageRastersAct.triggered.connect(self.manageRasters)

        layerMenu.addMenu(typeMenu2)
        readAct10.triggered.connect(self.rasterBathymetry)

        # SPS / UKOOA: choose explicitly what the file contains.
        # Nodes (R) and Shots (S) are separate load paths.
        ukooaMenu = QMenu('UKOOA', self)

        ukooaNodesAct = QAction(QIcon(":/icons/nodes.png"), 'Nodes', self)
        ukooaNodesAct.setStatusTip('Load UKOOA/SPS receiver records (R/G) as Nodes')
        ukooaNodesAct.triggered.connect(lambda: self.loadUKOOA(record_type='NODE'))
        ukooaMenu.addAction(ukooaNodesAct)

        ukooaShotsAct = QAction(QIcon(":/icons/shot.png"), 'Shots', self)
        ukooaShotsAct.setStatusTip('Load UKOOA/SPS source records (S) as Shots')
        ukooaShotsAct.triggered.connect(lambda: self.loadUKOOA(record_type='S'))
        ukooaMenu.addAction(ukooaShotsAct)

        layerMenu.addMenu(ukooaMenu)


        # Edit -- select/delete/move points in the nodes/shots/sail
        # layers. The actual interactive Select (Rect)/Select (Point)/
        # Move Selected tools live on the toolbar (same convention as
        # Connect/Select Area below); this menu just holds "Active
        # Layer" (which layer they act on) and the one-shot actions
        # that don't need a canvas tool of their own.
        editMenu = menubar.addMenu('&Edit')

        # Rebuilt on every aboutToShow (see _rebuildEditActiveLayerMenu)
        # from whatever point layers are actually loaded at that moment
        # -- not just a fixed nodes/shots/sail list -- so this is the
        # ONE place the Edit/Select active layer is chosen; it's sticky
        # (picked here, stays until changed here again) rather than
        # being asked on every use of Select.
        self.editActiveLayerMenu = QMenu('Active Layer', self)
        self.editActiveLayerGroup = QActionGroup(self)
        self.editActiveLayerActs = {}
        self.editActiveLayerMenu.aboutToShow.connect(self._rebuildEditActiveLayerMenu)
        editMenu.addMenu(self.editActiveLayerMenu)

        editMenu.addSeparator()

        self.actEditClearSelection = QAction('Clear Selection', self)
        self.actEditClearSelection.setStatusTip('Deselect all points in the active Edit layer')
        self.actEditClearSelection.triggered.connect(self.clearEditSelection)
        editMenu.addAction(self.actEditClearSelection)

        self.actEditDelete = QAction('Delete Selected', self)
        self.actEditDelete.setStatusTip('Delete the selected points from the active Edit layer '
            '(rewrites its file on disk)')
        self.actEditDelete.triggered.connect(self.deleteEditSelection)
        editMenu.addAction(self.actEditDelete)

        self.actEditList = QAction('List Selected...', self)
        self.actEditList.setStatusTip('List the selected points (Line, Station, X, Y) in a window')
        self.actEditList.triggered.connect(self.listEditSelection)
        editMenu.addAction(self.actEditList)

        # Select -- the same "Select" interactive tool action as the
        # toolbar shortcut, also reachable from a menu. Created here as
        # an EMPTY menu (in this position in the menu bar, right after
        # Edit); populated further down, once that QAction object
        # actually exists (built alongside the toolbar, later in
        # initUI) -- adding the very same QAction instance to both the
        # toolbar and this menu, not a copy, so checked/enabled state
        # always stays in sync automatically.
        self.selectMenu = menubar.addMenu('&Select')


        # View
        viewMenu = menubar.addMenu('View')

        # Window controls
        self.actMaximizeWindow = QAction('Maximize Window', self)
        self.actMaximizeWindow.setShortcut('Ctrl+Alt+M')
        self.actMaximizeWindow.setStatusTip('Maximize the main application window')
        self.actMaximizeWindow.triggered.connect(self.showMaximized)
        viewMenu.addAction(self.actMaximizeWindow)

        self.actIconizeWindow = QAction('Iconize Window', self)
        self.actIconizeWindow.setShortcut('Ctrl+Alt+I')
        self.actIconizeWindow.setStatusTip('Minimize the main application window to the taskbar')
        self.actIconizeWindow.triggered.connect(self.showMinimized)
        viewMenu.addAction(self.actIconizeWindow)

        self.actRestoreWindow = QAction('Restore Window', self)
        self.actRestoreWindow.setStatusTip('Restore the main application window to its previous size')
        self.actRestoreWindow.triggered.connect(self.showNormal)
        viewMenu.addAction(self.actRestoreWindow)
        viewMenu.addSeparator()

        self.viewStatAct = QAction('View statusbar', self, checkable=True)
#        exitAct.setShortcut('Ctrl+l')
        self.viewStatAct.setStatusTip('View statusbar')
        self.viewStatAct.setChecked(self.viewStatusbar)
        self.viewStatAct.triggered.connect(self.toggleMenu)
        viewMenu.addAction(self.viewStatAct)
        # apply the loaded/default state to the statusbar directly (not
        # via toggleMenu(), which also calls _saveParams() -- and the
        # other View checkboxes it reads don't exist yet at this point
        # in menu construction)
        if self.viewStatusbar:
            self.statusbar.show()
        else:
            self.statusbar.hide()

        self.actShowNodesLayer = QAction('View nodes layer', self, checkable=True)
        self.actShowNodesLayer.setStatusTip('View nodes layer')
        self.actShowNodesLayer.setChecked(self.viewNodesLayer)
        self.actShowNodesLayer.triggered.connect(self.showLayer)

        self.actShowShotsLayer = QAction('View shots layer', self, checkable=True)
        self.actShowShotsLayer.setStatusTip('View shots layer')
        self.actShowShotsLayer.setChecked(self.viewShotsLayer)
        self.actShowShotsLayer.triggered.connect(self.showLayer)

        self.actShowSailLayer = QAction('View sail layer', self, checkable=True)
        self.actShowSailLayer.setStatusTip('View sail layer')
        self.actShowSailLayer.setChecked(self.viewSailLayer)
        self.actShowSailLayer.triggered.connect(self.showLayer)

        self.actShowGridLayer = QAction('View grid layer', self, checkable=True)
        self.actShowGridLayer.setStatusTip('View grid layer')
        self.actShowGridLayer.setChecked(self.viewGridLayer)
        self.actShowGridLayer.triggered.connect(self.showLayer)

        self.actShowBlocoLayer = QAction('View Bloco layer', self, checkable=True)
        self.actShowBlocoLayer.setStatusTip('View Bloco layer')
        self.actShowBlocoLayer.setChecked(self.viewBlocoLayer)
        self.actShowBlocoLayer.triggered.connect(self.showLayer)


        self.actShowPolNodeLayer = QAction('View Polnode layer', self, checkable=True)
        self.actShowPolNodeLayer.setStatusTip('View Polnode layer')
        self.actShowPolNodeLayer.setChecked(self.viewPolNodeLayer)
        self.actShowPolNodeLayer.triggered.connect(self.showLayer)

        self.actShowPolShotLayer = QAction('View Polshot layer', self, checkable=True)
        self.actShowPolShotLayer.setStatusTip('View Polshot layer')
        self.actShowPolShotLayer.setChecked(self.viewPolShotLayer)
        self.actShowPolShotLayer.triggered.connect(self.showLayer)

        self.actShowHaloLayer = QAction('View Halo layer', self, checkable=True)
        self.actShowHaloLayer.setStatusTip('View Halo (expanded nodes polygon) layer')
        self.actShowHaloLayer.setChecked(self.viewHaloLayer)
        self.actShowHaloLayer.triggered.connect(self.showLayer)

        self.actShowRingFenceLayer = QAction('View Ring Fence layer', self, checkable=True)
        self.actShowRingFenceLayer.setStatusTip('View Ring Fence (polygon) layer')
        self.actShowRingFenceLayer.setChecked(self.viewRingFenceLayer)
        self.actShowRingFenceLayer.triggered.connect(self.showLayer)

        self.actShowObsSurfLayer = QAction('View Obstrucoes Superficie layer', self, checkable=True)
        self.actShowObsSurfLayer.setStatusTip('View surface obstructions (points) layer')
        self.actShowObsSurfLayer.setChecked(self.viewObsSurfLayer)
        self.actShowObsSurfLayer.triggered.connect(self.showLayer)

        self.actShowObsSubsurfLayer = QAction('View Obstrucoes Subsuperficie layer', self, checkable=True)
        self.actShowObsSubsurfLayer.setStatusTip('View subsurface obstructions (points or lines) layer')
        self.actShowObsSubsurfLayer.setChecked(self.viewObsSubsurfLayer)
        self.actShowObsSubsurfLayer.triggered.connect(self.showLayer)

        self.actShowRasterBathyLayer = QAction('View raster bathymetry layer', self, checkable=True)
        self.actShowRasterBathyLayer.setStatusTip('View raster bathymetry layer')
        self.actShowRasterBathyLayer.setChecked(self.viewRasterBathyLayer)
        self.actShowRasterBathyLayer.triggered.connect(self.showLayer)

        self.actShowFoldLayer = QAction('View fold map layer', self, checkable=True)
        self.actShowFoldLayer.setStatusTip('View fold map layer')
        self.actShowFoldLayer.setChecked(self.viewFoldLayer)
        self.actShowFoldLayer.triggered.connect(self.showLayer)

        self.actShowAzimuthLayer = QAction('View azimuth map layer', self, checkable=True)
        self.actShowAzimuthLayer.setStatusTip('View azimuth map layer')
        self.actShowAzimuthLayer.setChecked(self.viewAzimuthLayer)
        self.actShowAzimuthLayer.triggered.connect(self.showLayer)

        viewMenu.addSeparator()
        self.actLayerOrder = QAction('Layer Order...', self)
        self.actLayerOrder.setShortcut('Ctrl+Shift+L')
        self.actLayerOrder.setStatusTip('Reorder loaded layers (drag), hide them from the map, '
            'or delete (unload) them -- Ctrl+Shift+L')
        self.actLayerOrder.triggered.connect(self.showLayerOrderDialog)
        viewMenu.addAction(self.actLayerOrder)

        self.actUnloadAllLayers = QAction('Unload All Layers', self)
        self.actUnloadAllLayers.setStatusTip('Remove every loaded layer from the map '
            '(files on disk are not deleted)')
        self.actUnloadAllLayers.triggered.connect(self.unloadAllLayers)
        viewMenu.addAction(self.actUnloadAllLayers)

        # Snapshots -- camera.png/rolo.png come from the compiled
        # :/icons/ resource (icons.qrc -> icons.py). Same QAction objects are added to the
        # toolbar further down (right-aligned shortcuts section), same
        # convention as actLayerOrder/actionCalcSurveyReport above.
        viewMenu.addSeparator()
        self.actionTakeSnapshot = QAction(QIcon(':/icons/camera.png'),
            'Take Snapshot', self)
        self.actionTakeSnapshot.setStatusTip('Save the current map view as a PNG into the '
            'project\'s SNAPS subfolder (output_dir/SNAPS)')
        self.actionTakeSnapshot.triggered.connect(self.takeSnapshot)
        viewMenu.addAction(self.actionTakeSnapshot)

        self.actionManageSnapshots = QAction(QIcon(':/icons/rolo.png'),
            'Manage Snapshots...', self)
        self.actionManageSnapshots.setStatusTip('Browse, delete, and compare (select two, '
            'press space bar) snapshots saved to SNAPS')
        self.actionManageSnapshots.triggered.connect(self.manageSnapshots)
        viewMenu.addAction(self.actionManageSnapshots)

        # Layer Preferences
        layerPreferencesMenu = menubar.addMenu('&Layer Preferences')
        nodesTypeMenu = QMenu('Nodes Layer', self)
        shotsTypeMenu = QMenu('Shots Layer', self)
        sailTypeMenu = QMenu('Sail Layer', self)
        polNodesTypeMenu = QMenu('Nodes Polygon Layer', self)

        # Nodes: color + size
        actPreferencesNodesColor = QAction('Color', self)
        actPreferencesNodesColor.setStatusTip('Nodes color')
        nodesTypeMenu.addAction(actPreferencesNodesColor)
        actPreferencesNodesColor.triggered.connect(self.setNodesColor)

        actPreferencesNodesSize = QAction('Size', self)
        actPreferencesNodesSize.setStatusTip('Nodes size')
        nodesTypeMenu.addAction(actPreferencesNodesSize)
        actPreferencesNodesSize.triggered.connect(self.setNodesSize)

        actPreferencesNodesTransparency = QAction('Transparency', self)
        actPreferencesNodesTransparency.setStatusTip('Nodes transparency')
        nodesTypeMenu.addAction(actPreferencesNodesTransparency)
        actPreferencesNodesTransparency.triggered.connect(self.setNodesTransparency)

        layerPreferencesMenu.addMenu(nodesTypeMenu)

        # Shots: color + size
        actPreferencesShotsColor = QAction('Color', self)
        actPreferencesShotsColor.setStatusTip('Shots color')
        shotsTypeMenu.addAction(actPreferencesShotsColor)
        actPreferencesShotsColor.triggered.connect(self.setShotsColor)

        actPreferencesShotsSize = QAction('Size', self)
        actPreferencesShotsSize.setStatusTip('Shots size')
        shotsTypeMenu.addAction(actPreferencesShotsSize)
        actPreferencesShotsSize.triggered.connect(self.setShotsSize)

        actPreferencesShotsTransparency = QAction('Transparency', self)
        actPreferencesShotsTransparency.setStatusTip('Shots transparency')
        shotsTypeMenu.addAction(actPreferencesShotsTransparency)
        actPreferencesShotsTransparency.triggered.connect(self.setShotsTransparency)

        layerPreferencesMenu.addMenu(shotsTypeMenu)

        # Sail line: color + size
        actPreferencesSailColor = QAction('Color', self)
        actPreferencesSailColor.setStatusTip('Sail line color')
        sailTypeMenu.addAction(actPreferencesSailColor)
        actPreferencesSailColor.triggered.connect(self.setSailColor)

        actPreferencesSailSize = QAction('Size', self)
        actPreferencesSailSize.setStatusTip('Sail line size')
        sailTypeMenu.addAction(actPreferencesSailSize)
        actPreferencesSailSize.triggered.connect(self.setSailSize)

        actPreferencesSailTransparency = QAction('Transparency', self)
        actPreferencesSailTransparency.setStatusTip('Sail line transparency')
        sailTypeMenu.addAction(actPreferencesSailTransparency)
        actPreferencesSailTransparency.triggered.connect(self.setSailTransparency)

        layerPreferencesMenu.addMenu(sailTypeMenu)

        # Nodes polygon (pol2): color + line width
        actPreferencesPolNodeColor = QAction('Color', self)
        actPreferencesPolNodeColor.setStatusTip('Nodes polygon outline color')
        polNodesTypeMenu.addAction(actPreferencesPolNodeColor)
        actPreferencesPolNodeColor.triggered.connect(self.setPolNodeColor)

        actPreferencesPolNodeWidth = QAction('Line width', self)
        actPreferencesPolNodeWidth.setStatusTip('Nodes polygon outline width')
        polNodesTypeMenu.addAction(actPreferencesPolNodeWidth)
        actPreferencesPolNodeWidth.triggered.connect(self.setPolNodeWidth)

        actPreferencesPolNodeTransparency = QAction('Transparency', self)
        actPreferencesPolNodeTransparency.setStatusTip('Nodes polygon transparency')
        polNodesTypeMenu.addAction(actPreferencesPolNodeTransparency)
        actPreferencesPolNodeTransparency.triggered.connect(self.setPolNodeTransparency)

        layerPreferencesMenu.addMenu(polNodesTypeMenu)

        # Shots polygon (polshot): color + line width
        polShotsTypeMenu = QMenu('Shots Polygon Layer', self)

        actPreferencesPolShotColor = QAction('Color', self)
        actPreferencesPolShotColor.setStatusTip('Shots polygon outline color')
        polShotsTypeMenu.addAction(actPreferencesPolShotColor)
        actPreferencesPolShotColor.triggered.connect(self.setPolShotColor)

        actPreferencesPolShotWidth = QAction('Line width', self)
        actPreferencesPolShotWidth.setStatusTip('Shots polygon outline width')
        polShotsTypeMenu.addAction(actPreferencesPolShotWidth)
        actPreferencesPolShotWidth.triggered.connect(self.setPolShotWidth)

        actPreferencesPolShotTransparency = QAction('Transparency', self)
        actPreferencesPolShotTransparency.setStatusTip('Shots polygon transparency')
        polShotsTypeMenu.addAction(actPreferencesPolShotTransparency)
        actPreferencesPolShotTransparency.triggered.connect(self.setPolShotTransparency)

        layerPreferencesMenu.addMenu(polShotsTypeMenu)

        # Halo polygon (expanded nodes polygon): color + line width
        haloTypeMenu = QMenu('Halo Polygon Layer', self)

        actPreferencesHaloColor = QAction('Color', self)
        actPreferencesHaloColor.setStatusTip('Halo polygon outline color')
        haloTypeMenu.addAction(actPreferencesHaloColor)
        actPreferencesHaloColor.triggered.connect(self.setHaloColor)

        actPreferencesHaloWidth = QAction('Line width', self)
        actPreferencesHaloWidth.setStatusTip('Halo polygon outline width')
        haloTypeMenu.addAction(actPreferencesHaloWidth)
        actPreferencesHaloWidth.triggered.connect(self.setHaloWidth)

        actPreferencesHaloTransparency = QAction('Transparency', self)
        actPreferencesHaloTransparency.setStatusTip('Halo transparency')
        haloTypeMenu.addAction(actPreferencesHaloTransparency)
        actPreferencesHaloTransparency.triggered.connect(self.setHaloTransparency)

        layerPreferencesMenu.addMenu(haloTypeMenu)

        # Ring Fence polygon: color + line width + transparency
        ringFenceTypeMenu = QMenu('Ring Fence Layer', self)

        actPreferencesRingFenceColor = QAction('Color', self)
        actPreferencesRingFenceColor.setStatusTip('Ring fence outline/fill color')
        ringFenceTypeMenu.addAction(actPreferencesRingFenceColor)
        actPreferencesRingFenceColor.triggered.connect(self.setRingFenceColor)

        actPreferencesRingFenceWidth = QAction('Line width', self)
        actPreferencesRingFenceWidth.setStatusTip('Ring fence outline width')
        ringFenceTypeMenu.addAction(actPreferencesRingFenceWidth)
        actPreferencesRingFenceWidth.triggered.connect(self.setRingFenceWidth)

        actPreferencesRingFenceTransparency = QAction('Transparency', self)
        actPreferencesRingFenceTransparency.setStatusTip('Ring fence transparency')
        ringFenceTypeMenu.addAction(actPreferencesRingFenceTransparency)
        actPreferencesRingFenceTransparency.triggered.connect(self.setRingFenceTransparency)

        layerPreferencesMenu.addMenu(ringFenceTypeMenu)

        # Obstrucoes Superficie (points): color + size + transparency
        obsSurfTypeMenu = QMenu('Obstrucoes Superficie Layer', self)

        actPreferencesObsSurfColor = QAction('Color', self)
        actPreferencesObsSurfColor.setStatusTip('Obstrucoes superficie color')
        obsSurfTypeMenu.addAction(actPreferencesObsSurfColor)
        actPreferencesObsSurfColor.triggered.connect(self.setObsSurfColor)

        actPreferencesObsSurfSize = QAction('Size', self)
        actPreferencesObsSurfSize.setStatusTip('Obstrucoes superficie size')
        obsSurfTypeMenu.addAction(actPreferencesObsSurfSize)
        actPreferencesObsSurfSize.triggered.connect(self.setObsSurfSize)

        actPreferencesObsSurfTransparency = QAction('Transparency', self)
        actPreferencesObsSurfTransparency.setStatusTip('Obstrucoes superficie transparency')
        obsSurfTypeMenu.addAction(actPreferencesObsSurfTransparency)
        actPreferencesObsSurfTransparency.triggered.connect(self.setObsSurfTransparency)

        layerPreferencesMenu.addMenu(obsSurfTypeMenu)

        # Obstrucoes Subsuperficie (points or lines): color + size + line width + transparency
        obsSubsurfTypeMenu = QMenu('Obstrucoes Subsuperficie Layer', self)

        actPreferencesObsSubsurfColor = QAction('Color', self)
        actPreferencesObsSubsurfColor.setStatusTip('Obstrucoes subsuperficie color')
        obsSubsurfTypeMenu.addAction(actPreferencesObsSubsurfColor)
        actPreferencesObsSubsurfColor.triggered.connect(self.setObsSubsurfColor)

        actPreferencesObsSubsurfSize = QAction('Size (points)', self)
        actPreferencesObsSubsurfSize.setStatusTip('Obstrucoes subsuperficie point size')
        obsSubsurfTypeMenu.addAction(actPreferencesObsSubsurfSize)
        actPreferencesObsSubsurfSize.triggered.connect(self.setObsSubsurfSize)

        actPreferencesObsSubsurfWidth = QAction('Line width (lines)', self)
        actPreferencesObsSubsurfWidth.setStatusTip('Obstrucoes subsuperficie line width')
        obsSubsurfTypeMenu.addAction(actPreferencesObsSubsurfWidth)
        actPreferencesObsSubsurfWidth.triggered.connect(self.setObsSubsurfWidth)

        actPreferencesObsSubsurfTransparency = QAction('Transparency', self)
        actPreferencesObsSubsurfTransparency.setStatusTip('Obstrucoes subsuperficie transparency')
        obsSubsurfTypeMenu.addAction(actPreferencesObsSubsurfTransparency)
        actPreferencesObsSubsurfTransparency.triggered.connect(self.setObsSubsurfTransparency)

        layerPreferencesMenu.addMenu(obsSubsurfTypeMenu)

        # Fold map: transparency + color scale legend
        foldTypeMenu = QMenu('Fold Map Layer', self)

        actFoldTransparency = QAction('Transparency', self)
        actFoldTransparency.setStatusTip('Fold map transparency')
        foldTypeMenu.addAction(actFoldTransparency)
        actFoldTransparency.triggered.connect(self.setFoldTransparency)

        actFoldColorScale = QAction(QIcon(':/icons/colorbar.png'), 'Color scale', self)
        actFoldColorScale.setShortcut('Ctrl+B')
        actFoldColorScale.setStatusTip('Fold map color scale and range: theoretical max fold (default), '
            'data min/max, or manual min/max/interval (Ctrl+B)')
        foldTypeMenu.addAction(actFoldColorScale)
        actFoldColorScale.triggered.connect(self.setFoldColorScale)

        # also added to the toolbar (next to the Fold Map icon) further
        # down, once self.toolbar exists -- same QAction, so the menu
        # checkbox and the toolbar button always stay in sync
        self.actShowFoldLegend = QAction(QIcon(':/icons/colorbar.png'),
            'Show color legend', self, checkable=True)
        self.actShowFoldLegend.setShortcut('Ctrl+Shift+B')
        self.actShowFoldLegend.setStatusTip('Show/hide fold map color legend (Ctrl+Shift+B)')
        self.actShowFoldLegend.setChecked(self.foldLegendVisible)
        foldTypeMenu.addAction(self.actShowFoldLegend)
        self.actShowFoldLegend.triggered.connect(self.toggleFoldLegend)
        self.toggleFoldLegend(self.foldLegendVisible)  # apply the loaded/default state to the dock itself

        self.actShowFoldGrid = QAction('Show bin grid lines', self, checkable=True)
        self.actShowFoldGrid.setStatusTip('Show/hide the outline of each fold bin cell')
        self.actShowFoldGrid.setChecked(self.foldShowGrid)
        foldTypeMenu.addAction(self.actShowFoldGrid)
        self.actShowFoldGrid.triggered.connect(self.toggleFoldGrid)

        layerPreferencesMenu.addMenu(foldTypeMenu)

        # Azimuth map: transparency + color scale legend
        azimuthTypeMenu = QMenu('Azimuth Map Layer', self)

        actAzimuthTransparency = QAction('Transparency', self)
        actAzimuthTransparency.setStatusTip('Azimuth map transparency')
        azimuthTypeMenu.addAction(actAzimuthTransparency)
        actAzimuthTransparency.triggered.connect(self.setAzimuthTransparency)

        self.actShowAzimuthLegend = QAction('Show color legend', self, checkable=True)
        self.actShowAzimuthLegend.setStatusTip('Show/hide azimuth map color legend')
        self.actShowAzimuthLegend.setChecked(self.azimuthLegendVisible)
        azimuthTypeMenu.addAction(self.actShowAzimuthLegend)
        self.actShowAzimuthLegend.triggered.connect(self.toggleAzimuthLegend)
        self.toggleAzimuthLegend(self.azimuthLegendVisible)  # apply the loaded/default state to the dock itself

        layerPreferencesMenu.addMenu(azimuthTypeMenu)

        # Keep direct references so Layer Order can open the same preference
        # menu for whichever layer is selected there.
        self.layerPreferenceMenus = {
            'nodes': nodesTypeMenu,
            'shots': shotsTypeMenu,
            'sail': sailTypeMenu,
            'pol2': polNodesTypeMenu,
            'polshot': polShotsTypeMenu,
            'halo': haloTypeMenu,
            'ringfence': ringFenceTypeMenu,
            'obs_surf': obsSurfTypeMenu,
            'obs_subsurf': obsSubsurfTypeMenu,
            'fold_map': foldTypeMenu,
            'azimuth_map': azimuthTypeMenu,
        }

        # Background color lives directly under View. The old top-level
        # Preferences menu is intentionally removed.
        colorAct = QAction(QIcon(":/icons/backgroundcolor.png"), 'Background color', self)
        colorAct.setShortcut('Ctrl+w')
        colorAct.setStatusTip('Background color')
        colorAct.triggered.connect(self.colorDialog)
        viewMenu.addAction(colorAct)

        # "Data directory (input)" and "Output directory" both moved to
        # the File menu (see above).

        # Nodes/Shots Grid (Design) parameters (dx/dy/azimuth/start line-
        # station/staggered/etc, output filenames) live under the Design
        # menu itself, next to Generate Nodes/Generate Shots -- see below.

        # Computations
        computationsMenu = menubar.addMenu('&Computations')
        compAct = QAction(QIcon(':/icons/backgroundcolor.png'), 'Total Number of Nodes', self)

        foldAct = QAction(QIcon(":/icons/polygon.png"), 'Fold Map', self)
        foldAct.setStatusTip('Compute fold map from nodes and shots positions')
        computationsMenu.addAction(foldAct)
        foldAct.triggered.connect(self.computeFoldMap)

        # Azimuth Map removed from Computations -- not needed day to day
        # (computeAzimuthMap() and the "View azimuth map layer" / Layer
        # Preferences entries are left in place in case it's wanted back).

        foldRoseAct = QAction(QIcon(":/icons/polygon.png"), 'Fold Rose (Azimuth)', self)
        foldRoseAct.setStatusTip('Compute fold distribution by azimuth sector (polar diagram)')
        computationsMenu.addAction(foldRoseAct)
        foldRoseAct.triggered.connect(self.computeFoldRose)

        # (No CMP File submenu anymore: the CMP cache is built, saved,
        # reloaded and invalidated automatically, one per project -- see
        # getSourceReceiverPairs / _tryAdoptProjectCmpCache.)

        # Single shared QAction (Computations menu here, toolbar further
        # down once self.toolbar exists -- same convention as
        # actShowFoldLegend/actLayerOrder above): one QAction added to two
        # places keeps its checked/enabled state in sync automatically,
        # and keeps the keyboard shortcut from being registered twice
        # (which Qt would otherwise flag as an ambiguous shortcut).
        # report.png is loaded as a plain file (like fold.png/diagram.png
        # elsewhere in this file), not through the compiled :/icons/
        # resource -- drop it next to mapMenu.py for the icon to show up
        # (same file the toolbar button used before this action was
        # unified with the Computations menu one).
        self.actionCalcSurveyReport = QAction(QIcon(':/icons/report.png'), 'Survey Report (PDF)', self)
        self.actionCalcSurveyReport.setShortcut('Ctrl+R')
        self.actionCalcSurveyReport.setStatusTip('Generate a PDF report summarizing nodes, shots and sail lines '
            '(area, count, spacing, line count/length, and acquisition time) -- uses Survey '
            'Operation Parameters and Design Parameters, no dialogs asked (Ctrl+R)')
        computationsMenu.addAction(self.actionCalcSurveyReport)

        openReportAct = QAction(QIcon(':/icons/report.png'), 'Open Last Survey Report', self)
        openReportAct.setStatusTip('Open the Survey Report already calculated for this project, '
            'without recalculating it')
        openReportAct.triggered.connect(self.openLastSurveyReport)
        computationsMenu.addAction(openReportAct)
        self.actionCalcSurveyReport.triggered.connect(self.generateSurveyReport)

        # The Survey Report has NO parameters of its own anymore (the old
        # "Survey Report (Parameters)" submenu duplicated values that also
        # lived in the simulation/design): it reads
        #   - vessel speed, line-change time, standby -> Survey Operation
        #     Parameters (same dialog as the Vessel Operations Simulation)
        #   - max offset, record length, sample rate, grids -> Design >
        #     Check Design Parameters
        surveyOpAct = QAction('Survey Operation Parameters...', self)
        surveyOpAct.setStatusTip('Vessel speeds, line-change times, standby, recovery... -- used by '
            'both the Survey Report and the Vessel Operations Simulation')
        surveyOpAct.triggered.connect(self.setSimParameters)
        computationsMenu.addAction(surveyOpAct)

        haloAct = QAction(QIcon(":/icons/polygon.png"), 'Nodes Halo (Expand Polygon)', self)
        haloAct.setStatusTip('Expand the pol2 (Node Polygon) boundary outward by a fixed '
            'distance, so every point of the new boundary is that distance from the original')
        computationsMenu.addAction(haloAct)
        haloAct.triggered.connect(self.computeNodesHalo)

        computationsMenu.addSeparator()

        # kept as self.vesselSimAct (not a local var) so the same QAction
        # can also be dropped on the toolbar below, right next to the
        # other Calculate .../Computations shortcuts -- one-click access
        # to "calcular a vessel simulation" per the user's request.
        self.vesselSimAct = QAction(QIcon(":/icons/operation.png"), 'Vessel Operations Simulation...', self)
        self.vesselSimAct.setStatusTip('Animated simulation: OBN vessel laying/recovering nodes and '
            'source vessel shooting, with the max-offset recovery rule (see Simulation Parameters below)')
        computationsMenu.addAction(self.vesselSimAct)
        self.vesselSimAct.triggered.connect(self.showVesselSimulation)

        # Design
        designMenu = menubar.addMenu('&Design')
        self.designMenu = designMenu

        designNodesAct = QAction(QIcon(":/icons/polygon.png"), 'Generate Nodes (grid in Polygon)', self)
        designNodesAct.setStatusTip('Generate a regular nodes grid inside the pol2 (Node Polygon) boundary '
            '-- uses the dx/dy/azimuth/start line-station/staggered/output filename settings from '
            'Nodes Grid (Design) below, no dialogs asked')
        designMenu.addAction(designNodesAct)
        designNodesAct.triggered.connect(self.designNodesGrid)

        # Nodes Grid (Design) parameters -- dx/dy/azimuth/start line &
        # station/staggered/output filename, used directly by Gerar
        # Nodes above with no dialogs asked at run time (see
        # designNodesGrid)
        nodesDesignMenu = QMenu('Nodes Grid (Design)', self)

        actNodesDesignDx = QAction('Line spacing X (dx)', self)
        actNodesDesignDx.setStatusTip('Spacing between nodes along the line - X axis (m)')
        nodesDesignMenu.addAction(actNodesDesignDx)
        actNodesDesignDx.triggered.connect(self.setNodesDesignDx)

        actNodesDesignDy = QAction('Line spacing Y (dy)', self)
        actNodesDesignDy.setStatusTip('Spacing between node lines - Y axis (m)')
        nodesDesignMenu.addAction(actNodesDesignDy)
        actNodesDesignDy.triggered.connect(self.setNodesDesignDy)

        actNodesDesignAzimuth = QAction('Line direction (azimuth)', self)
        actNodesDesignAzimuth.setStatusTip('Direction of node lines (azimuth, degrees, 0 = North)')
        nodesDesignMenu.addAction(actNodesDesignAzimuth)
        actNodesDesignAzimuth.triggered.connect(self.setNodesDesignAzimuth)

        actNodesDesignStartLine = QAction('Starting line number (L)', self)
        actNodesDesignStartLine.setStatusTip('Number of the first line (L) generated')
        nodesDesignMenu.addAction(actNodesDesignStartLine)
        actNodesDesignStartLine.triggered.connect(self.setNodesDesignStartLine)

        actNodesDesignStartStation = QAction('Starting node number (S)', self)
        actNodesDesignStartStation.setStatusTip('Number of the first node/station (S) generated')
        nodesDesignMenu.addAction(actNodesDesignStartStation)
        actNodesDesignStartStation.triggered.connect(self.setNodesDesignStartStation)

        self.actNodesDesignStagger = QAction('Stagger nodes between lines', self, checkable=True)
        self.actNodesDesignStagger.setStatusTip('Even lines shifted by half the spacing '
            '(dx/2) -- "brick" pattern')
        self.actNodesDesignStagger.setChecked(self.nodesDesignStagger)
        nodesDesignMenu.addAction(self.actNodesDesignStagger)
        self.actNodesDesignStagger.triggered.connect(self.toggleNodesDesignStagger)

        self.actNodesIncludeBoundary = QAction('Include polygon boundary', self, checkable=True)
        self.actNodesIncludeBoundary.setStatusTip('Include points that fall exactly on the '
            'polygon boundary (instead of only strictly interior ones)')
        self.actNodesIncludeBoundary.setChecked(self.nodesIncludeBoundary)
        nodesDesignMenu.addAction(self.actNodesIncludeBoundary)
        self.actNodesIncludeBoundary.triggered.connect(self.toggleNodesIncludeBoundary)

        actNodesOutputFilename = QAction('Output filename', self)
        actNodesOutputFilename.setStatusTip('Name of the file saved to output_dir when generating the nodes grid')
        nodesDesignMenu.addAction(actNodesOutputFilename)
        actNodesOutputFilename.triggered.connect(self.setNodesOutputFilename)

        designMenu.addMenu(nodesDesignMenu)

        self.designShotsAct = QAction(QIcon(":/icons/polygon.png"), 'Generate Shots (grid in Polygon)', self)
        self.designShotsAct.setStatusTip('Generate a regular shots grid (and the matching Sail Lines) -- uses '
            'the dx/dy/azimuth/start line-station/n sources/polygon/output filename settings from '
            'Shots Grid (Design) below, no dialogs asked; runs in the background')
        designMenu.addAction(self.designShotsAct)
        self.designShotsAct.triggered.connect(self.designShotsGrid)

        # Shots Grid (Design) parameters -- same idea as Nodes Grid
        # (Design) above, plus n_sources (flip-flop) and which polygon
        # to clip against (loaded polshot, or the expanded halo)
        shotsDesignMenu = QMenu('Shots Grid (Design)', self)

        actShotsDesignDx = QAction('Shot spacing (dx)', self)
        actShotsDesignDx.setStatusTip('Interval between shots of the same source, along the line (m)')
        shotsDesignMenu.addAction(actShotsDesignDx)
        actShotsDesignDx.triggered.connect(self.setShotsDesignDx)

        actShotsDesignDy = QAction('Line spacing (dy)', self)
        actShotsDesignDy.setStatusTip('Spacing between shot lines (m)')
        shotsDesignMenu.addAction(actShotsDesignDy)
        actShotsDesignDy.triggered.connect(self.setShotsDesignDy)

        actShotsDesignAzimuth = QAction('Line direction (azimuth)', self)
        actShotsDesignAzimuth.setStatusTip('Direction of shot lines (azimuth, degrees, 0 = North)')
        shotsDesignMenu.addAction(actShotsDesignAzimuth)
        actShotsDesignAzimuth.triggered.connect(self.setShotsDesignAzimuth)

        actShotsDesignStartLine = QAction('Starting line number (L)', self)
        actShotsDesignStartLine.setStatusTip('Number of the first line (L) generated')
        shotsDesignMenu.addAction(actShotsDesignStartLine)
        actShotsDesignStartLine.triggered.connect(self.setShotsDesignStartLine)

        actShotsDesignStartStation = QAction('Starting shot number (S)', self)
        actShotsDesignStartStation.setStatusTip('Number of the first shot/station (S) generated')
        shotsDesignMenu.addAction(actShotsDesignStartStation)
        actShotsDesignStartStation.triggered.connect(self.setShotsDesignStartStation)

        actShotsDesignNSources = QAction('Number of sources (flip-flop)', self)
        actShotsDesignNSources.setStatusTip('1 = no flip-flop -- 2 = flip-flop -- 3 = flip-flap-flop '
            '-- up to 6')
        shotsDesignMenu.addAction(actShotsDesignNSources)
        actShotsDesignNSources.triggered.connect(self.setShotsDesignNSources)

        self.actShotsIncludeBoundary = QAction('Include polygon boundary', self, checkable=True)
        self.actShotsIncludeBoundary.setStatusTip('Include points that fall exactly on the '
            'polygon boundary (instead of only strictly interior ones)')
        self.actShotsIncludeBoundary.setChecked(self.shotsIncludeBoundary)
        shotsDesignMenu.addAction(self.actShotsIncludeBoundary)
        self.actShotsIncludeBoundary.triggered.connect(self.toggleShotsIncludeBoundary)

        self.actShotsDesignUseHalo = QAction('Use expanded polygon (halo)', self, checkable=True)
        self.actShotsDesignUseHalo.setStatusTip('Checked: computes on top of the "halo" (expanded '
            'polygon) layer. Unchecked: uses the loaded shots polygon (polshot)')
        self.actShotsDesignUseHalo.setChecked(self.shotsDesignUseHalo)
        shotsDesignMenu.addAction(self.actShotsDesignUseHalo)
        self.actShotsDesignUseHalo.triggered.connect(self.toggleShotsDesignUseHalo)

        self.actShotsDesignStagger = QAction('Stagger shots between source lines', self, checkable=True)
        self.actShotsDesignStagger.setStatusTip('Checked: each source line shifted along-track by '
            '(line mod n_sources) x pop. Unchecked (default): crossline source separation only')
        self.actShotsDesignStagger.setChecked(self.shotsDesignStagger)
        shotsDesignMenu.addAction(self.actShotsDesignStagger)
        self.actShotsDesignStagger.triggered.connect(self.toggleShotsDesignStagger)

        actShotsOutputFilename = QAction('Output filename', self)
        actShotsOutputFilename.setStatusTip('Name of the file saved to output_dir when generating the shots grid')
        shotsDesignMenu.addAction(actShotsOutputFilename)
        actShotsOutputFilename.triggered.connect(self.setShotsOutputFilename)

        designMenu.addMenu(shotsDesignMenu)

        self.shootingDiagramAct = QAction(QIcon(":/icons/polygon.png"),
            'Shooting Diagram', self)
        self.shootingDiagramAct.setStatusTip("Shows the shot line / navigation line / pops "
            "diagram (asks number of sources, spacings, passes and extent)")
        designMenu.addAction(self.shootingDiagramAct)
        self.shootingDiagramAct.triggered.connect(self.showShootingDiagram)

        designMenu.addSeparator()

        # Load a previously generated Design layer (nodes/shots/sail)
        # back from its GeoPackage copy in output_dir/GPKG_out (see
        # _exportDesignLayerToGpkg/_gpkgDir) -- e.g. after reopening the
        # project, or to bring back a design whose in-memory layer was
        # replaced by a newer Design > .../Generate run. No keyboard
        # shortcuts, same reasoning as the Ring Fence/Obstrucoes items
        # (Layers > GeoPackage) -- avoids the app's existing Ctrl+key
        # collisions.
        loadDesignMenu = QMenu('Load Design Layer (GPKG_out)', self)

        loadAllGpkgAct = QAction('All (Nodes + Shots + Sail)', self)
        loadAllGpkgAct.setStatusTip('Load Nodes, Shots and Sail Lines together from their auto-saved '
            'GPKG copies (output_dir/GPKG_out) -- no file dialogs, no azimuth/spacing questions, geometry '
            'taken directly from the survey\'s own Design parameters')
        loadDesignMenu.addAction(loadAllGpkgAct)
        loadAllGpkgAct.triggered.connect(self.loadAllDesignLayersFromGpkg)

        designMenu.addMenu(loadDesignMenu)

        checkDesignParamsAct = QAction('Check Design Parameters...', self)
        checkDesignParamsAct.setStatusTip('Show every Nodes/Shots Grid (Design) parameter in '
            'one editable dialog, instead of opening each Design submenu item one by one')
        designMenu.addAction(checkDesignParamsAct)
        checkDesignParamsAct.triggered.connect(self.checkDesignParameters)

        # Reposition Design so it appears immediately after Load layers.
        # The menu is built here because its actions depend on objects
        # created later in initUI, but its visible position is controlled
        # independently on the menu bar.
        menubar.removeAction(designMenu.menuAction())
        menubar.insertAction(editMenu.menuAction(), designMenu.menuAction())

        # Help
        helpMenu = menubar.addMenu('&Help')
        helpAct = QAction(QIcon(":/icons/info.png"), 'Manual / Help', self)
        helpAct.setStatusTip('View the program manual')
        helpMenu.addAction(helpAct)
        helpAct.triggered.connect(self.showHelp)

        aboutAct = QAction(QIcon(":/icons/info.png"), 'About', self)
        aboutAct.setStatusTip('About this program')
        helpMenu.addAction(aboutAct)
        aboutAct.triggered.connect(self.showAbout)

# Tool bar

        self.toolbar = self.addToolBar("Map Tools")

        # Pan
        self.actionPan = QAction(_qgisIcon('mActionPan.svg', ":/icons/pan.png"), 'Pan', self)
        self.actionPan.setShortcut("Ctrl+1")
        self.actionPan.setCheckable(True)
        self.actionPan.setStatusTip('Pan mode')
        self.toolbar.addAction(self.actionPan)
        self.actionPan.triggered.connect(self.tool_pan)
        self.tool_pan = QgsMapToolPan(self.map_canvas)

        # Zoom in
        self.actionZoomin = QAction(_qgisIcon('mActionZoomIn.svg', ":/icons/zoomin.png"),'Zoom In',self)
        self.actionZoomin.setShortcut("Ctrl+2")
        self.actionZoomin.setCheckable(True)
        self.actionZoomin.setStatusTip('Zoom in mode')
        self.toolbar.addAction(self.actionZoomin)
        self.actionZoomin.triggered.connect(self.zoom_in)
        self.tool_zoomin = QgsMapToolZoom(self.map_canvas,False)

        # Full zoom
        self.actionFullZoom= QAction(_qgisIcon('mActionZoomFullExtent.svg', ":/icons/fullzoom.png"), 'Full Zoom', self)
        self.actionFullZoom.setShortcut("Ctrl+3")
        self.actionFullZoom.setCheckable(True)
        self.actionFullZoom.setStatusTip('Full Zoom  mode')
        self.toolbar.addAction(self.actionFullZoom)
        self.actionFullZoom.triggered.connect(self.zoomExtent)
        self.tool_fullzoom = QgsMapToolZoom(self.map_canvas,False)

        # Zoom out
        self.actionZoomout= QAction(_qgisIcon('mActionZoomOut.svg', ":/icons/zoomout.png"), 'Zoom Out', self)
        self.actionZoomout.setShortcut("Ctrl+4")
        self.actionZoomout.setCheckable(True)
        self.actionZoomout.setStatusTip('Zoom Out  mode')
        self.toolbar.addAction(self.actionZoomout)
        self.actionZoomout.triggered.connect(self.zoomOut)
        self.tool_zoomout = QgsMapToolZoom(self.map_canvas,False)

        # Info
        self.actionInfo= QAction(_qgisIcon('mActionIdentify.svg', ":/icons/info.png"), 'Info', self)
        self.actionInfo.setShortcut("Ctrl+5")
        self.actionInfo.setCheckable(True)
        self.actionInfo.setStatusTip('Info mode')
        self.toolbar.addAction(self.actionInfo)
        self.actionInfo.triggered.connect(self.setInfoMode)
        self.tool_info =  infoTool(self.map_canvas)

        # Connect

        self.connect_action = QAction(QIcon(":/icons/distance.png"),"Connect",self)
        self.connect_action.setCheckable(True)
        self.toolbar.addAction(self.connect_action)
        self.connect_action.triggered.connect(self.connect_pt)
        self.tool_connect = ConnectTool(self.map_canvas)
        self.tool_connect.line_complete.connect(self.connect_complete)

        # Polar map: click an OBN to see the offsets/azimuths it really
        # records with the simulated deployment/shooting/pickup (data
        # from the last Vessel Operations Simulation, see
        # computePolarMaps/showPolarForNode)
        self.actionPolar = QAction(QIcon(":/icons/polar.png"), "Polar Map (OBN)", self)
        self.actionPolar.setCheckable(True)
        self.actionPolar.setStatusTip('Clique num OBN para ver o mapa polar offset x azimute '
            'que ele registra (gerado pela Vessel Operations Simulation)')
        self.toolbar.addAction(self.actionPolar)
        self.actionPolar.triggered.connect(self.setPolarMode)
        self.tool_polar = QgsMapToolEmitPoint(self.map_canvas)
        self.tool_polar.canvasClicked.connect(self._onPolarClick)
        # None = this project's last calculation; else a POLAR folder the
        # user picked (right-click on the P button, see _polarSourceMenu)
        self._polarChosenDir = None
        polar_btn = self.toolbar.widgetForAction(self.actionPolar)
        if polar_btn is not None:
            polar_btn.setContextMenuPolicy(Qt.CustomContextMenu)
            polar_btn.customContextMenuRequested.connect(
                lambda pos, b=polar_btn: self._polarSourceMenu(b.mapToGlobal(pos)))

        # Select area (count nodes/shots, or fold stats, in a dragged
        # rectangle) -- reports on whichever layer is currently drawn on
        # TOP of the map (map_canvas.layers()[0], following View > Layer
        # Order...) instead of a separately chosen layer -- no combo box
        # here any more; to analyze a different layer, move it to the
        # top in Layer Order first. See countInArea.
        self.area_select_action = QAction(QIcon(":/icons/polygon.png"), "Select Area", self)
        self.area_select_action.setCheckable(True)
        self.area_select_action.setStatusTip('Selecione uma area no mapa (retangulo, circulo ou '
            'poligono -- botao direito no botao para escolher) para contar/analisar a camada '
            'que estiver no topo do Layer Order (View > Layer Order...)')
        self.toolbar.addAction(self.area_select_action)
        self.area_select_action.triggered.connect(self.selectArea)
        self.tool_area_select = RectSelectTool(self.map_canvas)
        self.tool_area_select.area_selected.connect(self.countInArea)
        self.tool_area_circle = CircleSelectTool(self.map_canvas)
        self.tool_area_circle.circle_selected.connect(self.countInCircle)
        self.tool_area_polygon = PolygonDrawTool(self.map_canvas)
        self.tool_area_polygon.polygon_drawn.connect(self.countInPolygon)
        # right-click on the Select Area button: choose the shape
        area_btn = self.toolbar.widgetForAction(self.area_select_action)
        if area_btn is not None:
            area_btn.setContextMenuPolicy(Qt.CustomContextMenu)
            area_btn.customContextMenuRequested.connect(
                lambda pos, b=area_btn: self._areaSelectModeMenu(b.mapToGlobal(pos)))

        # Edit: a single "Select" tool acts on whichever layer is chosen
        # in Edit > Active Layer. Clicking it asks whether to select by
        # Point, Rectangle or Circle, then activates that map tool --
        # Move Selected isn't on the toolbar/menu at all anymore, only
        # via right-click once something is selected (see
        # contextMenuEvent), since it only ever makes sense right after
        # a selection already exists. select.png comes from the compiled
        # :/icons/ resource (icons.qrc -> icons.py).
        self.editSelectAction = QAction(QIcon(':/icons/select.png'), "Select", self)
        self.editSelectAction.setCheckable(True)
        self.editSelectAction.setStatusTip('Selecionar pontos da camada ativa (Edit > Active Layer) '
            'por ponto, retangulo ou circulo, para depois Deletar/Mover/Listar')
        self.toolbar.addAction(self.editSelectAction)
        self.editSelectAction.triggered.connect(self.editSelectMode)

        self.tool_edit_rect_select = RectSelectTool(self.map_canvas)
        self.tool_edit_rect_select.area_selected.connect(self.onEditRectSelected)
        self.tool_edit_click_select = PointPickTool(self.map_canvas)
        self.tool_edit_click_select.point_picked.connect(self.onEditPointPicked)
        self.tool_edit_circle_select = CircleSelectTool(self.map_canvas)
        self.tool_edit_circle_select.circle_selected.connect(self.onEditCircleSelected)
        self.tool_edit_move = MoveSelectionTool(self.map_canvas)
        self.tool_edit_move.move_complete.connect(self.applyMoveSelection)

        # Deselect -- clears the current Edit selection (same as Edit >
        # Clear Selection). deselect.png is loaded as a plain file, same
        # deal as select.png above -- drop it next to mapMenu.py.
        self.actionDeselect = QAction(QIcon(':/icons/deselect.png'), "Deselect", self)
        self.actionDeselect.setStatusTip('Clear the current Edit selection '
            '(same as Edit > Clear Selection)')
        self.toolbar.addAction(self.actionDeselect)
        self.actionDeselect.triggered.connect(self.clearEditSelection)

        # Undo -- reverts the single most recent Delete/Move (restores
        # the active layer's file to how it was right before that edit,
        # and reloads it). No toolbar shortcut for this one -- Select
        # menu only (see self.selectMenu.addAction below).
        self.actionUndoEdit = QAction("Undo", self)
        self.actionUndoEdit.setStatusTip('Undo the last Delete/Move made via Edit '
            '(restores that layer\'s file to before the edit)')
        self.actionUndoEdit.triggered.connect(self.undoLastEdit)

        # Layer Order -- same QAction as View > Layer Order... (Ctrl+Shift+L),
        # just also on the toolbar for one-click access. No dedicated icon
        # requested for this one yet, so a plain text button.
        self.toolbar.addAction(self.actLayerOrder)

        # Populate the "Select" menu (created earlier, right after Edit,
        # so its position in the menu bar comes before View/Preferences/
        # etc.) with these same QAction instances -- same objects as the
        # toolbar buttons above, so activating from either place keeps
        # both in sync.
        self.selectMenu.addAction(self.editSelectAction)
        self.selectMenu.addAction(self.actionDeselect)
        self.selectMenu.addAction(self.actionUndoEdit)

        # Right-aligned shortcuts: one-click Design > Generate Nodes/Shots/
        # Shooting Diagram and Computations > Fold Map/Survey Report,
        # pushed to the right edge of the toolbar with an expanding
        # spacer so they stay visually separate from the navigation
        # tools on the left. All toolbar icons come from the compiled
        # :/icons/ resource: after adding/changing a PNG, list it in
        # icons.qrc and rebuild icons.py with ./icon.sh (pyrcc5).
        # Quick-load buttons for the Design layers saved in GPKG_out
        # (one click, no file dialog, no questions -- see
        # quickLoadDesignLayer). Their icons (nodes_out/shot_out/
        # sail_out.png, in icons.qrc) carry a small green "OUT" badge so they're not confused with the Calculate Nodes/Shots
        # buttons on the right, which GENERATE new grids.
        self.toolbar.addSeparator()
        self.quickLoadActions = {}
        for _key, _label, _icon in (('nodes', 'Nodes', 'nodes_out.png'),
                                    ('shots', 'Shots', 'shot_out.png'),
                                    ('sail', 'Sail Lines', 'sail_out.png')):
            _act = QAction(_resIcon(_icon),
                           'Load %s from GPKG_out' % _label, self)
            _act.setToolTip('Load %s (GPKG_out)\nCarrega %s.gpkg gerado no Design, sem dialogo'
                            % (_label, _key))
            _act.setStatusTip('Quick-load the Design-generated %s layer from GPKG_out/%s.gpkg'
                              % (_label, _key))
            _act.triggered.connect(lambda checked=False, k=_key: self.quickLoadDesignLayer(k))
            self.toolbar.addAction(_act)
            self.quickLoadActions[_key] = _act

        # Same idea for the Fold Map: the most recent fold_map_*.gpkg
        # saved by Computations > Fold Map in output_dir/RASTER.
        _act = QAction(_resIcon('fold_out.png'), 'Load last Fold Map', self)
        _act.setToolTip('Load last Fold Map\nCarrega o ultimo Fold Map calculado (RASTER), sem dialogo')
        _act.setStatusTip('Quick-load the most recently calculated Fold Map from output_dir/RASTER')
        _act.triggered.connect(self.quickLoadLastFold)
        self.toolbar.addAction(_act)
        self.quickLoadActions['fold_map'] = _act

        toolbarSpacer = QWidget()
        toolbarSpacer.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Preferred)
        self.toolbar.addWidget(toolbarSpacer)

        self.actionCalcNodes = QAction(QIcon(":/icons/obn.png"), 'Calculate Nodes', self)
        self.actionCalcNodes.setStatusTip('Generate the Nodes grid in the polygon (same as Design > Generate Nodes)')
        self.toolbar.addAction(self.actionCalcNodes)
        self.actionCalcNodes.triggered.connect(self.designNodesGrid)

        self.actionCalcShots = QAction(QIcon(":/icons/shots_ast.png"), 'Calculate Shots', self)
        self.actionCalcShots.setStatusTip('Generate the Shots grid (and Sail Lines) in the polygon '
            '(same as Design > Generate Shots)')
        self.toolbar.addAction(self.actionCalcShots)
        self.actionCalcShots.triggered.connect(self.designShotsGrid)

        self.actionCalcDiagram = QAction(QIcon(':/icons/diagram.png'), 'Shooting Diagram', self)
        self.actionCalcDiagram.setStatusTip('Show the Shooting Diagram '
            '(same as Design > Shooting Diagram)')
        self.toolbar.addAction(self.actionCalcDiagram)
        self.actionCalcDiagram.triggered.connect(self.showShootingDiagram)

        self.actionCalcFold = QAction(QIcon(':/icons/fold.png'), 'Fold Map', self)
        self.actionCalcFold.setStatusTip('Compute the fold map from nodes and shots positions '
            '(same as Computations > Fold Map)')
        self.toolbar.addAction(self.actionCalcFold)
        self.actionCalcFold.triggered.connect(self.computeFoldMap)

        # The fold legend on/off button is no longer on the toolbar: the
        # legend has its own x, and right-click on the Fold Map in ACTIVE
        # LAYERS turns it back on. The action stays in the Fold Map menu;
        # added to the window too so Ctrl+Shift+B keeps working.
        self.addAction(self.actShowFoldLegend)

        # Same QAction as Computations > Vessel Operations Simulation...
        # (created above) -- one-click shortcut to open/calculate the
        # vessel simulation, per user request ("colocar um shortcut na
        # barra para calcular a vessel simulation").
        self.toolbar.addAction(self.vesselSimAct)

        # Same QAction as Computations > Survey Report (PDF) (Ctrl+R,
        # created earlier) -- just also on the toolbar for one-click
        # access, keeping menu/toolbar/shortcut all in sync.
        self.toolbar.addAction(self.actionCalcSurveyReport)

        # This group of buttons (Nodes, Shots, Diagram, Fold, Vessel
        # Simulation, Survey Report) gets bigger icons than the rest of
        # the toolbar: several of these images aren't square (nodes is
        # 1022x563) and shrank a lot inside the 25 px default.
        for _act in (self.actionCalcNodes, self.actionCalcShots, self.actionCalcDiagram,
                     self.actionCalcFold, self.vesselSimAct, self.actionCalcSurveyReport):
            _btn = self.toolbar.widgetForAction(_act)
            if _btn is not None:
                _btn.setIconSize(QSize(TOOLBAR_BIG_ICON_PX, TOOLBAR_BIG_ICON_PX))

        # Window controls -- top-right corner of the main window's menu
        # bar (same row as File/Load layers/Design/...), always visible
        # regardless of how crowded the toolbar gets. Minimize, and a
        # single Maximize/Restore toggle whose label follows the window
        # state (see changeEvent/_updateWindowButtons).
        windowCtrl = QWidget(self)
        windowCtrlLayout = QHBoxLayout(windowCtrl)
        windowCtrlLayout.setContentsMargins(0, 0, 6, 0)
        windowCtrlLayout.setSpacing(4)

        self.toolbarMinimizeButton = QToolButton(windowCtrl)
        self.toolbarMinimizeButton.setText("\u2013")
        self.toolbarMinimizeButton.setToolTip("Minimize Window")
        self.toolbarMinimizeButton.setFixedSize(30, 22)
        self.toolbarMinimizeButton.setAutoRaise(True)
        self.toolbarMinimizeButton.clicked.connect(self.showMinimized)
        windowCtrlLayout.addWidget(self.toolbarMinimizeButton)

        self.toolbarMaximizeButton = QToolButton(windowCtrl)
        self.toolbarMaximizeButton.setFixedSize(30, 22)
        self.toolbarMaximizeButton.setAutoRaise(True)
        self.toolbarMaximizeButton.clicked.connect(self._toggleMaximizeWindow)
        windowCtrlLayout.addWidget(self.toolbarMaximizeButton)

        self.menuBar().setCornerWidget(windowCtrl, Qt.TopRightCorner)
        self._updateWindowButtons()

        # Same QAction objects as View > Take Snapshot / Manage
        # Snapshots... above -- camera.png / rolo.png.
        self.toolbar.addAction(self.actionTakeSnapshot)
        self.toolbar.addAction(self.actionManageSnapshots)

        # Claude -- conversa com o Claude Code desta maquina sobre o
        # desenho aberto (assistente_claude.py). So aparece se o Claude
        # Code estiver instalado.
        self.claudeExe = localizarClaude()
        self.janelaClaude = None
        if self.claudeExe:
            self.actionClaude = QAction('Claude', self)
            self.actionClaude.setStatusTip('Pedir ao Claude uma tarefa sobre o desenho aberto')
            self.actionClaude.triggered.connect(self.abrirClaude)
            self.toolbar.addAction(self.actionClaude)
            self._iconeBotaoClaude()

        # Exit -- a separator sets it visually apart from the Calculate
        # Nodes/Shots/Shooting Diagram/Fold Map/Survey Report shortcuts,
        # but it stays in the same toolbar (past the expanding spacer
        # above), so it's still the very last, right-most button.
        self.toolbar.addSeparator()
        exitAct1 = QAction(QIcon(":/icons/quit.png"), 'Exit', self)
        # Ctrl+Q already bound to File > Exit -- a second binding here made
        # Qt treat it as ambiguous and disable both
        exitAct1.triggered.connect(qApp.quit)
        exitAct1.setStatusTip('Quit')
        self.toolbar.addAction(exitAct1)

        # make tools checkable

        tool_group = QActionGroup(self)

        tool_group.addAction(self.actionZoomin)
        tool_group.addAction(self.actionPan)
        tool_group.addAction(self.actionFullZoom)
        tool_group.addAction(self.actionZoomout)
        tool_group.addAction(self.actionInfo)
        tool_group.addAction(self.connect_action)
        tool_group.addAction(self.actionPolar)
        tool_group.addAction(self.editSelectAction)

        # Event

        self.statusBar()

    def _toggleMaximizeWindow(self):
        """ Top-right Maximize/Restore button: maximizes the main
        window, or restores it if it's already maximized. """
        if self.isMaximized():
            self.showNormal()
        else:
            self.showMaximized()

    def _updateWindowButtons(self):
        """ Keep the Maximize/Restore button's symbol and tooltip in
        sync with the current window state. """
        btn = getattr(self, 'toolbarMaximizeButton', None)
        if btn is None:
            return
        if self.isMaximized():
            btn.setText("\u2750")
            btn.setToolTip("Restore Window")
        else:
            btn.setText("\u25a1")
            btn.setToolTip("Maximize Window")

    def changeEvent(self, event):
        if event.type() == QEvent.WindowStateChange:
            self._updateWindowButtons()
        QMainWindow.changeEvent(self, event)

    def _reprojectIncomingVectorLayer(self, layer):
        """Return a copy of an incoming vector layer transformed to the
        project's CRS. The source file is never modified. Layers that are
        already in the project CRS are returned unchanged. """
        if not layer or not layer.isValid() or not isinstance(layer, QgsVectorLayer):
            return layer

        try:
            target_crs = QgsCoordinateReferenceSystem(self.projectCRS)
            source_crs = layer.crs()
            if not target_crs.isValid() or not source_crs.isValid():
                return layer
            if source_crs == target_crs:
                return layer

            uri = "{}?crs={}".format(
                QgsWkbTypes.displayString(layer.wkbType()), target_crs.authid())
            transformed = QgsVectorLayer(uri, layer.name(), "memory")
            if not transformed.isValid():
                return layer

            transformed.dataProvider().addAttributes(list(layer.fields()))
            transformed.updateFields()

            transform = QgsCoordinateTransform(source_crs, target_crs, self.project.instance())
            features = []
            for feature in layer.getFeatures():
                new_feature = QgsFeature(transformed.fields())
                new_feature.setAttributes(feature.attributes())
                geom = feature.geometry()
                if geom and not geom.isEmpty():
                    geom = QgsGeometry(geom)
                    geom.transform(transform)
                    new_feature.setGeometry(geom)
                features.append(new_feature)

            transformed.dataProvider().addFeatures(features)
            transformed.updateExtents()
            return transformed
        except Exception as exc:
            print("Falha ao reprojetar camada '{}' para o CRS do projeto: {}".format(
                layer.name() if layer else "?", exc))
            return layer

    # ------------------------------------------------------------------
    # Claude (assistente_claude.py)
    # ------------------------------------------------------------------
    def _iconeBotaoClaude(self):
        """ O botao Claude usa sempre ICONS/assistente.png (um capacete),
        o mesmo em todo projeto -- o logo/icone do cliente fica na janela,
        no mapa e nos relatorios. """
        act = getattr(self, 'actionClaude', None)
        if act is None:
            return
        act.setIcon(QIcon(os.path.join(os.path.dirname(os.path.realpath(__file__)),
                                       'ICONS', 'assistente.png')))

    def abrirClaude(self):
        """ Botao Claude: abre (ou traz para frente) a janela de conversa. """
        if self.janelaClaude is None:
            self.janelaClaude = AssistenteClaude(self, self.claudeExe,
                                                 self._contextoClaude,
                                                 self._camadasDoClaude)
        self.janelaClaude.show()
        self.janelaClaude.raise_()
        self.janelaClaude.activateWindow()

    def _contextoClaude(self):
        """ Desenho aberto, em texto, para acompanhar cada pedido. """
        app = os.path.dirname(os.path.realpath(__file__))
        pasta = self.output_dir
        if not pasta or not os.path.isdir(pasta) or os.path.realpath(pasta) == app:
            pasta = os.path.expanduser('~/OBN_DESIGN_CLAUDE')
            os.makedirs(pasta, exist_ok=True)
        r = self.map_canvas.extent()
        linhas = [
            "Projeto (JSON com os parametros do desenho): %s"
            % (self.currentProjectPath or 'nenhum aberto; parametros em %s' % self._paramsFilePath()),
            "Input directory: %s" % self.input_dir,
            "Output directory: %s" % self.output_dir,
            "CRS do projeto: %s" % self.projectCRS,
            "Area visivel: x %.0f-%.0f, y %.0f-%.0f"
            % (r.xMinimum(), r.xMaximum(), r.yMinimum(), r.yMaximum()),
            "Camadas no mapa (nome, arquivo de origem, feicoes, selecionadas):"]
        for x in list(lay):
            try:
                origem = (getattr(self, 'layerSourceFile', {}) or {}).get(x.name()) or x.source()
                if not isinstance(x, QgsVectorLayer):
                    linhas.append("  %s | %s | raster" % (x.name(), origem))
                    continue
                nsel = x.selectedFeatureCount()
                linhas.append("  %s | %s | %d | %d" % (x.name(), origem, x.featureCount(), nsel))
                campos = [f.name() for f in x.fields()]
                for i, f in enumerate(x.getSelectedFeatures()):
                    if i == 20:
                        linhas.append("    (... %d selecionadas)" % nsel)
                        break
                    g = f.geometry()
                    pos = ''
                    if g is not None and not g.isNull():
                        c = g.centroid().asPoint()
                        pos = '(%.1f, %.1f) ' % (c.x(), c.y())
                    linhas.append("    %s%s" % (pos, dict(zip(campos, f.attributes()))))
            except Exception:
                pass
        leitura = []
        for d in (self.input_dir,
                  os.path.dirname(self.currentProjectPath) if self.currentProjectPath else None):
            if d and os.path.isdir(d) and os.path.realpath(d) != app and d not in leitura:
                leitura.append(d)
        return {'pasta': pasta, 'app': app, 'crs': self.projectCRS,
                'texto': "\n".join(linhas), 'leitura': leitura}

    def _camadasDoClaude(self, arquivos):
        """ Poe no mapa os vetores que o Claude gravou: uma camada por
        arquivo (ou por tabela de um GPKG com varias), chave
        'claude:<nome>', no topo do Layer Order, reprojetada para o CRS
        do projeto por replaceLayerInLay. Recarregar o mesmo arquivo
        substitui a camada. """
        for arq in arquivos:
            base = os.path.splitext(os.path.basename(arq))[0]
            fontes = [(arq, base)]
            if arq.lower().endswith('.gpkg'):
                try:
                    con = sqlite3.connect(arq)
                    tabs = [r[0] for r in con.execute(
                        "SELECT table_name FROM gpkg_contents WHERE data_type='features'")]
                    con.close()
                except Exception:
                    tabs = []
                if len(tabs) > 1:
                    fontes = [("%s|layername=%s" % (arq, tb), "%s_%s" % (base, tb)) for tb in tabs]
            for fonte, nome in fontes:
                chave = 'claude:' + nome
                camada = QgsVectorLayer(fonte, chave, 'ogr')
                if not camada.isValid():
                    continue
                self.replaceLayerInLay(chave, camada)
                lay[-1].setName(chave)
                LAYER_ORDER_LABELS[chave] = 'Claude - ' + nome
                if chave in self.layerOrder:
                    self.layerOrder.remove(chave)
                self.layerOrder.insert(0, chave)
        self.showVisibleMapLayers()

    def replaceLayerInLay(self, name, new_layer):
        """Remove the previous layer and add the incoming vector layer.
        Every externally loaded vector layer is transformed to the project
        CRS first; the source file itself is never changed."""
        # remember where it came from (GPKG_in / GPKG_out / other) BEFORE
        # reprojecting -- the reprojected copy is a memory layer and no
        # longer knows its source file
        try:
            self.layerOrigin[name] = self._originTagForPath(new_layer.source())
        except Exception:
            self.layerOrigin[name] = ''
        try:
            src = str(new_layer.source()).split('|')[0].split('?')[0]
            if src.startswith('file://'):
                src = src[len('file://'):]
            self.layerSourceFile[name] = src if os.path.isfile(src) else None
        except Exception:
            self.layerSourceFile[name] = None
        if isinstance(new_layer, QgsVectorLayer):
            new_layer = self._reprojectIncomingVectorLayer(new_layer)

        existing = [x for x in lay if x.name() == name]
        for old in existing:
            lay.remove(old)
            try:
                self.project.instance().removeMapLayer(old.id())
            except Exception:
                pass
        lay.append(new_layer)

        if name in ('nodes', 'shots'):
            # the CMP cache (fold/azimuth/rose) was computed from the
            # previous nodes/shots geometry -- it's now stale, so drop it
            # rather than silently reusing wrong results -- unless this
            # project's own cache was built from exactly these nodes/
            # shots files, in which case it's picked straight back up
            self.cmp_file = None
            self.cmp_max_offset = None
            self.cmp_extent = None
            self._tryAdoptProjectCmpCache()

    def toPolygonLayer(self, point_layer, name):
        """ Build a single closed polygon from an ordered set of vertex points
        (e.g. loaded from a txt file). If the layer given is already a polygon
        layer (e.g. loaded from a polygon shapefile via ogr), return it as-is. """

        if not point_layer or not point_layer.isValid():
            return None

        if point_layer.geometryType() == QgsWkbTypes.PolygonGeometry:
            return point_layer

        pts = [f.geometry().asPoint() for f in point_layer.getFeatures()
              if f.geometry() and not f.geometry().isEmpty()]
        if len(pts) < 3:
            return None
        if pts[0] != pts[-1]:
            pts.append(pts[0])

        poly_layer = QgsVectorLayer("Polygon?crs=%s" % self._crsParam(), name, "memory")
        prov = poly_layer.dataProvider()
        feat = QgsFeature()
        feat.setGeometry(QgsGeometry.fromPolygonXY([pts]))
        prov.addFeatures([feat])
        poly_layer.updateExtents()
        return poly_layer

    def showVisibleMapLayers(self, silent=False):
     # A "View" checkbox can be checked (restored from a previous
     # session's saved preferences, or toggled by hand) while the
     # matching layer isn't actually loaded/computed yet -- none of
     # nodes/shots/sail/grid/pol2/polshot/halo/ringfence/obs_surf/
     # obs_subsurf/bathymetry/fold_map/azimuth_map are auto-loaded at
     # startup. In every such case below, the box is just unchecked
     # quietly -- no popup, no canvas message -- since the user didn't
     # explicitly ask for anything just now (this same function also
     # runs after every ordinary preference change). `silent` is kept as
     # a parameter for callers that still pass it, but no longer changes
     # anything here.
     lay1=[]
     # keyed by LAYER_ORDER_KEYS entry -- filled in as each layer type
     # below is (re)styled, then assembled into lay1 following
     # self.layerOrder (see View > Layer Order...) right before it's
     # handed to the canvas, instead of the old fixed nodes/shots/sail/
     # grid/pol2/polshot/halo/bathymetry/fold_map/azimuth_map order.
     styled = {}
     self._restyledKeys = set()
     self.project.instance().addMapLayers(lay)

     if (next((x for x in lay if x.name() == 'nodes'), None)):
       layer=next((x for x in lay if x.name() == 'nodes'), None)
       if self.actShowNodesLayer.isChecked():
         if self._styleChanged('nodes', layer, (self.nodesColor.name(), self.nodesSize, self.nodesOpacity)):
           isymbol = QgsMarkerSymbol.createSimple({'color' : self.nodesColor.name(),
                    'size' : str(self.nodesSize), 'name' : "circle" })
           renderer = QgsSingleSymbolRenderer(isymbol)
           layer.setRenderer(renderer)
           layer.setOpacity(self.nodesOpacity)
         styled['nodes'] = layer
     else:
       if self.actShowNodesLayer.isChecked():
         self.actShowNodesLayer.setChecked(False)

     if (next((x for x in lay if x.name() == 'shots'), None)):
       layer=next((x for x in lay if x.name() == 'shots'), None)
       if self.actShowShotsLayer.isChecked():
         if self._styleChanged('shots', layer, (self.shotsColor.name(), self.shotsSize, self.shotsOpacity)):
           # Point Cluster renderer was tried here and reverted: it turned
           # every shot into a plain colored circle ("bolotas azuis"),
           # losing the star shape, AND didn't actually reduce plotting
           # time -- meaning the slowness isn't from painting individual
           # symbols (which clustering would fix) but from something else
           # in reading/rendering the layer itself, so this needs a
           # different fix. Back to the plain single symbol for now.
           isymbol = QgsMarkerSymbol.createSimple({'color' : self.shotsColor.name(),
                    'size' : str(self.shotsSize), 'name' : "star" })
           renderer = QgsSingleSymbolRenderer(isymbol)
           layer.setRenderer(renderer)
           layer.setOpacity(self.shotsOpacity)
         styled['shots'] = layer

     else:
       if self.actShowShotsLayer.isChecked():
         self.actShowShotsLayer.setChecked(False)


#PORRA99999
     if (next((x for x in lay if x.name() == 'sail'), None)):
       layer=next((x for x in lay if x.name() == 'sail'), None)
       if self.actShowSailLayer.isChecked():
          if self._styleChanged('sail', layer, (self.sailColor.name(), self.sailSize, self.sailOpacity)):
            isymbol = QgsMarkerSymbol.createSimple({'color' : self.sailColor.name(),
                    'size' : str(self.sailSize), 'name' : "square" })
            renderer = QgsSingleSymbolRenderer(isymbol)
            layer.setRenderer(renderer)
            layer.setOpacity(self.sailOpacity)
          styled['sail'] = layer
     else:
       if self.actShowSailLayer.isChecked():
         self.actShowSailLayer.setChecked(False)



     if (next((x for x in lay if x.name() == 'grid'), None)):
       layer=next((x for x in lay if x.name() == 'grid'), None)
       if self.actShowGridLayer.isChecked():
          if self._styleChanged('grid', layer, ()):
            isymbol = QgsMarkerSymbol.createSimple({'color' : "255,0,5",
                    'size' : ".5", 'name' : "circle" })
            renderer = QgsSingleSymbolRenderer(isymbol)
            layer.setRenderer(renderer)
          styled['grid'] = layer
     else:
       if self.actShowGridLayer.isChecked():
         self.actShowGridLayer.setChecked(False)






     if (next((x for x in lay if x.name() == 'pol2'), None)):
       layer=next((x for x in lay if x.name() == 'pol2'), None)
       if self.actShowPolNodeLayer.isChecked():
         if self._styleChanged('pol2', layer, (self.polNodeColor.name(), self.polNodeOutlineWidth, self.polNodeOpacity)):
           fill_color = QColor(self.polNodeColor.red(), self.polNodeColor.green(),
                       self.polNodeColor.blue(), 60)
           symbol_layer = QgsSimpleFillSymbolLayer()
           symbol_layer.setColor(fill_color)
           symbol_layer.setStrokeColor(self.polNodeColor)
           symbol_layer.setStrokeWidth(self.polNodeOutlineWidth)
           isymbol = QgsFillSymbol()
           isymbol.changeSymbolLayer(0, symbol_layer)
           renderer = QgsSingleSymbolRenderer(isymbol)
           layer.setRenderer(renderer)
           layer.setOpacity(self.polNodeOpacity)
           layer.triggerRepaint()
         styled['pol2'] = layer
     else:
       if self.actShowPolNodeLayer.isChecked():
         self.actShowPolNodeLayer.setChecked(False)

     if (next((x for x in lay if x.name() == 'polshot'), None)):
       layer=next((x for x in lay if x.name() == 'polshot'), None)
       if self.actShowPolShotLayer.isChecked():
        if self._styleChanged('polshot', layer, (self.polShotColor.name(), self.polShotOutlineWidth, self.polShotOpacity)):
          fill_color = QColor(self.polShotColor.red(), self.polShotColor.green(),
                      self.polShotColor.blue(), 60)
          symbol_layer = QgsSimpleFillSymbolLayer()
          symbol_layer.setColor(fill_color)
          symbol_layer.setStrokeColor(self.polShotColor)
          symbol_layer.setStrokeWidth(self.polShotOutlineWidth)
          isymbol = QgsFillSymbol()
          isymbol.changeSymbolLayer(0, symbol_layer)
          renderer = QgsSingleSymbolRenderer(isymbol)
          layer.setRenderer(renderer)
          layer.setOpacity(self.polShotOpacity)
          layer.triggerRepaint()
        styled['polshot'] = layer
     else:
       if self.actShowPolShotLayer.isChecked():
         self.actShowPolShotLayer.setChecked(False)

     if (next((x for x in lay if x.name() == 'halo'), None)):
       layer=next((x for x in lay if x.name() == 'halo'), None)
       if self.actShowHaloLayer.isChecked():
        if self._styleChanged('halo', layer, (self.haloColor.name(), self.haloOutlineWidth, self.haloOpacity)):
          fill_color = QColor(self.haloColor.red(), self.haloColor.green(),
                      self.haloColor.blue(), 0)
          symbol_layer = QgsSimpleFillSymbolLayer()
          symbol_layer.setColor(fill_color)
          symbol_layer.setStrokeColor(self.haloColor)
          symbol_layer.setStrokeWidth(self.haloOutlineWidth)
          isymbol = QgsFillSymbol()
          isymbol.changeSymbolLayer(0, symbol_layer)
          renderer = QgsSingleSymbolRenderer(isymbol)
          layer.setRenderer(renderer)
          layer.setOpacity(self.haloOpacity)
          layer.triggerRepaint()
        styled['halo'] = layer
     else:
       if self.actShowHaloLayer.isChecked():
         self.actShowHaloLayer.setChecked(False)

     if (next((x for x in lay if x.name() == 'ringfence'), None)):
       layer=next((x for x in lay if x.name() == 'ringfence'), None)
       if self.actShowRingFenceLayer.isChecked():
        if self._styleChanged('ringfence', layer, (self.ringFenceColor.name(), self.ringFenceOutlineWidth, self.ringFenceOpacity)):
          fill_color = QColor(self.ringFenceColor.red(), self.ringFenceColor.green(),
                      self.ringFenceColor.blue(), 0)
          symbol_layer = QgsSimpleFillSymbolLayer()
          symbol_layer.setColor(fill_color)
          symbol_layer.setStrokeColor(self.ringFenceColor)
          symbol_layer.setStrokeWidth(self.ringFenceOutlineWidth)
          isymbol = QgsFillSymbol()
          isymbol.changeSymbolLayer(0, symbol_layer)
          renderer = QgsSingleSymbolRenderer(isymbol)
          layer.setRenderer(renderer)
          layer.setOpacity(self.ringFenceOpacity)
          layer.triggerRepaint()
        styled['ringfence'] = layer
     else:
       if self.actShowRingFenceLayer.isChecked():
         self.actShowRingFenceLayer.setChecked(False)

     if (next((x for x in lay if x.name() == 'obs_surf'), None)):
       layer=next((x for x in lay if x.name() == 'obs_surf'), None)
       if self.actShowObsSurfLayer.isChecked():
         if self._styleChanged('obs_surf', layer, (self.obsSurfColor.name(), self.obsSurfSize, self.obsSurfOpacity)):
           isymbol = QgsMarkerSymbol.createSimple({'color' : self.obsSurfColor.name(),
                    'size' : str(self.obsSurfSize), 'name' : "triangle" })
           renderer = QgsSingleSymbolRenderer(isymbol)
           layer.setRenderer(renderer)
           layer.setOpacity(self.obsSurfOpacity)
         styled['obs_surf'] = layer
     else:
       if self.actShowObsSurfLayer.isChecked():
         self.actShowObsSurfLayer.setChecked(False)

     if (next((x for x in lay if x.name() == 'obs_subsurf'), None)):
       layer=next((x for x in lay if x.name() == 'obs_subsurf'), None)
       if self.actShowObsSubsurfLayer.isChecked():
         if self._styleChanged('obs_subsurf', layer, (self.obsSubsurfColor.name(), self.obsSubsurfSize, self.obsSubsurfWidth, self.obsSubsurfOpacity)):
           # This one can be points OR lines depending on what was loaded
           # (see ogrObsSubsurfInput) -- pick the matching symbol type at
           # style time instead of assuming one geometry.
           if layer.geometryType() == QgsWkbTypes.LineGeometry:
             isymbol = QgsLineSymbol.createSimple({'color' : self.obsSubsurfColor.name(),
                      'width' : str(self.obsSubsurfWidth)})
           else:
             isymbol = QgsMarkerSymbol.createSimple({'color' : self.obsSubsurfColor.name(),
                      'size' : str(self.obsSubsurfSize), 'name' : "diamond" })
           renderer = QgsSingleSymbolRenderer(isymbol)
           layer.setRenderer(renderer)
           layer.setOpacity(self.obsSubsurfOpacity)
         styled['obs_subsurf'] = layer
     else:
       if self.actShowObsSubsurfLayer.isChecked():
         self.actShowObsSubsurfLayer.setChecked(False)

     # Rasters
     if (next((x for x in lay if x.name() == 'bathymetry'), None)):
       layer=next((x for x in lay if x.name() == 'bathymetry'), None)
       if self.actShowRasterBathyLayer.isChecked():
         if self._styleChanged('bathymetry', layer, ()):

           fcn = QgsColorRampShader()
           fcn.setColorRampType(QgsColorRampShader.Interpolated)
           lst = [ QgsColorRampShader.ColorRampItem(0, QColor(255,0,0)), \
           QgsColorRampShader.ColorRampItem(50, QColor(255,140,0)), \
           QgsColorRampShader.ColorRampItem(100, QColor(255,250,205)), \
           QgsColorRampShader.ColorRampItem(155, QColor(144,238,144)), \
           QgsColorRampShader.ColorRampItem(255, QColor(100,249,237)) ]

           fcn.setColorRampItemList(lst)
           shader = QgsRasterShader()
           shader.setRasterShaderFunction(fcn)

           renderer = QgsSingleBandPseudoColorRenderer(layer.dataProvider(), 1, shader)
           layer.setRenderer(renderer)
           layer.renderer().setOpacity(0.6)

         styled['bathymetry'] = layer

     else:
       if self.actShowRasterBathyLayer.isChecked():
         self.actShowRasterBathyLayer.setChecked(False)

     # Fold map (computed layer)
     if (next((x for x in lay if x.name() == 'fold_map'), None)):
       layer=next((x for x in lay if x.name() == 'fold_map'), None)
       if self.actShowFoldLayer.isChecked():
         if self._styleChanged('fold_map', layer, (self.foldColorScale, self.foldOpacity, getattr(self, 'foldShowGrid', True),
                                                  self.foldRangeMode, self.foldRangeMin, self.foldRangeMax,
                                                  self.foldRangeStep, self.foldScaleReverse,
                                                  self.foldLastMinOffset, self.foldLastMaxOffset,
                                                  self.nodesDx, self.nodesDy, self.surveyMaxOffset)):
           self.applyFoldRenderer(layer)
         styled['fold_map'] = layer
     else:
       if self.actShowFoldLayer.isChecked():
         # silently uncheck -- no popup: this fires every time the app
         # opens with the "show fold layer" preference remembered as
         # checked from a previous session, even though the fold_map
         # layer itself (computed in memory, or reloaded via Load Fold
         # Raster) doesn't exist yet this session
         self.actShowFoldLayer.setChecked(False)

     # Bloco (GeoPackage)
     # Keep the loaded GeoPackage layer in the actual canvas layer list.
     # Previously it was added to `lay`, but never added to `styled`, so
     # the final setLayers(lay1) silently discarded it from the map.
     if (next((x for x in lay if x.name() == 'bloco'), None)):
       layer = next((x for x in lay if x.name() == 'bloco'), None)
       if self.actShowBlocoLayer.isChecked():
         if self._styleChanged('bloco', layer, ()):
           if layer.geometryType() == QgsWkbTypes.PointGeometry:
             symbol = QgsMarkerSymbol.createSimple({
                 'color': '#ff7f00', 'size': '3.0', 'name': 'circle'})
             layer.setRenderer(QgsSingleSymbolRenderer(symbol))
           elif layer.geometryType() == QgsWkbTypes.LineGeometry:
             symbol = QgsLineSymbol.createSimple({
                 'color': '#ff7f00', 'width': '0.8'})
             layer.setRenderer(QgsSingleSymbolRenderer(symbol))
           else:
             symbol = QgsFillSymbol.createSimple({
                 'color': '#ff7f00', 'outline_color': '#000000',
                 'outline_width': '0.6'})
             layer.setRenderer(QgsSingleSymbolRenderer(symbol))
         styled['bloco'] = layer
       else:
         # The layer exists but is hidden. Keep the View checkbox as the
         # single source of truth for whether it reaches the canvas.
         pass
     else:
       if self.actShowBlocoLayer.isChecked():
         self.actShowBlocoLayer.setChecked(False)

     # Azimuth map (computed layer)
     if (next((x for x in lay if x.name() == 'azimuth_map'), None)):
       layer=next((x for x in lay if x.name() == 'azimuth_map'), None)
       if self.actShowAzimuthLayer.isChecked():
         if self._styleChanged('azimuth_map', layer, (self.azimuthOpacity,)):
           self.applyAzimuthRenderer(layer)
         styled['azimuth_map'] = layer
     else:
       if self.actShowAzimuthLayer.isChecked():
         self.actShowAzimuthLayer.setChecked(False)

     # Camadas gravadas pelo Claude (chave 'claude:<arquivo>'): sem
     # item no menu View; ficam visiveis ate serem apagadas no Layer
     # Order, e usam o estilo padrao do QGIS.
     for x in lay:
       if x.name().startswith('claude:'):
         styled[x.name()] = x

     # Assemble lay1 following self.layerOrder (topmost key first -- see
     # View > Layer Order...); fall back to the default order for any
     # styled layer whose key isn't in self.layerOrder for some reason
     # (should not normally happen, kept only as a safety net).
     order = list(self.layerOrder) if self.layerOrder else list(LAYER_ORDER_KEYS)
     lay1 = [styled[key] for key in order if key in styled]
     for key in styled:
         if key not in order:
             lay1.append(styled[key])

     self.project.instance().addMapLayers(lay1)

     # Zoom to full extent only when a layer reaches the canvas for the
     # FIRST time (just loaded/generated/recomputed). Plain show/hide or
     # reorder keeps the current view: re-zooming on every toggle changed
     # the extent, which threw away QGIS's per-layer render cache and
     # forced every visible layer (shots especially) to redraw from
     # scratch -- the main reason toggling felt slow.
     shown_ids = set(l.id() for l in lay1)
     needs_zoom = bool(shown_ids - self._zoomedLayerIds)
     self._zoomedLayerIds |= shown_ids

     if [l.id() for l in self.map_canvas.layers()] != [l.id() for l in lay1]:
       self.map_canvas.setLayers(lay1)
     # repaint ONLY the layers whose style really changed (their cached
     # image is stale); everything else is reused from the render cache
     for key in self._restyledKeys:
       if key in styled:
         styled[key].triggerRepaint()
     self._updateLayersLegend(lay1)
     self._updateSurveyInfoLegend()

     if needs_zoom:
       self.map_canvas.zoomToFullExtent()
###

    def unloadAllLayers(self):
        """ Remove EVERY loaded layer from the map at once (View > Unload
        All Layers, the "Unload all" button in ACTIVE LAYERS, and Layer
        Order's "Remove All"). Same cleanup as removing them one by one
        (_unloadLayer); files on disk are never touched. """
        keys = []
        for x in list(lay):
            if x.name() not in keys:
                keys.append(x.name())
        if not keys:
            QMessageBox.information(self, "Unload All Layers", "Nenhuma camada carregada.")
            return
        labels = ", ".join(LAYER_ORDER_LABELS.get(k, k) for k in keys)
        reply = QMessageBox.question(self, "Unload All Layers",
            "Descarregar TODAS as camadas do mapa?\n\n%s\n\n"
            "Os arquivos no disco nao serao apagados." % labels,
            QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
        if reply != QMessageBox.Yes:
            return
        for k in keys:
            self._unloadLayer(k)
        self.layerOrigin.clear()
        self._styleCache.clear()
        self._lineCountCache.clear()
        self._zoomedLayerIds.clear()
        self.cmp_file = None
        self.cmp_max_offset = None
        self.cmp_extent = None
        for name in ('foldLegendWidget', 'azimuthLegendDock'):
            w = getattr(self, name, None)
            if w is not None:
                w.hide()
        self.showVisibleMapLayers()
        self.map_canvas.refresh()
        self._saveParams()
        self.statusbar.showMessage("Todas as camadas foram descarregadas.", 4000)

    def _styleChanged(self, key, layer, signature):
        """ True when `layer` (the one currently registered under `key`)
        needs its renderer (re)applied: it's a different layer object
        than last time, or its Layer Preferences changed. Lets
        showVisibleMapLayers skip setRenderer/setOpacity/triggerRepaint
        on layers whose look didn't change, so QGIS can reuse their
        cached render instead of redrawing them on every show/hide. """
        try:
            token = (layer.id(), tuple(signature))
        except Exception:
            return True
        if self._styleCache.get(key) == token:
            return False
        self._styleCache[key] = token
        self._restyledKeys.add(key)
        return True

    def _unloadLayer(self, key):
        """ View > Layer Order... > Delete -- fully remove a loaded layer
        (by its LAYER_ORDER_KEYS key, e.g. 'nodes'/'pol2'/'fold_map') from
        the global `lay` list and from the QGIS project, and uncheck its
        View-menu visibility action. Mirrors the cleanup replaceLayerInLay
        already does before appending a replacement, just without adding
        one back -- the layer's source file on disk (if any) is untouched;
        to see it on the map again it has to be reloaded via Layers (or,
        for fold_map/azimuth_map, recomputed via Computations). """
        existing = [x for x in lay if x.name() == key]
        for old in existing:
            lay.remove(old)
            try:
                self.project.instance().removeMapLayer(old.id())
            except Exception:
                pass
        if hasattr(self, 'layerSourceFile'):
            self.layerSourceFile.pop(key, None)
        act = getattr(self, LAYER_ORDER_VIEW_ACTIONS.get(key, ''), None)
        if act is not None:
            act.setChecked(False)

    def showLayerOrderDialog(self):
        """View > Layer Order... (Ctrl+Shift+L).

        Reorders only the layers currently loaded, keeps the saved position
        of unloaded layers, and lets the user preview visibility/order before
        pressing Apply.  Delete is staged too: the layer is actually removed
        only when Apply is confirmed, so Cancel is safe.
        """
        loaded_keys = set(x.name() for x in lay)
        full_order = [k for k in self.layerOrder if k in LAYER_ORDER_LABELS]
        for k in LAYER_ORDER_KEYS:
            if k not in full_order:
                full_order.append(k)

        order = [k for k in full_order if k in loaded_keys]
        original_order = list(order)
        original_visibility = {}
        for key in loaded_keys:
            act = getattr(self, LAYER_ORDER_VIEW_ACTIONS.get(key, ''), None)
            original_visibility[key] = bool(act is not None and act.isChecked())

        dlg = QDialog(self)
        dlg.setWindowTitle("Layer Order")
        dlg.setMinimumSize(520, 560)
        vbox = QVBoxLayout(dlg)

        title = QLabel("<b>Layer Order</b>")
        vbox.addWidget(title)
        helpLabel = QLabel(
            "<b>TOP</b> = camada desenhada por cima no mapa.<br>"
            "Arraste uma camada ou use os botoes para alterar a ordem. "
            "Marque/desmarque para mostrar ou esconder. As alteracoes ficam "
            "em preview ate clicar em <b>Apply</b>.")
        helpLabel.setWordWrap(True)
        vbox.addWidget(helpLabel)

        listWidget = QListWidget(dlg)
        listWidget.setDragDropMode(QAbstractItemView.InternalMove)
        listWidget.setDefaultDropAction(Qt.MoveAction)
        listWidget.setSelectionMode(QAbstractItemView.SingleSelection)
        listWidget.setAlternatingRowColors(True)
        listWidget.setMinimumHeight(300)

        def _addRow(key):
            label = LAYER_ORDER_LABELS.get(key, key)
            origin = self.layerOrigin.get(key, '')
            if origin and any(x.name() == key for x in lay):
                label = "%s   [%s]" % (label, origin)
            act = getattr(self, LAYER_ORDER_VIEW_ACTIONS.get(key, ''), None)
            item = QListWidgetItem(label)
            item.setData(Qt.UserRole, key)
            item.setToolTip("%s\nKey: %s" % (label, key))
            item.setFlags(item.flags() | Qt.ItemIsUserCheckable | Qt.ItemIsDragEnabled)
            item.setCheckState(Qt.Checked if (act is not None and act.isChecked()) else Qt.Unchecked)
            listWidget.addItem(item)

        for key in order:
            _addRow(key)

        vbox.addWidget(listWidget)

        # Right-click on a layer row opens its Layer Preferences. The row
        # under the mouse becomes the current selection first, so the user
        # can directly configure that layer without using the button below.
        listWidget.setContextMenuPolicy(Qt.CustomContextMenu)

        def _layerOrderContextMenu(pos):
            item = listWidget.itemAt(pos)
            if item is None:
                return
            listWidget.setCurrentItem(item)
            key = item.data(Qt.UserRole)
            menu = getattr(self, 'layerPreferenceMenus', {}).get(key)
            if menu is None:
                return
            context = QMenu(listWidget)
            prefAction = context.addAction('Layer Preferences...')
            removeAction = context.addAction('Remove Layer')
            chosen = context.exec_(listWidget.viewport().mapToGlobal(pos))
            if chosen == prefAction:
                menu.exec_(listWidget.viewport().mapToGlobal(pos))
            elif chosen == removeAction:
                _removeSelected()

        listWidget.customContextMenuRequested.connect(_layerOrderContextMenu)

        # Explicit movement controls are easier to use than drag-and-drop,
        # especially with long layer names or a touchpad.
        moveRow = QHBoxLayout()
        topBtn = QPushButton("⇈  Top")
        upBtn = QPushButton("↑  Up")
        downBtn = QPushButton("↓  Down")
        bottomBtn = QPushButton("⇊  Bottom")
        for btn in (topBtn, upBtn, downBtn, bottomBtn):
            moveRow.addWidget(btn)
        vbox.addLayout(moveRow)

        # Preferences for the currently selected layer.  This keeps all
        # layer styling controls in one place while reusing the exact same
        # actions from the main Layer Preferences menu.
        prefBtn = QPushButton("Layer Preferences...")
        prefBtn.setEnabled(False)
        prefBtn.setToolTip("Abrir as preferencias da camada selecionada")
        vbox.addWidget(prefBtn)

        actionRow = QHBoxLayout()
        resetBtn = QPushButton("Reset Order")
        deleteBtn = QPushButton("Remove Layer")
        deleteBtn.setToolTip(
            "Stage the selected layer for unloading. The layer is removed "
            "only when Apply is pressed; Cancel restores it.")
        actionRow.addWidget(resetBtn)
        actionRow.addStretch()
        actionRow.addWidget(deleteBtn)
        removeAllBtn = QPushButton("Remove All")
        removeAllBtn.setToolTip("Descarregar todas as camadas ao clicar em Apply "
            "(arquivos no disco nao sao apagados)")
        actionRow.addWidget(removeAllBtn)
        vbox.addLayout(actionRow)

        statusLabel = QLabel()
        statusLabel.setStyleSheet("QLabel { padding: 5px; }")
        vbox.addWidget(statusLabel)

        staged_removed = set()

        def _selectedRow():
            item = listWidget.currentItem()
            return listWidget.row(item) if item is not None else -1

        def _selectedKey():
            item = listWidget.currentItem()
            return item.data(Qt.UserRole) if item is not None else None

        def _refreshStatus():
            row = _selectedRow()
            key = _selectedKey()
            prefBtn.setEnabled(bool(key in getattr(self, 'layerPreferenceMenus', {})))
            if row >= 0:
                statusLabel.setText(
                    "TOP  |  %d/%d  |  %s" %
                    (row + 1, listWidget.count(), listWidget.item(row).text()))
            else:
                statusLabel.setText("Selecione uma camada para mover ou remover.")

        def _openSelectedPreferences():
            key = _selectedKey()
            menu = getattr(self, 'layerPreferenceMenus', {}).get(key)
            if menu is None:
                QMessageBox.information(dlg, "Layer Preferences",
                    "Nao ha preferencias de estilo configuradas para esta camada.")
                return
            prefBtn.setDown(True)
            menu.exec_(prefBtn.mapToGlobal(prefBtn.rect().bottomLeft()))
            prefBtn.setDown(False)

        prefBtn.clicked.connect(_openSelectedPreferences)

        def _moveSelected(target_row):
            row = _selectedRow()
            if row < 0 or listWidget.count() < 2:
                return
            target_row = max(0, min(target_row, listWidget.count() - 1))
            if target_row == row:
                return
            item = listWidget.takeItem(row)
            listWidget.insertItem(target_row, item)
            listWidget.setCurrentItem(item)
            _refreshStatus()

        def _moveTop():
            _moveSelected(0)

        def _moveUp():
            row = _selectedRow()
            if row > 0:
                _moveSelected(row - 1)

        def _moveDown():
            row = _selectedRow()
            if row >= 0 and row < listWidget.count() - 1:
                _moveSelected(row + 1)

        def _moveBottom():
            _moveSelected(listWidget.count() - 1)

        topBtn.clicked.connect(_moveTop)
        upBtn.clicked.connect(_moveUp)
        downBtn.clicked.connect(_moveDown)
        bottomBtn.clicked.connect(_moveBottom)

        def _resetOrder():
            current = {
                listWidget.item(i).data(Qt.UserRole): listWidget.item(i).checkState()
                for i in range(listWidget.count())}
            listWidget.clear()
            for key in LAYER_ORDER_KEYS:
                if key in loaded_keys and key not in staged_removed:
                    _addRow(key)
                    listWidget.item(listWidget.count() - 1).setCheckState(
                        current.get(key, Qt.Unchecked))
            _refreshStatus()

        resetBtn.clicked.connect(_resetOrder)

        def _removeSelected():
            item = listWidget.currentItem()
            if item is None:
                return
            key = item.data(Qt.UserRole)
            label = LAYER_ORDER_LABELS.get(key, key)
            reply = QMessageBox.question(
                dlg, "Remove Layer",
                "Descarregar '%s' quando clicar em Apply?\n\n"
                "O arquivo original no disco nao sera apagado." % label,
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
            if reply != QMessageBox.Yes:
                return
            staged_removed.add(key)
            row = listWidget.row(item)
            listWidget.takeItem(row)
            _refreshStatus()

        deleteBtn.clicked.connect(_removeSelected)

        def _removeAll():
            keys = [listWidget.item(i).data(Qt.UserRole) for i in range(listWidget.count())]
            keys = [k for k in keys if k]
            if not keys:
                return
            reply = QMessageBox.question(
                dlg, "Remove All",
                "Descarregar TODAS as %d camadas quando clicar em Apply?\n\n"
                "Os arquivos no disco nao serao apagados." % len(keys),
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
            if reply != QMessageBox.Yes:
                return
            staged_removed.update(keys)
            listWidget.clear()
            _refreshStatus()

        removeAllBtn.clicked.connect(_removeAll)
        listWidget.currentRowChanged.connect(lambda _row: _refreshStatus())
        _refreshStatus()

        buttons = QDialogButtonBox(dlg)
        applyButton = buttons.addButton("Apply", QDialogButtonBox.AcceptRole)
        cancelButton = buttons.addButton("Cancel", QDialogButtonBox.RejectRole)
        vbox.addWidget(buttons)

        def _applyPreview():
            # Build the visible order from the dialog.
            shown_order = [
                listWidget.item(i).data(Qt.UserRole)
                for i in range(listWidget.count())]

            # Remove staged layers first, only now that Apply was requested.
            for key in list(staged_removed):
                self._unloadLayer(key)

            remaining_loaded = set(x.name() for x in lay)
            shown_order = [k for k in shown_order if k in remaining_loaded]
            leftover = [k for k in full_order
                        if k not in shown_order and k not in staged_removed]
            self.layerOrder = shown_order + leftover

            # Visibility follows the dialog checkboxes.
            for i in range(listWidget.count()):
                item = listWidget.item(i)
                key = item.data(Qt.UserRole)
                act = getattr(self, LAYER_ORDER_VIEW_ACTIONS.get(key, ''), None)
                if act is not None:
                    act.setChecked(item.checkState() == Qt.Checked)

            self._saveParams()
            self.showVisibleMapLayers()
            dlg.accept()

        def _cancel():
            # Nothing has been changed permanently while editing.  Restore
            # any visibility preview if the implementation is later extended
            # to update it live, and close without saving.
            for key, visible in original_visibility.items():
                act = getattr(self, LAYER_ORDER_VIEW_ACTIONS.get(key, ''), None)
                if act is not None:
                    act.setChecked(visible)
            dlg.reject()

        applyButton.clicked.connect(_applyPreview)
        cancelButton.clicked.connect(_cancel)

        # Make Apply the default button for Enter/Return. QDialog itself
        # has no setDefaultButton() method; the QPushButton does.
        applyButton.setDefault(True)
        dlg.exec_()

    def ogrNodesInput(self):
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           (name, ext) = os.path.basename(path[0]).split('.')
           layer = QgsVectorLayer(path[0], 'nodes', 'ogr')
           if layer.isValid():
             self.replaceLayerInLay('nodes', layer)
             self.actShowNodesLayer.setChecked(True)
             self.showVisibleMapLayers()
             self._resolveNodesGeometry("LAYER LOADED")
             QMessageBox.about(self, "LAYER LOADED", "Nodes GeoPackage loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Nodes GeoPackage NOT loaded")

    def ogrShotsInput(self):
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           layer = QgsVectorLayer(path[0], 'shots', 'ogr')
           if layer.isValid():
             self.replaceLayerInLay('shots', layer)
             self.actShowShotsLayer.setChecked(True)
             self.showVisibleMapLayers()
             self._resolveShotsGeometry("LAYER LOADED!")
             QMessageBox.about(self, "LAYER LOADED!", "Shots GeoPackage loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Shot GeoPackage NOT loaded")

    def ogrSailInput(self):
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           layer = QgsVectorLayer(path[0], 'sail', 'ogr')
           if layer.isValid():
             self.replaceLayerInLay('sail', layer)
             self.actShowSailLayer.setChecked(True)
             self.showVisibleMapLayers()
             self.sailAzimuth, self.sailDx, self.sailDy = self._askLineGeometry("sail lines", "LAYER LOADED!")
             QMessageBox.about(self, "LAYER LOADED!", "Sail GeoPackage loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Sail GeoPackage NOT loaded")

    def ogrGridInput(self):
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           layer = QgsVectorLayer(path[0], 'grid', 'ogr')
           if layer.isValid():
             self.replaceLayerInLay('grid', layer)
             self.actShowGridLayer.setChecked(True)
             self.showVisibleMapLayers()
             QMessageBox.about(self, "LAYER LOADED!", "Grid GeoPackage loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Grid GeoPackage NOT loaded")





    def _showBlocoCrsInfo(self, layer, gpkg_path, layer_name=None):
        """Show the CRS actually assigned/read by QGIS for the Bloco layer."""
        try:
            crs = layer.crs()
            authid = crs.authid() or "sem EPSG/autoridade"
            description = crs.description() or "sem descricao"
            name = layer_name or layer.name()
            QMessageBox.information(
                self, "Bloco - CRS",
                "Bloco carregado com sucesso.\n\n"
                "Arquivo: {}\n"
                "Camada: {}\n\n"
                "CRS da camada: {}\n"
                "Descricao: {}\n\n"
                "CRS do projeto: {}\n"
                "A camada foi transformada para o CRS do projeto.".format(
                    os.path.basename(gpkg_path), name, authid, description,
                    self.projectCRS))
        except Exception as exc:
            QMessageBox.information(
                self, "Bloco - CRS",
                "Bloco carregado, mas nao foi possivel obter o CRS da camada.\n\n{}".format(exc))

    def ogrBlocoInput(self):
        """Load any GeoPackage selected by the user as the Bloco layer.
        If the GeoPackage contains more than one vector layer, ask which
        layer should be loaded. The selected layer is kept as-is.
        """
        path = QFileDialog.getOpenFileName(
            self, 'Open Bloco GeoPackage', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if not path[0]:
            return

        gpkg_path = path[0]
        available_layers = []
        try:
            conn = sqlite3.connect(gpkg_path)
            cur = conn.cursor()
            cur.execute("SELECT table_name FROM gpkg_contents "
                        "WHERE data_type IN ('features', 'attributes') "
                        "ORDER BY table_name")
            available_layers = [str(row[0]) for row in cur.fetchall() if row and row[0]]
            conn.close()
        except Exception:
            available_layers = []

        if not available_layers:
            # Let OGR try the GeoPackage directly as a fallback.
            layer = QgsVectorLayer(gpkg_path, 'bloco', 'ogr')
            if layer.isValid():
                self.replaceLayerInLay('bloco', layer)
                layer = next((x for x in lay if x.name() == 'bloco'), layer)
                self.actShowBlocoLayer.setChecked(True)
                self.showVisibleMapLayers()
                try:
                    self._setBlocoAsActiveLayer(layer)
                except Exception:
                    pass
                QMessageBox.about(self, "LAYER LOADED!",
                    "Bloco GeoPackage loaded\n"
                    "Arquivo: {}\n"
                    "Features: {}".format(os.path.basename(gpkg_path), layer.featureCount()))
                self._showBlocoCrsInfo(layer, gpkg_path, layer.name())
                return
            QMessageBox.about(self, "LAYER NOT LOADED",
                "Nao foi possivel ler o GeoPackage selecionado.")
            return

        # A GeoPackage may contain one or several layers. If there is only
        # one, load it automatically. Otherwise let the user choose it.
        if len(available_layers) == 1:
            layer_name = available_layers[0]
        else:
            layer_name, ok = QInputDialog.getItem(
                self, "Bloco - GeoPackage",
                "Selecione a camada que sera carregada como Bloco:",
                available_layers, 0, False)
            if not ok or not layer_name:
                return

        source = gpkg_path + '|layername=' + layer_name
        layer = QgsVectorLayer(source, 'bloco', 'ogr')
        if layer.isValid():
            self.replaceLayerInLay('bloco', layer)
            layer = next((x for x in lay if x.name() == 'bloco'), layer)
            self.actShowBlocoLayer.setChecked(True)
            self.showVisibleMapLayers()
            try:
                self._setBlocoAsActiveLayer(layer)
            except Exception:
                pass
            QMessageBox.about(self, "LAYER LOADED!",
                "Bloco GeoPackage loaded\n"
                "Camada: {}\n"
                "Features: {}".format(layer_name, layer.featureCount()))
            self._showBlocoCrsInfo(layer, gpkg_path, layer_name)
        else:
            QMessageBox.about(self, "LAYER NOT LOADED",
                "Nao foi possivel carregar a camada '{}' do GeoPackage.".format(layer_name))

    def ogrPol2Input(self):
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           raw_layer = QgsVectorLayer(path[0], 'pol2', 'ogr')
           if raw_layer.isValid():
             poly_layer = self.toPolygonLayer(raw_layer, 'pol2')
             if poly_layer:
               self.replaceLayerInLay('pol2', poly_layer)
               self.polygonSources['pol2'] = {'path': path[0], 'kind': 'ogr'}
               self._saveParams()
               self.actShowPolNodeLayer.setChecked(True)
               self.showVisibleMapLayers()
               ext = poly_layer.extent()
               QMessageBox.about(self, "LAYER LOADED!",
                   "Pol2 GeoPackage loaded\nVertices (entrada): {}\nExtensao X: [{:.1f}, {:.1f}]  Y: [{:.1f}, {:.1f}]".format(
                       raw_layer.featureCount(),
                       ext.xMinimum(), ext.xMaximum(), ext.yMinimum(), ext.yMaximum()))
             else:
               QMessageBox.about(self, "LAYER NOT LOADED",
                   "Pol2: menos de 3 pontos validos, nao foi possivel montar o poligono")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Pol2 GeoPackage NOT loaded")

    def ogrPol3Input(self):
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           raw_layer = QgsVectorLayer(path[0], 'polshot', 'ogr')
           if raw_layer.isValid():
             poly_layer = self.toPolygonLayer(raw_layer, 'polshot')
             if poly_layer:
               self.replaceLayerInLay('polshot', poly_layer)
               self.polygonSources['polshot'] = {'path': path[0], 'kind': 'ogr'}
               self._saveParams()
               self.actShowPolShotLayer.setChecked(True)
               self.showVisibleMapLayers()
               ext = poly_layer.extent()
               QMessageBox.about(self, "LAYER LOADED!",
                   "Polshot GeoPackage loaded\nVertices (entrada): {}\nExtensao X: [{:.1f}, {:.1f}]  Y: [{:.1f}, {:.1f}]".format(
                       raw_layer.featureCount(),
                       ext.xMinimum(), ext.xMaximum(), ext.yMinimum(), ext.yMaximum()))
             else:
               QMessageBox.about(self, "LAYER NOT LOADED",
                   "Polshot: menos de 3 pontos validos, nao foi possivel montar o poligono")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Polshot GeoPackage NOT loaded")

    def ogrRingFenceInput(self):
        """ Layers > GeoPackage > Ring Fence -- a polygon boundary
        (e.g. an exclusion/safety perimeter around the survey area),
        same idea as Node Polygon/Shot Polygon: goes through
        toPolygonLayer so a GeoPackage already holding a closed polygon
        passes through as-is. """
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           raw_layer = QgsVectorLayer(path[0], 'ringfence', 'ogr')
           if raw_layer.isValid():
             poly_layer = self.toPolygonLayer(raw_layer, 'ringfence')
             if poly_layer:
               self.replaceLayerInLay('ringfence', poly_layer)
               self.actShowRingFenceLayer.setChecked(True)
               self.showVisibleMapLayers()
               QMessageBox.about(self, "LAYER LOADED!", "Ring Fence GeoPackage loaded")
             else:
               QMessageBox.about(self, "LAYER NOT LOADED",
                   "Ring Fence: menos de 3 pontos validos, nao foi possivel montar o poligono")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Ring Fence GeoPackage NOT loaded")

    def ogrObsSurfInput(self):
        """ Layers > GeoPackage > Obstrucoes Superficie -- point layer
        (surface obstructions: platforms, buoys, wrecks, etc.), loaded
        as-is like Nodes/Shots -- no polygon construction needed. """
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           layer = QgsVectorLayer(path[0], 'obs_surf', 'ogr')
           if layer.isValid():
             self.replaceLayerInLay('obs_surf', layer)
             self.actShowObsSurfLayer.setChecked(True)
             self.showVisibleMapLayers()
             QMessageBox.about(self, "LAYER LOADED!", "Obstrucoes Superficie GeoPackage loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Obstrucoes Superficie GeoPackage NOT loaded")

    def ogrObsSubsurfInput(self):
        """ Layers > GeoPackage > Obstrucoes Subsuperficie -- subsurface
        obstructions (pipelines, cables, wellheads, etc.), which can be
        EITHER points or lines depending on the source file -- loaded
        as-is either way (see showVisibleMapLayers, which picks the
        matching symbol type at render time). """
        path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if path[0]:
           layer = QgsVectorLayer(path[0], 'obs_subsurf', 'ogr')
           if layer.isValid():
             self.replaceLayerInLay('obs_subsurf', layer)
             self.actShowObsSubsurfLayer.setChecked(True)
             self.showVisibleMapLayers()
             QMessageBox.about(self, "LAYER LOADED!", "Obstrucoes Subsuperficie GeoPackage loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Obstrucoes Subsuperficie GeoPackage NOT loaded")

    def txtNodesInput(self):
       path = QFileDialog.getOpenFileName(self, 'Open file',
           os.path.join(self.input_dir, ASCII_DEFAULT_FILENAMES['nodes']),
           ASCII_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
       if path[0]:
         filename = "file://"+path[0]
         uri=filename+"?delimiter=%s&crs=%s&spatialIndex=yes&LField=%s&SField=%s&xField=%s&yField=%s" % ("  ", self._crsParam(), "L", "S", "X", "Y")
         layer = QgsVectorLayer(uri, "nodes", "delimitedtext")
         if layer.isValid():
             self.replaceLayerInLay('nodes', layer)
             self.actShowNodesLayer.setChecked(True)
             self.showVisibleMapLayers()
             self._resolveNodesGeometry("LAYER LOADED!")
             QMessageBox.about(self, "LAYER LOADED!", "Nodes txt layer  loaded")
         else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Nodes txt-delimited NOT loaded")

    def txtShotsInput(self):
       path = QFileDialog.getOpenFileName(self, 'Open file',
           os.path.join(self.input_dir, ASCII_DEFAULT_FILENAMES['shots']),
           ASCII_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
       if path[0]:
           filename = "file://"+path[0]   
           uri=filename+"?delimiter=%s&crs=%s&spatialIndex=yes&LField=%s&SField=%s&xField=%s&yField=%s" % ("  ", self._crsParam(), "L", "S", "X", "Y")
           layer = QgsVectorLayer(uri, "shots", "delimitedtext")
           if layer.isValid():
             self.replaceLayerInLay('shots', layer)
             self.actShowShotsLayer.setChecked(True)
             self.showVisibleMapLayers()
             self._resolveShotsGeometry("LAYER LOADED!")
             QMessageBox.about(self, "LAYER LOADED!", "Shots txt layer  loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Shots txt-delimited NOT loaded")

    def txtSailInput(self):
       path = QFileDialog.getOpenFileName(self, 'Open file', self.input_dir, options=QFileDialog.DontUseNativeDialog)
       if path[0]:
           filename = "file://"+path[0]   
           uri=filename+"?delimiter=%s&crs=%s&spatialIndex=yes&LField=%s&SField=%s&xField=%s&yField=%s" % ("  ", self._crsParam(), "L", "S", "X", "Y")
           layer = QgsVectorLayer(uri, "sail", "delimitedtext")
           if layer.isValid():
             self.replaceLayerInLay('sail', layer)
             self.actShowSailLayer.setChecked(True)
             self.showVisibleMapLayers()
             self.sailAzimuth, self.sailDx, self.sailDy = self._askLineGeometry("sail lines", "LAYER LOADED!")
             QMessageBox.about(self, "LAYER LOADED!", "Sail txt layer  loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Sail txt-delimited NOT loaded")

    def txtGridInput(self):
       path = QFileDialog.getOpenFileName(self, 'Open file', self.input_dir, options=QFileDialog.DontUseNativeDialog)
       if path[0]:
           filename = "file://"+path[0]   
           uri=filename+"?delimiter=%s&crs=%s&spatialIndex=yes&LField=%s&SField=%s&xField=%s&yField=%s" % ("  ", self._crsParam(), "L", "S", "X", "Y")
           layer = QgsVectorLayer(uri, "grid", "delimitedtext")
           if layer.isValid():
             self.replaceLayerInLay('grid', layer)
             self.actShowGridLayer.setChecked(True)
             self.showVisibleMapLayers()
             QMessageBox.about(self, "LAYER LOADED!", "Grid txt layer  loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Grid txt-delimited NOT loaded")




    def txtPol2Input(self):
       path = QFileDialog.getOpenFileName(self, 'Open file',
           os.path.join(self.input_dir, ASCII_DEFAULT_FILENAMES['pol2']),
           ASCII_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
       if path[0]:
           filename = "file://"+path[0]   
           uri=filename+"?delimiter=%s&crs=%s&spatialIndex=yes&LField=%s&SField=%s&xField=%s&yField=%s" % ("  ", self._crsParam(), "L", "S", "X", "Y")
           raw_layer = QgsVectorLayer(uri, "pol2", "delimitedtext")
           if raw_layer.isValid():
             poly_layer = self.toPolygonLayer(raw_layer, 'pol2')
             if poly_layer:
               self.replaceLayerInLay('pol2', poly_layer)
               self.polygonSources['pol2'] = {'path': path[0], 'kind': 'txt'}
               self._saveParams()
               self.actShowPolNodeLayer.setChecked(True)
               self.showVisibleMapLayers()
               ext = poly_layer.extent()
               QMessageBox.about(self, "LAYER LOADED!",
                   "Pol2 txt layer loaded\nVertices (entrada): {}\nExtensao X: [{:.1f}, {:.1f}]  Y: [{:.1f}, {:.1f}]".format(
                       raw_layer.featureCount(),
                       ext.xMinimum(), ext.xMaximum(), ext.yMinimum(), ext.yMaximum()))
             else:
               QMessageBox.about(self, "LAYER NOT LOADED",
                   "Pol2: menos de 3 pontos validos, nao foi possivel montar o poligono")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Pol2 txt-delimited NOT loaded")

    def txtPol3Input(self):
       path = QFileDialog.getOpenFileName(self, 'Open file',
           os.path.join(self.input_dir, ASCII_DEFAULT_FILENAMES['polshot']),
           ASCII_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
       if path[0]:
           filename = "file://"+path[0]   
           uri=filename+"?delimiter=%s&crs=%s&spatialIndex=yes&LField=%s&SField=%s&xField=%s&yField=%s" % ("  ", self._crsParam(), "L", "S", "X", "Y")
           raw_layer = QgsVectorLayer(uri, "polshot", "delimitedtext")
           if raw_layer.isValid():
             poly_layer = self.toPolygonLayer(raw_layer, 'polshot')
             if poly_layer:
               self.replaceLayerInLay('polshot', poly_layer)
               self.polygonSources['polshot'] = {'path': path[0], 'kind': 'txt'}
               self._saveParams()
               self.actShowPolShotLayer.setChecked(True)
               self.showVisibleMapLayers()
               ext = poly_layer.extent()
               QMessageBox.about(self, "LAYER LOADED!",
                   "Polshot txt layer loaded\nVertices (entrada): {}\nExtensao X: [{:.1f}, {:.1f}]  Y: [{:.1f}, {:.1f}]".format(
                       raw_layer.featureCount(),
                       ext.xMinimum(), ext.xMaximum(), ext.yMinimum(), ext.yMaximum()))
             else:
               QMessageBox.about(self, "LAYER NOT LOADED",
                   "Polshot: menos de 3 pontos validos, nao foi possivel montar o poligono")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Polshot txt-delimited NOT loaded")

    def rasterBathymetry(self):
       path = QFileDialog.getOpenFileName(self, 'Open file', self._gpkgInDir(), options=QFileDialog.DontUseNativeDialog)
       if path[0]:
           layer = QgsRasterLayer(path[0], "bathymetry")
           if layer.isValid():
             lay.append(layer)
             self.layerOrigin['bathymetry'] = self._originTagForPath(path[0])
             QMessageBox.about(self, "LAYER LOADED!", "Bathymetry raster layer loaded")
           else:
             QMessageBox.about(self, "LAYER NOT LOADED", "Bathymetry raster NOT loaded")

    def closeEvent(self, event):

        reply = QMessageBox.question(self, 'Message',
            "Are you sure to quit?", QMessageBox.Yes | 
            QMessageBox.No, QMessageBox.No)

        if reply == QMessageBox.Yes:
            event.accept()
        else:
            event.ignore()        

    def _setBlocoAsActiveLayer(self, layer):
        """Make Bloco the active/current layer when the app exposes a
        QGIS layer-tree view. Safe no-op for builds without a layer tree."""
        try:
            layer_tree = self.project.instance().layerTreeRoot()
            node = layer_tree.findLayer(layer.id())
            if node is not None:
                node.setItemVisibilityChecked(True)
            layer_view = getattr(self, 'layerTreeView', None)
            if layer_view is not None:
                layer_view.setCurrentLayer(layer)
        except Exception:
            pass

    def showLayer(self):
        self._saveParams()
        self.showVisibleMapLayers()

    def toggleMenu(self, state):
        self.viewStatusbar = bool(state)
        self._saveParams()
        if state:
            self.statusbar.show()
        else:
            self.statusbar.hide()

    def tool_pan(self):
        self.map_canvas.setMapTool(self.tool_pan)
        self.actionPan.setChecked(True)

    def zoom_in(self):
        self.map_canvas.setMapTool(self.tool_zoomin)
        self.actionZoomin.setChecked(True)

    def zoomExtent(self):
        self.map_canvas.zoomToFullExtent()

    def zoomOut(self):
        self.map_canvas.zoomOut()

    def setInfoMode(self):
        self.map_canvas.setMapTool(self.tool_info)

    def _execEditSelectionMenu(self, global_pos):
        """ Shows the Move/Delete/Info/Deselect quick menu for the
        current Edit selection at global_pos (a QPoint in screen/global
        coordinates). Returns True if it was shown (there was a
        selection to act on) -- callers fall back to their own default
        menu when this returns False. Shared by contextMenuEvent (right-
        click on the window in general) and showMapContextMenu
        (right-click on the map canvas specifically) so both show
        exactly the same menu. """
        if not self.editSelectedFids:
            return False
        n = len(self.editSelectedFids)
        cmenu = QMenu(self)
        moveAct = cmenu.addAction("Move Selected (%d point(s))" % n)
        deleteAct = cmenu.addAction("Delete Selected (%d point(s))" % n)
        cmenu.addSeparator()
        infoAct = cmenu.addAction("Info: %d point(s) selected" % n)
        deselectAct = cmenu.addAction("Deselect All")
        action = cmenu.exec_(global_pos)
        if action == moveAct:
            self.editMoveMode()
        elif action == deleteAct:
            self.deleteEditSelection()
        elif action == infoAct:
            QMessageBox.information(self, "Edit",
                "%d point(s) selected in '%s'." % (n, self.editActiveLayer))
        elif action == deselectAct:
            self.clearEditSelection()
        return True

    def _execDefaultContextMenu(self, global_pos):
        """ The generic (New/Open/Quit) context menu, shown wherever
        _execEditSelectionMenu didn't apply (no active Edit selection). """
        cmenu = QMenu(self)
        newAct = cmenu.addAction("New")
        opnAct = cmenu.addAction("Open")
        quitAct = cmenu.addAction("Quit")
        action = cmenu.exec_(global_pos)
        if action == quitAct:
            qApp.quit()

    def showMapContextMenu(self, pos):
        """ SLOT for map_canvas.customContextMenuRequested -- right-click
        anywhere ON THE MAP CANVAS itself (pos is in canvas-local
        coordinates). See the note where this is connected, in initUI,
        for why this is needed in addition to contextMenuEvent below. """
        # while drawing a Select Area polygon the right click CLOSES the
        # polygon (see PolygonDrawTool) -- no menu on top of that (the
        # New/Open/Quit menu here made it easy to quit by accident)
        if self.map_canvas.mapTool() is getattr(self, 'tool_area_polygon', None):
            return
        global_pos = self.map_canvas.mapToGlobal(pos)
        if not self._execEditSelectionMenu(global_pos):
            self._execDefaultContextMenu(global_pos)

    def contextMenuEvent(self, event):
        """ Right-click anywhere else in the main window (menu bar/
        toolbar chrome, empty areas -- NOT the map canvas, which has its
        own handler above since Qt doesn't bubble the event up to here
        from it). """
        global_pos = self.mapToGlobal(event.pos())
        if not self._execEditSelectionMenu(global_pos):
            self._execDefaultContextMenu(global_pos)

    def keyPressEvent(self, e):
        """ Esc no longer quits the app (it asked "Are you sure to
        quit?" whenever Esc reached the main window, e.g. to leave a map
        tool): it cancels a Select Area polygon being drawn, else goes
        back to the Pan tool. Quit: Ctrl+Q, the Exit button or the
        window's X. """
        if e.key() == Qt.Key_Escape:
            poly = getattr(self, 'tool_area_polygon', None)
            if poly is not None and self.map_canvas.mapTool() is poly and poly.points:
                poly._reset()
            elif hasattr(self, 'actionPan'):
                self.actionPan.trigger()
            return
        QMainWindow.keyPressEvent(self, e)

    def colorDialog(self):

        col = QColorDialog.getColor()

        if col.isValid():
#            self.frame.setStyleSheet("QWidget { background-color: %s }"
#                % col.name())

          self.map_canvas.setCanvasColor(QColor(col))

    def _readCMPHeader(self, path):
        """ Read just the metadata header of a CMP cache file (binary
        format): returns (extent, max_offset, count) where extent is
        (xmin,xmax,ymin,ymax) or None, max_offset is a float or None, and
        count is the number of pair records in the file (computed from
        the file size -- no need to scan the records). Returns
        (None, None, 0) on any read error or if the file isn't a
        recognized CMP cache file. """
        try:
            with open(path, 'rb') as f:
                magic = f.read(len(CMP_MAGIC))
                if magic != CMP_MAGIC:
                    return None, None, 0
                header_bytes = f.read(CMP_HEADER_SIZE)
                if len(header_bytes) < CMP_HEADER_SIZE:
                    return None, None, 0
                xmin, xmax, ymin, ymax, max_offset = struct.unpack(CMP_HEADER_FMT, header_bytes)
            total_size = os.path.getsize(path)
            data_size = total_size - len(CMP_MAGIC) - CMP_HEADER_SIZE
            count = max(0, data_size // CMP_RECORD_SIZE)
            return (xmin, xmax, ymin, ymax), max_offset, count
        except Exception:
            return None, None, 0

    def _paramsFilePath(self):
        return os.path.join(curr_dir, PARAMS_FILENAME)

    def _paramNumber(self, params, key):
        """ Return params[key] if it's a plain number (int/float, not
        bool -- isinstance(True, int) is True in Python, so bool needs
        excluding explicitly), else None. """
        val = params.get(key)
        if isinstance(val, (int, float)) and not isinstance(val, bool):
            return val
        return None

    def _paramFilename(self, params, key):
        """ Return params[key] as a safe bare filename (no path
        separators -- os.path.basename strips any directory component
        someone might have put in the params file, so this can never be
        used to write outside output_dir), or None if missing/blank. """
        val = params.get(key)
        if not isinstance(val, str):
            return None
        name = os.path.basename(val.strip())
        return name if name else None

    def _paramColor(self, params, key):
        """ Return params[key] (a "#rrggbb" hex string, as saved by
        _saveParams via QColor.name()) as a QColor, or None if missing/
        not a valid color. """
        val = params.get(key)
        if not isinstance(val, str):
            return None
        col = QColor(val)
        return col if col.isValid() else None

    def _loadParams(self):
        """ Load persisted settings (input_dir/output_dir, the nodes/
        shots include-boundary defaults, the Nodes/Shots Grid (Design)
        defaults, and the Survey Report parameters) from the JSON params
        file next to mapMenu.py, if it
        exists. Any missing/invalid key, or a folder that no longer
        exists on disk, is silently left at its default -- this is
        best-effort, never fatal: a missing or corrupt params file just
        means the app starts with the same defaults it always had. """
        path = self._paramsFilePath()
        if not os.path.isfile(path):
            return
        try:
            with open(path, 'r') as f:
                params = json.load(f)
        except Exception:
            return
        last = params.get('last_project')
        self._lastProjectAtStartup = last if isinstance(last, str) and last.strip() else None
        self._applyParams(params)

    def _applyParams(self, params):
        """ Apply a params dict (this app's own settings JSON, whether
        loaded from the default file at startup by _loadParams, or from
        an arbitrary "project" file via File > Open Project) onto self.
        Shared by both so a saved project's file is read exactly the
        same way the app's own settings are. Any missing/invalid key
        just leaves the current value untouched -- best-effort, same as
        _loadParams' own doc above. """
        in_dir = params.get('input_dir')
        if in_dir and os.path.isdir(in_dir):
            self.input_dir = in_dir

        out_dir = params.get('output_dir')
        if out_dir and os.path.isdir(out_dir):
            self.output_dir = out_dir

        # logo/icon of this project (see _applyLogoSettings); a JSON
        # without them keeps the defaults
        # (always re-applied: even with no "logo"/"icon" keys, the images
        # in this project's working folder are looked up)
        logo = params.get('logo')
        icon = params.get('icon')
        if isinstance(logo, str) and logo.strip():
            self.logoSetting = logo.strip()
        if isinstance(icon, str) and icon.strip():
            self.iconSetting = icon.strip()
        self._applyLogoSettings()

        # 'snaps_dir' (if present in an older/other saved params file) is
        # intentionally NOT read back here -- see the note on
        # self.snapsDir in __init__. Snapshots always follow output_dir,
        # set right above.

        crs = params.get('project_crs')
        if isinstance(crs, str) and crs and QgsCoordinateReferenceSystem(crs).isValid():
            self.projectCRS = crs

        if isinstance(params.get('nodes_include_boundary'), bool):
            self.nodesIncludeBoundary = params['nodes_include_boundary']

        if isinstance(params.get('shots_include_boundary'), bool):
            self.shotsIncludeBoundary = params['shots_include_boundary']

        val = self._paramNumber(params, 'nodes_design_dx')
        if val is not None and val > 0:
            self.nodesDesignDx = val

        val = self._paramNumber(params, 'nodes_design_dy')
        if val is not None and val > 0:
            self.nodesDesignDy = val

        val = self._paramNumber(params, 'nodes_design_azimuth')
        if val is not None and 0.0 <= val < 360.0:
            self.nodesDesignAzimuth = val

        val = self._paramNumber(params, 'nodes_design_start_line')
        if val is not None and val >= 1:
            self.nodesDesignStartLine = int(val)

        val = self._paramNumber(params, 'nodes_design_start_station')
        if val is not None and val >= 1:
            self.nodesDesignStartStation = int(val)

        if isinstance(params.get('nodes_design_stagger'), bool):
            self.nodesDesignStagger = params['nodes_design_stagger']

        name = self._paramFilename(params, 'nodes_output_filename')
        if name:
            self.nodesOutputFilename = name

        val = self._paramNumber(params, 'shots_design_dx')
        if val is not None and val > 0:
            self.shotsDesignDx = val

        val = self._paramNumber(params, 'shots_design_dy')
        if val is not None and val > 0:
            self.shotsDesignDy = val

        val = self._paramNumber(params, 'shots_design_azimuth')
        if val is not None and 0.0 <= val < 360.0:
            self.shotsDesignAzimuth = val

        val = self._paramNumber(params, 'shots_design_start_line')
        if val is not None and val >= 1:
            self.shotsDesignStartLine = int(val)

        val = self._paramNumber(params, 'shots_design_start_station')
        if val is not None and val >= 1:
            self.shotsDesignStartStation = int(val)

        val = self._paramNumber(params, 'shots_design_n_sources')
        if val is not None and 1 <= val <= 6:
            self.shotsDesignNSources = int(val)

        if isinstance(params.get('shots_design_use_halo'), bool):
            self.shotsDesignUseHalo = params['shots_design_use_halo']

        if isinstance(params.get('shots_design_stagger'), bool):
            self.shotsDesignStagger = params['shots_design_stagger']

        name = self._paramFilename(params, 'shots_output_filename')
        if name:
            self.shotsOutputFilename = name

        # Survey Report: vessel speed/turn time (used in the time
        # calculations) and max offset/record length/sample rate (design
        # specs shown in the report)
        val = self._paramNumber(params, 'survey_vessel_speed')
        if val is not None and val > 0:
            self.surveyVesselSpeed = val

        val = self._paramNumber(params, 'survey_turn_time')
        if val is not None and val >= 0:
            self.surveyTurnTime = val

        val = self._paramNumber(params, 'survey_max_offset')
        if val is not None and val > 0:
            self.surveyMaxOffset = val

        val = self._paramNumber(params, 'survey_record_length')
        if val is not None and val > 0:
            self.surveyRecordLength = val

        val = self._paramNumber(params, 'survey_sample_rate')
        if val is not None and val > 0:
            self.surveySampleRate = val

        name = self._paramFilename(params, 'survey_report_filename')
        if name:
            self.surveyReportFilename = name

        # Vessel Operations Simulation parameters
        val = self._paramNumber(params, 'sim_obn_speed')
        if val is not None and val > 0:
            self.simObnSpeed = val

        for key, attr in (('sim_deploy_offset', 'simDeployOffset'),
                          ('sim_recovery_offset', 'simRecoveryOffset')):
            val = self._paramNumber(params, key)
            if val is not None and val > 0:
                setattr(self, attr, val)

        val = self._paramNumber(params, 'sim_lines_before_shoot')
        if val is not None and val >= 1:
            self.simLinesBeforeShoot = int(val)

        val = self._paramNumber(params, 'sim_max_soak_hours')
        if val is not None and val > 0:
            self.simMaxSoakHours = val

        val = self._paramNumber(params, 'sim_obn_lines_per_pass')
        if val is not None and val >= 1:
            self.simObnLinesPerPass = int(val)

        val = self._paramNumber(params, 'sim_recovery_speed')
        if val is not None and val > 0:
            self.simRecoverySpeed = val

        val = self._paramNumber(params, 'sim_pickup_min_per_node')
        if val is not None and val >= 0:
            self.simPickupMinPerNode = val

        val = self._paramNumber(params, 'sim_obn_turn_min')
        if val is not None and val >= 0:
            self.simObnTurnMin = val
        for key in ('pol2', 'polshot'):
            src = params.get('%s_source' % key)
            if isinstance(src, dict) and src.get('path') and src.get('kind') in ('txt', 'ogr'):
                self.polygonSources[key] = {'path': src['path'], 'kind': src['kind']}
        if isinstance(params.get('last_fold_path'), str) and params['last_fold_path']:
            self.lastFoldPath = params['last_fold_path']
        if isinstance(params.get('last_report_path'), str) and params['last_report_path']:
            self.lastReportPath = params['last_report_path']
        cmeta = params.get('cmp_cache')
        if isinstance(cmeta, dict) and isinstance(cmeta.get('path'), str):
            self.cmpCacheMeta = dict(cmeta)
        dlp = params.get('design_layer_paths')
        if isinstance(dlp, dict):
            for key in ('nodes', 'shots', 'sail'):
                meta = dlp.get(key)
                if isinstance(meta, dict) and isinstance(meta.get('path'), str):
                    self.designLayerPaths[key] = dict(meta)
        if isinstance(params.get('sim_alternate_lines'), bool):
            self.simAlternateLines = params['sim_alternate_lines']
        val = self._paramNumber(params, 'survey_standby_pct')
        if val is not None and val >= 0:
            self.surveyStandbyPct = val

        mode = params.get('sim_recovery_mode')
        if mode in dict(SIM_RECOVERY_MODES):
            self.simRecoveryMode = mode

        # Layer Preferences: nodes/shots/sail color+size, pol2/polshot/
        # halo polygon outline color+width, fold/azimuth map opacity and
        # color-legend visibility
        col = self._paramColor(params, 'nodes_color')
        if col:
            self.nodesColor = col
        val = self._paramNumber(params, 'nodes_size')
        if val is not None and val > 0:
            self.nodesSize = val
        val = self._paramNumber(params, 'nodes_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.nodesOpacity = val

        col = self._paramColor(params, 'shots_color')
        if col:
            self.shotsColor = col
        val = self._paramNumber(params, 'shots_size')
        if val is not None and val > 0:
            self.shotsSize = val
        val = self._paramNumber(params, 'shots_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.shotsOpacity = val

        col = self._paramColor(params, 'sail_color')
        if col:
            self.sailColor = col
        val = self._paramNumber(params, 'sail_size')
        if val is not None and val > 0:
            self.sailSize = val
        val = self._paramNumber(params, 'sail_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.sailOpacity = val

        col = self._paramColor(params, 'pol_node_color')
        if col:
            self.polNodeColor = col
        val = self._paramNumber(params, 'pol_node_outline_width')
        if val is not None and val > 0:
            self.polNodeOutlineWidth = val
        val = self._paramNumber(params, 'pol_node_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.polNodeOpacity = val

        col = self._paramColor(params, 'pol_shot_color')
        if col:
            self.polShotColor = col
        val = self._paramNumber(params, 'pol_shot_outline_width')
        if val is not None and val > 0:
            self.polShotOutlineWidth = val
        val = self._paramNumber(params, 'pol_shot_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.polShotOpacity = val

        col = self._paramColor(params, 'halo_color')
        if col:
            self.haloColor = col
        val = self._paramNumber(params, 'halo_outline_width')
        if val is not None and val > 0:
            self.haloOutlineWidth = val
        val = self._paramNumber(params, 'halo_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.haloOpacity = val

        col = self._paramColor(params, 'ringfence_color')
        if col:
            self.ringFenceColor = col
        val = self._paramNumber(params, 'ringfence_outline_width')
        if val is not None and val > 0:
            self.ringFenceOutlineWidth = val
        val = self._paramNumber(params, 'ringfence_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.ringFenceOpacity = val

        col = self._paramColor(params, 'obs_surf_color')
        if col:
            self.obsSurfColor = col
        val = self._paramNumber(params, 'obs_surf_size')
        if val is not None and val > 0:
            self.obsSurfSize = val
        val = self._paramNumber(params, 'obs_surf_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.obsSurfOpacity = val

        col = self._paramColor(params, 'obs_subsurf_color')
        if col:
            self.obsSubsurfColor = col
        val = self._paramNumber(params, 'obs_subsurf_size')
        if val is not None and val > 0:
            self.obsSubsurfSize = val
        val = self._paramNumber(params, 'obs_subsurf_width')
        if val is not None and val > 0:
            self.obsSubsurfWidth = val
        val = self._paramNumber(params, 'obs_subsurf_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.obsSubsurfOpacity = val

        val = self._paramNumber(params, 'fold_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.foldOpacity = val

        if params.get('area_select_mode') in ('rect', 'circle', 'polygon'):
            self.areaSelectMode = params['area_select_mode']

        val = self._paramNumber(params, 'fold_bin_x')
        if val is not None and val > 0:
            self.foldBinX = float(val)
        val = self._paramNumber(params, 'fold_bin_y')
        if val is not None and val > 0:
            self.foldBinY = float(val)

        if isinstance(params.get('fold_legend_visible'), bool):
            self.foldLegendVisible = params['fold_legend_visible']

        if isinstance(params.get('fold_show_grid'), bool):
            self.foldShowGrid = params['fold_show_grid']

        if params.get('fold_range_mode') in [m for m, _ in FOLD_RANGE_MODES]:
            self.foldRangeMode = params['fold_range_mode']
        for key, attr in (('fold_range_min', 'foldRangeMin'), ('fold_range_max', 'foldRangeMax'),
                          ('fold_range_step', 'foldRangeStep')):
            val = self._paramNumber(params, key)
            if val is not None:
                setattr(self, attr, float(val))
        if isinstance(params.get('fold_scale_reverse'), bool):
            self.foldScaleReverse = params['fold_scale_reverse']

        # fold_color_scale is intentionally NOT persisted -- Ctrl+B/Color
        # scale always starts back at FOLD_COLOR_SCALE_DEFAULT each time
        # the app opens, per user request.

        val = self._paramNumber(params, 'azimuth_opacity')
        if val is not None and 0.0 <= val <= 1.0:
            self.azimuthOpacity = val

        if isinstance(params.get('azimuth_legend_visible'), bool):
            self.azimuthLegendVisible = params['azimuth_legend_visible']

        shape = params.get('edit_select_shape')
        if shape in ('Point', 'Rectangle', 'Circle'):
            self.editSelectShape = shape

        # View menu: which layers/statusbar are checked
        view_bool_keys = {
            'view_statusbar': 'viewStatusbar',
            'view_nodes_layer': 'viewNodesLayer',
            'view_shots_layer': 'viewShotsLayer',
            'view_sail_layer': 'viewSailLayer',
            'view_grid_layer': 'viewGridLayer',
            'view_bloco_layer': 'viewBlocoLayer',
            'view_pol_node_layer': 'viewPolNodeLayer',
            'view_pol_shot_layer': 'viewPolShotLayer',
            'view_halo_layer': 'viewHaloLayer',
            'view_ringfence_layer': 'viewRingFenceLayer',
            'view_obs_surf_layer': 'viewObsSurfLayer',
            'view_obs_subsurf_layer': 'viewObsSubsurfLayer',
            'view_raster_bathy_layer': 'viewRasterBathyLayer',
            'view_fold_layer': 'viewFoldLayer',
            'view_azimuth_layer': 'viewAzimuthLayer',
        }
        for param_key, attr_name in view_bool_keys.items():
            if isinstance(params.get(param_key), bool):
                setattr(self, attr_name, params[param_key])

        # View > Layer Order... -- validate against the known keys so a
        # stale/foreign params file can't sneak in a bogus layer key;
        # any known key missing from a saved list is appended at the end
        # (covers a params file saved before this feature existed, or
        # before a new layer type was added).
        raw_order = params.get('layer_order')
        if isinstance(raw_order, list):
            cleaned = []
            for k in raw_order:
                if k in LAYER_ORDER_LABELS and k not in cleaned:
                    cleaned.append(k)
            for k in LAYER_ORDER_KEYS:
                if k not in cleaned:
                    cleaned.append(k)
            self.layerOrder = cleaned

    def _saveParams(self):
        """ Persist input_dir/output_dir, the nodes/shots include-boundary
        defaults, the Nodes/Shots Grid (Design) defaults, the Survey
        Report parameters, and all Layer Preferences (colors/sizes/
        widths/opacities/legend visibility) to the JSON params file so
        they survive across app restarts.
        Best-effort: a write failure (e.g. read-only folder) is reported
        but never blocks the setting change itself -- the new value is
        still used for the rest of this session.

        If a project is currently open (File > Open Project / Save
        Project As -- self.currentProjectPath), that project's own
        .json is ALSO updated with the same content, so it stays in
        sync automatically: any change made while a project is open
        (Design defaults, CRS, directories, Survey Report params,
        Layer Preferences, View...) used to only reach the app's own
        default settings file, leaving the open project's file stale
        until the user remembered to Save Project As again -- which is
        why, e.g., the Shooting Diagram could show different numbers
        after reopening a project than what was last set. """
        path = self._paramsFilePath()
        params = self._buildParamsDict()
        # the app's own settings file also remembers which project is
        # open, so the next start reopens it (see _openLastProject);
        # the project's own .json doesn't need that key
        app_params = dict(params)
        app_params['last_project'] = getattr(self, 'currentProjectPath', None)
        try:
            with open(path, 'w') as f:
                json.dump(app_params, f, indent=2)
        except Exception as e:
            QMessageBox.warning(self, "Parameters",
                "A opcao foi alterada para esta sessao, mas nao foi possivel "
                "salvar em disco (%s): %s" % (path, str(e)))

        if getattr(self, 'currentProjectPath', None):
            try:
                with open(self.currentProjectPath, 'w') as f:
                    json.dump(params, f, indent=2)
            except Exception as e:
                QMessageBox.warning(self, "Parameters",
                    "A opcao foi alterada para esta sessao, mas nao foi possivel "
                    "atualizar o projeto aberto (%s): %s" % (self.currentProjectPath, str(e)))

    def _buildParamsDict(self):
        """ Build the same params dict _saveParams writes to the app's
        own settings file -- shared with File > Save Project (As), which
        writes it to a user-chosen path instead, as a portable snapshot
        of one project's settings (CRS, input/output folders, Design
        defaults, Survey Report parameters, Layer Preferences, View
        checkboxes). """
        params = {
            'logo': self.logoSetting,
            'icon': self.iconSetting,
            'input_dir': self.input_dir,
            'output_dir': self.output_dir,
            'snaps_dir': self.snapsDir,
            'project_crs': self.projectCRS,
            'nodes_include_boundary': self.nodesIncludeBoundary,
            'shots_include_boundary': self.shotsIncludeBoundary,
            'nodes_design_dx': self.nodesDesignDx,
            'nodes_design_dy': self.nodesDesignDy,
            'nodes_design_azimuth': self.nodesDesignAzimuth,
            'nodes_design_start_line': self.nodesDesignStartLine,
            'nodes_design_start_station': self.nodesDesignStartStation,
            'nodes_design_stagger': self.nodesDesignStagger,
            'nodes_output_filename': self.nodesOutputFilename,
            'shots_design_dx': self.shotsDesignDx,
            'shots_design_dy': self.shotsDesignDy,
            'shots_design_azimuth': self.shotsDesignAzimuth,
            'shots_design_start_line': self.shotsDesignStartLine,
            'shots_design_start_station': self.shotsDesignStartStation,
            'shots_design_n_sources': self.shotsDesignNSources,
            'shots_design_use_halo': self.shotsDesignUseHalo,
            'shots_design_stagger': self.shotsDesignStagger,
            'shots_output_filename': self.shotsOutputFilename,
            'survey_vessel_speed': self.surveyVesselSpeed,
            'survey_turn_time': self.surveyTurnTime,
            'survey_max_offset': self.surveyMaxOffset,
            'survey_record_length': self.surveyRecordLength,
            'survey_sample_rate': self.surveySampleRate,
            'survey_report_filename': self.surveyReportFilename,
            'sim_obn_speed': self.simObnSpeed,
            'sim_lines_before_shoot': self.simLinesBeforeShoot,
            'sim_deploy_offset': self.simDeployOffset,
            'sim_recovery_offset': self.simRecoveryOffset,
            'sim_max_soak_hours': self.simMaxSoakHours,
            'sim_obn_lines_per_pass': self.simObnLinesPerPass,
            'sim_recovery_mode': self.simRecoveryMode,
            'sim_recovery_speed': self.simRecoverySpeed,
            'sim_pickup_min_per_node': self.simPickupMinPerNode,
            'sim_obn_turn_min': self.simObnTurnMin,
            'pol2_source': self.polygonSources.get('pol2'),
            'polshot_source': self.polygonSources.get('polshot'),
            'last_fold_path': self.lastFoldPath,
            'design_layer_paths': self.designLayerPaths,
            'last_report_path': self.lastReportPath,
            'cmp_cache': self.cmpCacheMeta,
            'sim_alternate_lines': self.simAlternateLines,
            'survey_standby_pct': self.surveyStandbyPct,
            'nodes_color': self.nodesColor.name(),
            'nodes_size': self.nodesSize,
            'nodes_opacity': self.nodesOpacity,
            'shots_color': self.shotsColor.name(),
            'shots_size': self.shotsSize,
            'shots_opacity': self.shotsOpacity,
            'sail_color': self.sailColor.name(),
            'sail_size': self.sailSize,
            'sail_opacity': self.sailOpacity,
            'pol_node_color': self.polNodeColor.name(),
            'pol_node_outline_width': self.polNodeOutlineWidth,
            'pol_node_opacity': self.polNodeOpacity,
            'pol_shot_color': self.polShotColor.name(),
            'pol_shot_outline_width': self.polShotOutlineWidth,
            'pol_shot_opacity': self.polShotOpacity,
            'halo_color': self.haloColor.name(),
            'halo_outline_width': self.haloOutlineWidth,
            'halo_opacity': self.haloOpacity,
            'ringfence_color': self.ringFenceColor.name(),
            'ringfence_outline_width': self.ringFenceOutlineWidth,
            'ringfence_opacity': self.ringFenceOpacity,
            'obs_surf_color': self.obsSurfColor.name(),
            'obs_surf_size': self.obsSurfSize,
            'obs_surf_opacity': self.obsSurfOpacity,
            'obs_subsurf_color': self.obsSubsurfColor.name(),
            'obs_subsurf_size': self.obsSubsurfSize,
            'obs_subsurf_width': self.obsSubsurfWidth,
            'obs_subsurf_opacity': self.obsSubsurfOpacity,
            'fold_opacity': self.foldOpacity,
            'area_select_mode': self.areaSelectMode,
            'fold_bin_x': self.foldBinX,
            'fold_bin_y': self.foldBinY,
            'fold_legend_visible': self.foldLegendVisible,
            'fold_show_grid': self.foldShowGrid,
            'fold_range_mode': self.foldRangeMode,
            'fold_range_min': self.foldRangeMin,
            'fold_range_max': self.foldRangeMax,
            'fold_range_step': self.foldRangeStep,
            'fold_scale_reverse': self.foldScaleReverse,
            'azimuth_opacity': self.azimuthOpacity,
            'azimuth_legend_visible': self.azimuthLegendVisible,
            'edit_select_shape': self.editSelectShape,
            # View menu -- read straight off the live checkboxes rather
            # than a separate shadow attribute for each, since showLayer()
            # (the one triggered slot shared by all of them) has no way
            # to know which single one changed
            'view_statusbar': self.viewStatusbar,
            'view_nodes_layer': self.actShowNodesLayer.isChecked(),
            'view_shots_layer': self.actShowShotsLayer.isChecked(),
            'view_sail_layer': self.actShowSailLayer.isChecked(),
            'view_grid_layer': self.actShowGridLayer.isChecked(),
            'view_bloco_layer': self.actShowBlocoLayer.isChecked(),
            'view_pol_node_layer': self.actShowPolNodeLayer.isChecked(),
            'view_pol_shot_layer': self.actShowPolShotLayer.isChecked(),
            'view_halo_layer': self.actShowHaloLayer.isChecked(),
            'view_ringfence_layer': self.actShowRingFenceLayer.isChecked(),
            'view_obs_surf_layer': self.actShowObsSurfLayer.isChecked(),
            'view_obs_subsurf_layer': self.actShowObsSubsurfLayer.isChecked(),
            'view_raster_bathy_layer': self.actShowRasterBathyLayer.isChecked(),
            'view_fold_layer': self.actShowFoldLayer.isChecked(),
            'view_azimuth_layer': self.actShowAzimuthLayer.isChecked(),
            'layer_order': list(self.layerOrder),
        }
        return params

    def _clearMapForProject(self):
        """ Remove every layer and everything derived from them (CMP
        cache, fold/azimuth legends, render caches) -- used by New
        Project and Open Project, so nothing from the previous project
        stays on the map. Files on disk are never touched. """
        for key in list(LAYER_ORDER_KEYS) + [x.name() for x in list(lay)]:
            self._unloadLayer(key)
        self.layerOrigin.clear()
        self._styleCache.clear()
        self._lineCountCache.clear()
        self._zoomedLayerIds.clear()
        self.cmp_file = None
        self.cmp_max_offset = None
        self.cmp_extent = None
        self.foldRanges = []
        self.azimuthRanges = []
        self.foldDataRange = None
        self.foldLastMinOffset = None
        self.foldLastMaxOffset = None
        if getattr(self, 'foldLegendWidget', None):
            self.foldLegendWidget.hide()
        if getattr(self, 'azimuthLegendDock', None):
            self.azimuthLegendDock.hide()

    def _loadPolygonFile(self, key, path, kind):
        """ Load the node ('pol2') or shot ('polshot') polygon from a
        txt vertex list (kind 'txt') or GeoPackage ('ogr') without any
        dialog. Returns True on success. """
        if not path or not os.path.exists(path):
            return False
        if kind == 'txt':
            uri = ("file://" + path + "?delimiter=%s&crs=%s&spatialIndex=yes&LField=%s&SField=%s&xField=%s&yField=%s"
                   % ("  ", self._crsParam(), "L", "S", "X", "Y"))
            raw_layer = QgsVectorLayer(uri, key, "delimitedtext")
        else:
            raw_layer = QgsVectorLayer(path, key, 'ogr')
        if not raw_layer.isValid():
            return False
        poly_layer = self.toPolygonLayer(raw_layer, key)
        if not poly_layer:
            return False
        self.replaceLayerInLay(key, poly_layer)
        self.polygonSources[key] = {'path': path, 'kind': kind}
        return True

    def _loadProjectPolygons(self):
        """ Load ONLY this project's node and shot polygons: from the
        files recorded in the project (pol2_source/polshot_source),
        or else polnodes.txt/pol2.txt and polshots.txt/polshot.txt/
        pol3.txt (or .gpkg) found in the project's input folder, its
        GPKG_in, or the project file's folder. Returns the keys loaded. """
        loaded = []
        # accepted file names (case-insensitive), in order of preference
        fallbacks = {
            'pol2': ['polnodes.txt', 'polnode.txt', 'pol_nodes.txt', 'pol2.txt',
                     'polnodes.gpkg', 'pol2.gpkg'],
            'polshot': ['polshots.txt', 'polshot.txt', 'pol_shots.txt', 'pol3.txt',
                        'polshots.gpkg', 'polshot.gpkg'],
        }
        # where to look: the project's input folder, its GPKG_in, and the
        # folder the project .json itself is in
        folders = []
        for d in (self.input_dir, os.path.join(self.input_dir or '', GPKG_IN_SUBDIR),
                  os.path.dirname(self.currentProjectPath) if getattr(self, 'currentProjectPath', None) else None):
            if d and os.path.isdir(d) and d not in folders:
                folders.append(d)
        for key in ('pol2', 'polshot'):
            ok = False
            src = self.polygonSources.get(key)
            if src:
                ok = self._loadPolygonFile(key, src.get('path'), src.get('kind'))
            if not ok:
                for folder in folders:
                    try:
                        by_lower = {f.lower(): f for f in os.listdir(folder)}
                    except OSError:
                        continue
                    for name in fallbacks[key]:
                        real = by_lower.get(name)
                        if real and self._loadPolygonFile(
                                key, os.path.join(folder, real),
                                'ogr' if name.endswith('.gpkg') else 'txt'):
                            ok = True
                            break
                    if ok:
                        break
            if ok:
                loaded.append(key)
        self.actShowPolNodeLayer.setChecked('pol2' in loaded)
        self.actShowPolShotLayer.setChecked('polshot' in loaded)
        return loaded

    def newProject(self):
        """ File > New Project -- start a blank project in this same
        session: unloads every layer currently on the map/in the QGIS
        project (nodes/shots/sail/grid/pol2/polshot/halo/ringfence/
        obs_surf/obs_subsurf/bathymetry/fold_map/azimuth_map -- same
        per-layer cleanup as View > Layer Order... > Delete, see
        _unloadLayer) and detaches from whichever project .json file
        was open (self.currentProjectPath = None, so Save Project asks
        for a file again next time, same as before any project was
        ever opened this session). Also drops the CMP cache and the
        Fold/Azimuth Map legends, since both are meaningless once
        nodes/shots are gone.

        Deliberately does NOT touch Data/Output directory, CRS, Design
        (Nodes/Shots Grid) parameters, Survey Report settings or Layer
        Preferences (colors/sizes/etc) -- those are this session's own
        working defaults (the app's own auto-saved settings file, not
        the project .json), same as opening the app itself never
        resets them either. """
        if lay:
            reply = QMessageBox.question(self, "New Project",
                "Isso vai descarregar todas as camadas do mapa atual (Nodes, "
                "Shots, Sail, poligonos, Fold Map, etc.) e desvincular o "
                "projeto aberto. Nenhum arquivo ja salvo em disco e apagado. "
                "Deseja continuar?",
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
            if reply != QMessageBox.Yes:
                return

        self._clearMapForProject()
        self.polygonSources = {'pol2': None, 'polshot': None}
        self.lastFoldPath = None
        # this project's own generated Design layers: {'nodes'|'shots'|
        # 'sail': {'path', 'azimuth', 'dx', 'dy', 'n_sources'}} -- the
        # OUT buttons / Design output loaders use these, never another
        # project's files sitting in the same GPKG_out
        self.designLayerPaths = {}
        self.lastReportPath = None   # this project's last Survey Report (.html)
        # this project's CMP cache and the exact nodes/shots files it was
        # built from: {'path', 'max_offset', 'nodes': [file, mtime, size],
        # 'shots': [...]} -- reused automatically whenever those same
        # files are loaded again (see _tryAdoptProjectCmpCache)
        self.cmpCacheMeta = None

        self.currentProjectPath = None
        self._projectOpened = False
        self.logoSetting = LOGO_FILENAMES[0]   # no explicit logo/icon in a new project
        self.iconSetting = ICON_FILENAME
        self._applyLogoSettings()   # the previous project's client logo goes away
        self._saveParams()   # no project to reopen at the next startup

        self._updateProjectNameLabel()
        self.showVisibleMapLayers()
        self.map_canvas.refresh()
        self.statusbar.showMessage("Novo projeto iniciado.", 4000)

    def saveProject(self):
        """ File > Save Project (Ctrl+Shift+S): write the current
        settings straight to the already-open project file
        (self.currentProjectPath), with no dialog -- a quick "save now"
        for whenever you want to be sure nothing is lost (e.g. before
        stepping away, or if the program has to be closed suddenly).
        Since _saveParams() already keeps the open project's file in
        sync automatically after every change, this mostly just gives
        an explicit, immediate confirmation that it's saved -- it's
        also what you want after any change made without going through
        _saveParams (none currently, but kept for safety).
        If no project is open yet, there is nothing to save straight
        to, so this behaves exactly like Save Project As (asks for a
        file first, and that file becomes the open project from then
        on). """
        if not self.currentProjectPath:
            self.saveProjectAs()
            return
        params = self._buildParamsDict()
        try:
            with open(self.currentProjectPath, 'w') as f:
                json.dump(params, f, indent=2)
        except Exception as e:
            QMessageBox.warning(self, "Save Project",
                "Could not save project (%s): %s" % (self.currentProjectPath, str(e)))
            return
        self.statusbar.showMessage("Project saved: %s" % self.currentProjectPath, 4000)

    def saveProjectAs(self):
        """ File > Save Project As: write the current settings (CRS,
        input/output folders, Design defaults, Survey Report parameters,
        Layer Preferences, View checkboxes -- the same content as the
        app's own settings file) to a .json file chosen by the user, so
        different surveys/projects can each keep their own settings file
        to reopen later with File > Open Project. Does NOT save the
        actual layers (nodes/shots/sail/...) themselves -- just reload
        those the usual way (Layers menu) after opening the project. """
        default_dir = self.output_dir or self.input_dir or curr_dir
        path, _ = QFileDialog.getSaveFileName(self, "Save Project As",
            os.path.join(default_dir, "project.json"), "JSON (*.json)",
            options=QFileDialog.DontUseNativeDialog)
        if not path:
            return
        if not path.lower().endswith('.json'):
            path += '.json'
        params = self._buildParamsDict()
        try:
            with open(path, 'w') as f:
                json.dump(params, f, indent=2)
        except Exception as e:
            QMessageBox.warning(self, "Save Project", "Could not save project (%s): %s" % (path, str(e)))
            return
        self.currentProjectPath = path
        self._applyLogoSettings()   # images of the new project folder
        self._updateProjectNameLabel()
        self._saveParams()   # remember it as the project to reopen at startup
        QMessageBox.information(self, "Save Project", "Project saved to:\n%s" % path)

    def openProjectFile(self):
        """ File > Open Project: load settings from a .json file
        previously written by Save Project (As) -- applies the same
        keys _loadParams reads from the app's own settings file (see
        _applyParams), then syncs the View menu's checkboxes and
        redraws so the change is visible immediately, since (unlike
        startup) the UI already exists at this point. As with Save
        Project, this does NOT load the layers themselves -- load
        nodes/shots/sail/etc. the usual way (Layers menu) after
        opening the project. """
        default_dir = self.output_dir or self.input_dir or curr_dir
        path, _ = QFileDialog.getOpenFileName(self, "Open Project", default_dir,
            "JSON (*.json)", options=QFileDialog.DontUseNativeDialog)
        if not path:
            return
        self._openProjectPath(path)

    def _openLastProject(self):
        """ At startup: reopen the project that was open when the app
        was last used ("last_project" in the app's own settings file,
        see _saveParams) -- quietly, with a statusbar message instead of
        the Open Project popup. A project file that no longer exists is
        just reported in the statusbar/terminal. """
        path = getattr(self, '_lastProjectAtStartup', None)
        if not path:
            return
        if not os.path.isfile(path):
            msg = "Ultimo projeto nao encontrado: %s" % path
            print("[project] " + msg)
            self.statusbar.showMessage(msg, 8000)
            return
        self._openProjectPath(path, notify=False)

    def _openProjectPath(self, path, notify=True):
        """ Open the project .json at path (File > Open Project, or the
        last project at startup with notify=False -- no popups, only a
        statusbar message). See openProjectFile's doc. """
        try:
            with open(path, 'r') as f:
                params = json.load(f)
        except Exception as e:
            if notify:
                QMessageBox.warning(self, "Open Project", "Could not read project (%s): %s" % (path, str(e)))
            else:
                print("[project] nao foi possivel ler %s: %s" % (path, e))
                self.statusbar.showMessage("Nao foi possivel abrir o ultimo projeto: %s" % path, 8000)
            return

        # Opening a project REPLACES the current one on the map: every
        # layer of the previous project is removed first, and per-project
        # references (polygon files, last Fold Map) are reset so a
        # project file without them doesn't inherit the previous ones.
        self._clearMapForProject()
        self.polygonSources = {'pol2': None, 'polshot': None}
        self.lastFoldPath = None
        # this project's own generated Design layers: {'nodes'|'shots'|
        # 'sail': {'path', 'azimuth', 'dx', 'dy', 'n_sources'}} -- the
        # OUT buttons / Design output loaders use these, never another
        # project's files sitting in the same GPKG_out
        self.designLayerPaths = {}
        self.lastReportPath = None   # this project's last Survey Report (.html)
        # this project's CMP cache and the exact nodes/shots files it was
        # built from: {'path', 'max_offset', 'nodes': [file, mtime, size],
        # 'shots': [...]} -- reused automatically whenever those same
        # files are loaded again (see _tryAdoptProjectCmpCache)
        self.cmpCacheMeta = None

        self._applyParams(params)

        # From now on this session, reading nodes/shots via the Layers
        # menu trusts this project's own Nodes/Shots Grid (Design)
        # defaults (direction, spacing, number of sources) outright
        # instead of asking -- see _resolveNodesGeometry/
        # _resolveShotsGeometry.
        self._projectOpened = True
        self.currentProjectPath = path
        self._applyLogoSettings()   # now that the project folder is known
        self._updateProjectNameLabel()
        self._updateCrsLabel()

        # sync the View menu's checkboxes (and the statusbar) to the
        # just-loaded shadow attributes -- _applyParams only sets
        # self.view*/viewStatusbar, which is all _loadParams needs at
        # startup (initUI reads them when building each checkable
        # QAction), but the actions already exist at this point and are
        # themselves the source of truth from here on (see _saveParams).
        self.viewStatAct.setChecked(self.viewStatusbar)
        if self.viewStatusbar:
            self.statusbar.show()
        else:
            self.statusbar.hide()
        view_actions = {
            'viewNodesLayer': self.actShowNodesLayer,
            'viewShotsLayer': self.actShowShotsLayer,
            'viewSailLayer': self.actShowSailLayer,
            'viewGridLayer': self.actShowGridLayer,
            'viewBlocoLayer': self.actShowBlocoLayer,
            'viewPolNodeLayer': self.actShowPolNodeLayer,
            'viewPolShotLayer': self.actShowPolShotLayer,
            'viewHaloLayer': self.actShowHaloLayer,
            'viewRingFenceLayer': self.actShowRingFenceLayer,
            'viewObsSurfLayer': self.actShowObsSurfLayer,
            'viewObsSubsurfLayer': self.actShowObsSubsurfLayer,
            'viewRasterBathyLayer': self.actShowRasterBathyLayer,
            'viewFoldLayer': self.actShowFoldLayer,
            'viewAzimuthLayer': self.actShowAzimuthLayer,
        }
        for attr_name, action in view_actions.items():
            action.setChecked(getattr(self, attr_name))

        # only the project's node and shot polygons come back on the map
        loaded_polys = self._loadProjectPolygons()
        self.showVisibleMapLayers()
        self.map_canvas.zoomToFullExtent()
        self.map_canvas.refresh()
        self._saveParams()
        poly_names = {'pol2': 'Node Polygon', 'polshot': 'Shot Polygon'}
        poly_msg = (", ".join(poly_names[k] for k in loaded_polys) if loaded_polys
                    else "nenhum poligono encontrado (pol2/polshot)")
        if not notify:
            self.statusbar.showMessage("Projeto aberto: %s (%s)" % (path, poly_msg), 8000)
            return
        QMessageBox.information(self, "Open Project",
            "Project loaded from:\n%s\n\nCamadas do projeto anterior removidas do mapa.\n"
            "Carregado: %s" % (path, poly_msg))

    def showProjectInfo(self):
        """ File > Show Project Info: a read-only dump of every current
        value -- which project file (if any) is open, CRS, folders, the
        Nodes/Shots Grid (Design) defaults (the ones a fresh Layers >
        Nodes/Shots load or the Shooting Diagram pre-fill from), Survey
        Report parameters, Layer Preferences and View -- plus, for
        troubleshooting, the actual session-only azimuth/dx/dy/n_sources
        of whatever nodes/shots/sail layer is currently loaded (these
        are NOT part of the project file; see _resolveNodesGeometry/
        _resolveShotsGeometry). Meant as a quick way to confirm
        everything came through correctly right after Open Project,
        without having to open each Design/Preferences dialog one by
        one. """
        p = self._buildParamsDict()

        def onoff(b):
            return "yes" if b else "no"

        def fmt_val(v):
            return "(not set)" if v is None else str(v)

        lines = []
        lines.append("<h3>Project file</h3>")
        if self.currentProjectPath:
            lines.append("<p><b>%s</b><br>(project opened this session: %s)</p>" %
                (self.currentProjectPath, onoff(self._projectOpened)))
        else:
            lines.append("<p>(none -- using the app's own default settings; "
                "File &gt; Save Project As / Open Project not used yet this session)</p>")

        lines.append("<h3>Folders / CRS</h3>")
        lines.append("<p>Working directory: %s<br>"
            "Project CRS: %s</p>" % (p['output_dir'] or '(not set)', p['project_crs']))

        lines.append("<h3>Nodes Grid (Design)</h3>")
        lines.append("<p>dx: %.2f m &nbsp; dy: %.2f m &nbsp; azimuth: %.1f&deg;<br>"
            "start line: %d &nbsp; start station: %d &nbsp; stagger: %s<br>"
            "include boundary: %s &nbsp; output filename: %s</p>" % (
            p['nodes_design_dx'], p['nodes_design_dy'], p['nodes_design_azimuth'],
            p['nodes_design_start_line'], p['nodes_design_start_station'],
            onoff(p['nodes_design_stagger']), onoff(p['nodes_include_boundary']),
            p['nodes_output_filename']))

        lines.append("<h3>Shots Grid (Design)</h3>")
        lines.append("<p>dx: %.2f m &nbsp; dy: %.2f m &nbsp; azimuth: %.1f&deg; &nbsp; "
            "n. sources: %d<br>start line: %d &nbsp; start station: %d &nbsp; "
            "use halo boundary: %s &nbsp; stagger: %s<br>include boundary: %s &nbsp; output filename: %s</p>" % (
            p['shots_design_dx'], p['shots_design_dy'], p['shots_design_azimuth'],
            p['shots_design_n_sources'], p['shots_design_start_line'], p['shots_design_start_station'],
            onoff(p['shots_design_use_halo']), onoff(p['shots_design_stagger']),
            onoff(p['shots_include_boundary']),
            p['shots_output_filename']))

        lines.append("<h3>Survey Report</h3>")
        lines.append("<p>Vessel speed: %.2f kt &nbsp; Turn time: %.2f min &nbsp; Standby: %.1f %%<br>"
            "Max offset: %.1f m &nbsp; Record length: %.2f s &nbsp; Sample rate: %.2f ms<br>"
            "Output filename: %s</p>" % (p['survey_vessel_speed'], p['survey_turn_time'],
            p.get('survey_standby_pct', 0.0),
            p['survey_max_offset'], p['survey_record_length'], p['survey_sample_rate'],
            p['survey_report_filename']))

        lines.append("<h3>Currently loaded layers (session-only -- NOT part of the project "
            "file)</h3>")
        lines.append("<p>Nodes: azimuth %s &nbsp; dx %s &nbsp; dy %s<br>"
            "Shots: azimuth %s &nbsp; dx %s &nbsp; dy %s &nbsp; n. sources %s<br>"
            "Sail: azimuth %s &nbsp; dx %s &nbsp; dy %s</p>" % (
            fmt_val(getattr(self, 'nodesAzimuth', None)), fmt_val(getattr(self, 'nodesDx', None)),
            fmt_val(getattr(self, 'nodesDy', None)),
            fmt_val(getattr(self, 'shotsAzimuth', None)), fmt_val(getattr(self, 'shotsDx', None)),
            fmt_val(getattr(self, 'shotsDy', None)), fmt_val(getattr(self, 'shotsNSources', None)),
            fmt_val(getattr(self, 'sailAzimuth', None)), fmt_val(getattr(self, 'sailDx', None)),
            fmt_val(getattr(self, 'sailDy', None))))

        lines.append("<h3>Layer Preferences</h3>")
        lines.append("<p>Nodes: %s, size %.1f, opacity %.2f<br>"
            "Shots: %s, size %.1f, opacity %.2f<br>"
            "Sail: %s, size %.1f, opacity %.2f<br>"
            "Node polygon: %s, width %.1f, opacity %.2f<br>"
            "Shot polygon: %s, width %.1f, opacity %.2f<br>"
            "Halo: %s, width %.1f, opacity %.2f<br>"
            "Fold map opacity %.2f (legend: %s, grid: %s)<br>"
            "Azimuth map opacity %.2f (legend: %s)</p>" % (
            p['nodes_color'], p['nodes_size'], p['nodes_opacity'],
            p['shots_color'], p['shots_size'], p['shots_opacity'],
            p['sail_color'], p['sail_size'], p['sail_opacity'],
            p['pol_node_color'], p['pol_node_outline_width'], p['pol_node_opacity'],
            p['pol_shot_color'], p['pol_shot_outline_width'], p['pol_shot_opacity'],
            p['halo_color'], p['halo_outline_width'], p['halo_opacity'],
            p['fold_opacity'], onoff(p['fold_legend_visible']), onoff(p['fold_show_grid']),
            p['azimuth_opacity'], onoff(p['azimuth_legend_visible'])))

        lines.append("<h3>View</h3>")
        view_labels = [
            ('view_statusbar', 'Statusbar'), ('view_nodes_layer', 'Nodes'),
            ('view_shots_layer', 'Shots'), ('view_sail_layer', 'Sail'),
            ('view_grid_layer', 'Grid'), ('view_pol_node_layer', 'Node polygon'),
            ('view_pol_shot_layer', 'Shot polygon'), ('view_halo_layer', 'Halo'),
            ('view_ringfence_layer', 'Ring Fence'), ('view_obs_surf_layer', 'Obs. Superficie'),
            ('view_obs_subsurf_layer', 'Obs. Subsuperficie'),
            ('view_raster_bathy_layer', 'Raster bathymetry'), ('view_fold_layer', 'Fold map'),
            ('view_azimuth_layer', 'Azimuth map'),
        ]
        lines.append("<p>" + " &nbsp;|&nbsp; ".join(
            "%s: %s" % (label, onoff(p[key])) for key, label in view_labels) + "</p>")

        lines.append("<h3>Layer Order</h3>")
        order_p = p.get('layer_order') or list(LAYER_ORDER_KEYS)
        lines.append("<p>Drawing order (top to bottom on the map): %s</p>" % (
            " &gt; ".join(LAYER_ORDER_LABELS.get(k, k) for k in order_p)))

        dialog = QDialog(self)
        dialog.setWindowTitle("Project Info")
        dialog.resize(650, 600)
        layout = QVBoxLayout(dialog)

        text = QTextEdit()
        text.setReadOnly(True)
        text.setHtml("".join(lines))
        layout.addWidget(text)

        close_btn = QPushButton("Fechar")
        close_btn.clicked.connect(dialog.close)
        layout.addWidget(close_btn)

        dialog.setLayout(layout)
        dialog.exec_()

    def checkDesignParameters(self):
        """ Design > Check Design Parameters... -- every Nodes/Shots Grid
        (Design) parameter shown together in one dialog and directly
        editable, instead of opening Nodes Grid (Design) / Shots Grid
        (Design) and each of their individual items one by one. OK
        applies every field at once (same effect as using each
        Design > ... > set... dialog in turn) and persists them with a
        single _saveParams(); Cancel discards all changes. """
        dlg = QDialog(self)
        dlg.setWindowTitle("Check Design Parameters")
        vbox = QVBoxLayout(dlg)

        nodesBox = QFrame(dlg)
        nodesForm = QFormLayout(nodesBox)
        nodesForm.addRow(QLabel("<b>Nodes Grid (Design)</b>"))

        nodesDxBox, nodesDx = _numericEdit(self.nodesDesignDx, 0.1, 100000.0, 1, 'm', dlg)
        nodesForm.addRow("Line spacing X (dx):", nodesDxBox)

        nodesDyBox, nodesDy = _numericEdit(self.nodesDesignDy, 0.1, 100000.0, 1, 'm', dlg)
        nodesForm.addRow("Line spacing Y (dy):", nodesDyBox)

        nodesAzBox, nodesAz = _numericEdit(self.nodesDesignAzimuth, 0.0, 359.9, 1, 'deg', dlg)
        nodesForm.addRow("Line direction (azimuth):", nodesAzBox)

        nodesStartLineBox, nodesStartLine = _numericEdit(self.nodesDesignStartLine, 1, 999999, 0, None, dlg)
        nodesForm.addRow("Starting line number (L):", nodesStartLineBox)

        nodesStartStationBox, nodesStartStation = _numericEdit(self.nodesDesignStartStation, 1, 999999, 0, None, dlg)
        nodesForm.addRow("Starting node number (S):", nodesStartStationBox)

        nodesStagger = QCheckBox(); nodesStagger.setChecked(self.nodesDesignStagger)
        nodesForm.addRow("Stagger nodes between lines:", nodesStagger)

        nodesIncludeBoundary = QCheckBox(); nodesIncludeBoundary.setChecked(self.nodesIncludeBoundary)
        nodesForm.addRow("Include polygon boundary:", nodesIncludeBoundary)

        nodesOutFilename = QLineEdit(self.nodesOutputFilename)
        nodesForm.addRow("Output filename:", nodesOutFilename)

        vbox.addWidget(nodesBox)

        shotsBox = QFrame(dlg)
        shotsForm = QFormLayout(shotsBox)
        shotsForm.addRow(QLabel("<b>Shots Grid (Design)</b>"))

        shotsDxBox, shotsDx = _numericEdit(self.shotsDesignDx, 0.1, 100000.0, 1, 'm', dlg)
        shotsForm.addRow("Shot spacing (dx):", shotsDxBox)

        shotsDyBox, shotsDy = _numericEdit(self.shotsDesignDy, 0.1, 100000.0, 1, 'm', dlg)
        shotsForm.addRow("Line spacing (dy):", shotsDyBox)

        shotsAzBox, shotsAz = _numericEdit(self.shotsDesignAzimuth, 0.0, 359.9, 1, 'deg', dlg)
        shotsForm.addRow("Line direction (azimuth):", shotsAzBox)

        shotsStartLineBox, shotsStartLine = _numericEdit(self.shotsDesignStartLine, 1, 999999, 0, None, dlg)
        shotsForm.addRow("Starting line number (L):", shotsStartLineBox)

        shotsStartStationBox, shotsStartStation = _numericEdit(self.shotsDesignStartStation, 1, 999999, 0, None, dlg)
        shotsForm.addRow("Starting shot number (S):", shotsStartStationBox)

        shotsSourcesBox, shotsNSources = _numericEdit(self.shotsDesignNSources, 1, 6, 0, None, dlg)
        shotsForm.addRow("Number of sources (flip-flop):", shotsSourcesBox)

        shotsIncludeBoundary = QCheckBox(); shotsIncludeBoundary.setChecked(self.shotsIncludeBoundary)
        shotsForm.addRow("Include polygon boundary:", shotsIncludeBoundary)

        shotsUseHalo = QCheckBox(); shotsUseHalo.setChecked(self.shotsDesignUseHalo)
        shotsForm.addRow("Use expanded polygon (halo):", shotsUseHalo)

        shotsStagger = QCheckBox(); shotsStagger.setChecked(self.shotsDesignStagger)
        shotsForm.addRow("Stagger shots between source lines:", shotsStagger)

        shotsOutFilename = QLineEdit(self.shotsOutputFilename)
        shotsForm.addRow("Output filename:", shotsOutFilename)

        vbox.addWidget(shotsBox)

        acqBox = QFrame(dlg)
        acqForm = QFormLayout(acqBox)
        acqForm.addRow(QLabel("<b>Acquisition (Design)</b>"))
        acqOffBox, acqMaxOffset = _numericEdit(self.surveyMaxOffset, 1.0, 1000000.0, 0, 'm', dlg)
        acqForm.addRow("Maximum offset:", acqOffBox)
        acqDepBox, acqDepOffset = _numericEdit(self.simDeployOffset or self.surveyMaxOffset,
                                               1.0, 1000000.0, 0, 'm', dlg)
        acqDepOffset.setToolTip("So atira quando todos os OBNs ate esta distancia do tiro ja estao no fundo")
        acqForm.addRow("Max offset -- deployment:", acqDepBox)
        acqRecOffBox, acqRecOffset = _numericEdit(self.simRecoveryOffset or self.surveyMaxOffset,
                                                  1.0, 1000000.0, 0, 'm', dlg)
        acqRecOffset.setToolTip("So recolhe o no quando todos os tiros ate esta distancia dele ja foram dados")
        acqForm.addRow("Max offset -- pickup:", acqRecOffBox)
        acqRecBox, acqRecord = _numericEdit(self.surveyRecordLength, 0.1, 1000.0, 2, 's', dlg)
        acqForm.addRow("Record length:", acqRecBox)
        acqSrBox, acqSample = _numericEdit(self.surveySampleRate, 0.01, 100.0, 2, 'ms', dlg)
        acqForm.addRow("Sample rate:", acqSrBox)
        vbox.addWidget(acqBox)

        buttons = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel, dlg)
        buttons.accepted.connect(dlg.accept)
        buttons.rejected.connect(dlg.reject)
        vbox.addWidget(buttons)

        if dlg.exec_() != QDialog.Accepted:
            return False

        try:
            self.surveyMaxOffset = _readNumericEdit(acqMaxOffset, 1.0, 1000000.0)
            self.simDeployOffset = _readNumericEdit(acqDepOffset, 1.0, 1000000.0)
            self.simRecoveryOffset = _readNumericEdit(acqRecOffset, 1.0, 1000000.0)
            self.surveyRecordLength = _readNumericEdit(acqRecord, 0.1, 1000.0)
            self.surveySampleRate = _readNumericEdit(acqSample, 0.01, 100.0)
        except ValueError as exc:
            QMessageBox.warning(self, 'Check Design Parameters', str(exc))
            return

        try:
            self.nodesDesignDx = _readNumericEdit(nodesDx, 0.1, 100000.0)
            self.nodesDesignDy = _readNumericEdit(nodesDy, 0.1, 100000.0)
            self.nodesDesignAzimuth = _readNumericEdit(nodesAz, 0.0, 359.9)
            self.nodesDesignStartLine = _readNumericEdit(nodesStartLine, 1, 999999, integer=True)
            self.nodesDesignStartStation = _readNumericEdit(nodesStartStation, 1, 999999, integer=True)
        except ValueError as exc:
            QMessageBox.warning(self, 'Check Design Parameters', str(exc))
            return
        self.nodesDesignStagger = nodesStagger.isChecked()
        self.nodesIncludeBoundary = nodesIncludeBoundary.isChecked()
        name = nodesOutFilename.text().strip()
        if name:
            name = os.path.basename(name)
            if not name.lower().endswith('.txt'):
                name += '.txt'
            self.nodesOutputFilename = name
        if hasattr(self, 'actNodesDesignStagger'):
            self.actNodesDesignStagger.setChecked(self.nodesDesignStagger)
        if hasattr(self, 'actNodesIncludeBoundary'):
            self.actNodesIncludeBoundary.setChecked(self.nodesIncludeBoundary)

        try:
            self.shotsDesignDx = _readNumericEdit(shotsDx, 0.1, 100000.0)
            self.shotsDesignDy = _readNumericEdit(shotsDy, 0.1, 100000.0)
            self.shotsDesignAzimuth = _readNumericEdit(shotsAz, 0.0, 359.9)
            self.shotsDesignStartLine = _readNumericEdit(shotsStartLine, 1, 999999, integer=True)
            self.shotsDesignStartStation = _readNumericEdit(shotsStartStation, 1, 999999, integer=True)
            self.shotsDesignNSources = _readNumericEdit(shotsNSources, 1, 6, integer=True)
        except ValueError as exc:
            QMessageBox.warning(self, 'Check Design Parameters', str(exc))
            return
        self.shotsIncludeBoundary = shotsIncludeBoundary.isChecked()
        self.shotsDesignUseHalo = shotsUseHalo.isChecked()
        self.shotsDesignStagger = shotsStagger.isChecked()
        if hasattr(self, 'actShotsDesignStagger'):
            self.actShotsDesignStagger.setChecked(self.shotsDesignStagger)
        name = shotsOutFilename.text().strip()
        if name:
            name = os.path.basename(name)
            if not name.lower().endswith('.txt'):
                name += '.txt'
            self.shotsOutputFilename = name
        if hasattr(self, 'actShotsIncludeBoundary'):
            self.actShotsIncludeBoundary.setChecked(self.shotsIncludeBoundary)
        if hasattr(self, 'actShotsDesignUseHalo'):
            self.actShotsDesignUseHalo.setChecked(self.shotsDesignUseHalo)

        self._saveParams()

    def _cmpDefaultPath(self):
        """ Where the CMP cache lives: GPKG_out/<project>/cmp_cache.cmp
        with a project open (one cache per project), else
        <working dir>/cmp_cache.cmp. """
        if getattr(self, 'currentProjectPath', None):
            return os.path.join(self._projectGpkgOutDir(), "cmp_cache.cmp")
        return os.path.join(self.output_dir, "cmp_cache.cmp")

    def _layerFileSignature(self, key):
        """ [file, mtime, size] of the file the loaded `key` layer came
        from, or None (in-memory/generated layer, or not loaded). """
        path = getattr(self, 'layerSourceFile', {}).get(key)
        if not path or not os.path.isfile(path):
            return None
        st = os.stat(path)
        return [os.path.realpath(path), int(st.st_mtime), int(st.st_size)]

    def _recordCmpCache(self, path, max_offset):
        """ Remember (in the project) the CMP cache just written and the
        nodes/shots files it was computed from. """
        sig_n = self._layerFileSignature('nodes')
        sig_s = self._layerFileSignature('shots')
        if not sig_n or not sig_s:
            self.cmpCacheMeta = None
            return
        self.cmpCacheMeta = {'path': path, 'max_offset': max_offset,
                             'nodes': sig_n, 'shots': sig_s}
        self._saveParams()

    def _tryAdoptProjectCmpCache(self):
        """ If this project's CMP cache was built from exactly the
        nodes/shots files now loaded (same file, size and modification
        time), use it again instead of recomputing every pair. """
        meta = getattr(self, 'cmpCacheMeta', None)
        if not meta or not os.path.exists(meta.get('path') or ''):
            return False
        sig_n = self._layerFileSignature('nodes')
        sig_s = self._layerFileSignature('shots')
        if not sig_n or not sig_s:
            return False
        if list(meta.get('nodes') or []) != sig_n or list(meta.get('shots') or []) != sig_s:
            return False
        extent, max_offset_cap, count = self._readCMPHeader(meta['path'])
        if count == 0 or max_offset_cap is None:
            return False
        self.cmp_file = meta['path']
        self.cmp_extent = extent
        self.cmp_max_offset = max_offset_cap
        try:
            self.statusbar.showMessage(
                "Cache CMP do projeto reaproveitado (%d pares, offset ate %.0f m)"
                % (count, max_offset_cap), 6000)
        except Exception:
            pass
        return True

    def _tryAutoLoadCMPCache(self, notify=False):
        """ If <output_dir>/cmp_cache.cmp exists, adopt it as the current
        CMP cache (self.cmp_file/self.cmp_max_offset/self.cmp_extent) so
        it is reused instead of silently ignored -- this is what lets the
        cache survive across app restarts, since only the in-memory
        reference (not the file itself) is lost when the app closes. """
        candidate = self._cmpDefaultPath()
        if not os.path.exists(candidate):
            return False

        extent, max_offset_cap, count = self._readCMPHeader(candidate)
        if count == 0 or max_offset_cap is None:
            return False

        self.cmp_file = candidate
        self.cmp_extent = extent
        self.cmp_max_offset = max_offset_cap

        if notify:
            QMessageBox.information(self, "CMP File",
                "Cache CMP encontrado e carregado automaticamente:\n%s\n\n"
                "%d pares, offset maximo = %.1f m"
                % (candidate, count, max_offset_cap))
        return True

    def _askStartupDirectories(self):
        """ Asked once, right at startup (see __init__, right after
        initUI() and BEFORE the pol2.txt/polshot.txt auto-load) -- lets
        the user confirm or change the Working directory (used for
        BOTH input and output, see setWorkDir) before anything is
        actually read from/written to it, instead of only noticing
        much later (File menu) that a folder left over from a previous
        session/project was still selected.

        Defaults to whatever _loadParams already restored (last
        session's value, self.output_dir), so just clicking OK changes
        nothing -- Cancel does the same, the app is never blocked from
        opening over this. """
        dlg = QDialog(self)
        dlg.setWindowTitle("OBN Design -- Diretorio de Trabalho")
        vbox = QVBoxLayout(dlg)
        vbox.addWidget(QLabel("Confirme (ou altere) o diretorio de trabalho antes de continuar\n"
            "(usado tanto para ler quanto para salvar arquivos):"))

        form = QFormLayout()

        workEdit = QLineEdit(self.output_dir)
        workBrowse = QPushButton("...")
        workBrowse.setFixedWidth(30)
        workRow = QHBoxLayout()
        workRow.setContentsMargins(0, 0, 0, 0)
        workRow.addWidget(workEdit)
        workRow.addWidget(workBrowse)
        workRowWidget = QWidget()
        workRowWidget.setLayout(workRow)
        form.addRow("Diretorio de trabalho:", workRowWidget)

        vbox.addLayout(form)

        def _browseWork():
            d = QFileDialog.getExistingDirectory(dlg,
                "Escolha o diretorio de trabalho (entrada e saida de arquivos)",
                workEdit.text() or self.output_dir, options=QFileDialog.DontUseNativeDialog)
            if d:
                workEdit.setText(d)

        workBrowse.clicked.connect(_browseWork)

        buttons = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel, dlg)
        buttons.accepted.connect(dlg.accept)
        buttons.rejected.connect(dlg.reject)
        vbox.addWidget(buttons)

        if dlg.exec_() != QDialog.Accepted:
            return   # keep whatever _loadParams already restored

        new_dir = workEdit.text().strip() or self.output_dir

        if os.path.isdir(new_dir):
            self.input_dir = new_dir
            self.output_dir = new_dir
        else:
            QMessageBox.warning(self, "Diretorio de Trabalho",
                "Diretorio invalido, mantendo o anterior:\n%s" % self.output_dir)

        self._applyLogoSettings()   # logo/icon of the chosen folder
        self._saveParams()

    def setWorkDir(self):
        """ File > Working directory... -- ONE folder used for BOTH
        input (default location for the "Open file" dialogs: nodes/
        shots/sail/grid/pol2/pol3, and auto-loading pol2.txt/
        polshot.txt at startup) and output (generated files: design
        grids, sail.txt, cmp_cache.cmp, survey_report.pdf, RASTER/
        SNAPS/GPKG_in/GPKG_out). self.input_dir and self.output_dir stay two
        separate attributes internally -- most of the app still reads
        one or the other by name -- but from here on they're always
        set to the same value together, so there's nothing left to
        keep in sync. Also checks for (and offers to reuse) a
        cmp_cache.cmp already sitting in the new folder, same as the
        old separate Output directory setter did. """
        new_dir = QFileDialog.getExistingDirectory(self,
            "Escolha o diretorio de trabalho (entrada e saida de arquivos)",
            self.output_dir, options=QFileDialog.DontUseNativeDialog)
        if new_dir:
            self.input_dir = new_dir
            self.output_dir = new_dir
            self._applyLogoSettings()   # logo/icon of the new folder
            self._saveParams()
            self._tryAutoLoadCMPCache(notify=True)

    def _crsParam(self):
        """ self.projectCRS (an authid like "EPSG:31983"), in the
        lowercase "epsg:NNNN" form QGIS's delimitedtext URIs and memory-
        provider connection strings expect wherever this app builds one
        (nodes/shots/sail/grid/pol2/polshot txt loaders, and the
        pol2/halo/fold_map/azimuth_map memory layers). """
        return self.projectCRS.lower()

    def setProjectCRS(self):
        """ File > Set Project CRS: choose the coordinate system all of
        this project's layers are assumed to already be in (NOT a
        reprojection -- txt/shapefile coordinates are read as-is and
        just labeled with this CRS). Takes effect for layers loaded/
        created AFTER this is changed; anything already loaded keeps
        whatever CRS it was given when it was read. Persisted like
        input_dir/output_dir. """
        dlg = QgsProjectionSelectionDialog(self)
        current = QgsCoordinateReferenceSystem(self.projectCRS)
        if current.isValid():
            dlg.setCrs(current)
        if dlg.exec_():
            new_crs = dlg.crs()
            if new_crs.isValid() and new_crs.authid():
                self.projectCRS = new_crs.authid()
                self._updateCrsLabel()
                self._saveParams()
                QMessageBox.information(self, "Project CRS",
                    "Project CRS set to %s.\n\n"
                    "Applies to layers loaded/generated from now on -- "
                    "layers already loaded keep their current CRS."
                    % self.projectCRS)
            else:
                QMessageBox.warning(self, "Project CRS",
                    "Invalid or unknown CRS -- keeping %s." % self.projectCRS)

    def toggleNodesIncludeBoundary(self, checked):
        self.nodesIncludeBoundary = checked
        self._saveParams()

    def toggleShotsIncludeBoundary(self, checked):
        self.shotsIncludeBoundary = checked
        self._saveParams()

    def setNodesDesignDx(self):
        val, ok = QInputDialog.getDouble(self, "Nodes Grid (Design)",
            "Espacamento entre nodes na linha - eixo X (m):", self.nodesDesignDx, 0.1, 100000.0, 1)
        if ok:
            self.nodesDesignDx = val
            self._saveParams()

    def setNodesDesignDy(self):
        val, ok = QInputDialog.getDouble(self, "Nodes Grid (Design)",
            "Espacamento entre linhas de nodes - eixo Y (m):", self.nodesDesignDy, 0.1, 100000.0, 1)
        if ok:
            self.nodesDesignDy = val
            self._saveParams()

    def setNodesDesignAzimuth(self):
        val, ok = QInputDialog.getDouble(self, "Nodes Grid (Design)",
            "Direcao das linhas de nodes (azimute, graus, 0 = Norte):",
            self.nodesDesignAzimuth, 0.0, 359.9, 1)
        if ok:
            self.nodesDesignAzimuth = val
            self._saveParams()

    def setNodesDesignStartLine(self):
        val, ok = QInputDialog.getInt(self, "Nodes Grid (Design)",
            "Numero da primeira linha (L):", self.nodesDesignStartLine, 1, 999999, 1)
        if ok:
            self.nodesDesignStartLine = val
            self._saveParams()

    def setNodesDesignStartStation(self):
        val, ok = QInputDialog.getInt(self, "Nodes Grid (Design)",
            "Numero da primeira estacao/node (S):", self.nodesDesignStartStation, 1, 999999, 1)
        if ok:
            self.nodesDesignStartStation = val
            self._saveParams()

    def toggleNodesDesignStagger(self, checked):
        self.nodesDesignStagger = checked
        self._saveParams()

    def setNodesOutputFilename(self):
        name, ok = QInputDialog.getText(self, "Nodes Grid (Design)",
            "Output filename (salvo em output_dir):", text=self.nodesOutputFilename)
        if ok and name.strip():
            name = os.path.basename(name.strip())
            if not name.lower().endswith('.txt'):
                name += '.txt'
            self.nodesOutputFilename = name
            self._saveParams()

    def setShotsDesignDx(self):
        val, ok = QInputDialog.getDouble(self, "Shots Grid (Design)",
            "Espacamento de tiro - intervalo entre tiros de uma mesma fonte, na linha (m):",
            self.shotsDesignDx, 0.1, 100000.0, 1)
        if ok:
            self.shotsDesignDx = val
            self._saveParams()

    def setShotsDesignDy(self):
        val, ok = QInputDialog.getDouble(self, "Shots Grid (Design)",
            "Espacamento entre linhas de tiro (m):", self.shotsDesignDy, 0.1, 100000.0, 1)
        if ok:
            self.shotsDesignDy = val
            self._saveParams()

    def setShotsDesignAzimuth(self):
        val, ok = QInputDialog.getDouble(self, "Shots Grid (Design)",
            "Direcao das linhas de shots (azimute, graus, 0 = Norte):",
            self.shotsDesignAzimuth, 0.0, 359.9, 1)
        if ok:
            self.shotsDesignAzimuth = val
            self._saveParams()

    def setShotsDesignStartLine(self):
        val, ok = QInputDialog.getInt(self, "Shots Grid (Design)",
            "Numero da primeira linha (L):", self.shotsDesignStartLine, 1, 999999, 1)
        if ok:
            self.shotsDesignStartLine = val
            self._saveParams()

    def setShotsDesignStartStation(self):
        val, ok = QInputDialog.getInt(self, "Shots Grid (Design)",
            "Numero da primeira estacao/shot (S):", self.shotsDesignStartStation, 1, 999999, 1)
        if ok:
            self.shotsDesignStartStation = val
            self._saveParams()

    def setShotsDesignNSources(self):
        val, ok = QInputDialog.getInt(self, "Shots Grid (Design)",
            "Numero de fontes do navio:\n1 = sem flip-flop -- 2 = flip-flop -- 3 = flip-flap-flop -- ate 6",
            self.shotsDesignNSources, 1, 6, 1)
        if ok:
            self.shotsDesignNSources = val
            self._saveParams()

    def toggleShotsDesignStagger(self, checked):
        self.shotsDesignStagger = checked
        self._saveParams()

    def toggleShotsDesignUseHalo(self, checked):
        self.shotsDesignUseHalo = checked
        self._saveParams()

    def setShotsOutputFilename(self):
        name, ok = QInputDialog.getText(self, "Shots Grid (Design)",
            "Output filename (salvo em output_dir):", text=self.shotsOutputFilename)
        if ok and name.strip():
            name = os.path.basename(name.strip())
            if not name.lower().endswith('.txt'):
                name += '.txt'
            self.shotsOutputFilename = name
            self._saveParams()

    def setSurveyVesselSpeed(self):
        val, ok = QInputDialog.getDouble(self, "Survey Report (Parameters)",
            "Vessel speed (knots) -- usada no calculo de tempo das sail lines:",
            self.surveyVesselSpeed, 0.1, 30.0, 2)
        if ok:
            self.surveyVesselSpeed = val
            self._saveParams()

    def setSurveyTurnTime(self):
        val, ok = QInputDialog.getDouble(self, "Survey Report (Parameters)",
            "Tempo medio de mudanca de linha / virada entre sail lines (minutos):",
            self.surveyTurnTime, 0.0, 600.0, 1)
        if ok:
            self.surveyTurnTime = val
            self._saveParams()

    def setSurveyStandbyPct(self):
        val, ok = QInputDialog.getDouble(self, "Survey Report (Parameters)",
            "Standby dos tiros (clima, equipamento, pesca...) em % do tempo total:",
            self.surveyStandbyPct, 0.0, 500.0, 1)
        if ok:
            self.surveyStandbyPct = val
            self._saveParams()

    def setSurveyMaxOffset(self):
        val, ok = QInputDialog.getDouble(self, "Survey Report (Parameters)",
            "Survey maximum offset (m):", self.surveyMaxOffset, 0.1, 1000000.0, 1)
        if ok:
            self.surveyMaxOffset = val
            self._saveParams()

    def setSurveyRecordLength(self):
        val, ok = QInputDialog.getDouble(self, "Survey Report (Parameters)",
            "Record length (s):", self.surveyRecordLength, 0.1, 100000.0, 1)
        if ok:
            self.surveyRecordLength = val
            self._saveParams()

    def setSurveySampleRate(self):
        val, ok = QInputDialog.getDouble(self, "Survey Report (Parameters)",
            "Amostragem / intervalo de amostragem (ms):", self.surveySampleRate, 0.01, 1000.0, 2)
        if ok:
            self.surveySampleRate = val
            self._saveParams()

    def setSurveyReportFilename(self):
        name, ok = QInputDialog.getText(self, "Survey Report (Parameters)",
            "Output filename (PDF, salvo em output_dir):", text=self.surveyReportFilename)
        if ok and name.strip():
            name = os.path.basename(name.strip())
            if not name.lower().endswith('.pdf'):
                name += '.pdf'
            self.surveyReportFilename = name
            self._saveParams()

    def setSimParameters(self):
        """Edit all Vessel Operations Simulation parameters in one dialog.
        Returns True when the user confirms, False on Cancel.
        """
        dlg = QDialog(self)
        dlg.setWindowTitle("Survey Operation Parameters")
        dlg.setModal(True)
        dlg.setMinimumWidth(390)

        form = QFormLayout(dlg)
        form.setContentsMargins(14, 14, 14, 10)
        form.setVerticalSpacing(7)

        obn_box, obn_edit = _numericEdit(self.simObnSpeed, 0.1, 30.0, 2, "kn", dlg)
        form.addRow("OBN vessel speed:", obn_box)

        source_box, source_edit = _numericEdit(self.surveyVesselSpeed, 0.1, 60.0, 2, "kn", dlg)
        form.addRow("Source vessel speed:", source_box)

        pass_box, pass_edit = _numericEdit(self.simObnLinesPerPass, 1, 10, 0, None, dlg)
        form.addRow("Nodes lines per OBN pass:", pass_box)

        form.addRow(QLabel("<i>Usados pelo Survey Report e pela Vessel Operations Simulation.</i>"))
        offset_box, offset_edit = _numericEdit(self.surveyMaxOffset, 1.0, 1000000.0, 0, "m", dlg)
        form.addRow("Maximum offset (Design):", offset_box)
        # editable here too: it's the same single value (surveyMaxOffset)
        # as Design > Check Design Parameters (Acquisition), saved to the
        # params JSON -- changing it in either place changes both
        offset_edit.setToolTip("Mesmo valor de Design > Check Design Parameters (Acquisition)")
        dep_box, dep_edit = _numericEdit(self.simDeployOffset or self.surveyMaxOffset,
                                         1.0, 1000000.0, 0, "m", dlg)
        dep_edit.setToolTip("So atira quando todos os OBNs ate esta distancia do tiro ja estao no fundo")
        form.addRow("Max offset -- deployment (start shooting):", dep_box)
        reco_box, reco_edit = _numericEdit(self.simRecoveryOffset or self.surveyMaxOffset,
                                           1.0, 1000000.0, 0, "m", dlg)
        reco_edit.setToolTip("So recolhe o no quando todos os tiros ate esta distancia dele ja foram dados")
        form.addRow("Max offset -- pickup (recover nodes):", reco_box)

        soak_box, soak_edit = _numericEdit(self.simMaxSoakHours, 0.1, 100000.0, 1, "h", dlg)
        form.addRow("Maximum OBN soak time:", soak_box)

        recovery_combo = QComboBox(dlg)
        for key, label in SIM_RECOVERY_MODES:
            recovery_combo.addItem(label, key)
        idx = recovery_combo.findData(self.simRecoveryMode)
        recovery_combo.setCurrentIndex(idx if idx >= 0 else 0)
        form.addRow("Recolher OBNs:", recovery_combo)

        rec_box, rec_edit = _numericEdit(
            self.simRecoverySpeed if self.simRecoverySpeed else self.simObnSpeed,
            0.1, 30.0, 2, "kn", dlg)
        form.addRow("Recovery speed (along line):", rec_box)

        pick_box, pick_edit = _numericEdit(self.simPickupMinPerNode, 0.0, 600.0, 1, "min", dlg)
        form.addRow("Pickup time per node:", pick_box)

        sturn_box, sturn_edit = _numericEdit(self.surveyTurnTime, 0.0, 1440.0, 1, "min", dlg)
        form.addRow("Line change -- source vessel:", sturn_box)
        oturn_box, oturn_edit = _numericEdit(self.simObnTurnMin, 0.0, 1440.0, 1, "min", dlg)
        form.addRow("Line change -- OBN vessel:", oturn_box)
        alt_chk = QCheckBox("Alternate line direction (vai-e-volta)", dlg)
        alt_chk.setChecked(bool(self.simAlternateLines))
        form.addRow("", alt_chk)
        sb_box, sb_edit = _numericEdit(self.surveyStandbyPct, 0.0, 500.0, 1, "%", dlg)
        form.addRow("Shooting standby (% of total):", sb_box)

        buttons = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel, dlg)
        buttons.accepted.connect(dlg.accept)
        buttons.rejected.connect(dlg.reject)
        form.addRow(buttons)

        if dlg.exec_() != QDialog.Accepted:
            return

        try:
            obn_speed = _readNumericEdit(obn_edit, 0.1, 30.0)
            source_speed = _readNumericEdit(source_edit, 0.1, 60.0)
            lines_per_pass = _readNumericEdit(pass_edit, 1, 10, integer=True)
            max_offset = _readNumericEdit(offset_edit, 1.0, 1000000.0)
            deploy_offset = _readNumericEdit(dep_edit, 1.0, 1000000.0)
            recovery_offset = _readNumericEdit(reco_edit, 1.0, 1000000.0)
            max_soak = _readNumericEdit(soak_edit, 0.1, 100000.0)
            rec_speed = _readNumericEdit(rec_edit, 0.1, 30.0)
            pick_min = _readNumericEdit(pick_edit, 0.0, 600.0)
            source_turn = _readNumericEdit(sturn_edit, 0.0, 1440.0)
            obn_turn = _readNumericEdit(oturn_edit, 0.0, 1440.0)
            standby = _readNumericEdit(sb_edit, 0.0, 500.0)
        except ValueError as exc:
            QMessageBox.warning(self, "Simulation Parameters", str(exc))
            return

        self.simObnSpeed = obn_speed
        self.surveyVesselSpeed = source_speed
        self.simObnLinesPerPass = lines_per_pass
        self.surveyMaxOffset = max_offset
        self.simDeployOffset = deploy_offset
        self.simRecoveryOffset = recovery_offset
        self.simMaxSoakHours = max_soak
        self.simRecoveryMode = recovery_combo.currentData()
        self.simRecoverySpeed = rec_speed
        self.simPickupMinPerNode = pick_min
        self.surveyTurnTime = source_turn
        self.simObnTurnMin = obn_turn
        self.simAlternateLines = alt_chk.isChecked()
        self.surveyStandbyPct = standby
        self._saveParams()
        return True

    def setSimObnSpeed(self):
        val, ok = QInputDialog.getDouble(self, "Simulation Parameters",
            "OBN vessel speed (knots):", self.simObnSpeed, 0.1, 30.0, 2)
        if ok:
            self.simObnSpeed = val
            self._saveParams()

    def setSimLinesBeforeShoot(self):
        val, ok = QInputDialog.getInt(self, "Simulation Parameters",
            "Numero de linhas de OBN a lancar antes do navio fonte comecar a atirar:",
            self.simLinesBeforeShoot, 1, 1000, 1)
        if ok:
            self.simLinesBeforeShoot = val
            self._saveParams()

    def setSimMaxSoak(self):
        val, ok = QInputDialog.getDouble(self, "Simulation Parameters",
            "Tempo maximo que um OBN pode ficar na agua (horas):",
            self.simMaxSoakHours, 0.1, 100000.0, 1)
        if ok:
            self.simMaxSoakHours = val
            self._saveParams()

    def setSimObnLinesPerPass(self):
        val, ok = QInputDialog.getInt(self, "Simulation Parameters",
            "Linhas de nodes lancadas por passada do navio OBN (1 ou 2):",
            self.simObnLinesPerPass, 1, 10, 1)
        if ok:
            self.simObnLinesPerPass = val
            self._saveParams()

    def showHelp(self):
        dialog = QDialog(self)
        dialog.setWindowTitle("Ajuda - OBN Design")
        dialog.resize(700, 600)
        layout = QVBoxLayout(dialog)

        text = QTextEdit()
        text.setReadOnly(True)
        text.setHtml(HELP_HTML)
        layout.addWidget(text)

        close_btn = QPushButton("Fechar")
        close_btn.clicked.connect(dialog.close)
        layout.addWidget(close_btn)

        dialog.setLayout(layout)
        dialog.exec_()

    def showAbout(self):
        QMessageBox.about(self, "Sobre o OBN Design",
            "<h3>OBN Design</h3>"
            "<p>Versao %s</p>"
            "<p>Desenvolvido no ambito do projeto <b>%s</b>.</p>"
            "<p>Ferramenta para desenho e QC de aquisicao sismica OBN "
            "(Ocean Bottom Node): plotagem de nodes, shots, sail lines e "
            "poligonos de area; geracao de grid de nodes/shots; calculo de "
            "fold, azimute e diagramas offset-azimute.</p>"
            % (APP_VERSION, APP_PROJECT))

    def colorLayerDialog(self):

        col= QColorDialog.getColor()
        if col.isValid():
           isymbol = QgsMarkerSymbolV2.createSimple({'color' : col,
                  'size' : "5", 'name' : "circle" })
           renderer = QgsSingleSymbolRendererV2(isymbol)
           self.layer.setRendererV2(renderer)

    def setNodesColor(self):
        col = QColorDialog.getColor(self.nodesColor, self, "Cor dos Nodes")
        if col.isValid():
            self.nodesColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setNodesSize(self):
        size, ok = QInputDialog.getDouble(self, "Tamanho dos Nodes",
            "Tamanho:", self.nodesSize, 0.1, 50.0, 1)
        if ok:
            self.nodesSize = size
            self._saveParams()
            self.showVisibleMapLayers()

    def setNodesTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia dos Nodes",
            "Opacidade (%):", int(self.nodesOpacity * 100), 0, 100, 5)
        if ok:
            self.nodesOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def setShotsColor(self):
        col = QColorDialog.getColor(self.shotsColor, self, "Cor dos Shots")
        if col.isValid():
            self.shotsColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setShotsSize(self):
        size, ok = QInputDialog.getDouble(self, "Tamanho dos Shots",
            "Tamanho:", self.shotsSize, 0.1, 50.0, 1)
        if ok:
            self.shotsSize = size
            self._saveParams()
            self.showVisibleMapLayers()

    def setShotsTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia dos Shots",
            "Opacidade (%):", int(self.shotsOpacity * 100), 0, 100, 5)
        if ok:
            self.shotsOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def setSailColor(self):
        col = QColorDialog.getColor(self.sailColor, self, "Cor da Sail Line")
        if col.isValid():
            self.sailColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setSailSize(self):
        size, ok = QInputDialog.getDouble(self, "Tamanho da Sail Line",
            "Tamanho:", self.sailSize, 0.1, 50.0, 1)
        if ok:
            self.sailSize = size
            self._saveParams()
            self.showVisibleMapLayers()

    def setSailTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia da Sail Line",
            "Opacidade (%):", int(self.sailOpacity * 100), 0, 100, 5)
        if ok:
            self.sailOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def setPolNodeColor(self):
        col = QColorDialog.getColor(self.polNodeColor, self, "Cor do Poligono de Nodes")
        if col.isValid():
            self.polNodeColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setPolNodeWidth(self):
        width, ok = QInputDialog.getDouble(self, "Espessura da linha - Poligono de Nodes",
            "Espessura (mm):", self.polNodeOutlineWidth, 0.1, 20.0, 2)
        if ok:
            self.polNodeOutlineWidth = width
            self._saveParams()
            self.showVisibleMapLayers()

    def setPolNodeTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia - Poligono de Nodes",
            "Opacidade (%):", int(self.polNodeOpacity * 100), 0, 100, 5)
        if ok:
            self.polNodeOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def setPolShotColor(self):
        col = QColorDialog.getColor(self.polShotColor, self, "Cor do Poligono de Shots")
        if col.isValid():
            self.polShotColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setPolShotWidth(self):
        width, ok = QInputDialog.getDouble(self, "Espessura da linha - Poligono de Shots",
            "Espessura (mm):", self.polShotOutlineWidth, 0.1, 20.0, 2)
        if ok:
            self.polShotOutlineWidth = width
            self._saveParams()
            self.showVisibleMapLayers()

    def setPolShotTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia - Poligono de Shots",
            "Opacidade (%):", int(self.polShotOpacity * 100), 0, 100, 5)
        if ok:
            self.polShotOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def setHaloColor(self):
        col = QColorDialog.getColor(self.haloColor, self, "Cor do Halo")
        if col.isValid():
            self.haloColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setHaloWidth(self):
        width, ok = QInputDialog.getDouble(self, "Espessura da linha - Halo",
            "Espessura (mm):", self.haloOutlineWidth, 0.1, 20.0, 2)
        if ok:
            self.haloOutlineWidth = width
            self._saveParams()
            self.showVisibleMapLayers()

    def setHaloTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia do Halo",
            "Opacidade (%):", int(self.haloOpacity * 100), 0, 100, 5)
        if ok:
            self.haloOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def setRingFenceColor(self):
        col = QColorDialog.getColor(self.ringFenceColor, self, "Cor do Ring Fence")
        if col.isValid():
            self.ringFenceColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setRingFenceWidth(self):
        width, ok = QInputDialog.getDouble(self, "Espessura da linha - Ring Fence",
            "Espessura (mm):", self.ringFenceOutlineWidth, 0.1, 20.0, 2)
        if ok:
            self.ringFenceOutlineWidth = width
            self._saveParams()
            self.showVisibleMapLayers()

    def setRingFenceTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia - Ring Fence",
            "Opacidade (%):", int(self.ringFenceOpacity * 100), 0, 100, 5)
        if ok:
            self.ringFenceOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def setObsSurfColor(self):
        col = QColorDialog.getColor(self.obsSurfColor, self, "Cor - Obstrucoes Superficie")
        if col.isValid():
            self.obsSurfColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setObsSurfSize(self):
        size, ok = QInputDialog.getDouble(self, "Tamanho - Obstrucoes Superficie",
            "Tamanho:", self.obsSurfSize, 0.1, 50.0, 1)
        if ok:
            self.obsSurfSize = size
            self._saveParams()
            self.showVisibleMapLayers()

    def setObsSurfTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia - Obstrucoes Superficie",
            "Opacidade (%):", int(self.obsSurfOpacity * 100), 0, 100, 5)
        if ok:
            self.obsSurfOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def setObsSubsurfColor(self):
        col = QColorDialog.getColor(self.obsSubsurfColor, self, "Cor - Obstrucoes Subsuperficie")
        if col.isValid():
            self.obsSubsurfColor = col
            self._saveParams()
            self.showVisibleMapLayers()

    def setObsSubsurfSize(self):
        size, ok = QInputDialog.getDouble(self, "Tamanho (pontos) - Obstrucoes Subsuperficie",
            "Tamanho:", self.obsSubsurfSize, 0.1, 50.0, 1)
        if ok:
            self.obsSubsurfSize = size
            self._saveParams()
            self.showVisibleMapLayers()

    def setObsSubsurfWidth(self):
        width, ok = QInputDialog.getDouble(self, "Espessura da linha (linhas) - Obstrucoes Subsuperficie",
            "Espessura (mm):", self.obsSubsurfWidth, 0.1, 20.0, 2)
        if ok:
            self.obsSubsurfWidth = width
            self._saveParams()
            self.showVisibleMapLayers()

    def setObsSubsurfTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparencia - Obstrucoes Subsuperficie",
            "Opacidade (%):", int(self.obsSubsurfOpacity * 100), 0, 100, 5)
        if ok:
            self.obsSubsurfOpacity = opacity_pct / 100.0
            self._saveParams()
            self.showVisibleMapLayers()

    def _refreshLogoOverlay(self):
        """ (Re)draw the logo overlay on the map canvas from
        self.logo_path -- at startup (initUI) and whenever a project's
        JSON picks another logo. Removed if there is no logo. """
        if not hasattr(self, 'map_canvas'):
            return
        logo_pix = QPixmap(self.logo_path) if os.path.exists(self.logo_path or '') else QPixmap()
        if logo_pix.isNull():
            if self.logoLabel:
                self.logoLabel.hide()
            return
        logo_pix = logo_pix.scaled(LOGO_MAX_WIDTH_PX, LOGO_HEIGHT_PX,
                                   Qt.KeepAspectRatio, Qt.SmoothTransformation)
        if not self.logoLabel:
            self.logoLabel = QLabel(self.map_canvas)
            self.logoLabel.setAttribute(Qt.WA_TransparentForMouseEvents, True)
            # Follow the CANVAS size itself (not only the main window's
            # resizeEvent): at startup the canvas gets its final size
            # only after the window is shown/maximized and docks/toolbars
            # are laid out, which left the logo stranded mid-canvas. The
            # filter repositions it on every canvas Resize/Show.
            self.map_canvas.installEventFilter(self)
        self.logoLabel.setPixmap(logo_pix)
        self.logoLabel.adjustSize()
        self.logoLabel.raise_()
        self._positionLogo()

    def _applyLogoSettings(self):
        """ Apply self.logoSetting/self.iconSetting (the JSON's "logo"
        and "icon"): logo for the map overlay, Shooting Diagram, Survey
        Report and vessel animation; icon for the window and for the
        .desktop launcher (GNOME on Wayland only shows the launcher's
        icon in the taskbar, so its Icon= line is updated -- visible
        from the next time the app is opened). A file that doesn't
        exist is reported in the terminal and the default is used. """
        # Each project belongs to a client: images in the project's own
        # working folder (see _workDirLogoIcon) win over the app's
        # defaults in ICONS/; an explicit non-default path in the JSON
        # still wins over both.
        wd_logo, wd_icon = self._workDirLogoIcon()
        logo_set = self.logoSetting if self.logoSetting not in (LOGO_FILENAMES[0], '') else None
        icon_set = self.iconSetting if self.iconSetting not in (ICON_FILENAME, '') else None

        logo = _resolveAppFile(logo_set) if logo_set else None
        if logo_set and not logo:
            print("[logo] arquivo do JSON nao encontrado: %s" % logo_set)
        logo = logo or wd_logo or _resolveAppFile(self.logoSetting)
        _setLogoFile(logo)
        self.logo_path = _logoFilePath() or ''

        icon = _resolveAppFile(icon_set) if icon_set else None
        if icon_set and not icon:
            print("[icon] arquivo do JSON nao encontrado: %s" % icon_set)
        icon = icon or wd_icon or _resolveAppFile(ICON_FILENAME)
        icon = icon or self.logo_path
        if icon:
            self.setWindowIcon(QIcon(icon))
            self._syncDesktopIcon(icon)
        self.iconeProjeto = icon or None
        self._iconeBotaoClaude()
        self._refreshLogoOverlay()

    def _workDirLogoIcon(self):
        """ (logo, icon) found in the project's working folder -- the
        folder of the open project's .json, then output_dir, then
        input_dir (top level only). Icon: an image whose name contains
        "icon" (e.g. UFF_icon.png); logo: an image whose name contains
        "logo", or else the only other image there (e.g. UFF.png).
        None for what isn't found. """
        exts = ('.png', '.jpg', '.jpeg', '.svg')
        dirs = []
        if getattr(self, 'currentProjectPath', None):
            dirs.append(os.path.dirname(self.currentProjectPath))
        dirs += [getattr(self, 'output_dir', None), getattr(self, 'input_dir', None)]
        app_dir = os.path.dirname(os.path.realpath(__file__))
        logo = icon = None
        seen = set()
        for d in dirs:
            if not d or not os.path.isdir(d):
                continue
            d = os.path.realpath(d)
            if d in seen or d == app_dir:
                continue
            seen.add(d)
            try:
                imgs = sorted(f for f in os.listdir(d)
                              if f.lower().endswith(exts) and os.path.isfile(os.path.join(d, f)))
            except OSError:
                continue
            icons = [f for f in imgs if 'icon' in f.lower()]
            others = [f for f in imgs if 'icon' not in f.lower()]
            logos = [f for f in others if 'logo' in f.lower()] or (others if len(others) == 1 else [])
            if icon is None and icons:
                icon = os.path.join(d, icons[0])
            if logo is None and logos:
                logo = os.path.join(d, logos[0])
            if logo and icon:
                break
        return logo, icon

    def _syncDesktopIcon(self, icon):
        """ Point the Icon= line of this app's .desktop launcher
        (~/.local/share/applications/<desktopFileName>.desktop, see
        Map.py) at icon. Does nothing if there is no such launcher. """
        try:
            from PyQt5.QtGui import QGuiApplication
            name = QGuiApplication.desktopFileName()
            if not name:
                return
            path = os.path.join(os.path.expanduser('~/.local/share/applications'), name + '.desktop')
            if not os.path.isfile(path):
                return
            with open(path, 'r') as f:
                lines = f.read().splitlines()
            new = [('Icon=%s' % icon) if l.startswith('Icon=') else l for l in lines]
            if new != lines:
                with open(path, 'w') as f:
                    f.write('\n'.join(new) + '\n')
        except Exception as e:
            print("[icon] nao foi possivel atualizar o lancador: %s" % e)

    def _positionLogo(self):
        """ Keep the GISIS logo overlay pinned to the bottom-left corner
        of the map canvas, with a small margin. """
        if not getattr(self, 'logoLabel', None):
            return
        margin = 10
        x = margin
        y = max(self.map_canvas.height() - self.logoLabel.height() - margin, 0)
        self.logoLabel.move(x, y)
        self.logoLabel.show()
        self.logoLabel.raise_()

    def _updateProjectNameLabel(self):
        """ Refresh the top-left canvas overlay with the name of the
        currently open/saved project (self.currentProjectPath), or a
        neutral placeholder when no project has been loaded/saved this
        session -- called from openProjectFile/saveProjectAs whenever
        that path changes. """
        if not getattr(self, 'projectNameLabel', None):
            return
        if self.currentProjectPath:
            name = os.path.splitext(os.path.basename(self.currentProjectPath))[0]
            self.projectNameLabel.setText("Project: %s" % name)
            self.projectNameLabel.setToolTip(self.currentProjectPath)
        else:
            self.projectNameLabel.setText("No project loaded")
            self.projectNameLabel.setToolTip('')
        self.projectNameLabel.adjustSize()
        self._positionProjectNameLabel()

    def _positionProjectNameLabel(self):
        """ Keep the project-name overlay pinned to the top-left corner
        of the map canvas, with a small margin. """
        if not getattr(self, 'projectNameLabel', None):
            return
        margin = 10
        self.projectNameLabel.move(margin, margin)

    # Layer key -> attribute holding its single flat QColor (Layer
    # Preferences), used by _updateLayersLegend below for the swatch next
    # to each line. Rasters (bathymetry/fold_map/azimuth_map) and 'grid'
    # aren't a single color (color ramp / default style), so they're left
    # out and just get a neutral bullet.
    _LEGEND_COLOR_ATTR = {
        'nodes': 'nodesColor', 'shots': 'shotsColor', 'sail': 'sailColor',
        'pol2': 'polNodeColor', 'polshot': 'polShotColor', 'halo': 'haloColor',
        'ringfence': 'ringFenceColor', 'obs_surf': 'obsSurfColor',
        'obs_subsurf': 'obsSubsurfColor',
    }

    def _updateLayersLegend(self, active_layers=None):
        """Refresh the interactive layer list using the ACTUAL QGIS canvas layers."""
        lw = getattr(self, 'layersLegendList', None)
        panel = getattr(self, 'layersLegendLabel', None)
        if lw is None or panel is None:
            return

        try:
            canvas_layers = list(active_layers) if active_layers is not None else list(self.map_canvas.layers())
        except Exception:
            canvas_layers = []

        # Also consider layers registered in `lay`, but never let that registry
        # prevent the real canvas layers from being displayed.
        try:
            registry_layers = list(lay)
        except Exception:
            registry_layers = []

        by_name = {}
        for layer in registry_layers + canvas_layers:
            try:
                name = layer.name()
            except Exception:
                continue
            if name:
                by_name[name] = layer

        active_names = []
        for layer in canvas_layers:
            try:
                name = layer.name()
            except Exception:
                continue
            if name and name not in active_names:
                active_names.append(name)

        # Build the displayed order from the persisted order, then append every
        # real layer that wasn't represented there. This deliberately does NOT
        # require names to be present in LAYER_ORDER_KEYS.
        preferred = list(self.layerOrder) if getattr(self, 'layerOrder', None) else list(LAYER_ORDER_KEYS)
        order = [k for k in preferred if k in by_name]
        for name in by_name:
            if name not in order:
                order.append(name)

        for _btn in getattr(self, '_layerLegendDeleteButtons', []):
            try:
                _btn.deleteLater()
            except Exception:
                pass
        self._layerLegendDeleteButtons = []

        self._updatingLayersLegend = True
        try:
            lw.blockSignals(True)
            lw.clear()

            for key in order:
                label = LAYER_ORDER_LABELS.get(key, key)
                item = QListWidgetItem(str(label))
                item.setData(Qt.UserRole, key)
                item.setFlags(item.flags() | Qt.ItemIsUserCheckable |
                              Qt.ItemIsDragEnabled | Qt.ItemIsDropEnabled)
                item.setCheckState(Qt.Checked if key in active_names else Qt.Unchecked)

                # Force readable text regardless of the application's palette.
                item.setForeground(QBrush(Qt.white))
                item.setToolTip('Marque para mostrar/ocultar. Arraste para alterar a ordem.')
                lw.addItem(item)

                # Put the delete control as a small overlay on the list viewport.
                # Using setItemWidget() here would replace the whole QListWidget
                # row and hide its native checkbox/text.
                if not hasattr(self, '_layerLegendDeleteButtons'):
                    self._layerLegendDeleteButtons = []
                delete_btn = QPushButton('✕', lw.viewport())
                delete_btn.setObjectName('layerDeleteButton')
                delete_btn.setFixedSize(24, 24)
                delete_btn.setCursor(Qt.PointingHandCursor)
                delete_btn.setToolTip('Excluir esta camada')
                delete_btn.setStyleSheet(
                    "QPushButton#layerDeleteButton { color: #777777; "
                    "background: #e7e7e7; border: 1px solid #cccccc; "
                    "border-radius: 12px; font-size: 13px; font-weight: bold; padding: 0px; } "
                    "QPushButton#layerDeleteButton:hover { background: #f3caca; "
                    "color: #a00000; border: 1px solid #c88888; } ")
                delete_btn.clicked.connect(lambda _checked=False, k=key: self._deleteLayerFromCanvasLegend(k))
                delete_btn.show()
                self._layerLegendDeleteButtons.append(delete_btn)

            if not getattr(self, '_layerLegendScrollConnected', False):
                try:
                    lw.verticalScrollBar().valueChanged.connect(self._positionLayerLegendDeleteButtons)
                except Exception:
                    pass
                self._layerLegendScrollConnected = True

            if lw.count() == 0:
                empty = QListWidgetItem('Nenhuma camada carregada')
                empty.setForeground(QBrush(Qt.white))
                empty.setFlags(Qt.NoItemFlags)
                lw.addItem(empty)
        finally:
            lw.blockSignals(False)
            self._updatingLayersLegend = False

        lw.setVisible(True)
        lw.setEnabled(True)
        lw.setMinimumHeight(max(110, min(360, 30 * max(1, lw.count()) + 8)))
        lw.setMaximumHeight(360)
        panel.adjustSize()
        panel.show()
        panel.raise_()
        lw.raise_()
        self._positionLayersLegend()
        self._positionLayerLegendDeleteButtons()

    def _canvasLayersLegendContextMenu(self, pos):
        """Show layer actions when right-clicking a layer in ACTIVE LAYERS."""
        lw = getattr(self, 'layersLegendList', None)
        if lw is None:
            return
        item = lw.itemAt(pos)
        if item is None or not item.data(Qt.UserRole):
            return

        lw.setCurrentItem(item)
        key = item.data(Qt.UserRole)
        label = LAYER_ORDER_LABELS.get(key, key)

        context = QMenu(lw)
        pref_menu = getattr(self, 'layerPreferenceMenus', {}).get(key)
        if pref_menu is not None:
            context.addMenu(pref_menu)
            context.addSeparator()

        legend_action = None
        if key == 'fold_map':
            legend_action = context.addAction('Mostrar legenda (escala de cores)')
            legend_action.setCheckable(True)
            legend_action.setChecked(bool(self.foldLegendVisible))
            context.addSeparator()

        remove_action = context.addAction('Remove Layer')
        chosen = context.exec_(lw.viewport().mapToGlobal(pos))

        if legend_action is not None and chosen == legend_action:
            self.setFoldLegendVisible(legend_action.isChecked())
            return

        if chosen == remove_action:
            self._deleteLayerFromCanvasLegend(key)

    def _positionLayerLegendDeleteButtons(self):
        """Keep the X button aligned with the right side of each visible row."""
        lw = getattr(self, 'layersLegendList', None)
        buttons = getattr(self, '_layerLegendDeleteButtons', [])
        if lw is None:
            return
        for i, btn in enumerate(buttons):
            if i >= lw.count():
                btn.hide()
                continue
            rect = lw.visualItemRect(lw.item(i))
            if not rect.isValid() or rect.height() <= 0:
                btn.hide()
                continue
            btn.move(max(0, lw.viewport().width() - btn.width() - 6),
                     rect.y() + max(0, (rect.height() - btn.height()) // 2))
            btn.show()
            btn.raise_()

    def _deleteLayerFromCanvasLegend(self, key):
        """Delete one loaded layer directly from the ACTIVE LAYERS box."""
        if not key:
            return
        layer = next((x for x in list(lay) if x.name() == key), None)
        if layer is None:
            return

        label = LAYER_ORDER_LABELS.get(key, key)
        reply = QMessageBox.question(
            self,
            "Excluir camada",
            "Deseja excluir a camada '%s' do mapa?\n\n"
            "O arquivo original no disco nao sera apagado." % label,
            QMessageBox.Yes | QMessageBox.No,
            QMessageBox.No)
        if reply != QMessageBox.Yes:
            return

        # Use the same cleanup path as View > Layer Order > Delete.
        self._unloadLayer(key)
        self.showVisibleMapLayers()
        self._saveParams()

    def _onCanvasLegendVisibilityChanged(self, item):
        """Apply a visibility checkbox changed directly in the map legend."""
        if getattr(self, '_updatingLayersLegend', False) or item is None:
            return
        key = item.data(Qt.UserRole)
        if not key:
            return
        act = getattr(self, LAYER_ORDER_VIEW_ACTIONS.get(key, ''), None)
        if act is None:
            return

        checked = item.checkState() == Qt.Checked
        # Updating the QAction may itself trigger showLayer/showVisibleMapLayers.
        if act.isChecked() != checked:
            act.setChecked(checked)
        self.showVisibleMapLayers()

    def _onCanvasLegendOrderChanged(self, *args):
        """Save a drag/drop reorder made directly in the map canvas legend."""
        if getattr(self, '_updatingLayersLegend', False):
            return
        if not getattr(self, 'layersLegendList', None):
            return

        shown_order = [
            self.layersLegendList.item(i).data(Qt.UserRole)
            for i in range(self.layersLegendList.count())]
        shown_order = [k for k in shown_order if k]

        # Preserve unloaded layer positions, exactly as View > Layer Order...
        # does, while replacing the loaded portion with the new canvas order.
        old_order = list(self.layerOrder) if self.layerOrder else list(LAYER_ORDER_KEYS)
        leftover = [k for k in old_order if k not in shown_order]
        self.layerOrder = shown_order + [k for k in leftover if k not in shown_order]

        self._saveParams()
        # Reapply the canvas order and refresh the legend without creating a
        # second reorder event (the refresh is protected by the guard above).
        self.showVisibleMapLayers()

    def eventFilter(self, obj, event):
        """Allow the ACTIVE LAYERS title bar to drag the whole overlay.
        Also keeps the logo pinned bottom-left whenever the map canvas
        is resized/shown (see initUI)."""
        if obj is getattr(self, 'map_canvas', None) and event.type() in (QEvent.Resize, QEvent.Show):
            self._positionLogo()
            return False
        title = getattr(self, 'layersLegendTitle', None)
        widget = getattr(self, 'layersLegendLabel', None)
        frame = getattr(self, 'mapFrame', None)
        canvas = getattr(self, 'map_canvas', None)

        lw = getattr(self, 'layersLegendList', None)
        if lw is not None and obj is lw.viewport() and event.type() == QEvent.Resize:
            QTimer.singleShot(0, self._positionLayerLegendDeleteButtons)
            return False

        grip = getattr(self, 'layersLegendGrip', None)
        if obj is grip and widget is not None and canvas is not None:
            if event.type() == QEvent.MouseButtonDblClick:
                # back to the automatic size
                self._layersLegendResizing = False
                self._layersLegendUserSize = None
                self.layersLegendList.setMaximumHeight(360)
                self._positionLayersLegend()
                return True
            if event.type() == QEvent.MouseButtonPress and event.button() == Qt.LeftButton:
                self._layersLegendResizing = True
                self._layersLegendResizeStart = (event.globalPos(), widget.size())
                # let the list grow past its automatic-size cap
                self.layersLegendList.setMaximumHeight(16777215)
                return True
            if event.type() == QEvent.MouseMove and self._layersLegendResizing:
                start_pos, start_size = self._layersLegendResizeStart
                delta = event.globalPos() - start_pos
                self._resizeLayersLegend(start_size.width() + delta.x(),
                                         start_size.height() + delta.y())
                return True
            if event.type() == QEvent.MouseButtonRelease and event.button() == Qt.LeftButton:
                self._layersLegendResizing = False
                return True

        if obj is title and widget is not None and frame is not None and canvas is not None:
            if event.type() == QEvent.MouseButtonPress and event.button() == Qt.LeftButton:
                self._layersLegendDragging = True
                self._layersLegendDragOffset = event.pos()
                title.setCursor(Qt.ClosedHandCursor)
                return True

            if event.type() == QEvent.MouseMove and self._layersLegendDragging:
                global_pos = title.mapToGlobal(event.pos())
                parent_pos = frame.mapFromGlobal(global_pos - self._layersLegendDragOffset)

                # Keep the entire box inside the map canvas.
                canvas_pos = canvas.mapTo(frame, QPoint(0, 0))
                min_x = canvas_pos.x()
                min_y = canvas_pos.y()
                max_x = canvas_pos.x() + canvas.width() - widget.width()
                max_y = canvas_pos.y() + canvas.height() - widget.height()
                x = max(min_x, min(parent_pos.x(), max_x))
                y = max(min_y, min(parent_pos.y(), max_y))

                widget.move(x, y)
                self._layersLegendUserPositioned = True
                widget.raise_()
                return True

            if event.type() == QEvent.MouseButtonRelease and event.button() == Qt.LeftButton:
                self._layersLegendDragging = False
                title.setCursor(Qt.OpenHandCursor)
                return True

        return QMainWindow.eventFilter(self, obj, event)

    def _resizeLayersLegend(self, w, h):
        """ Resize the ACTIVE LAYERS box to w x h (dragged with its
        bottom-right grip), never smaller than its contents' minimum nor
        past the bottom/right edge of the map canvas. The size is kept
        (self._layersLegendUserSize) across legend refreshes/resizes. """
        widget = self.layersLegendLabel
        canvas = self.map_canvas
        frame = getattr(self, 'mapFrame', None) or canvas.parentWidget() or self
        min_size = widget.minimumSizeHint()
        canvas_pos = canvas.mapTo(frame, QPoint(0, 0))
        max_w = canvas_pos.x() + canvas.width() - widget.x()
        max_h = canvas_pos.y() + canvas.height() - widget.y()
        w = max(min_size.width(), min(int(w), max_w))
        h = max(min_size.height(), min(int(h), max_h))
        widget.resize(w, h)
        self._layersLegendUserSize = (w, h)
        widget.raise_()

    def _positionLayersLegend(self):
        """Position the interactive layer control, preserving manual dragging."""
        widget = getattr(self, 'layersLegendLabel', None)
        canvas = getattr(self, 'map_canvas', None)
        frame = getattr(self, 'mapFrame', None)
        if widget is None or canvas is None:
            return
        if frame is None:
            frame = canvas.parentWidget() or self

        # keep the size the user dragged it to (see _resizeLayersLegend),
        # else fit the contents
        user_size = getattr(self, '_layersLegendUserSize', None)
        if user_size:
            widget.resize(max(widget.minimumSizeHint().width(), user_size[0]),
                          max(widget.minimumSizeHint().height(), user_size[1]))
        else:
            widget.adjustSize()

        # Once the user has dragged the box, do not snap it back to the
        # top-left corner on every legend refresh or window resize.
        if not getattr(self, '_layersLegendUserPositioned', False):
            margin = 10
            try:
                pos = canvas.mapTo(frame, QPoint(margin, margin))
                left, top = pos.x(), pos.y()
            except Exception:
                left, top = margin, margin
            # Keep it below the project-name badge when that badge is visible.
            if getattr(self, 'projectNameLabel', None) and self.projectNameLabel.isVisible():
                p = self.projectNameLabel.mapTo(frame, QPoint(0, self.projectNameLabel.height() + 6))
                top = max(top, p.y())
            widget.move(left, top)
        else:
            # Resize can make a previously valid position fall outside the
            # canvas, so clamp the existing position without changing it otherwise.
            canvas_pos = canvas.mapTo(frame, QPoint(0, 0))
            min_x = canvas_pos.x()
            min_y = canvas_pos.y()
            max_x = max(min_x, canvas_pos.x() + canvas.width() - widget.width())
            max_y = max(min_y, canvas_pos.y() + canvas.height() - widget.height())
            x = max(min_x, min(widget.x(), max_x))
            y = max(min_y, min(widget.y(), max_y))
            widget.move(x, y)

        widget.raise_()
        widget.show()

    def _updateSurveyInfoLegend(self):
        """ Refresh the survey-info overlay (bottom-right corner of the
        map canvas): a quick summary of the currently loaded Nodes/Sail
        Lines -- numero de OBN (node points), numero de linhas OBN,
        numero de linhas sail lines, espacamento das sail lines e
        numero de fontes. Called from showVisibleMapLayers, right
        alongside _updateLayersLegend, so it refreshes whenever nodes/
        shots/sail are loaded, (re)generated, or hidden. Hidden
        whenever there's no nodes/sail layer to summarize. """
        if not getattr(self, 'surveyInfoLabel', None):
            return

        nodes_layer = next((x for x in lay if x.name() == 'nodes'), None)
        sail_layer = next((x for x in lay if x.name() == 'sail'), None)

        if nodes_layer is None and sail_layer is None:
            self.surveyInfoLabel.hide()
            return

        def _lineCount(layer):
            """ Cheap line count: number of distinct 'l' field values
            (this app's own generated/loaded nodes/shots/sail files
            always carry a reliable 'l' -- no need for the heavier
            geometric clustering _layerLineStats does for the Survey
            Report). Returns None if the field isn't found. """
            if layer is None:
                return None
            l_idx = self._findFieldIndex(layer, 'l')
            if l_idx < 0:
                return None
            # cached per layer object + feature count: this runs on every
            # show/hide, and walking every feature of a big sail/nodes
            # layer each time was noticeable
            ck = (layer.id(), layer.featureCount())
            if ck in self._lineCountCache:
                return self._lineCountCache[ck]
            req = QgsFeatureRequest().setFlags(QgsFeatureRequest.NoGeometry).setSubsetOfAttributes([l_idx])
            vals = set()
            for feat in layer.getFeatures(req):
                vals.add(feat.attribute(l_idx))
            self._lineCountCache[ck] = len(vals)
            return len(vals)

        n_obn = nodes_layer.featureCount() if nodes_layer is not None else None
        n_obn_lines = _lineCount(nodes_layer)
        n_sail_lines = _lineCount(sail_layer)

        sail_spacing = self.sailDy
        if sail_spacing is None:
            sail_spacing = self.shotsDesignNSources * self.shotsDesignDy

        n_sources = self.shotsNSources if self.shotsNSources is not None else self.shotsDesignNSources

        def _fmt(v, suffix=""):
            return "--" if v is None else ("%d%s" % (v, suffix) if isinstance(v, int) else ("%.1f%s" % (v, suffix)))

        rows = [
            "<b>Survey</b>",
            "N&ordm; OBN: %s" % _fmt(n_obn),
            "N&ordm; linhas OBN: %s" % _fmt(n_obn_lines),
            "N&ordm; linhas Sail: %s" % _fmt(n_sail_lines),
            "Espacamento Sail: %s" % _fmt(sail_spacing, " m"),
            "N&ordm; fontes: %s" % _fmt(n_sources),
        ]
        self.surveyInfoLabel.setText("<br>".join(rows))
        self.surveyInfoLabel.adjustSize()
        self.surveyInfoLabel.show()
        self.surveyInfoLabel.raise_()
        self._positionSurveyInfoLegend()

    def _positionSurveyInfoLegend(self):
        """ Keep the survey-info legend overlay pinned to the bottom-
        right corner of the map canvas, with a small margin. """
        if not getattr(self, 'surveyInfoLabel', None):
            return
        margin = 10
        x = max(self.map_canvas.width() - self.surveyInfoLabel.width() - margin, 0)
        y = max(self.map_canvas.height() - self.surveyInfoLabel.height() - margin, 0)
        self.surveyInfoLabel.move(x, y)

    def _updateCrsLabel(self):
        """ Refresh the Project CRS readout in the status bar (next to the
        X/Y coordinates) -- called on startup and whenever self.projectCRS
        changes (setProjectCRS, and _applyParams via Open Project). """
        if not getattr(self, 'lblCRS', None):
            return
        self.lblCRS.setText(self.projectCRS)
        self.lblCRS.setToolTip("Project CRS: %s (File > Set Project CRS...)" % self.projectCRS)

    def showEvent(self, event):
        QMainWindow.showEvent(self, event)
        # final layout only settles after the first show -- reposition
        # the logo on the next event-loop tick, once sizes are real
        QTimer.singleShot(0, self._positionLogo)

    def resizeEvent(self, event):
        QMainWindow.resizeEvent(self, event)
        self._positionLogo()
        self._positionProjectNameLabel()
        self._positionLayersLegend()
        self._positionFoldLegend()
        self._positionSurveyInfoLegend()

    def _askLineGeometry(self, friendly_name, title, ask_n_sources=False):
        """ Ask, right after a nodes/shots/sail layer is loaded manually
        (Layers menu), whether to enter the real design azimuth and X/Y
        spacing directly, instead of letting the Survey Report try to
        measure/estimate them from the loaded geometry -- which can be
        thrown off by a skipped station, noisy real-world coordinates,
        or edge effects near an irregular polygon. Since these are
        normally known design values (whoever built the survey knows
        them), entering them directly is more reliable than any
        geometric measurement.

        Returns (azimuth, dx, dy): each is the value entered, or None if
        the user answered "Nao" to the initial question, or canceled
        that specific field's dialog (in which case just that value
        falls back to automatic measurement/estimation in
        _layerLineStats). Layers generated by Design > Generate Nodes/Shots
        already know these values exactly and don't call this.

        If ask_n_sources is True (shots only), also asks for the number
        of sources (flip-flop/flip-flap-flop) actually used to acquire
        this layer, and a 4th value, n_sources, is returned (int, or
        None if declined/canceled) -- used by the Survey Report instead
        of the Design (forward-looking) default. """
        reply = QMessageBox.question(self, title,
            "Quer entrar com o azimute e o espacamento X/Y das linhas de %s?" % friendly_name,
            QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
        if reply != QMessageBox.Yes:
            return (None, None, None, None) if ask_n_sources else (None, None, None)

        azimuth, ok1 = QInputDialog.getDouble(self, title,
            "Direcao das linhas de %s (azimute, graus, 0 = Norte):" % friendly_name,
            0.0, 0.0, 359.9, 1)
        azimuth = azimuth if ok1 else None

        dx, ok2 = QInputDialog.getDouble(self, title,
            "Espacamento de %s -- eixo X, ao longo da linha (m):" % friendly_name,
            50.0, 0.01, 100000.0, 2)
        dx = dx if ok2 else None

        dy, ok3 = QInputDialog.getDouble(self, title,
            "Espacamento de %s -- eixo Y, entre linhas (m):" % friendly_name,
            50.0, 0.01, 100000.0, 2)
        dy = dy if ok3 else None

        if not ask_n_sources:
            return azimuth, dx, dy

        n_sources, ok4 = QInputDialog.getInt(self, title,
            "Numero de fontes (flip-flop/flip-flap-flop) de %s:" % friendly_name,
            self.shotsDesignNSources, 1, 6, 1)
        n_sources = n_sources if ok4 else None

        return azimuth, dx, dy, n_sources

    def _syncShotsDesignDefaults(self):
        """ Copy whichever of self.shotsAzimuth/shotsDx/shotsDy/
        shotsNSources are currently known (not None) -- for the shots
        layer just loaded (via _askLineGeometry, Layers menu) or
        generated (Design > Generate Shots) -- into the persisted
        Shots Grid (Design) defaults (shotsDesignAzimuth/Dx/Dy/
        NSources). That way "direcao da linha", "intervalo de fonte"
        (shot interval, dx) and "numero de fontes" always reflect the
        shots actually in use, and show up as the pre-filled defaults
        the next time they're needed -- e.g. Shooting Diagram's
        dialogs -- instead of always resetting to whatever was last
        set under Design > Shots Grid (Design), or a fixed hardcoded
        default. Called after every read/generate of 'shots'; a value
        that's still None (e.g. the user declined to inform it, or
        canceled that one field) simply leaves the existing default
        untouched. """
        if self.shotsAzimuth is not None:
            self.shotsDesignAzimuth = self.shotsAzimuth
        if self.shotsDx is not None:
            self.shotsDesignDx = self.shotsDx
        if self.shotsDy is not None:
            self.shotsDesignDy = self.shotsDy
        if self.shotsNSources is not None:
            self.shotsDesignNSources = self.shotsNSources
        self._saveParams()

    def _syncNodesDesignDefaults(self):
        """ Nodes equivalent of _syncShotsDesignDefaults() above: copy
        whichever of self.nodesAzimuth/nodesDx/nodesDy are currently
        known (not None) -- for the nodes layer just loaded via
        _askLineGeometry (Layers menu), or generated (Design > Generate
        Nodes) -- into the persisted Nodes Grid (Design) defaults
        (nodesDesignAzimuth/Dx/Dy), so "direcao da linha" and
        "intervalo de nodes" (dx) always reflect the nodes actually in
        use, and are what gets saved/reloaded by Save/Open Project. """
        if self.nodesAzimuth is not None:
            self.nodesDesignAzimuth = self.nodesAzimuth
        if self.nodesDx is not None:
            self.nodesDesignDx = self.nodesDx
        if self.nodesDy is not None:
            self.nodesDesignDy = self.nodesDy
        self._saveParams()

    def _resolveNodesGeometry(self, title):
        """ Sets self.nodesAzimuth/nodesDx/nodesDy for a nodes layer
        just loaded via the Layers menu (ogrNodesInput/txtNodesInput).

        If a project has been opened this session (File > Open
        Project), these are already known -- the project's own Nodes
        Grid (Design) defaults are used directly, with NO dialog asked,
        since a loaded project already states the survey's real
        geometry. Otherwise, falls back to asking via _askLineGeometry
        as always, and syncs the answer into those Design defaults
        afterwards (_syncNodesDesignDefaults) so it's available as a
        default from here on -- including if the user then does Save
        Project. """
        if self._projectOpened:
            self.nodesAzimuth = self.nodesDesignAzimuth
            self.nodesDx = self.nodesDesignDx
            self.nodesDy = self.nodesDesignDy
        else:
            self.nodesAzimuth, self.nodesDx, self.nodesDy = self._askLineGeometry("nodes", title)
            self._syncNodesDesignDefaults()

    def _resolveShotsGeometry(self, title):
        """ Shots equivalent of _resolveNodesGeometry() above -- sets
        self.shotsAzimuth/shotsDx/shotsDy/shotsNSources for a shots
        layer just loaded via the Layers menu (ogrShotsInput/
        txtShotsInput), taking them straight from Shots Grid (Design)
        with no dialog when a project is already open this session, or
        asking (and syncing the answer back) otherwise. """
        if self._projectOpened:
            self.shotsAzimuth = self.shotsDesignAzimuth
            self.shotsDx = self.shotsDesignDx
            self.shotsDy = self.shotsDesignDy
            self.shotsNSources = self.shotsDesignNSources
        else:
            self.shotsAzimuth, self.shotsDx, self.shotsDy, self.shotsNSources = self._askLineGeometry(
                "shots", title, ask_n_sources=True)
            self._syncShotsDesignDefaults()

    def showXY( self, p ):
       """ SLOT. Show coordinates, rounded to 1 decimal place """
       self.lblXY.setText( "%.1f | %.1f" % (p.x(), p.y()) )

    def connect_pt(self):
        self.map_canvas.setMapTool(self.tool_connect)
        self.connect_action.setChecked(True)

    AREA_SELECT_MODES = (
        ('rect', 'Retangulo', 'Arraste um retangulo no mapa'),
        ('circle', 'Circulo', 'Clique no centro e arraste ate o raio'),
        ('polygon', 'Poligono (desenhar)',
         'Clique os vertices; botao direito, duplo clique ou Enter fecha; '
         'Backspace desfaz o ultimo vertice; Esc cancela'),
    )

    def _areaSelectModeMenu(self, global_pos):
        """ Right-click on the Select Area button: choose rectangle,
        circle or a polygon drawn by the user; picking one also turns
        the tool on. """
        menu = QMenu(self)
        group = QActionGroup(menu)
        for mode, label, tip in self.AREA_SELECT_MODES:
            act = menu.addAction(label)
            act.setCheckable(True)
            act.setChecked(mode == self.areaSelectMode)
            act.setStatusTip(tip)
            act.setData(mode)
            group.addAction(act)
        chosen = menu.exec_(global_pos)
        if chosen is not None:
            self.areaSelectMode = chosen.data()
            self._saveParams()
            self.selectArea()

    def selectArea(self):
        tools = {'rect': self.tool_area_select,
                 'circle': self.tool_area_circle,
                 'polygon': self.tool_area_polygon}
        self.map_canvas.setMapTool(tools.get(self.areaSelectMode, self.tool_area_select))
        self.area_select_action.setChecked(True)
        tip = dict((m, t) for m, l, t in self.AREA_SELECT_MODES).get(self.areaSelectMode, '')
        self.statusbar.showMessage("Select Area (%s): %s" % (
            dict((m, l) for m, l, t in self.AREA_SELECT_MODES).get(self.areaSelectMode, ''), tip))

    def countInCircle(self, center, radius, ctrl_held=False):
        """ SLOT for tool_area_circle -- same report as countInArea, in
        a circle (96-sided polygon, close to the rubber band drawn). """
        if radius <= 0:
            return
        # 96-sided polygon drawn slightly OUTSIDE the circle (vertex
        # radius r/cos(pi/n), +0.05%) so points right on the circle
        # (distance == radius) are still counted
        n = 96
        rv = radius / math.cos(math.pi / n)
        pts = [QgsPointXY(center.x() + rv * math.cos(2 * math.pi * i / n),
                          center.y() + rv * math.sin(2 * math.pi * i / n))
               for i in range(n + 1)]
        header = ("Area selecionada (circulo):\nCentro: %.1f, %.1f   Raio: %.1f m\n"
                  % (center.x(), center.y(), radius))
        self._countInGeometry(QgsGeometry.fromPolygonXY([pts]), header)

    def countInPolygon(self, geom):
        """ SLOT for tool_area_polygon -- same report as countInArea,
        inside the polygon drawn by the user. """
        n_vertices = max(len(geom.asPolygon()[0]) - 1, 0) if not geom.isMultipart() else 0
        header = "Area selecionada (poligono, %d vertices):\n" % n_vertices
        self._countInGeometry(geom, header)

    def countInArea(self, rect, ctrl_held=False):
        header = ("Area selecionada:\nX: [%.1f, %.1f]   Y: [%.1f, %.1f]\n"
                  % (rect.xMinimum(), rect.xMaximum(), rect.yMinimum(), rect.yMaximum()))
        self._countInGeometry(QgsGeometry.fromRect(rect), header)

    def _countInGeometry(self, area_geom, header):
        """ SLOT for tool_area_select.area_selected -- reports on
        whichever layer is currently drawn on TOP of the map, i.e. the
        first one in map_canvas.layers() (which follows the same order
        as View > Layer Order..., topmost/first = drawn on top). There's
        no separate layer combo any more -- to analyze a different
        layer, just move it to the top of the Layer Order first.

        Point layers (nodes/shots/sail/grid) get a point-in-rectangle
        count; fold_map gets bin count + fold min/max/mean (as before,
        since "counting points" doesn't apply to a polygon/bin layer);
        any other vector layer (pol2/polshot/halo) gets a feature-
        intersects-rectangle count; a raster (bathymetry) isn't counted
        at all -- there's nothing to select there. """
        layers_on_top = self.map_canvas.layers()
        layer = layers_on_top[0] if layers_on_top else None
        layer_key = layer.name() if layer else None
        friendly_name = LAYER_ORDER_LABELS.get(layer_key, layer_key) if layer_key else None

        header += "Area: %.3f km2\n\n" % (area_geom.area() / 1.0e6)
        # prepared geometry + bounding-box prefilter: fast point-in-
        # polygon tests even on a big shots layer
        engine = QgsGeometry.createGeometryEngine(area_geom.constGet())
        engine.prepareGeometry()
        bbox_request = QgsFeatureRequest().setFilterRect(area_geom.boundingBox())

        if layer is None or not layer.isValid():
            QMessageBox.information(self, "Contagem na Area",
                header + "Nenhuma camada visivel no topo do Layer Order "
                "(View > Layer Order...) para analisar.")
            self.area_select_action.setChecked(False)
            return

        if layer_key == 'fold_map':
            # fold_map is a polygon (bin) layer -- "counting" points
            # doesn't apply, so report bin count + fold min/max/mean
            # instead, over every bin that overlaps the selected area
            fold_values = []
            for f in layer.getFeatures(bbox_request):
                geom = f.geometry()
                if geom and not geom.isEmpty() and engine.intersects(geom.constGet()):
                    fold_values.append(f['fold'])
            if fold_values:
                msg = (header + "Fold Map: %d bin(s) na area\n"
                       "Fold minimo: %d\nFold maximo: %d\nFold medio: %.1f"
                       % (len(fold_values), min(fold_values), max(fold_values),
                          sum(fold_values) / float(len(fold_values))))
            else:
                msg = header + "Nenhum bin de Fold Map na area."
        elif isinstance(layer, QgsRasterLayer):
            msg = (header + "'%s' e uma camada raster -- Select Area nao conta "
                   "feicoes nela; suba outra camada no Layer Order (View > Layer "
                   "Order...) para analisar." % friendly_name)
        elif layer.geometryType() == QgsWkbTypes.PointGeometry:
            count = 0
            for f in layer.getFeatures(bbox_request):
                geom = f.geometry()
                if geom and not geom.isEmpty() and engine.intersects(geom.constGet()):
                    count += 1
            msg = header + "%s: %d" % (friendly_name, count)
        else:
            count = 0
            for f in layer.getFeatures(bbox_request):
                geom = f.geometry()
                if geom and not geom.isEmpty() and engine.intersects(geom.constGet()):
                    count += 1
            msg = header + "%s: %d feicao(oes) na area" % (friendly_name, count)

        QMessageBox.information(self, "Contagem na Area", msg)
        self.area_select_action.setChecked(False)

    # ------------------------------------------------------------------
    # Edit tab: select (rectangle/click), delete, move (drag) and list
    # points of whichever layer is set as "Active Layer" (nodes/shots/
    # sail). Selection is kept as a set of feature ids (editSelectedFids)
    # of the CURRENTLY loaded active layer -- cleared whenever the active
    # layer changes, or right after a Delete/Move actually rewrites that
    # layer's file and reloads it (a fresh QgsVectorLayer gets fresh
    # feature ids, so the old ones can't be trusted to still mean the
    # same points afterwards; the user just re-selects if they need to
    # keep editing).
    # ------------------------------------------------------------------

    def setEditActiveLayer(self, layer_key):
        """ SLOT. Edit > Active Layer > (whatever point layers are
        loaded -- see _rebuildEditActiveLayerMenu). This is the ONE
        place the active layer is chosen: it's sticky, staying in
        effect across as many uses of Select as you like until you
        change it here again. """
        if layer_key == self.editActiveLayer:
            return
        self.editActiveLayer = layer_key
        self.editSelectedFids = set()
        act = self.editActiveLayerActs.get(layer_key)
        if act is not None:
            act.setChecked(True)
        layer = next((x for x in lay if x.name() == self.editActiveLayer), None)
        self.tool_edit_click_select.setLayer(layer)
        self._refreshEditSelectionHighlight()

    def _rebuildEditActiveLayerMenu(self):
        """ SLOT for editActiveLayerMenu.aboutToShow -- rebuilds the
        Active Layer submenu right before it's displayed, from whatever
        point layers (nodes/shots/sail/grid/...) are loaded at that
        moment, so it always offers exactly what's actually available
        rather than a fixed nodes/shots/sail list. Also lists 'fold_map'
        (if loaded) -- but Select/Delete/Move/List are genuinely
        point-only throughout this whole Edit pipeline (geom.asPoint()
        everywhere), so picking Fold Map here just makes it the active
        layer; using it is guarded/blocked with a message in
        editSelectMode/deleteEditSelection/applyMoveSelection/
        listEditSelection below, same as a layer that isn't loaded. """
        self.editActiveLayerMenu.clear()
        for act in list(self.editActiveLayerGroup.actions()):
            self.editActiveLayerGroup.removeAction(act)
        self.editActiveLayerActs = {}

        point_layers = [x for x in lay
            if isinstance(x, QgsVectorLayer) and x.isValid()
            and x.geometryType() == QgsWkbTypes.PointGeometry]
        fold_layer = next((x for x in lay if x.name() == 'fold_map' and x.isValid()), None)
        offered_layers = point_layers + ([fold_layer] if fold_layer else [])
        if not offered_layers:
            none_act = self.editActiveLayerMenu.addAction("(no point layer loaded)")
            none_act.setEnabled(False)
            return

        for layer in offered_layers:
            name = layer.name()
            is_fold = (name == 'fold_map')
            act = QAction(name, self, checkable=True)
            if is_fold:
                act.setStatusTip("Fold Map is a polygon (bin) layer -- listed here for reference only; "
                    "Select/Delete/Move/List are point-only and don't work on it")
            else:
                act.setStatusTip('Select/Delete/Move/List in Edit act on the %s layer' % name)
            act.setChecked(name == self.editActiveLayer)
            act.triggered.connect(lambda checked, k=name: self.setEditActiveLayer(k))
            self.editActiveLayerGroup.addAction(act)
            self.editActiveLayerMenu.addAction(act)
            self.editActiveLayerActs[name] = act

    def editSelectMode(self):
        """ SLOT for the "Select" toolbar/menu action -- asks whether to
        select by Point, Rectangle or Circle, for whatever layer is
        currently the Active Layer (Edit > Active Layer -- sticky, not
        asked here every time; see setEditActiveLayer). Canceling the
        chooser, or the active layer not actually being loaded, just
        un-checks the button again (no tool change). Still asks every
        time, but defaults to editSelectShape -- the last shape picked,
        persisted in obn_design_params.json -- instead of always
        defaulting back to Rectangle. """
        layer = next((x for x in lay if x.name() == self.editActiveLayer), None)
        if layer is None or not layer.isValid():
            QMessageBox.information(self, "Select",
                "'%s' is not loaded -- pick a loaded layer first in Edit > Active Layer."
                % self.editActiveLayer)
            self.editSelectAction.setChecked(False)
            return
        if layer.geometryType() != QgsWkbTypes.PointGeometry:
            # Fold Map is offered in Active Layer too (see
            # _rebuildEditActiveLayerMenu), but every step from here on
            # (Point/Rectangle/Circle select,
            # Delete, Move, List) assumes point geometry -- guard it here
            # rather than let it silently misbehave on a polygon layer.
            QMessageBox.information(self, "Select",
                "'%s' e uma camada de poligonos -- Select/Delete/Move/List "
                "so funcionam em camadas de pontos (nodes/shots/sail/etc). "
                "Pra inspecionar bins de Fold Map, use Select Area na barra "
                "de ferramentas." % self.editActiveLayer)
            self.editSelectAction.setChecked(False)
            return

        shapes = ["Point", "Rectangle", "Circle"]
        default_index = shapes.index(self.editSelectShape) if self.editSelectShape in shapes else 1
        shape_choice, ok = QInputDialog.getItem(self, "Select",
            "Selecionar pontos de '%s' por:" % self.editActiveLayer,
            shapes, default_index, False)
        if not ok:
            self.editSelectAction.setChecked(False)
            return

        self.editSelectShape = shape_choice
        self._saveParams()

        if shape_choice == "Point":
            self.tool_edit_click_select.setLayer(layer)
            self.map_canvas.setMapTool(self.tool_edit_click_select)
        elif shape_choice == "Circle":
            self.map_canvas.setMapTool(self.tool_edit_circle_select)
        else:
            self.map_canvas.setMapTool(self.tool_edit_rect_select)
        self.editSelectAction.setChecked(True)

    def editMoveMode(self):
        """ Activates the drag-to-move tool for the current selection --
        called from the right-click context menu (Move Selected), not
        from a toolbar/menu button of its own (moving only makes sense
        once something is already selected). """
        if not self.editSelectedFids:
            QMessageBox.information(self, "Edit",
                "No points selected to move -- select some first with Select.")
            return
        self.editSelectAction.setChecked(False)
        self._updateMoveToolPoints()
        self.map_canvas.setMapTool(self.tool_edit_move)

    def _getEditSpatialIndex(self, layer):
        """ Returns a QgsSpatialIndex (in-memory R-tree -- the same tool
        already used elsewhere in this app for the CMP/pairs
        calculation) over `layer`'s features, building it once and
        reusing it across repeated selections.

        This exists because relying on QgsFeatureRequest.setFilterRect()
        alone turned out to still cost roughly O(total features in the
        layer) for delimited-text layers in practice -- fine for nodes
        (fast), but still slow for shots (many more points), even
        though only a handful end up inside the rectangle/circle. A
        real R-tree we build and own ourselves doesn't depend on the
        provider's own filtering actually being fast.

        Cached by object identity (editSpatialIndexLayer) -- Delete/
        Move/Undo/reload always produce a brand-new QgsVectorLayer
        object even when the name is unchanged, and switching Active
        Layer changes which layer object is passed in, so a plain
        identity check is enough to know the cached index is stale and
        needs rebuilding; nothing needs to invalidate it by hand. """
        if layer is self.editSpatialIndexLayer and self.editSpatialIndex is not None:
            return self.editSpatialIndex
        index = QgsSpatialIndex()
        for f in layer.getFeatures():
            geom = f.geometry()
            if geom and not geom.isEmpty():
                index.insertFeature(f)
        self.editSpatialIndex = index
        self.editSpatialIndexLayer = layer
        return index

    def onEditRectSelected(self, rect, ctrl_held=False):
        """ SLOT for tool_edit_rect_select.area_selected -- adds every
        point of the active layer inside `rect` to the running
        selection. By default the tool then turns itself off (one
        rectangle = one selection, same idea as Select Area) -- hold
        Ctrl while dragging to keep it active and accumulate more.

        Uses a cached QgsSpatialIndex (see _getEditSpatialIndex) to
        find candidate fids in the rectangle's neighborhood without
        scanning every feature in the layer, then fetches just those
        candidates by fid and does the exact containment check --
        what keeps this fast on a big shots layer (tens of thousands
        of points) instead of a full linear scan on every drag. """
        layer = next((x for x in lay if x.name() == self.editActiveLayer), None)
        if layer is None or not layer.isValid():
            QMessageBox.information(self, "Edit", "'%s' layer is not loaded." % self.editActiveLayer)
            return
        index = self._getEditSpatialIndex(layer)
        candidate_ids = index.intersects(rect)
        if candidate_ids:
            request = QgsFeatureRequest().setFilterFids(candidate_ids)
            for f in layer.getFeatures(request):
                geom = f.geometry()
                if geom and not geom.isEmpty() and rect.contains(geom.asPoint()):
                    self.editSelectedFids.add(f.id())
        self._refreshEditSelectionHighlight()
        if not ctrl_held:
            self._disableEditSelectTools()

    def onEditPointPicked(self, fid, ctrl_held=False):
        """ SLOT for tool_edit_click_select.point_picked -- toggles one
        point in/out of the running selection. By default the tool then
        turns itself off (one click = one point) -- hold Ctrl while
        clicking to keep it active and pick more points in a row. """
        if fid is None:
            return
        if fid in self.editSelectedFids:
            self.editSelectedFids.discard(fid)
        else:
            self.editSelectedFids.add(fid)
        self._refreshEditSelectionHighlight()
        if not ctrl_held:
            self._disableEditSelectTools()

    def onEditCircleSelected(self, center, radius, ctrl_held=False):
        """ SLOT for tool_edit_circle_select.circle_selected -- adds
        every point of the active layer within `radius` of `center` to
        the running selection. Same one-shot-unless-Ctrl behavior as
        onEditRectSelected/onEditPointPicked.

        Same spatial-index shortcut as onEditRectSelected: first prune
        to the circle's bounding square using the cached QgsSpatialIndex
        (_getEditSpatialIndex), then do the exact in-circle distance
        check only on that much smaller candidate set -- avoids a
        full-layer scan on every drag. """
        layer = next((x for x in lay if x.name() == self.editActiveLayer), None)
        if layer is None or not layer.isValid():
            QMessageBox.information(self, "Edit", "'%s' layer is not loaded." % self.editActiveLayer)
            return
        r2 = radius * radius
        bbox = QgsRectangle(center.x() - radius, center.y() - radius,
                             center.x() + radius, center.y() + radius)
        index = self._getEditSpatialIndex(layer)
        candidate_ids = index.intersects(bbox)
        if candidate_ids:
            request = QgsFeatureRequest().setFilterFids(candidate_ids)
            for f in layer.getFeatures(request):
                geom = f.geometry()
                if not geom or geom.isEmpty():
                    continue
                pt = geom.asPoint()
                dx = pt.x() - center.x()
                dy = pt.y() - center.y()
                if dx * dx + dy * dy <= r2:
                    self.editSelectedFids.add(f.id())
        self._refreshEditSelectionHighlight()
        if not ctrl_held:
            self._disableEditSelectTools()

    def _disableEditSelectTools(self):
        """ Turn off Select after one selection action (unless Ctrl was
        held -- see onEditRectSelected/onEditPointPicked/
        onEditCircleSelected) and return the canvas to Pan, so a plain
        click/drag afterwards navigates the map instead of silently
        still selecting. """
        self.editSelectAction.setChecked(False)
        self.map_canvas.setMapTool(self.tool_pan)
        self.actionPan.setChecked(True)

    def _selectedFeaturePoints(self):
        """ Positions (QgsPointXY) of the currently selected features
        in the active layer -- fetched directly by fid
        (QgsFeatureRequest.setFilterFids), NOT by scanning every
        feature in the layer. This is what _refreshEditSelectionHighlight
        and _updateMoveToolPoints used to do (a full getFeatures() loop
        checking "is this one selected?" for every point), which was
        the main reason selecting on a big shots layer felt slow: every
        selection action was doing multiple full-layer scans. Fetching
        by fid is O(selected), not O(total), so this stays fast
        regardless of how many thousands of shots are loaded. """
        layer = next((x for x in lay if x.name() == self.editActiveLayer), None)
        points = []
        if layer is not None and self.editSelectedFids:
            request = QgsFeatureRequest().setFilterFids(list(self.editSelectedFids))
            for f in layer.getFeatures(request):
                geom = f.geometry()
                if geom and not geom.isEmpty():
                    points.append(geom.asPoint())
        return points

    def _refreshEditSelectionHighlight(self):
        """ Redraw the yellow selection-marker rubber band from
        editSelectedFids, update the status bar count, and refresh the
        Move tool's point list (it needs the selection's current
        positions to preview the drag). Created lazily on first call --
        self.map_canvas doesn't exist yet when __init__ sets
        editSelectionRubberband = None. """
        if self.editSelectionRubberband is None:
            self.editSelectionRubberband = QgsRubberBand(self.map_canvas, QgsWkbTypes.PointGeometry)
            self.editSelectionRubberband.setColor(QColor(255, 255, 0))
            self.editSelectionRubberband.setIconSize(14)
            self.editSelectionRubberband.setIcon(QgsRubberBand.ICON_BOX)
        self.editSelectionRubberband.reset(QgsWkbTypes.PointGeometry)

        # addPoint's 2nd arg (doUpdate) forces the rubber band to
        # recompute its geometry AND repaint the canvas right then --
        # passing True for every point (the default) meant a full
        # repaint per point, which is what made highlighting a big
        # selection (thousands of shots) visibly slow on its own, on
        # top of the feature lookups. Batch with doUpdate=False and
        # only let the LAST point trigger the one recompute+repaint.
        points = self._selectedFeaturePoints()
        n = len(points)
        for i, pt in enumerate(points):
            self.editSelectionRubberband.addPoint(pt, i == n - 1)

        self.statusbar.showMessage(
            "Edit (%s): %d point(s) selected" % (self.editActiveLayer, len(self.editSelectedFids)))
        self._updateMoveToolPoints()

    def _updateMoveToolPoints(self):
        self.tool_edit_move.setPoints(self._selectedFeaturePoints())

    def clearEditSelection(self):
        self.editSelectedFids = set()
        self._refreshEditSelectionHighlight()

    def _layerBackingPath(self, layer):
        """ Best-effort resolve the plain .txt file path backing
        `layer`, so Delete/Move can rewrite it in place (in this app's
        own "x y s l" format, same as _saveGridLayer always writes)
        instead of asking a fresh "Save as" every time. Only trusts
        delimitedtext/ogr layers whose resolved path is an existing
        .txt file -- anything else (e.g. a real .shp) returns None, so
        the caller falls back to a normal Save As dialog: this can only
        make Edit faster/quieter, never silently reformat a file this
        app didn't itself create. """
        try:
            if layer is None or layer.dataProvider() is None:
                return None
            provider_name = layer.dataProvider().name()
            uri = layer.dataProvider().dataSourceUri()
            if provider_name == 'delimitedtext':
                path = uri.split('?', 1)[0]
            elif provider_name == 'ogr':
                path = uri.split('|', 1)[0]
            else:
                return None
            if path.startswith('file://'):
                path = path[len('file://'):]
            path = urllib.parse.unquote(path)
            if os.path.isfile(path) and path.lower().endswith('.txt'):
                return path
        except Exception:
            pass
        return None

    def deleteEditSelection(self):
        layer = next((x for x in lay if x.name() == self.editActiveLayer), None)
        if layer is None or not layer.isValid():
            QMessageBox.information(self, "Edit", "'%s' layer is not loaded." % self.editActiveLayer)
            return
        if not self.editSelectedFids:
            QMessageBox.information(self, "Edit", "No points selected.")
            return

        n = len(self.editSelectedFids)
        reply = QMessageBox.question(self, "Delete Selected",
            "Delete %d selected point(s) from '%s'?\n\n"
            "This rewrites the layer's file -- use Undo right after if you "
            "change your mind." % (n, self.editActiveLayer),
            QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
        if reply != QMessageBox.Yes:
            return

        l_idx = self._findFieldIndex(layer, 'l')
        s_idx = self._findFieldIndex(layer, 's')
        rows = []
        for f in layer.getFeatures():
            if f.id() in self.editSelectedFids:
                continue
            geom = f.geometry()
            if not geom or geom.isEmpty():
                continue
            pt = geom.asPoint()
            l_val = f.attribute(l_idx) if l_idx >= 0 else 0
            s_val = f.attribute(s_idx) if s_idx >= 0 else 0
            rows.append((pt.x(), pt.y(), int(s_val), int(l_val)))

        path = self._layerBackingPath(layer)
        self._captureUndoState(self.editActiveLayer, path)
        saved = self._saveGridLayer(rows, self.editActiveLayer, self.editActiveLayer, "Edit",
            ask_save=(path is None), save_path=path)
        if saved:
            self.editSelectedFids = set()
            self._refreshEditSelectionHighlight()
            self._offerSaveOrDiscard("%d point(s) deleted from '%s'." % (n, self.editActiveLayer))

    def applyMoveSelection(self, dx, dy):
        """ SLOT for tool_edit_move.move_complete(dx, dy) -- applies the
        drag offset to every currently selected point and rewrites the
        active layer's file. """
        self.map_canvas.setMapTool(self.tool_pan)
        self.actionPan.setChecked(True)
        layer = next((x for x in lay if x.name() == self.editActiveLayer), None)
        if layer is None or not layer.isValid() or not self.editSelectedFids:
            return

        n = len(self.editSelectedFids)
        l_idx = self._findFieldIndex(layer, 'l')
        s_idx = self._findFieldIndex(layer, 's')
        rows = []
        for f in layer.getFeatures():
            geom = f.geometry()
            if not geom or geom.isEmpty():
                continue
            pt = geom.asPoint()
            x, y = pt.x(), pt.y()
            if f.id() in self.editSelectedFids:
                x += dx
                y += dy
            l_val = f.attribute(l_idx) if l_idx >= 0 else 0
            s_val = f.attribute(s_idx) if s_idx >= 0 else 0
            rows.append((x, y, int(s_val), int(l_val)))

        path = self._layerBackingPath(layer)
        self._captureUndoState(self.editActiveLayer, path)
        saved = self._saveGridLayer(rows, self.editActiveLayer, self.editActiveLayer, "Edit",
            ask_save=(path is None), save_path=path)
        if saved:
            self.editSelectedFids = set()
            self._refreshEditSelectionHighlight()
            self._offerSaveOrDiscard(
                "%d point(s) moved by (%.2f, %.2f) m in '%s'." % (n, dx, dy, self.editActiveLayer))

    def _captureUndoState(self, layer_name, path):
        """ Snapshots path's CURRENT content into editUndoState, right
        before deleteEditSelection/applyMoveSelection overwrite it --
        so undoLastEdit can restore it. Single-level undo: capturing
        again overwrites whatever was captured before, so only the
        most recent in-place Delete/Move can be undone. If path is None
        (the edit is instead about to go through a "Save as" dialog,
        e.g. a layer that wasn't backed by a plain .txt file), there's
        nothing sensible to restore later, so any previous undo state is
        cleared instead of left pointing at a now-unrelated edit. """
        if path is None:
            self.editUndoState = None
            return
        try:
            with open(path, 'r') as f:
                content = f.read()
            self.editUndoState = {'layer_name': layer_name, 'path': path, 'content': content}
        except Exception:
            self.editUndoState = None

    def undoLastEdit(self):
        """ SLOT for the "Undo" toolbar/Select-menu action -- restores
        the single most recent Delete/Move's snapshot (see
        _captureUndoState) and reloads that layer. Single-level: this
        clears editUndoState, so Undo can't be chained further back.
        Shares its restore logic with the Save/Discard popup's Discard
        button via _discardLastEdit -- the only difference here is the
        final confirmation message. """
        if self.editUndoState is None:
            QMessageBox.information(self, "Edit", "Nothing to undo.")
            return
        layer_name = self.editUndoState['layer_name']
        if not self._discardLastEdit():
            return
        QMessageBox.information(self, "Edit", "Last edit on '%s' undone." % layer_name)

    def _discardLastEdit(self):
        """ Restores editUndoState's snapshot to disk and reloads the
        layer -- the shared restore action behind both Undo and the
        Save/Discard popup's Discard button. Returns True on success,
        False if there was nothing to discard or the restore failed
        (a warning is shown in the failure cases; callers should not
        show their own success/failure message on a False return). """
        if self.editUndoState is None:
            return False
        state = self.editUndoState
        try:
            with open(state['path'], 'w') as f:
                f.write(state['content'])
        except Exception as e:
            QMessageBox.warning(self, "Edit", "Erro ao desfazer: %s" % str(e))
            return False

        new_layer = self._reloadTextLayerFile(state['path'], state['layer_name'])
        self.editUndoState = None
        if new_layer is None:
            QMessageBox.warning(self, "Edit",
                "'%s' foi restaurado em disco, mas nao foi possivel recarregar a camada."
                % state['layer_name'])
            return False
        if state['layer_name'] == self.editActiveLayer:
            self.editSelectedFids = set()
            self._refreshEditSelectionHighlight()
        return True

    def _offerSaveOrDiscard(self, summary):
        """ Shown right after Delete/Move completes, in place of a plain
        confirmation message: summary describes what just happened, and
        -- if there's an undo snapshot to fall back to -- "Save" and
        "Discard" buttons let the user keep the change or immediately
        revert it (Discard reuses the same restore logic as Undo). If
        there's nothing to discard back to (e.g. the edit went through
        a "Save as" dialog instead of an in-place rewrite), this just
        shows summary as a plain informational message, same as before
        this feature existed. """
        if self.editUndoState is None:
            QMessageBox.information(self, "Edit", summary)
            return
        box = QMessageBox(self)
        box.setWindowTitle("Edit")
        box.setText(summary + "\n\nManter esta alteracao ou descarta-la e voltar ao estado anterior?")
        box.setIcon(QMessageBox.Information)
        save_btn = box.addButton("Save", QMessageBox.AcceptRole)
        discard_btn = box.addButton("Discard", QMessageBox.DestructiveRole)
        box.setDefaultButton(save_btn)
        box.exec_()
        if box.clickedButton() == discard_btn:
            if self._discardLastEdit():
                QMessageBox.information(self, "Edit", "Alteracao descartada.")

    def listEditSelection(self):
        layer = next((x for x in lay if x.name() == self.editActiveLayer), None)
        if layer is None or not layer.isValid():
            QMessageBox.information(self, "Edit", "'%s' layer is not loaded." % self.editActiveLayer)
            return
        if not self.editSelectedFids:
            QMessageBox.information(self, "Edit", "No points selected.")
            return

        l_idx = self._findFieldIndex(layer, 'l')
        s_idx = self._findFieldIndex(layer, 's')
        rows = []
        request = QgsFeatureRequest().setFilterFids(list(self.editSelectedFids))
        for f in layer.getFeatures(request):
            geom = f.geometry()
            if not geom or geom.isEmpty():
                continue
            pt = geom.asPoint()
            l_val = f.attribute(l_idx) if l_idx >= 0 else ''
            s_val = f.attribute(s_idx) if s_idx >= 0 else ''
            rows.append((l_val, s_val, pt.x(), pt.y()))
        rows.sort(key=lambda r: (r[0], r[1]))

        dlg = QDialog(self)
        dlg.setWindowTitle("Selected Points -- %s (%d)" % (self.editActiveLayer, len(rows)))
        dlg.resize(420, 520)
        layout = QVBoxLayout(dlg)
        table = QTableWidget(len(rows), 4, dlg)
        table.setHorizontalHeaderLabels(["L", "S", "X", "Y"])
        table.setEditTriggers(QTableWidget.NoEditTriggers)
        for i, (l_val, s_val, x, y) in enumerate(rows):
            table.setItem(i, 0, QTableWidgetItem(str(l_val)))
            table.setItem(i, 1, QTableWidgetItem(str(s_val)))
            table.setItem(i, 2, QTableWidgetItem("%.2f" % x))
            table.setItem(i, 3, QTableWidgetItem("%.2f" % y))
        table.resizeColumnsToContents()
        layout.addWidget(table)
        close_btn = QPushButton("Close", dlg)
        close_btn.clicked.connect(dlg.close)
        layout.addWidget(close_btn)
        dlg.show()
        # keep a reference so it isn't garbage-collected right after
        # this method returns (Qt doesn't keep Python objects alive on
        # its own -- same reason _showReportWindow does this)
        self._editListWindow = dlg

    def connect_complete(self, pt1, pt2):

        distance_calc = QgsDistanceArea()
        a=pt1.x()-pt2.x()
        distance = distance_calc.measureLine([pt1,pt2]) / 1000
        angle = math.atan2(pt2.x()-pt1.x(), pt2.y()-pt1.y())
        angle = math.degrees(angle)
        if angle < 0: 
          angle=angle + 360
        # parent = the main window: with None the box is a separate
        # top-level window, and GNOME/Wayland may open it BEHIND the
        # (maximized) main window -- being modal, it then blocks the map
        # with nothing visible, so the app looks frozen.
        self.statusbar.showMessage("Distance = %.3f km   Azimuth = %.2f deg" % (distance, angle))
        QMessageBox.information(self,
                                "Distance and Azimuth",
                                "Distance = %.3f km\nAzimuth = %.2f degrees" % (distance, angle))

    def showDEP ( self, p ):
        """ SLOT. SHOW Depth """
        if (next((x for x in lay if x.name() == 'bathymetry'), None)):
          layer=next((x for x in lay if x.name() == 'bathymetry'), None)
          ident = layer.dataProvider().identify(p, QgsRaster.IdentifyFormatValue)
          
          pal = self.lblDep.palette()
          pal.setColor(QPalette.WindowText, QColor("red"))
          self.lblDep.setPalette(pal)

          self.lblDep.setText( str(ident.results()[1]) +  "  m" )
          self.lblDep.setFont(QFont("Arial", 22))


    def showScale( self, scale ):
       """ SLOT. Show scale """
       self.lblScale.setText( "Scale 1:" + str(round(scale)) )

    def getSourceReceiverPairs(self, min_offset, max_offset, progress_title="Calculando...", cache_path=None):
        """ Generator yielding (mx, my, offset, azimuth) tuples for every
        node-shot pair with min_offset <= offset <= max_offset.

        Memory-safe for very large surveys: pairs are streamed one at a
        time, never all held in memory at once, and the on-disk cache is
        a compact binary format (fast to read/write, no text parsing).

        - If an on-disk CMP cache (self.cmp_file) already covers
          max_offset, pairs are streamed back from that file (filtered by
          offset), without touching the nodes/shots layers again.
        - Otherwise, pairs are computed fresh from the nodes/shots layers
          (via a spatial index) and, in the same pass, streamed straight
          to a new CMP cache file on disk (cache_path, defaulting to
          <data_dir>/cmp_cache.cmp) -- so every Fold/Azimuth/Rose
          calculation doubles as "Gerar arquivo CMP" automatically.

        After exhausting the generator, check self.pairs_error (a message
        string, or None), self.pairs_canceled (bool) and
        self.pairs_from_cache (bool) to know the outcome. """

        self.pairs_error = None
        self.pairs_canceled = False
        self.pairs_from_cache = False

        if (self.cmp_file and self.cmp_max_offset is not None
                and max_offset <= self.cmp_max_offset
                and os.path.exists(self.cmp_file)):
            self.pairs_from_cache = True
            try:
                with open(self.cmp_file, 'rb') as f:
                    magic = f.read(len(CMP_MAGIC))
                    if magic != CMP_MAGIC:
                        raise ValueError("formato de arquivo CMP invalido ou incompativel")
                    f.read(CMP_HEADER_SIZE)   # already known via self.cmp_extent/self.cmp_max_offset

                    total_size = os.path.getsize(self.cmp_file)
                    data_size = total_size - len(CMP_MAGIC) - CMP_HEADER_SIZE
                    total_records = max(0, data_size // CMP_RECORD_SIZE)

                    # reading a big CMP cache can still take a while (many
                    # millions of records) -- show progress instead of
                    # leaving the app looking frozen
                    progress = QProgressDialog(progress_title, "Cancelar", 0, total_records, self)
                    progress.setWindowTitle("Calculando")
                    progress.setWindowModality(Qt.WindowModal)
                    progress.setMinimumDuration(0)

                    i = 0
                    try:
                        while True:
                            chunk = f.read(CMP_RECORD_SIZE)
                            if len(chunk) < CMP_RECORD_SIZE:
                                break
                            if i % 5000 == 0:
                                progress.setValue(i)
                                if progress.wasCanceled():
                                    self.pairs_canceled = True
                                    break
                            i += 1
                            mx, my, offset, azimuth = struct.unpack(CMP_RECORD_FMT, chunk)
                            if min_offset <= offset <= max_offset:
                                yield (mx, my, offset, azimuth)
                        progress.setValue(total_records)
                    finally:
                        progress.close()
            except Exception as e:
                self.pairs_error = "Erro ao ler o cache CMP (%s): %s" % (self.cmp_file, str(e))
            return

        nodes_layer = next((x for x in lay if x.name() == 'nodes'), None)
        shots_layer = next((x for x in lay if x.name() == 'shots'), None)

        if not nodes_layer or not shots_layer:
            self.pairs_error = "Carregue as camadas de Nodes e Shots antes de calcular."
            return
        if not nodes_layer.isValid() or not shots_layer.isValid():
            self.pairs_error = "As camadas de Nodes e/ou Shots nao sao validas."
            return

        node_pts = [f.geometry().asPoint() for f in nodes_layer.getFeatures()
                   if f.geometry() and not f.geometry().isEmpty()]
        shot_pts = [f.geometry().asPoint() for f in shots_layer.getFeatures()
                   if f.geometry() and not f.geometry().isEmpty()]

        if not node_pts or not shot_pts:
            self.pairs_error = "As camadas de Nodes/Shots estao vazias."
            return

        index = QgsSpatialIndex()
        node_feats = []
        for i, p in enumerate(node_pts):
            feat = QgsFeature(i)
            feat.setGeometry(QgsGeometry.fromPointXY(p))
            node_feats.append(feat)
            index.insertFeature(feat)

        all_x = [p.x() for p in node_pts] + [p.x() for p in shot_pts]
        all_y = [p.y() for p in node_pts] + [p.y() for p in shot_pts]
        self.cmp_extent = (min(all_x), max(all_x), min(all_y), max(all_y))

        if cache_path is None:
            cache_path = self._cmpDefaultPath()

        cache_f = None
        try:
            cache_f = open(cache_path, 'wb')
            cache_f.write(CMP_MAGIC)
            cache_f.write(struct.pack(CMP_HEADER_FMT,
                self.cmp_extent[0], self.cmp_extent[1],
                self.cmp_extent[2], self.cmp_extent[3], max_offset))
        except Exception:
            cache_f = None   # if the cache file can't be written, still compute normally

        progress = QProgressDialog(progress_title, "Cancelar", 0, len(shot_pts), self)
        progress.setWindowTitle("Calculando")
        progress.setWindowModality(Qt.WindowModal)
        progress.setMinimumDuration(0)

        try:
            for i, sp in enumerate(shot_pts):
                if i % 20 == 0:
                    progress.setValue(i)
                    if progress.wasCanceled():
                        self.pairs_canceled = True
                        break
                rect = QgsRectangle(sp.x() - max_offset, sp.y() - max_offset,
                                    sp.x() + max_offset, sp.y() + max_offset)
                for nid in index.intersects(rect):
                    np_ = node_pts[nid]
                    dx = np_.x() - sp.x()
                    dy = np_.y() - sp.y()
                    offset = math.hypot(dx, dy)
                    if offset > max_offset or offset < min_offset:
                        continue
                    mx = (sp.x() + np_.x()) / 2.0
                    my = (sp.y() + np_.y()) / 2.0
                    azimuth = math.degrees(math.atan2(dx, dy))
                    if azimuth < 0:
                        azimuth += 360.0
                    if cache_f:
                        cache_f.write(struct.pack(CMP_RECORD_FMT, mx, my, offset, azimuth))
                    yield (mx, my, offset, azimuth)
            progress.setValue(len(shot_pts))
        finally:
            if cache_f:
                cache_f.close()
                if not self.pairs_canceled and not self.pairs_error:
                    self.cmp_file = cache_path
                    self.cmp_max_offset = max_offset
                    self._recordCmpCache(cache_path, max_offset)
                else:
                    try:
                        os.remove(cache_path)
                    except OSError:
                        pass

    def buildCMPTable(self):
        """ Compute ALL node-shot pairs (mx, my, offset, azimuth) up to a
        chosen max offset, streaming them straight to a CSV file on disk
        (never holding the full set in memory). Any Fold/Azimuth/Rose
        calculation done afterwards with max offset <= this cap reuses the
        file instead of recomputing the full spatial search. """

        max_offset, ok = QInputDialog.getDouble(self, "CMP File",
            "Offset maximo a incluir no arquivo CMP (m):\n"
            "Calculos feitos depois podem usar qualquer offset ate este valor\n"
            "sem precisar recalcular tudo de novo.",
            8000.0, 0.0, 1000000.0, 1)
        if not ok:
            return

        default_path = self._cmpDefaultPath()
        path, _ = QFileDialog.getSaveFileName(self, "Salvar arquivo CMP", default_path,
            "CMP File (*.cmp)", options=QFileDialog.DontUseNativeDialog)
        if not path:
            return
        if not path.lower().endswith('.cmp'):
            path += '.cmp'

        old_file, old_cap = self.cmp_file, self.cmp_max_offset
        self.cmp_file, self.cmp_max_offset = None, None   # force a fresh computation

        count = 0
        for _ in self.getSourceReceiverPairs(0.0, max_offset, "Gerando arquivo CMP...", cache_path=path):
            count += 1

        if self.pairs_error:
            self.cmp_file, self.cmp_max_offset = old_file, old_cap
            QMessageBox.warning(self, "CMP File", self.pairs_error)
            return
        if self.pairs_canceled:
            self.cmp_file, self.cmp_max_offset = old_file, old_cap
            QMessageBox.information(self, "CMP File", "Geracao cancelada.")
            return
        if count == 0:
            self.cmp_file, self.cmp_max_offset = old_file, old_cap
            QMessageBox.information(self, "CMP File",
                "Nenhum par fonte-receptor encontrado ate o offset informado.")
            return

        QMessageBox.information(self, "CMP File",
            "CMP File gerado e salvo em disco:\n%s\n\n"
            "%d pares (offset ate %.1f m).\n\n"
            "Fold Map, Azimuth Map e Fold Rose calculados agora com offset\n"
            "maximo ate esse valor vao reaproveitar o arquivo automaticamente."
            % (path, count, max_offset))

    def saveCMPTable(self):
        """ Save a copy of the current on-disk CMP cache elsewhere. """
        if not self.cmp_file or not os.path.exists(self.cmp_file):
            QMessageBox.warning(self, "CMP File",
                "Nenhum arquivo CMP em cache no momento. Calcule um Fold/Azimuth Map, "
                "ou use 'Gerar arquivo CMP' primeiro.")
            return

        path, _ = QFileDialog.getSaveFileName(self, "Salvar copia do arquivo CMP",
            self.output_dir, "CMP File (*.cmp)", options=QFileDialog.DontUseNativeDialog)
        if not path:
            return
        if not path.lower().endswith('.cmp'):
            path += '.cmp'

        try:
            shutil.copy(self.cmp_file, path)
        except Exception as e:
            QMessageBox.warning(self, "CMP File", "Erro ao copiar: %s" % str(e))
            return

        QMessageBox.information(self, "CMP File", "Copia salva em:\n%s" % path)

    def loadCMPTable(self):
        path, _ = QFileDialog.getOpenFileName(self, "Carregar arquivo CMP", os.path.dirname(self._cmpDefaultPath()),
            "CMP File (*.cmp)", options=QFileDialog.DontUseNativeDialog)
        if not path:
            return

        extent, max_offset_cap, count = self._readCMPHeader(path)

        if count == 0:
            QMessageBox.warning(self, "CMP File", "Arquivo vazio ou invalido.")
            return

        self.cmp_file = path
        self.cmp_extent = extent
        self.cmp_max_offset = max_offset_cap

        if self.cmp_max_offset is None:
            max_offset_cap, ok = QInputDialog.getDouble(self, "CMP File",
                "O arquivo nao tem cabecalho de offset maximo.\n"
                "Informe o offset maximo coberto por este arquivo (m):",
                8000.0, 0.0, 1000000.0, 1)
            if ok:
                self.cmp_max_offset = max_offset_cap

        QMessageBox.information(self, "CMP File",
            "CMP File carregado (%s): %d pares, offset maximo = %s m"
            % (path, count, str(self.cmp_max_offset)))

    def _loadPolygonForDesign(self, poly_name, friendly_name, title):
        """ Look up poly_name in the loaded layers and return its (single
        feature) geometry, or None (with a warning already shown to the
        user) if it's missing, invalid or empty. """
        pol_layer = next((x for x in lay if x.name() == poly_name), None)
        if not pol_layer or not pol_layer.isValid():
            QMessageBox.warning(self, title,
                "Carregue o poligono de %s (%s) antes de gerar o grid." % (friendly_name, poly_name))
            return None

        feats = list(pol_layer.getFeatures())
        if not feats or not feats[0].geometry() or feats[0].geometry().isEmpty():
            QMessageBox.warning(self, title,
                "O poligono de %s (%s) esta vazio ou invalido." % (friendly_name, poly_name))
            return None
        return feats[0].geometry()

    def computeNodesHalo(self):
        """ Expand (buffer outward) the pol2 (Node Polygon) boundary by a
        fixed distance -- the "halo" -- so every point on the new
        boundary sits exactly that distance away from the original
        polygon. This is a standard GEOS/QGIS round buffer: an outward
        Minkowski sum of the polygon with a disk of the given radius,
        which is exactly the "expanded polygon at a fixed distance"
        operation being asked for. Saves the result as a new 'halo'
        polygon layer, shown on the map the same way as pol2/polshot. """
        title = 'Nodes Halo'
        poly_geom = self._loadPolygonForDesign('pol2', 'nodes', title)
        if poly_geom is None:
            return

        halo_dist, ok = QInputDialog.getDouble(self, title,
            "Halo distance -- how far outward to expand the nodes polygon (m):",
            500.0, 0.1, 1000000.0, 1)
        if not ok:
            return

        # segments per quarter-circle for the buffer's round joins -- higher
        # means a smoother (more circular) halo around convex corners
        buffer_segments = 16

        halo_geom = poly_geom.buffer(halo_dist, buffer_segments)
        if halo_geom is None or halo_geom.isEmpty():
            QMessageBox.warning(self, title,
                "Nao foi possivel calcular o halo (poligono invalido ou distancia invalida).")
            return

        halo_layer = QgsVectorLayer("Polygon?crs=%s" % self._crsParam(), 'halo', "memory")
        prov = halo_layer.dataProvider()
        feat = QgsFeature()
        feat.setGeometry(halo_geom)
        prov.addFeatures([feat])
        halo_layer.updateExtents()

        self.replaceLayerInLay('halo', halo_layer)
        self.actShowHaloLayer.setChecked(True)
        self.showVisibleMapLayers()

        ext = halo_layer.extent()
        QMessageBox.about(self, title,
            "Halo calculado: poligono de nodes expandido em {:.1f} m.\n"
            "Extensao X: [{:.1f}, {:.1f}]  Y: [{:.1f}, {:.1f}]".format(
                halo_dist, ext.xMinimum(), ext.xMaximum(), ext.yMinimum(), ext.yMaximum()))

    def _extractSimLines(self, layer):
        """ Group `layer`'s features by their 'l' (line) field, each
        group's points ordered by 's' (station) -- used by the Vessel
        Operations Simulation (see showVesselSimulation/VesselSimEngine)
        to turn an already-loaded nodes/shots layer into an ordered
        vessel path, the same L/S convention this app's own "x y s l"
        files use everywhere else (see _saveGridLayer). Returns a list
        of (line_num, [(x,y), ...]) sorted by line_num ascending, each
        line's points sorted by station ascending -- or [] if the layer
        has no usable 'l'/'s' fields. """
        if layer is None or not layer.isValid():
            return []
        l_idx = self._findFieldIndex(layer, 'l')
        s_idx = self._findFieldIndex(layer, 's')
        if l_idx < 0 or s_idx < 0:
            return []
        by_line = {}
        for f in layer.getFeatures():
            geom = f.geometry()
            if geom is None or geom.isEmpty():
                continue
            pt = geom.asPoint()
            try:
                l_val = float(f.attributes()[l_idx])
                s_val = float(f.attributes()[s_idx])
            except (TypeError, ValueError):
                continue
            by_line.setdefault(l_val, []).append((s_val, pt.x(), pt.y()))
        lines = []
        for l_val in sorted(by_line.keys()):
            pts = sorted(by_line[l_val], key=lambda r: r[0])
            lines.append((l_val, [(x, y) for (_, x, y) in pts]))
        return lines

    def _polarDir(self, create=True):
        """ <output_dir>/POLAR/<project name>/ (plain POLAR/ with no
        project open) -- where computePolarMaps saves one file per OBN
        plus index.json. """
        d = os.path.join(self.output_dir, "POLAR")
        if getattr(self, 'currentProjectPath', None):
            d = os.path.join(d, os.path.splitext(os.path.basename(self.currentProjectPath))[0])
        if create:
            try:
                os.makedirs(d, exist_ok=True)
            except OSError:
                pass
        return d

    def _simLineStations(self, layer):
        """ {line: [station values sorted]} of a nodes layer -- the same
        grouping/order as _extractSimLines, so the engine's per-line
        point index maps back to the real station number. """
        out = {}
        if layer is None or not layer.isValid():
            return out
        l_idx = self._findFieldIndex(layer, 'l')
        s_idx = self._findFieldIndex(layer, 's')
        if l_idx < 0 or s_idx < 0:
            return out
        for f in layer.getFeatures(QgsFeatureRequest().setFlags(QgsFeatureRequest.NoGeometry)):
            try:
                out.setdefault(float(f.attributes()[l_idx]), []).append(float(f.attributes()[s_idx]))
            except (TypeError, ValueError):
                continue
        for k in out:
            out[k].sort()
        return out

    def computePolarMaps(self, engine, parent_widget=None):
        """ After the Vessel Operations Simulation: for EVERY OBN, the
        offset and azimuth of every shot it really records -- i.e. fired
        while that OBN was on the seafloor, between its deployment
        (deposit_t) and its pickup (pickup_t) -- next to every shot it
        could have recorded (all shots up to the max offset, whatever
        the timing). Binned per OBN in POLAR_OFFSET_BINS rings x
        POLAR_AZ_BIN_DEG sectors and saved as one .npz per OBN in
        _polarDir(), plus index.json (positions, line/station, times,
        counts) used by the "P" map tool (showPolarForNode).

        Shot positions: the 'shots' layer when loaded (the real source
        positions); each shot's time = when the source vessel passed the
        nearest Sail Line point (engine.shot_points[].fired_t). Without
        a shots layer, the Sail Line points themselves are used.
        Azimuth: from the OBN to the shot, 0 = North, clockwise. """
        import numpy as np
        title = "Mapa Polar"
        parent_widget = parent_widget or self
        if not engine.obn_points or not engine.shot_points:
            return
        max_off = float(engine.max_offset)
        n_off = POLAR_OFFSET_BINS
        n_az = int(round(360.0 / POLAR_AZ_BIN_DEG))

        sail_xy = np.array([(p['x'], p['y']) for p in engine.shot_points], dtype=float)
        sail_t = np.array([p['fired_t'] for p in engine.shot_points], dtype=float)
        shots_layer = next((x for x in lay if x.name() == 'shots'), None)
        sh_xy = None
        if shots_layer is not None and shots_layer.isValid():
            pts = []
            for f in shots_layer.getFeatures():
                g = f.geometry()
                if g is not None and not g.isEmpty():
                    try:
                        pt = g.asPoint()
                    except Exception:
                        continue
                    pts.append((pt.x(), pt.y()))
            if pts:
                sh_xy = np.array(pts, dtype=float)
        if sh_xy is not None:
            try:
                from scipy.spatial import cKDTree
                _d, idx = cKDTree(sail_xy).query(sh_xy)
            except ImportError:
                sidx = QgsSpatialIndex()
                for i, (x, y) in enumerate(sail_xy):
                    f = QgsFeature(i)
                    f.setGeometry(QgsGeometry.fromPointXY(QgsPointXY(x, y)))
                    sidx.addFeature(f)
                idx = np.array([sidx.nearestNeighbor(QgsPointXY(x, y), 1)[0] for x, y in sh_xy])
            sh_t = sail_t[idx]
            shots_desc = "camada Shots (%d tiros)" % len(sh_xy)
        else:
            sh_xy, sh_t = sail_xy, sail_t
            shots_desc = "pontos das Sail Lines (%d) -- camada Shots nao carregada" % len(sh_xy)

        order = np.argsort(sh_xy[:, 0])
        xs, ys, ts = sh_xy[order, 0], sh_xy[order, 1], sh_t[order]

        out_dir = self._polarDir()
        for fn in os.listdir(out_dir):
            if fn.endswith('.npz') or fn == POLAR_INDEX_FILENAME:
                try:
                    os.remove(os.path.join(out_dir, fn))
                except OSError:
                    pass

        nodes_layer = next((x for x in lay if x.name() == 'nodes'), None)
        stations = self._simLineStations(nodes_layer)
        total_end = float(engine.total_t or 0.0)

        progress = QProgressDialog("Calculando offsets/azimutes por OBN...", "Cancelar",
                                   0, len(engine.obn_points), parent_widget)
        progress.setWindowTitle(title)
        progress.setWindowModality(Qt.WindowModal)
        progress.setMinimumDuration(300)
        update_every = max(1, len(engine.obn_points) // 200)
        nodes = []
        canceled = False
        try:
            for k, p in enumerate(engine.obn_points):
                nx, ny = float(p['x']), float(p['y'])
                i0 = np.searchsorted(xs, nx - max_off, 'left')
                i1 = np.searchsorted(xs, nx + max_off, 'right')
                dx = xs[i0:i1] - nx
                dy = ys[i0:i1] - ny
                tt = ts[i0:i1]
                d = np.hypot(dx, dy)
                m = d <= max_off
                dx, dy, d, tt = dx[m], dy[m], d[m], tt[m]
                az = np.degrees(np.arctan2(dx, dy)) % 360.0
                oi = np.minimum((d / max_off * n_off).astype(np.int64), n_off - 1)
                ai = np.minimum((az / POLAR_AZ_BIN_DEG).astype(np.int64), n_az - 1)
                flat = oi * n_az + ai
                possible = np.bincount(flat, minlength=n_off * n_az).reshape(n_off, n_az)
                dep = float(p['deposit_t'])
                pick = float(p['pickup_t']) if p.get('pickup_t') is not None else total_end
                rec = (tt >= dep) & (tt <= pick)
                recorded = np.bincount(flat[rec], minlength=n_off * n_az).reshape(n_off, n_az)

                line = p['line']
                st_list = stations.get(float(line))
                si = int(p['station'])
                station = st_list[si] if st_list and 0 <= si < len(st_list) else si + 1
                fname = "obn_L%g_S%g.npz" % (line, station)
                np.savez_compressed(os.path.join(out_dir, fname),
                                    possible=possible.astype(np.int32),
                                    recorded=recorded.astype(np.int32))
                nodes.append({'file': fname, 'line': line, 'station': station,
                              'x': nx, 'y': ny,
                              'deposit_h': dep / 3600.0, 'pickup_h': pick / 3600.0,
                              'n_possible': int(len(flat)), 'n_recorded': int(rec.sum())})
                if k % update_every == 0:
                    progress.setValue(k)
                    QApplication.processEvents()
                    if progress.wasCanceled():
                        canceled = True
                        break
        finally:
            progress.close()
        if canceled:
            self.statusbar.showMessage("Mapa Polar cancelado -- nada foi salvo por completo.", 8000)
            return

        index = {
            'created': QDateTime.currentDateTime().toString("yyyy-MM-dd HH:mm:ss"),
            'project': (os.path.basename(self.currentProjectPath)
                        if getattr(self, 'currentProjectPath', None) else None),
            'max_offset': max_off, 'offset_bins': n_off, 'az_bin_deg': POLAR_AZ_BIN_DEG,
            'shots_source': shots_desc, 'total_h': total_end / 3600.0,
            'azimuth_convention': 'do OBN para o tiro, 0 = Norte, horario',
            'nodes': nodes,
        }
        with open(os.path.join(out_dir, POLAR_INDEX_FILENAME), 'w') as f:
            json.dump(index, f, indent=1)
        self._polarIndexCache = None
        self._polarChosenDir = None
        n_rec = sum(n['n_recorded'] for n in nodes)
        n_pos = sum(n['n_possible'] for n in nodes)
        self.statusbar.showMessage(
            "Mapa Polar: %d OBNs salvos em %s -- %d de %d pares tiro-OBN registrados (%.1f%%)."
            % (len(nodes), out_dir, n_rec, n_pos, 100.0 * n_rec / n_pos if n_pos else 0.0), 15000)

    def _polarActiveDir(self):
        """ Folder the P tool reads: the one chosen with the right-click
        menu, or this project's last calculation (_polarDir). """
        return getattr(self, '_polarChosenDir', None) or self._polarDir(create=False)

    def _polarSourceMenu(self, global_pos):
        """ Right-click on the P button: use the last calculation of this
        project, or open the POLAR folder and pick another one (any
        folder with an index.json, e.g. another project's or a saved copy
        of an earlier strategy). Picking either also turns the tool on. """
        menu = QMenu(self)
        last = menu.addAction("Ultimo calculado (projeto atual)")
        last.setCheckable(True)
        last.setChecked(not getattr(self, '_polarChosenDir', None))
        last.setStatusTip(self._polarDir(create=False))
        other = menu.addAction("Abrir diretorio POLAR...")
        if getattr(self, '_polarChosenDir', None):
            cur = menu.addAction("Em uso: %s" % self._polarChosenDir)
            cur.setEnabled(False)
        chosen = menu.exec_(global_pos)
        if chosen is last:
            self._polarChosenDir = None
            self.setPolarMode()
        elif chosen is other:
            start = self._polarChosenDir or self._polarDir(create=False)
            if not os.path.isdir(start):
                start = os.path.join(self.output_dir, "POLAR")
            if not os.path.isdir(start):
                start = self.output_dir
            d = QFileDialog.getExistingDirectory(self, "Escolher pasta do Mapa Polar", start)
            if not d:
                return
            if not os.path.isfile(os.path.join(d, POLAR_INDEX_FILENAME)):
                QMessageBox.warning(self, "Mapa Polar",
                    "A pasta escolhida nao tem %s:\n%s\n\nEscolha uma pasta gerada pela "
                    "Vessel Operations Simulation (POLAR/<projeto>)." % (POLAR_INDEX_FILENAME, d))
                return
            self._polarChosenDir = d
            self.setPolarMode()

    def _loadPolarIndex(self):
        """ The active POLAR index.json (cached until the file changes),
        or None if there isn't one yet. """
        path = os.path.join(self._polarActiveDir(), POLAR_INDEX_FILENAME)
        if not os.path.isfile(path):
            return None
        mtime = os.path.getmtime(path)
        cache = getattr(self, '_polarIndexCache', None)
        if cache and cache[0] == path and cache[1] == mtime:
            return cache[2]
        try:
            with open(path) as f:
                index = json.load(f)
        except Exception as e:
            print("[polar] nao foi possivel ler %s: %s" % (path, e))
            return None
        self._polarIndexCache = (path, mtime, index)
        return index

    def setPolarMode(self):
        self.map_canvas.setMapTool(self.tool_polar)
        self.actionPolar.setChecked(True)
        if self._loadPolarIndex() is None:
            self.statusbar.showMessage("Mapa Polar: rode a Vessel Operations Simulation primeiro "
                                       "(ela gera os dados em %s)." % self._polarActiveDir(), 10000)
        else:
            self.statusbar.showMessage("Mapa Polar: clique num OBN no mapa (dados de %s)."
                                       % self._polarActiveDir(), 8000)

    def _onPolarClick(self, point, button=None):
        """ "P" map tool: the OBN nearest the click (within ~15 px) ->
        its polar map (showPolarForNode). """
        index = self._loadPolarIndex()
        if index is None:
            QMessageBox.information(self, "Mapa Polar",
                "Ainda nao ha mapas polares para este projeto.\n\n"
                "Rode a Vessel Operations Simulation: ao terminar o calculo ela gera "
                "os offsets/azimutes de cada OBN em\n%s" % self._polarActiveDir())
            return
        nodes = index.get('nodes') or []
        if not nodes:
            return
        best = min(nodes, key=lambda n: (n['x'] - point.x()) ** 2 + (n['y'] - point.y()) ** 2)
        tol = 15 * self.map_canvas.mapUnitsPerPixel()
        if math.hypot(best['x'] - point.x(), best['y'] - point.y()) > max(tol, 1.0):
            self.statusbar.showMessage("Mapa Polar: nenhum OBN perto do clique.", 5000)
            return
        self.showPolarForNode(index, best)

    def showPolarForNode(self, index, node):
        """ Polar maps of one OBN, side by side: what it RECORDS (shots
        fired while it was on the seafloor) and what it LOSES (shots
        within the max offset fired before its deployment or after its
        pickup). Rings = offset, angle = azimuth (OBN -> shot, 0 = N,
        clockwise), color = number of shots. """
        try:
            import numpy as np
            import matplotlib
            matplotlib.use('Qt5Agg')
            from matplotlib.backends.backend_qt5agg import FigureCanvasQTAgg as FigureCanvas
            from matplotlib.figure import Figure
        except ImportError as e:
            QMessageBox.warning(self, "Mapa Polar",
                "Nao foi possivel carregar o matplotlib (backend Qt5):\n%s\n\n"
                "Fedora: sudo dnf install python3-matplotlib python3-matplotlib-qt5" % e)
            return
        path = os.path.join(self._polarActiveDir(), node['file'])
        try:
            data = np.load(path)
            recorded = data['recorded']
            lost = data['possible'] - recorded
        except Exception as e:
            QMessageBox.warning(self, "Mapa Polar", "Nao foi possivel ler %s:\n%s" % (path, e))
            return

        max_off = float(index['max_offset'])
        n_off, n_az = recorded.shape
        theta = np.radians(np.linspace(0.0, 360.0, n_az + 1))
        radii = np.linspace(0.0, max_off, n_off + 1)
        T, R = np.meshgrid(theta, radii)
        vmax = max(int(recorded.max()), 1)

        # only the RECORDED map (what this OBN really gets); the lost
        # shots are summed up in the header
        fig = Figure(figsize=(9, 8.5))
        ax = fig.add_axes([0.08, 0.06, 0.70, 0.72], projection='polar')
        ax.set_theta_zero_location('N')
        ax.set_theta_direction(-1)
        mesh = ax.pcolormesh(T, R, np.ma.masked_equal(recorded, 0), cmap='jet',
                             vmin=1, vmax=vmax, shading='flat')
        ax.set_ylim(0, max_off)
        ax.set_rlabel_position(22.5)
        ax.tick_params(labelsize=10)
        cax = fig.add_axes([0.86, 0.14, 0.03, 0.56])
        fig.colorbar(mesh, cax=cax, label='Tiros por celula')

        def _placeAxes(_event=None):
            # polar circle centered under the header, colorbar right next
            # to it -- recomputed on every resize so a wide/maximized
            # window doesn't leave the colorbar far from the circle
            W, H = fig.get_size_inches() * fig.dpi
            if W <= 0 or H <= 0:
                return
            avail_h = 0.72 * H
            d = min(avail_h, 0.80 * W)
            cb_w, gap = 0.025 * d, 0.10 * d
            total = d + gap + cb_w
            x0 = (W - total) / 2.0
            y0 = 0.05 * H + (avail_h - d) / 2.0
            ax.set_position([x0 / W, y0 / H, d / W, d / H])
            cax.set_position([(x0 + d + gap) / W, (y0 + 0.12 * d) / H, cb_w / W, 0.76 * d / H])
        _placeAxes()
        n_pos, n_rec = node['n_possible'], node['n_recorded']
        fig.text(0.5, 0.975,
            "OBN linha %g estacao %g" % (node['line'], node['station']),
            ha='center', va='top', fontsize=15, fontweight='bold')
        fig.text(0.5, 0.925,
            "Lancado %.1f h, recolhido %.1f h (%.1f h no fundo)\n"
            "Registrados %d de %d tiros ate %g m (%.1f%%) -- perdidos %d\n"
            "Aneis de %g m, setores de %g graus | azimute OBN -> tiro, 0 = Norte"
            % (node['deposit_h'], node['pickup_h'], node['pickup_h'] - node['deposit_h'],
               n_rec, n_pos, max_off, 100.0 * n_rec / n_pos if n_pos else 0.0,
               int(lost.sum()), max_off / n_off, 360.0 / n_az),
            ha='center', va='top', fontsize=11, linespacing=1.5)
        win = self._showFigureWindow(fig, FigureCanvas,
                               "Mapa Polar - OBN L%g S%g" % (node['line'], node['station']))
        try:
            fig.canvas.mpl_connect('resize_event', _placeAxes)
            _placeAxes()
            fig.canvas.draw_idle()
        except Exception:
            pass
        return win

    def showVesselSimulation(self):
        """Open the Vessel Simulation parameters first, exactly like
        Generate Nodes, Generate Shots and Fold Map: one click on the
        shortcut opens one compact parameter dialog. Only after pressing
        OK is the animated vessel simulation opened.
        """
        if not self.setSimParameters():
            return

        """ Computations > Vessel Operations Simulation... -- builds a
        VesselSimEngine from the currently loaded 'nodes' and 'sail'
        layers (grouped into lines via their 'l'/'s' fields, see
        _extractSimLines) and opens the animated
        VesselSimulationDialog. The source vessel follows the Sail
        Lines, not the raw Shots -- Sail Lines already fold in the
        number of sources the vessel carries (e.g. 3 sources -> each
        sail covers 3 shot lines), so they're the vessel's actual
        trajectory; the individual shot lines are a derived product,
        not something the source vessel physically sails.  Both layers
        have to already be loaded (Design > Generate Nodes/Shots+Sail,
        or Layers) -- this reuses whatever geometry is already on the
        map instead of asking for parameters that would just duplicate
        it. """
        title = "Vessel Operations Simulation"
        nodes_layer = next((x for x in lay if x.name() == 'nodes'), None)
        sail_layer = next((x for x in lay if x.name() == 'sail'), None)
        if nodes_layer is None or sail_layer is None:
            QMessageBox.warning(self, title,
                "Carregue (ou gere via Design) as camadas Nodes e Sail Lines antes de simular.")
            return

        obn_lines = self._extractSimLines(nodes_layer)
        source_lines = self._extractSimLines(sail_layer)
        if not obn_lines or not source_lines:
            QMessageBox.warning(self, title,
                "Nao foi possivel agrupar Nodes/Sail em linhas (campos 'l'/'s' "
                "nao encontrados ou vazios).")
            return

        # background context polygons, if loaded -- purely visual, no
        # effect on the simulation itself
        pol2_layer = next((x for x in lay if x.name() == 'pol2'), None)
        polshot_layer = next((x for x in lay if x.name() == 'polshot'), None)
        halo_layer = next((x for x in lay if x.name() == 'halo'), None)
        polygons = []
        for lyr, color in ((pol2_layer, QColor(255, 0, 0)), (polshot_layer, QColor(0, 0, 255)),
                            (halo_layer, QColor(150, 150, 150))):
            if lyr is None or not lyr.isValid():
                continue
            for f in lyr.getFeatures():
                geom = f.geometry()
                if geom is None or geom.isEmpty():
                    continue
                try:
                    ring = [(pt.x(), pt.y()) for pt in geom.asPolygon()[0]]
                except Exception:
                    continue
                polygons.append((ring, color))

        dlg = VesselSimulationDialog(self, obn_lines, source_lines, polygons,
            self.simObnSpeed, self.surveyVesselSpeed, self.surveyMaxOffset,
            self.simLinesBeforeShoot, self.simMaxSoakHours, self.simObnLinesPerPass,
            recovery_mode=self.simRecoveryMode,
            recovery_speed_kn=self.simRecoverySpeed,
            pickup_min_per_node=self.simPickupMinPerNode,
            source_turn_min=self.surveyTurnTime, obn_turn_min=self.simObnTurnMin,
            alternate_lines=self.simAlternateLines, standby_pct=self.surveyStandbyPct,
            n_sources=(self.shotsNSources if self.shotsNSources else self.shotsDesignNSources),
            deploy_offset_m=self.simDeployOffset or self.surveyMaxOffset,
            recovery_offset_m=self.simRecoveryOffset or self.surveyMaxOffset)
        if dlg.engine is None:
            return   # engine build failed -- dlg already showed the warning
        dlg.exec_()

    def _computeGridPoints(self, poly_geom, dx, dy, azimuth, start_line, start_station,
                            include_boundary, title, progress_label,
                            stagger_positions=1, l_phase_offset=0.0):
        """ Core grid math, shared by Nodes, Shots and (automatically)
        Sail Lines: a regular point grid spaced dx along the line and dy
        between lines, running at the given azimuth (0 = North), clipped
        to poly_geom. Returns a list of (x, y, station, line) rows, or
        None if the user canceled or nothing could be generated (a
        message is already shown to the user in that case).

        stagger_positions/pop model round-robin along-track offsets: line
        i (0-indexed) is shifted along-track by (i mod stagger_positions)
        * pop, where pop = dx / stagger_positions. stagger_positions=1
        means no offset. l_phase_offset shifts the whole line series
        (used to center Sail Lines between their group of source
        lines); it's 0.0 for Nodes/Shots, which keeps lines starting
        right at the polygon's edge. """

        pop = dx / stagger_positions

        theta = math.radians(azimuth)
        u = (math.sin(theta), math.cos(theta))     # along the line (station direction, spaced by dx)
        v = (math.cos(theta), -math.sin(theta))    # perpendicular (line direction, spaced by dy)

        verts = list(poly_geom.vertices())
        if not verts:
            QMessageBox.warning(self, title, "Nao foi possivel ler os vertices do poligono.")
            return None

        bbox = poly_geom.boundingBox()
        cx = (bbox.xMinimum() + bbox.xMaximum()) / 2.0
        cy = (bbox.yMinimum() + bbox.yMaximum()) / 2.0

        s_vals = []
        l_vals = []
        for pt in verts:
            rx = pt.x() - cx
            ry = pt.y() - cy
            s_vals.append(rx * u[0] + ry * u[1])
            l_vals.append(rx * v[0] + ry * v[1])

        s_min, s_max = min(s_vals), max(s_vals)
        l_min, l_max = min(l_vals), max(l_vals)

        l0 = math.floor((l_min - l_phase_offset) / dy) * dy + l_phase_offset
        s0 = math.floor(s_min / dx) * dx
        n_lines = int(math.floor((l_max - l0) / dy)) + 2
        n_stations = int(math.floor((s_max - s0) / dx)) + 2

        total_candidates = n_lines * n_stations
        if total_candidates > 500000:
            reply = QMessageBox.question(self, title,
                "Essa configuracao vai testar aproximadamente %d pontos candidatos, "
                "o que pode demorar bastante. Deseja continuar?" % total_candidates,
                QMessageBox.Yes | QMessageBox.No)
            if reply != QMessageBox.Yes:
                return None

        progress = QProgressDialog(progress_label, "Cancelar", 0, n_lines, self)
        progress.setWindowTitle(title)
        progress.setWindowModality(Qt.WindowModal)
        progress.setMinimumDuration(0)

        rows = []
        line_num = start_line
        canceled = False
        for li in range(n_lines):
            progress.setValue(li)
            if progress.wasCanceled():
                canceled = True
                break
            l_coord = l0 + li * dy
            if l_coord > l_max + dy:
                break
            s_offset = (li % stagger_positions) * pop if stagger_positions > 1 else 0.0
            station_num = start_station
            any_in_line = False
            for si in range(n_stations):
                s_coord = s0 + s_offset + si * dx
                if s_coord > s_max + dx:
                    break
                x = cx + s_coord * u[0] + l_coord * v[0]
                y = cy + s_coord * u[1] + l_coord * v[1]
                pt_geom = QgsGeometry.fromPointXY(QgsPointXY(x, y))
                is_inside = poly_geom.intersects(pt_geom) if include_boundary else poly_geom.contains(pt_geom)
                if is_inside:
                    rows.append((x, y, station_num, line_num))
                    station_num += 1
                    any_in_line = True
            if any_in_line:
                line_num += 1
        progress.setValue(n_lines)

        if canceled:
            QMessageBox.information(self, title, "Geracao cancelada.")
            return None

        if not rows:
            QMessageBox.information(self, title,
                "Nenhum ponto caiu dentro do poligono com esses parametros.")
            return None

        return rows

    def _saveGridLayer(self, rows, layer_name, friendly_name, title, ask_save=True, save_path=None):
        """ Write rows (x, y, station, line tuples) to a <layer_name>.txt
        file and (re)load it as a QGIS layer, replacing any existing
        layer with that name and checking its View menu entry.

        If ask_save is True, opens a "Save as" dialog (default suggested
        name "<layer_name>_design.txt", same as before). If ask_save is
        False, writes straight to save_path with no dialog -- used for
        Sail Lines, which are now calculated and saved automatically
        (always as "sail.txt") right after Generate Shots, with no extra
        questions.

        Returns the path actually saved to, or None if the user canceled
        the save dialog or the write failed (a message is already shown
        to the user in that case). """

        if ask_save:
            default_path = os.path.join(self.output_dir, "%s_design.txt" % layer_name)
            path, _ = QFileDialog.getSaveFileName(self, "Salvar %s.txt gerado" % layer_name,
                default_path, "Text Files (*.txt)", options=QFileDialog.DontUseNativeDialog)
            if not path:
                return None
            if not path.lower().endswith('.txt'):
                path += '.txt'
        else:
            path = save_path

        # Hourglass cursor for the whole write-to-disk + reload-as-layer
        # + redraw sequence, so it's clear something is happening and
        # worth waiting for (this can take a moment for large shots/
        # sail files) -- always restored in the finally, whichever way
        # this method returns.
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            try:
                with open(path, 'w') as f:
                    f.write("x y s l\n")
                    for x, y, s, l in rows:
                        f.write("%.2f %.2f %d %d\n" % (x, y, s, l))
            except Exception as e:
                QMessageBox.warning(self, title, "Erro ao salvar: %s" % str(e))
                return None

            new_layer = self._reloadTextLayerFile(path, layer_name)
            if new_layer is None:
                QMessageBox.warning(self, title,
                    "%s gerados e salvos em:\n%s\n\nmas nao foi possivel carregar automaticamente."
                    % (friendly_name.capitalize(), path))
                return path
            return path
        finally:
            QApplication.restoreOverrideCursor()

    def _reloadTextLayerFile(self, path, layer_name, auto_show=True):
        """ (Re)loads `path` as a delimited-text layer named `layer_name`
        (this app's own "x y s l" / L,S,X,Y format), replacing any
        existing layer with that name -- same as the tail of
        _saveGridLayer (which calls this after writing the file) --
        also used by undoLastEdit, after restoring a layer's file from
        its undo snapshot, to reload it the same way.

        auto_show=True (the default, unchanged behavior) also checks
        the layer's View entry and repaints the map so it appears
        immediately -- right for Undo/Delete/Move, where the layer was
        already visible before the edit. Pass auto_show=False to load
        the layer into `lay`/the project WITHOUT touching its View
        checkbox or redrawing the map -- used by the background Shots/
        Sail generation (designShotsGrid), so a newly generated 100k+
        point layer doesn't force a possibly slow redraw the user
        didn't ask for; the layer is loaded and ready to use in Edit
        etc. either way, just not painted until the user turns its
        View checkbox on themselves.

        Returns the new layer, or None if it didn't load validly (no
        message box here -- callers show their own, since the right
        wording differs between "just generated" and "just restored"). """
        filename = "file://" + path
        uri = filename + "?delimiter=%s&crs=%s&spatialIndex=yes&LField=%s&SField=%s&xField=%s&yField=%s" % ("  ", self._crsParam(), "L", "S", "X", "Y")
        new_layer = QgsVectorLayer(uri, layer_name, "delimitedtext")
        if not new_layer.isValid():
            return None

        self.replaceLayerInLay(layer_name, new_layer)
        if auto_show:
            view_checkbox = {
                'nodes': self.actShowNodesLayer,
                'shots': self.actShowShotsLayer,
                'sail': self.actShowSailLayer,
            }.get(layer_name)
            if view_checkbox is not None:
                view_checkbox.setChecked(True)
            self.showVisibleMapLayers()
        return new_layer

    def _computeSailLinesFromShots(self, shot_rows, azimuth, n_sources, pop, title):
        """ Derive sail line waypoints directly from the shot rows that
        were actually generated -- NOT by independently re-clipping a
        fresh grid against the shot polygon -- so sail lines always
        match the real acquisition geometry exactly, including near
        irregular polygon edges where a re-clipped grid would drift out
        of sync with the real shots.

        Real shot lines are grouped into consecutive blocks of
        n_sources lines (one flip-flop/flip-flap-flop group). Each sail
        line is centered on its OWN block's average cross-line position
        (measured from the real points, not assumed from the nominal
        grid spacing), and its way-points are sampled across that
        block's own real along-track extent, spaced at "pop" (the real
        shot-firing interval = intervalo de tiro / n_sources). Sail line
        numbering (L/S) is independent of the shot line numbering and
        always restarts at 1.

        Returns a list of (x, y, station, line) rows, or None if there
        aren't at least n_sources shot lines to group (a message is
        shown to the user in that case). """
        theta = math.radians(azimuth)
        u = (math.sin(theta), math.cos(theta))     # along-line direction
        v = (math.cos(theta), -math.sin(theta))    # perpendicular (line-to-line) direction

        lines = {}
        for x, y, s, l in shot_rows:
            lines.setdefault(l, []).append((s, x, y))
        line_nums = sorted(lines.keys())
        for l in line_nums:
            lines[l].sort(key=lambda p: p[0])

        if len(line_nums) < n_sources:
            QMessageBox.warning(self, title,
                "So %d linha(s) de tiro gerada(s) -- sao necessarias pelo menos %d (numero de "
                "fontes) para calcular as sail lines." % (len(line_nums), n_sources))
            return None

        block_starts = list(range(0, len(line_nums), n_sources))
        progress = QProgressDialog("Calculando sail lines...", "Cancelar", 0, len(block_starts), self)
        progress.setWindowTitle(title)
        progress.setWindowModality(Qt.WindowModal)
        progress.setMinimumDuration(0)

        sail_rows = []
        sail_line_num = 1
        canceled = False
        for bi, block_start in enumerate(block_starts):
            progress.setValue(bi)
            if progress.wasCanceled():
                canceled = True
                break
            block_lines = line_nums[block_start:block_start + n_sources]
            pts = []
            for l in block_lines:
                pts.extend(lines[l])
            if not pts:
                continue

            xs = [p[1] for p in pts]
            ys = [p[2] for p in pts]
            cx = sum(xs) / len(xs)
            cy = sum(ys) / len(ys)

            # project every point of this block onto the along-track axis
            # (u), relative to the block's own centroid, to get the
            # block's real along-track extent -- and onto the
            # perpendicular axis (v) to get the block's own average
            # cross-line position, i.e. exactly where the sail line sits
            # between its group of real source lines.
            s_vals = [(p[1] - cx) * u[0] + (p[2] - cy) * u[1] for p in pts]
            l_vals = [(p[1] - cx) * v[0] + (p[2] - cy) * v[1] for p in pts]
            s_min, s_max = min(s_vals), max(s_vals)
            l_avg = sum(l_vals) / len(l_vals)

            n_pts = int(math.floor((s_max - s_min) / pop)) + 1 if pop > 0 else 0
            station_num = 1
            for i in range(n_pts + 1):
                s_coord = s_min + i * pop
                if s_coord > s_max + 1e-6:
                    break
                x = cx + s_coord * u[0] + l_avg * v[0]
                y = cy + s_coord * u[1] + l_avg * v[1]
                sail_rows.append((x, y, station_num, sail_line_num))
                station_num += 1
            sail_line_num += 1
        progress.setValue(len(block_starts))

        if canceled:
            QMessageBox.information(self, title, "Calculo de sail lines cancelado.")
            return None

        if not sail_rows:
            QMessageBox.warning(self, title,
                "Nao foi possivel calcular as sail lines a partir dos shots gerados.")
            return None

        return sail_rows

    def _showNodesDesignDialog(self):
        """Open one consolidated Nodes calculation dialog using numeric fields only."""
        dlg = QDialog(self)
        dlg.setWindowTitle('Calculate Nodes')
        dlg.setModal(True)
        dlg.setMinimumWidth(340)
        form = QFormLayout(dlg)
        form.setContentsMargins(10, 10, 10, 10)
        form.setVerticalSpacing(6)
        form.setLabelAlignment(Qt.AlignRight)
        form.setFieldGrowthPolicy(QFormLayout.AllNonFixedFieldsGrow)

        info = QLabel(
            '<b>Parametros do grid de Nodes</b><br>'
            'Ajuste os valores abaixo e clique em <b>Gerar nodes</b>.'
        )
        info.setWordWrap(True)
        form.addRow(info)

        dx_box, dx_edit = _numericEdit(self.nodesDesignDx, 0.1, 100000.0, 1, 'm', dlg)
        form.addRow('Espacamento X (dx):', dx_box)

        dy_box, dy_edit = _numericEdit(self.nodesDesignDy, 0.1, 100000.0, 1, 'm', dlg)
        form.addRow('Espacamento Y (dy):', dy_box)

        az_box, az_edit = _numericEdit(self.nodesDesignAzimuth, 0.0, 359.9, 1, 'deg', dlg)
        form.addRow('Azimute:', az_box)

        line_box, line_edit = _numericEdit(self.nodesDesignStartLine, 1, 999999, 0, None, dlg)
        form.addRow('Primeira linha (L):', line_box)

        station_box, station_edit = _numericEdit(self.nodesDesignStartStation, 1, 999999, 0, None, dlg)
        form.addRow('Primeiro node (S):', station_box)

        stagger = QCheckBox('Alternar nodes entre linhas (dx/2)', dlg)
        stagger.setChecked(self.nodesDesignStagger)
        form.addRow('Padrao:', stagger)

        include_boundary = QCheckBox('Incluir pontos sobre a borda do poligono', dlg)
        include_boundary.setChecked(self.nodesIncludeBoundary)
        form.addRow('Borda:', include_boundary)

        output_edit = QLineEdit(self.nodesOutputFilename, dlg)
        output_edit.setPlaceholderText('nodes.txt')
        form.addRow('Arquivo de saida:', output_edit)

        hint = QLabel(
            'Os valores sao preenchidos diretamente, sem controles deslizantes. '
            'O grid sera calculado usando o poligono de Nodes (pol2).', dlg)
        hint.setWordWrap(True)
        hint.setStyleSheet('color: #666; padding-top: 6px;')
        form.addRow('', hint)

        buttons = QDialogButtonBox(QDialogButtonBox.Cancel | QDialogButtonBox.Ok, parent=dlg)
        buttons.button(QDialogButtonBox.Ok).setText('Gerar nodes')
        buttons.button(QDialogButtonBox.Cancel).setText('Cancelar')
        buttons.accepted.connect(dlg.accept)
        buttons.rejected.connect(dlg.reject)
        form.addRow('', buttons)

        if dlg.exec_() != QDialog.Accepted:
            return None

        filename = os.path.basename(output_edit.text().strip())
        if not filename:
            filename = 'nodes.txt'
        if not filename.lower().endswith('.txt'):
            filename += '.txt'

        try:
            dx = _readNumericEdit(dx_edit, 0.1, 100000.0)
            dy = _readNumericEdit(dy_edit, 0.1, 100000.0)
            azimuth = _readNumericEdit(az_edit, 0.0, 359.9)
            start_line = _readNumericEdit(line_edit, 1, 999999, integer=True)
            start_station = _readNumericEdit(station_edit, 1, 999999, integer=True)
        except ValueError as exc:
            QMessageBox.warning(self, 'Calculate Nodes', str(exc))
            return None

        return {
            'dx': dx,
            'dy': dy,
            'azimuth': azimuth,
            'start_line': start_line,
            'start_station': start_station,
            'stagger': stagger.isChecked(),
            'include_boundary': include_boundary.isChecked(),
            'output_filename': filename,
        }

    def designNodesGrid(self):
        title = 'Design Nodes'

        params = self._showNodesDesignDialog()
        if params is None:
            return

        # Keep the consolidated dialog and the existing Nodes Grid (Design)
        # menu in sync: values chosen here become the new persisted defaults.
        self.nodesDesignDx = params['dx']
        self.nodesDesignDy = params['dy']
        self.nodesDesignAzimuth = params['azimuth']
        self.nodesDesignStartLine = params['start_line']
        self.nodesDesignStartStation = params['start_station']
        self.nodesDesignStagger = params['stagger']
        self.nodesIncludeBoundary = params['include_boundary']
        self.nodesOutputFilename = params['output_filename']
        self._saveParams()

        poly_geom = self._loadPolygonForDesign('pol2', 'nodes', title)
        if poly_geom is None:
            return

        dx = params['dx']
        dy = params['dy']
        azimuth = params['azimuth']
        start_line = params['start_line']
        start_station = params['start_station']
        include_boundary = params['include_boundary']
        stagger_positions = 2 if params['stagger'] else 1

        rows = self._computeGridPoints(poly_geom, dx, dy, azimuth, start_line, start_station,
            include_boundary, title, "Gerando grid de nodes...", stagger_positions=stagger_positions)
        if not rows:
            return

        # Calculate + save only -- NOT plotted (plotting a big layer is
        # the slow part). Load it afterwards with the Nodes OUT button.
        path = os.path.join(self.output_dir, self.nodesOutputFilename)
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            try:
                _writeGridRowsFile(path, rows)
            except Exception as e:
                QMessageBox.warning(self, title, "Erro ao salvar: %s" % str(e))
                return
            gpkg_path = self._writeDesignGpkgNoMap('nodes', rows, path)
        finally:
            QApplication.restoreOverrideCursor()

        self.nodesAzimuth = azimuth
        self.nodesDx = dx
        self.nodesDy = dy
        self._syncNodesDesignDefaults()
        if gpkg_path:
            self._recordDesignLayer('nodes', gpkg_path,
                                    {'azimuth': azimuth, 'dx': dx, 'dy': dy})
        dropped = self._dropStaleDesignLayers(['nodes'])

        n_lines_out = len(set(r[3] for r in rows))
        QMessageBox.information(self, title,
            "Grid de nodes CALCULADO: %d pontos em %d linhas, dentro do poligono.\n\n"
            "Salvo em:\n%s%s\n\n"
            "Nao foi plotado no mapa (para nao demorar). Use o botao Nodes OUT "
            "da barra de ferramentas para carregar.%s"
            % (len(rows), n_lines_out, path,
               ("\nGeoPackage: %s" % gpkg_path) if gpkg_path else "\n(GeoPackage NAO foi gravado)",
               "\n\nOs nodes antigos foram retirados do mapa." if dropped else ""))

    def designShotsGrid(self):
        """Generate Shots (+ Sail Lines) using one parameter dialog, then
        run the actual grid/sail computation in the background thread."""
        title = 'Design Shots'

        if self._shotsSailGenWorker is not None and self._shotsSailGenWorker.isRunning():
            QMessageBox.information(self, title,
                "Ja existe uma geracao de shots/sail em andamento em segundo plano.")
            return

        # One window for all parameters, matching the Shooting Diagram UX.
        dlg = QDialog(self)
        dlg.setWindowTitle('Calculate Shots')
        dlg.setModal(True)
        dlg.setMinimumWidth(340)
        form = QFormLayout(dlg)
        form.setContentsMargins(10, 10, 10, 10)
        form.setVerticalSpacing(6)
        form.setLabelAlignment(Qt.AlignRight)
        form.setFieldGrowthPolicy(QFormLayout.AllNonFixedFieldsGrow)

        info = QLabel(
            '<b>Parametros do grid de Shots</b><br>'
            'Ajuste os valores abaixo e clique em <b>Gerar shots</b>. '
            'As Sail Lines serao calculadas automaticamente.'
        )
        info.setWordWrap(True)
        form.addRow(info)

        dx_box, dx_edit = _numericEdit(self.shotsDesignDx, 0.1, 100000.0, 1, 'm', dlg)
        form.addRow('Espacamento X (dx):', dx_box)

        dy_box, dy_edit = _numericEdit(self.shotsDesignDy, 0.1, 100000.0, 1, 'm', dlg)
        form.addRow('Espacamento Y (dy):', dy_box)

        az_box, az_edit = _numericEdit(self.shotsDesignAzimuth, 0.0, 359.9, 1, 'deg', dlg)
        form.addRow('Azimute:', az_box)

        start_line_box, start_line_edit = _numericEdit(self.shotsDesignStartLine, 1, 999999, 0, None, dlg)
        form.addRow('Primeira linha (L):', start_line_box)

        start_station_box, start_station_edit = _numericEdit(self.shotsDesignStartStation, 1, 999999, 0, None, dlg)
        form.addRow('Primeiro shot (S):', start_station_box)

        sources_box, sources_edit = _numericEdit(self.shotsDesignNSources, 1, 6, 0, None, dlg)
        form.addRow('Numero de fontes:', sources_box)

        boundary_cb = QCheckBox('Incluir pontos sobre a borda do poligono', dlg)
        boundary_cb.setChecked(self.shotsIncludeBoundary)
        form.addRow('Borda:', boundary_cb)

        halo_cb = QCheckBox('Usar poligono expandido (Halo)', dlg)
        halo_cb.setChecked(self.shotsDesignUseHalo)
        form.addRow('Poligono:', halo_cb)

        stagger_cb = QCheckBox('Alternar (escalonar) shots entre linhas de fonte', dlg)
        stagger_cb.setChecked(self.shotsDesignStagger)
        stagger_cb.setToolTip('Marcado: cada linha de fonte e deslocada ao longo do rumo por '
            '(linha mod n fontes) x pop.\nDesmarcado (padrao): fontes separadas so '
            'lateralmente (dy), sem deslocamento ao longo da linha.')
        form.addRow('Escalonar:', stagger_cb)

        filename_edit = QLineEdit(self.shotsOutputFilename, dlg)
        form.addRow('Arquivo de saida:', filename_edit)

        hint = QLabel(
            '1 fonte = sem flip-flop | 2 = flip-flop | 3 = flip-flap-flop | ate 6 fontes.'
        )
        hint.setWordWrap(True)
        form.addRow(hint)

        buttons = QDialogButtonBox(QDialogButtonBox.Cancel | QDialogButtonBox.Ok, parent=dlg)
        buttons.button(QDialogButtonBox.Ok).setText('Gerar shots')
        buttons.button(QDialogButtonBox.Cancel).setText('Cancelar')
        buttons.accepted.connect(dlg.accept)
        buttons.rejected.connect(dlg.reject)
        form.addRow(buttons)

        if dlg.exec_() != QDialog.Accepted:
            return

        try:
            dx = _readNumericEdit(dx_edit, 0.1, 100000.0)
            dy = _readNumericEdit(dy_edit, 0.1, 100000.0)
            azimuth = _readNumericEdit(az_edit, 0.0, 359.9)
            start_line = _readNumericEdit(start_line_edit, 1, 999999, integer=True)
            start_station = _readNumericEdit(start_station_edit, 1, 999999, integer=True)
            n_sources = _readNumericEdit(sources_edit, 1, 6, integer=True)
        except ValueError as exc:
            QMessageBox.warning(self, 'Calculate Shots', str(exc))
            return
        include_boundary = boundary_cb.isChecked()
        use_halo = halo_cb.isChecked()
        stagger = stagger_cb.isChecked()
        output_name = os.path.basename(filename_edit.text().strip())
        if not output_name:
            output_name = 'shots.txt'
        if not output_name.lower().endswith('.txt'):
            output_name += '.txt'

        # Persist exactly what was used, so the Design > Shots Grid settings
        # and subsequent reports/diagrams remain synchronized.
        self.shotsDesignDx = dx
        self.shotsDesignDy = dy
        self.shotsDesignAzimuth = azimuth
        self.shotsDesignStartLine = start_line
        self.shotsDesignStartStation = start_station
        self.shotsDesignNSources = n_sources
        self.shotsIncludeBoundary = include_boundary
        self.shotsDesignUseHalo = use_halo
        self.shotsDesignStagger = stagger
        if hasattr(self, 'actShotsDesignStagger'):
            self.actShotsDesignStagger.setChecked(stagger)
        self.shotsOutputFilename = output_name
        self._saveParams()

        if self.shotsDesignUseHalo:
            poly_geom = self._loadPolygonForDesign('halo', 'Halo', title)
        else:
            poly_geom = self._loadPolygonForDesign('polshot', 'shots', title)
        if poly_geom is None:
            return

        dims = _gridDims(poly_geom, dx, dy, azimuth)
        if dims is None:
            QMessageBox.warning(self, title, "Nao foi possivel ler os vertices do poligono.")
            return
        if dims['total_candidates'] > 500000:
            reply = QMessageBox.question(self, title,
                "Essa configuracao vai testar aproximadamente %d pontos candidatos, "
                "o que pode demorar (sera feito em segundo plano, sem travar o "
                "programa). Deseja continuar?" % dims['total_candidates'],
                QMessageBox.Yes | QMessageBox.No)
            if reply != QMessageBox.Yes:
                return

        self._shotsGenContext = {
            'title': title, 'dx': dx, 'dy': dy, 'azimuth': azimuth, 'n_sources': n_sources,
        }

        shots_path = os.path.join(self.output_dir, self.shotsOutputFilename)
        sail_path = os.path.join(self.output_dir, "sail.txt")

        self.designShotsAct.setEnabled(False)
        self.actionCalcShots.setEnabled(False)
        self.statusbar.showMessage("Gerando shots em segundo plano...")
        self.genProgressBar.setValue(0)
        self.genProgressBar.setVisible(True)

        gpkg_dir = self._projectGpkgOutDir()
        worker = ShotsSailGenWorker(poly_geom, dims, dx, dy, azimuth, start_line, start_station,
            include_boundary, n_sources, shots_path, sail_path, parent=self,
            stagger=stagger,
            shots_gpkg_path=os.path.join(gpkg_dir, 'shots.gpkg'),
            sail_gpkg_path=os.path.join(gpkg_dir, 'sail.gpkg'),
            crs_authid=self.projectCRS)
        self._startGenStopwatch()
        worker.progress.connect(self._onShotsSailGenProgress)
        worker.progress_pct.connect(self.genProgressBar.setValue)
        worker.finished_ok.connect(self._onShotsSailGenFinished)
        worker.failed.connect(self._onShotsSailGenFailed)
        self._shotsSailGenWorker = worker
        worker.start()

    def _onShotsSailGenProgress(self, text):
        self.statusbar.showMessage(text)

    def _startGenStopwatch(self):
        """ Elapsed-time readout next to the progress bar (status bar),
        ticking every half second while Generate Shots runs. """
        if not getattr(self, 'genTimeLabel', None):
            self.genTimeLabel = QLabel()
            self.genTimeLabel.setStyleSheet("font-weight: bold; padding: 0 6px;")
            self.statusbar.addPermanentWidget(self.genTimeLabel)
            self._genTimer = QTimer(self)
            self._genTimer.setInterval(500)
            self._genTimer.timeout.connect(self._tickGenStopwatch)
        self._genT0 = time.monotonic()
        self._tickGenStopwatch()
        self.genTimeLabel.setVisible(True)
        self._genTimer.start()

    def _genElapsedText(self):
        sec = int(time.monotonic() - getattr(self, '_genT0', time.monotonic()))
        return "%02d:%02d" % (sec // 60, sec % 60) if sec < 3600 else \
               "%d:%02d:%02d" % (sec // 3600, (sec % 3600) // 60, sec % 60)

    def _tickGenStopwatch(self):
        if getattr(self, 'genTimeLabel', None):
            self.genTimeLabel.setText("Tempo: %s" % self._genElapsedText())

    def _stopGenStopwatch(self):
        if getattr(self, '_genTimer', None):
            self._genTimer.stop()
        if getattr(self, 'genTimeLabel', None):
            self.genTimeLabel.setVisible(False)

    def _shotsSailGenDone(self):
        """ Common cleanup for both _onShotsSailGenFinished and
        _onShotsSailGenFailed -- re-enables the Generate Shots
        action/toolbar button, hides the progress bar again, and drops
        the worker reference (it's already done running by the time
        either signal fires). """
        self.designShotsAct.setEnabled(True)
        self.actionCalcShots.setEnabled(True)
        self.genProgressBar.setVisible(False)
        self._stopGenStopwatch()
        self._shotsSailGenWorker = None

    def _onShotsSailGenFailed(self, message):
        ctx = self._shotsGenContext or {}
        title = ctx.get('title', 'Design Shots')
        self._shotsSailGenDone()
        self.statusbar.clearMessage()
        QMessageBox.warning(self, title, message)

    def _onShotsSailGenFinished(self, result):
        """ Background Shots + Sail Lines run finished: record this
        project's files and report. Nothing is loaded/plotted on the
        map (that's the slow part for 100k+ points) -- use the Shots /
        Sail OUT buttons to load them. """
        ctx = self._shotsGenContext or {}
        title = ctx.get('title', 'Design Shots')
        dx, dy, azimuth, n_sources = ctx.get('dx'), ctx.get('dy'), ctx.get('azimuth'), ctx.get('n_sources')

        rows = result['rows']
        pop = result['pop']
        dy_sail = n_sources * dy
        dx_sail = pop

        self.shotsAzimuth = azimuth
        self.shotsDx = dx
        self.shotsDy = dy
        self.shotsNSources = n_sources
        self._syncShotsDesignDefaults()

        # GeoPackages were written in the background worker; if GDAL
        # wasn't available there, write them now (still without
        # putting anything on the map)
        shots_gpkg_path = result.get('shots_gpkg')
        if not shots_gpkg_path:
            self.statusbar.showMessage("Salvando shots.gpkg...")
            self.genProgressBar.setValue(90)
            self._tickGenStopwatch()
            QApplication.processEvents()
            shots_gpkg_path = self._writeDesignGpkgNoMap('shots', rows, result['shots_path'])
        if shots_gpkg_path:
            self._recordDesignLayer('shots', shots_gpkg_path,
                {'azimuth': azimuth, 'dx': dx, 'dy': dy, 'n_sources': n_sources})

        n_lines_out = len(set(r[3] for r in rows))
        extra_note = ""
        if n_sources > 1:
            extra_note = ("\n\n%d fontes (flip-flop/flap): pop (intervalo real de disparo) = %.2f m, "
                         "intervalo de tiro por fonte = %.2f m, linhas espacadas de %.2f m."
                         % (n_sources, pop, dx, dy))

        sail_note = ""
        sail_rows = result['sail_rows']
        sail_path = result['sail_path']
        if sail_path:
            sail_gpkg_path = result.get('sail_gpkg')
            if not sail_gpkg_path:
                self.statusbar.showMessage("Salvando sail.gpkg...")
                self.genProgressBar.setValue(96)
                self._tickGenStopwatch()
                QApplication.processEvents()
                sail_gpkg_path = self._writeDesignGpkgNoMap('sail', sail_rows, sail_path)
            if sail_gpkg_path:
                self._recordDesignLayer('sail', sail_gpkg_path,
                    {'azimuth': azimuth, 'dx': dx_sail, 'dy': dy_sail, 'n_sources': n_sources})
            n_sail_lines = len(set(r[3] for r in sail_rows))
            sail_note = ("\n\nSail Lines: %d fontes x %.2f m = %.2f m entre sail lines, "
                         "pop = %.2f m; %d pontos em %d linhas.\nSalvo em:\n%s%s"
                         % (n_sources, dy, dy_sail, dx_sail, len(sail_rows), n_sail_lines,
                            sail_path, ("\nGeoPackage: %s" % sail_gpkg_path) if sail_gpkg_path
                            else "\n(GeoPackage NAO foi gravado)"))
        elif result.get('sail_error'):
            sail_note = "\n\nSail Lines nao calculadas: %s" % result['sail_error']

        dropped = self._dropStaleDesignLayers(['shots', 'sail'])

        self.genProgressBar.setValue(100)
        elapsed = self._genElapsedText()
        self._shotsSailGenDone()
        self.statusbar.showMessage("Shots + Sail Lines calculados em %s" % elapsed, 8000)

        QMessageBox.information(self, title,
            "Shots CALCULADOS: %d pontos em %d linhas, dentro do poligono.\n"
            "Tempo total: %s\n\nSalvo em:\n%s%s%s%s\n\n"
            "Nada foi plotado no mapa (para nao demorar). Use os botoes Shots OUT e "
            "Sail OUT da barra de ferramentas para carregar.%s"
            % (len(rows), n_lines_out, elapsed, result['shots_path'],
               ("\nGeoPackage: %s" % shots_gpkg_path) if shots_gpkg_path else "\n(GeoPackage NAO foi gravado)",
               extra_note, sail_note,
               "\n\nShots/Sail antigos foram retirados do mapa." if dropped else ""))

    def showShootingDiagram(self):
        """ Design > Diagrama de Disposicao de Tiro: a small, fast,
        PARAMETRIC diagram of the shooting pattern (source lines, the
        vessel/navigation line, and the pops), built purely from the
        values entered here -- it does not read the real nodes/shots/
        sail layers at all, so it stays instant regardless of how big
        the actual survey is.

        Model: n_sources lines per vessel pass, spaced dy apart
        laterally; passes spaced n_sources * dy apart (matching the
        real dy_sail relationship used when Sail Lines are derived
        from real shots). Within a line, shots repeat every dx (the
        per-source interval); across sources they're staggered so the
        real, interleaved firing interval is pop = dx / n_sources
        (source i starts at i * pop). The navigation line for a pass
        runs down its center, with waypoints every pop -- and a single
        blue triangle at the top only (the vessel icon), no legend. """
        title = 'Shooting Diagram'

        try:
            import matplotlib
            matplotlib.use('Qt5Agg')
            from matplotlib.backends.backend_qt5agg import FigureCanvasQTAgg as FigureCanvas
            from matplotlib.figure import Figure
        except ImportError as e:
            QMessageBox.warning(self, title,
                "Could not load matplotlib with its Qt5 backend in this QGIS Python environment:\n"
                f"{e}\n\n"
                "Fedora: sudo dnf install python3-matplotlib python3-matplotlib-qt5\n"
                "Other systems: pip install matplotlib (in the same Python used by QGIS).")
            return

        # Defaults below come from the Shots Grid (Design) parameters --
        # kept in sync with whatever shots were actually last read
        # (Layers menu) or generated (Design > Generate Shots), via
        # _syncShotsDesignDefaults() -- instead of a fixed hardcoded
        # value, so the diagram starts from the real current shots
        # setup and the user only needs to change what's different.
        # Todos os parametros do diagrama sao preenchidos diretamente,
        # sem sliders nem botoes +/- . As unidades ficam fora da caixa.
        dlg = QDialog(self)
        dlg.setWindowTitle(title)
        dlg.setModal(True)
        dlg.setMinimumWidth(340)
        form = QFormLayout(dlg)
        form.setContentsMargins(10, 10, 10, 10)
        form.setVerticalSpacing(6)
        form.setLabelAlignment(Qt.AlignRight)
        form.setFieldGrowthPolicy(QFormLayout.AllNonFixedFieldsGrow)

        def add_numeric_row(label, value, minimum, maximum, decimals=0, unit=None):
            box, edit = _numericEdit(value, minimum, maximum, decimals, unit, dlg)
            form.addRow(label, box)
            return edit

        n_sources_edit = add_numeric_row(
            'Numero de fontes:', self.shotsDesignNSources, 1, 6, 0)
        n_sources_edit.setToolTip('1 = sem flip-flop | 2 = flip-flop | 3 = flip-flap-flop | ate 6')

        dx_edit = add_numeric_row(
            'Intervalo de tiro:', self.shotsDesignDx, 0.1, 100000.0, 1, 'm')

        dy_edit = add_numeric_row(
            'Espacamento entre linhas:', self.shotsDesignDy, 0.1, 100000.0, 1, 'm')

        passes_edit = add_numeric_row(
            'Numero de passadas:', 6, 1, 50, 0)

        extent_edit = add_numeric_row(
            'Extensao ao longo da linha:', 250.0, 1.0, 1000000.0, 1, 'm')

        speed_edit = add_numeric_row(
            'Velocidade media do navio:', 4.5, 0.1, 30.0, 2, 'kn')

        diag_stagger_cb = QCheckBox('Alternar (escalonar) shots entre linhas de fonte', dlg)
        diag_stagger_cb.setChecked(True)   # diagram defaults to staggered (flip-flop jog); Shots grid default stays off
        form.addRow('Escalonar:', diag_stagger_cb)

        hint = QLabel(
            'Ajuste os valores acima e clique em Gerar. O diagrama e o Blending serao recalculados.')
        hint.setWordWrap(True)
        form.addRow('', hint)

        buttons = QDialogButtonBox(QDialogButtonBox.Cancel | QDialogButtonBox.Ok, parent=dlg)
        buttons.button(QDialogButtonBox.Ok).setText('Gerar diagrama')
        buttons.button(QDialogButtonBox.Cancel).setText('Cancelar')
        buttons.accepted.connect(dlg.accept)
        buttons.rejected.connect(dlg.reject)
        form.addRow('', buttons)

        if dlg.exec_() != QDialog.Accepted:
            return

        try:
            n_sources = _readNumericEdit(n_sources_edit, 1, 6, integer=True)
            dx = _readNumericEdit(dx_edit, 0.1, 100000.0)
            dy = _readNumericEdit(dy_edit, 0.1, 100000.0)
            n_passes = _readNumericEdit(passes_edit, 1, 50, integer=True)
            along_extent = _readNumericEdit(extent_edit, 1.0, 1000000.0)
            speed_kn = _readNumericEdit(speed_edit, 0.1, 30.0)
            stagger = diag_stagger_cb.isChecked()
        except ValueError as exc:
            QMessageBox.warning(self, title, str(exc))
            return

        pop = dx / n_sources
        n_pts = max(1, int(round(along_extent / dx)) + 1)
        sailline_interval = n_sources * dy
        speed_ms = speed_kn * 1.852 * 1000.0 / 3600.0
        blend_s = pop / speed_ms if speed_ms > 0 else None

        info_text = (
            "SI (shot interval): %.2f m     "
            "PI (pop interval): %.2f m\n"
            "Lateral source separation: %.2f m     "
            "Sail line interval: %.2f m\n"
            "Blending: %s"
            % (dx, pop, dy, sailline_interval,
               ("%.2f s" % blend_s) if blend_s is not None else "N/A")
        )

        palette = ['#d62728', '#2ca02c', '#1f77b4', '#ff7f0e', '#9467bd', '#8c564b']

        fig = Figure(figsize=(9, 7))
        ax = fig.add_subplot(111)

        # the navigation line (and its vessel triangle) reaches a bit
        # further than the shot lines -- the vessel keeps going past
        # the last shot -- instead of stopping exactly at the same top.
        nav_extent = along_extent + max(along_extent * 0.35, pop * 5)

        for p in range(n_passes):
            base_x = p * (n_sources * dy)
            for s in range(n_sources):
                line_x = base_x + s * dy
                color = palette[s % len(palette)]
                s_offset = s * pop if stagger else 0.0
                ys = [s_offset + k * dx for k in range(n_pts)]
                xs = [line_x] * len(ys)
                ax.plot(xs, ys, linestyle='--', linewidth=1, color=color, zorder=1)
                ax.scatter(xs, ys, s=18, color=color, zorder=2)

            # navigation line: centered on this pass's source lines,
            # waypoints every pop -- blue triangle at the top only,
            # extending above the shot lines (see nav_extent above)
            center_x = base_x + (n_sources - 1) * dy / 2.0
            n_wp = max(1, int(round(nav_extent / pop)) + 1)
            ys = [k * pop for k in range(n_wp)]
            xs = [center_x] * len(ys)
            ax.plot(xs, ys, linestyle='-', linewidth=1.2, color='#1f4e8c', zorder=1)
            ax.scatter([center_x], [ys[-1]], marker='^', s=100, color='#1f4e8c', zorder=3)

        ax.set_aspect('equal', adjustable='box')
        ax.set_xlabel('X (m)', fontsize=18)
        ax.set_ylabel('Y (m)', fontsize=18)
        ax.set_title('Shooting Diagram', fontsize=22, fontweight='bold')
        ax.tick_params(axis='both', labelsize=15)
        ax.grid(True, linestyle=':', linewidth=0.5, alpha=0.5)

        # Parameter legend (SI/PI/separation/sailline/blending) -- below
        # the plot, centered, so the larger font never covers the shots.
        # This is a different thing from the old upper-left line/color
        # legend that was removed before.
        fig.text(0.5, 0.02, info_text, va='bottom', ha='center', fontsize=14, linespacing=1.4,
                 bbox=dict(boxstyle='round', facecolor='white', edgecolor='#888888', alpha=0.9))

        # use the figure area better (less empty margin around the axes);
        # bottom leaves room for the X label plus the parameter box
        fig.subplots_adjust(left=0.11, right=0.98, bottom=0.28, top=0.83)

        # GISIS logo -- top-right corner, outside the axes box (reuses
        # the same logo file as the rest of the app; silently skipped
        # if it's missing so the diagram still works without it).
        try:
            if os.path.exists(getattr(self, 'logo_path', '')):
                import matplotlib.image as mpimg
                logo_img = mpimg.imread(self.logo_path)
                # box anchored top-right: a square logo stays in the
                # corner, a wide one (PRIO) uses the width
                logo_ax = fig.add_axes([0.84, 0.94, 0.14, 0.048])
                logo_ax.imshow(logo_img)
                logo_ax.set_anchor('NE')
                logo_ax.axis('off')
        except Exception:
            pass

        self._showFigureWindow(fig, FigureCanvas, title)

    def _findFieldIndex(self, layer, name):
        """ Case-insensitive field lookup on a layer; returns the field
        index, or -1 if not found. """
        idx = layer.fields().indexFromName(name)
        if idx >= 0:
            return idx
        for i, f in enumerate(layer.fields()):
            if f.name().lower() == name.lower():
                return i
        return -1

    def _tryReadDesignTextFast(self, layer):
        """ Fast path for _layerLineStats: when `layer` is backed by one
        of this app's own "x y s l" delimited-text files (exactly as
        written by _saveGridLayer for nodes/shots/sail), read it
        directly off disk instead of going through QGIS's per-feature
        Python API. For large files (tens/hundreds of thousands of
        points) that per-feature API crossing (geometry()/attribute()
        calls, one round-trip each, for every single point) is the
        real cost of computing stats -- this skips it entirely.

        Returns a list of (l_val, s_val, x, y) tuples, matching what
        the normal QGIS-based read builds -- or None if `layer` isn't
        a delimited-text layer, its file can't be found/read, or its
        content doesn't look exactly like this app's own format (any
        doubt at all falls back to the always-correct QGIS read, so
        this can only make things faster, never wrong). """
        # DEBUG (temporary): records why the fast path was skipped, if
        # it was, so generateSurveyReport can show it -- remove once
        # the real cause of the slowness is confirmed.
        self._lastFastPathReason = None
        try:
            if layer is None or layer.dataProvider() is None:
                self._lastFastPathReason = "layer/provider is None"
                return None
            provider_name = layer.dataProvider().name()
            if provider_name != 'delimitedtext':
                self._lastFastPathReason = "provider is '%s', not 'delimitedtext'" % provider_name
                return None

            uri = layer.dataProvider().dataSourceUri()
            path = uri.split('?', 1)[0]
            if path.startswith('file://'):
                path = path[len('file://'):]
            path = urllib.parse.unquote(path)
            if not os.path.isfile(path):
                self._lastFastPathReason = "resolved path not found on disk: %r (from uri %r)" % (path, uri)
                return None

            raw_pts = []
            with open(path, 'r') as f:
                header = f.readline()
                header_fields = header.strip().lower().split()
                if header_fields != ['x', 'y', 's', 'l']:
                    self._lastFastPathReason = "header is %r, not ['x','y','s','l']" % header_fields
                    return None
                n = 0
                for line_num, line in enumerate(f, start=2):
                    line = line.strip()
                    if not line:
                        continue
                    parts = line.split()
                    if len(parts) != 4:
                        self._lastFastPathReason = "line %d has %d fields, not 4: %r" % (line_num, len(parts), line)
                        return None
                    x = float(parts[0])
                    y = float(parts[1])
                    s_val = int(float(parts[2]))
                    l_val = int(float(parts[3]))
                    raw_pts.append((l_val, s_val, x, y))
                    n += 1
                    if n % 3000 == 0:
                        qApp.processEvents()
            return raw_pts
        except Exception as e:
            self._lastFastPathReason = "exception: %s" % str(e)
            return None

    def _lineClusterGap(self, sorted_v_proj):
        """ Pick a clustering threshold, in the same units as
        sorted_v_proj, that separates "same physical line" gaps (small:
        coordinate noise, or exactly zero for a perfectly straight line)
        from "different line" gaps (large: the real line-to-line
        spacing) -- WITHOUT knowing the real spacing up front. Works by
        finding the single biggest RELATIVE jump between consecutive
        sorted gap sizes (a 1-D natural-break / Jenks-style split): real
        survey data is normally bimodal here (many small within-line
        gaps, few large between-line gaps), so the biggest ratio jump
        reliably falls between the two populations, whatever their
        absolute scale. Returns the midpoint of that jump, or a small
        positive fallback if there's no usable gap. """
        gaps = sorted(max(sorted_v_proj[i + 1] - sorted_v_proj[i], 0.0)
                      for i in range(len(sorted_v_proj) - 1))
        if not gaps:
            return 1.0
        best_ratio = -1.0
        best_idx = 0
        for i in range(1, len(gaps)):
            lo, hi = gaps[i - 1], gaps[i]
            if hi <= 1e-9:
                continue
            ratio = hi / max(lo, 1e-6)
            if ratio > best_ratio:
                best_ratio = ratio
                best_idx = i
        lo, hi = gaps[best_idx - 1], gaps[best_idx]
        return (lo + hi) / 2.0 if hi > 0 else 1.0

    def _layerLineStats(self, layer, azimuth=None, dx_override=None, dy_override=None):
        """ Derive, for a point layer: point count, line count, total
        line length (km), average line length (km), and the along-line
        ("dx", eixo X) / line-to-line ("dy", eixo Y) spacing, in meters.

        Physical LINES are found GEOMETRICALLY -- by clustering points
        on their projected position along the perpendicular of the line
        direction (azimuth) -- rather than trusting the file's own 'l'
        attribute. Real files can have an 'l' that doesn't actually
        match the real, azimuth-aligned lines (repeated/out-of-order
        values, or one physical line split across several 'l' values),
        which silently produces a wrong line count and wrong per-line
        stats; clustering by real position is immune to that. The 's'
        (station) attribute is similarly not trusted for ordering
        points along a line -- points are ordered by their own
        projection onto the along-line direction instead.

        dx/dy PRIORITIZE the values the user (or Design) already knows:
        if dx_override/dy_override are given (not None), they're used
        directly -- entering the real design spacing is more reliable
        than any geometric measurement. dy_override (when given) is
        also used as the line-clustering distance (half of it), since
        it's the most reliable hint available; otherwise the threshold
        is picked automatically (see _lineClusterGap). Whichever of
        dx/dy has no override is measured as a PROJECTION onto the line
        direction (azimuth) and its perpendicular -- not a raw point-
        to-point/centroid-to-centroid distance, which overstates
        spacing when a station is missing or coordinates are noisy --
        aggregated with the MEDIAN across all the individual gaps.

        'azimuth' (degrees, 0=Norte, sentido horario), if given (not
        None), is the along-line direction used both for line
        clustering and for whichever of dx/dy needs measuring. If None,
        the direction is auto-detected from the file's own 'l'-grouped
        longest line's endpoint vector, used ONLY to bootstrap this
        estimate (the final line count/stats still come from the
        geometric clustering above, not from that grouping).

        Returns None if the layer is missing/invalid/empty. dx/dy/
        max_pts_line/min_pts_line in the result can individually be
        None when there's not enough data and no override was given. """
        if layer is None or not layer.isValid():
            return None

        l_idx = self._findFieldIndex(layer, 'l')
        s_idx = self._findFieldIndex(layer, 's')

        # Fast path: read this app's own "x y s l" file straight off
        # disk (see _tryReadDesignTextFast) instead of iterating the
        # layer through QGIS's per-feature Python API -- the per-
        # feature geometry()/attribute() calls are the real cost for
        # big nodes/shots/sail layers. Falls back to the normal QGIS
        # read below whenever anything about the layer doesn't match
        # exactly this app's own format.
        # DEBUG (temporary): times both paths and records which one ran,
        # so generateSurveyReport can show it -- remove once the real
        # cause of the slowness is confirmed.
        _t_read_start = time.perf_counter()
        raw_pts = self._tryReadDesignTextFast(layer)
        if raw_pts is not None:
            n_points = len(raw_pts)
            _read_path_used = 'fast (direct file read)'
        else:
            fallback_reason = getattr(self, '_lastFastPathReason', None)
            raw_pts = []   # (l_val, s_val, x, y) -- l/s kept only for the azimuth bootstrap below
            n_points = 0
            for feat in layer.getFeatures():
                geom = feat.geometry()
                if not geom or geom.isEmpty():
                    continue
                pt = geom.asPoint()
                l_val = feat.attribute(l_idx) if l_idx >= 0 else 0
                s_val = feat.attribute(s_idx) if s_idx >= 0 else n_points
                raw_pts.append((l_val, s_val, pt.x(), pt.y()))
                n_points += 1
                if n_points % 3000 == 0:
                    # keep the UI (and any progress dialog showing over this
                    # call) repainting/responsive during a big layer scan,
                    # instead of it looking frozen/black until this returns
                    qApp.processEvents()
            _read_path_used = 'QGIS getFeatures() fallback (%s)' % fallback_reason
        _read_seconds = time.perf_counter() - _t_read_start

        if n_points == 0:
            return None

        # --- along-line direction (u) and its perpendicular (v) ---
        if azimuth is not None:
            theta = math.radians(azimuth)
            u = (math.sin(theta), math.cos(theta))
            azimuth_source = 'informado'
            azimuth_deg = azimuth % 360.0
        else:
            # bootstrap only: estimate direction from the file's own 'l'
            # grouping's longest line. Final line count/stats below are
            # geometric and don't depend on this grouping being correct.
            bootstrap_lines = {}
            for l_val, s_val, x, y in raw_pts:
                bootstrap_lines.setdefault(l_val, []).append((s_val, x, y))
            best_len = -1.0
            u = (1.0, 0.0)
            for pts in bootstrap_lines.values():
                if len(pts) < 2:
                    continue
                pts_sorted = sorted(pts, key=lambda p: p[0])
                dx_e = pts_sorted[-1][1] - pts_sorted[0][1]
                dy_e = pts_sorted[-1][2] - pts_sorted[0][2]
                length = math.hypot(dx_e, dy_e)
                if length > best_len:
                    best_len = length
                    u = (dx_e / length, dy_e / length) if length > 0 else (1.0, 0.0)
            azimuth_source = 'estimado'
            # u = (sin(theta), cos(theta)) by construction (see the
            # 'informado' branch above) -- recover theta (degrees, 0 =
            # Norte, sentido horario) the same way, from the estimated u.
            azimuth_deg = math.degrees(math.atan2(u[0], u[1])) % 360.0
        v = (u[1], -u[0])   # perpendicular to u

        # --- group points into physical lines GEOMETRICALLY: project
        # onto v (perpendicular to the line direction) and cluster by
        # proximity, instead of trusting the file's 'l' attribute. ---
        ref_x = sum(p[2] for p in raw_pts) / n_points
        ref_y = sum(p[3] for p in raw_pts) / n_points
        proj = []
        for l_val, s_val, x, y in raw_pts:
            pu = (x - ref_x) * u[0] + (y - ref_y) * u[1]
            pv = (x - ref_x) * v[0] + (y - ref_y) * v[1]
            proj.append((pv, pu, x, y))
        proj.sort(key=lambda p: p[0])

        if dy_override is not None and dy_override > 0:
            cluster_gap = dy_override * 0.5
        else:
            cluster_gap = self._lineClusterGap([p[0] for p in proj])

        clusters = []
        current = [proj[0]]
        for i in range(1, len(proj)):
            if proj[i][0] - proj[i - 1][0] > cluster_gap:
                clusters.append(current)
                current = []
            current.append(proj[i])
        clusters.append(current)
        # order points within each physical line along u (the along-line
        # direction) -- not by the file's 's' attribute, for the same
        # reason 'l' isn't trusted for cross-line grouping.
        for i in range(len(clusters)):
            clusters[i] = sorted(clusters[i], key=lambda p: p[1])

        line_lengths_km = []
        dx_gaps = []
        centroids = []
        pts_per_line = []
        for pts in clusters:
            xs = [p[2] for p in pts]
            ys = [p[3] for p in pts]
            centroids.append((sum(xs) / len(xs), sum(ys) / len(ys)))
            pts_per_line.append(len(pts))
            if len(pts) >= 2:
                length_m = math.hypot(xs[-1] - xs[0], ys[-1] - ys[0])
                line_lengths_km.append(length_m / 1000.0)
                for i in range(1, len(pts)):
                    gx = xs[i] - xs[i - 1]
                    gy = ys[i] - ys[i - 1]
                    proj_g = abs(gx * u[0] + gy * u[1])
                    if proj_g > 1e-6:
                        dx_gaps.append(proj_g)
            else:
                line_lengths_km.append(0.0)

        n_lines = len(clusters)
        total_km = sum(line_lengths_km)
        avg_length_km = total_km / n_lines if n_lines else 0.0

        if dx_override is not None:
            avg_dx = dx_override
            dx_source = 'informado'
        else:
            avg_dx = statistics.median(dx_gaps) if dx_gaps else None
            dx_source = 'medido'
        max_pts_line = max(pts_per_line) if pts_per_line else None
        min_pts_line = min(pts_per_line) if pts_per_line else None

        # centroids are already in spatial (v-projection) order, since
        # clusters were built by walking the v-sorted points in order.
        if dy_override is not None:
            avg_dy = dy_override
            dy_source = 'informado'
        else:
            dy_gaps = []
            for i in range(1, len(centroids)):
                gx = centroids[i][0] - centroids[i - 1][0]
                gy = centroids[i][1] - centroids[i - 1][1]
                proj_g = abs(gx * v[0] + gy * v[1])
                if proj_g > 1e-6:
                    dy_gaps.append(proj_g)
            avg_dy = statistics.median(dy_gaps) if dy_gaps else None
            dy_source = 'medido'

        return {
            'n_points': n_points, 'n_lines': n_lines, 'total_km': total_km,
            'avg_length_km': avg_length_km, 'avg_dx': avg_dx, 'avg_dy': avg_dy,
            'max_pts_line': max_pts_line, 'min_pts_line': min_pts_line,
            'azimuth_deg': azimuth_deg,
            'azimuth_source': azimuth_source, 'dx_source': dx_source, 'dy_source': dy_source,
            # per-line lengths (km), one per physical line, in spatial
            # (perpendicular-projection) order -- i.e. already in a
            # sensible "line 1, line 2, ..." sequence, since clusters
            # were built by walking the v-sorted points in order. Line
            # NUMBERS are just this sequential position (1..n_lines),
            # not the file's own 'l' attribute (not trusted -- see
            # docstring above).
            'line_lengths_km': line_lengths_km,
            'points_per_line': pts_per_line,
            # kept for troubleshooting (not shown in the report itself
            # anymore): which read path was used and how long it took
            'debug_read_path': _read_path_used, 'debug_read_seconds': _read_seconds,
        }

    def _polygonAreaKm2(self, poly_name):
        pol_layer = next((x for x in lay if x.name() == poly_name), None)
        if not pol_layer or not pol_layer.isValid():
            return None
        feats = list(pol_layer.getFeatures())
        if not feats or not feats[0].geometry() or feats[0].geometry().isEmpty():
            return None
        return feats[0].geometry().area() / 1.0e6   # m^2 -> km^2

    def _showReportWindow(self, title, html_content):
        """ Show a report's HTML in its own non-modal window. Chapter
        links (index) jump inside the report; per-line tables (sail/
        node/shot lines) start collapsed and expand/collapse on click
        (see _reportLineTable / _renderReportCollapsed). Keeps a
        reference on self so the window isn't garbage-collected. """
        dlg = QDialog(self)
        dlg.setWindowTitle(title)
        dlg.resize(720, 820)
        layout = QVBoxLayout(dlg)
        browser = _ReportBrowser(dlg)
        browser.setOpenLinks(False)
        browser.setOpenExternalLinks(False)
        layout.addWidget(browser)

        collapsible = [m.group(1) for m in _REPORT_COLLAPSE_RE.finditer(html_content)]
        state = {'expanded': set()}

        def _render(keep_scroll=True):
            bar = browser.verticalScrollBar()
            pos = bar.value()
            browser.setHtml(_renderReportCollapsed(html_content, state['expanded']))
            if keep_scroll:
                bar.setValue(pos)

        def _onLink(url):
            if url.scheme() == 'toggle':
                key = url.path() or url.toString().split(':', 1)[-1]
                if key in state['expanded']:
                    state['expanded'].discard(key)
                else:
                    state['expanded'].add(key)
                _render()
            elif url.hasFragment():
                browser.scrollToAnchor(url.fragment())

        browser.anchorClicked.connect(_onLink)
        _render(keep_scroll=False)

        btnRow = QHBoxLayout()
        if collapsible:
            expandBtn = QPushButton("Expandir tabelas", dlg)
            collapseBtn = QPushButton("Recolher tabelas", dlg)
            expandBtn.clicked.connect(lambda: (state['expanded'].update(collapsible), _render()))
            collapseBtn.clicked.connect(lambda: (state['expanded'].clear(), _render()))
            btnRow.addWidget(expandBtn)
            btnRow.addWidget(collapseBtn)
        btnRow.addStretch()
        close_btn = QPushButton("Close", dlg)
        close_btn.clicked.connect(dlg.close)
        btnRow.addWidget(close_btn)
        layout.addLayout(btnRow)
        dlg.setLayout(layout)
        dlg.show()
        dlg.raise_()
        dlg.activateWindow()
        self._reportWindow = dlg

    def openLastSurveyReport(self):
        """ Computations > Open Last Survey Report -- shows this
        project's last calculated Survey Report again (the .html saved
        next to its PDF), with no recalculation. """
        title = "Survey Report"
        path = self.lastReportPath
        if not path and not getattr(self, 'currentProjectPath', None):
            guess = os.path.splitext(os.path.join(self.output_dir, self.surveyReportFilename))[0] + '.html'
            path = guess if os.path.exists(guess) else None
        if not path:
            QMessageBox.information(self, title,
                "Nenhum Survey Report foi calculado ainda neste projeto.\n\n"
                "Calcule em Computations > Survey Report (PDF).")
            return
        if not os.path.exists(path):
            QMessageBox.warning(self, title,
                "O relatorio deste projeto nao foi encontrado:\n%s\n\nCalcule de novo." % path)
            return
        try:
            with open(path, 'r', encoding='utf-8') as f:
                html_content = f.read()
        except Exception as e:
            QMessageBox.warning(self, title, "Nao foi possivel ler o relatorio:\n%s" % e)
            return
        self._showReportWindow("%s -- %s" % (title, os.path.basename(path)), html_content)

    def generateSurveyReport(self):
        """ Computations > Survey Report: summarizes the currently
        loaded nodes/shots/sail layers (area, point count, spacing,
        line count/length) and, for sail lines, the estimated
        acquisition/turn time -- everything is read back from the
        loaded layers' geometry/attributes, not from whatever
        parameters were used when they were generated (so it also works
        for layers loaded from disk, not just ones just designed in
        this session). Vessel speed, turn time, max offset, record
        length and sample rate come straight from the persisted Survey
        Report (Parameters) settings (Computations menu) -- no dialogs
        asked here at all. Opens in its own window right away, and is
        also saved as a PDF (the window doesn't depend on the PDF save
        actually happening). """
        title = 'Survey Report'

        speed_kn = self.surveyVesselSpeed
        turn_min = self.surveyTurnTime

        speed_kmh = speed_kn * 1.852
        speed_ms = speed_kmh * 1000.0 / 3600.0

        nodes_layer = next((x for x in lay if x.name() == 'nodes'), None)
        shots_layer = next((x for x in lay if x.name() == 'shots'), None)
        sail_layer = next((x for x in lay if x.name() == 'sail'), None)

        progress = QProgressDialog("Calculating nodes statistics...", "Cancel", 0, 4, self)
        progress.setWindowTitle(title)
        progress.setWindowModality(Qt.WindowModal)
        progress.setMinimumDuration(0)

        progress.setValue(0)
        qApp.processEvents()
        if progress.wasCanceled():
            return
        nodes_stats = self._layerLineStats(nodes_layer, self.nodesAzimuth, self.nodesDx, self.nodesDy)

        progress.setLabelText("Calculating shots statistics...")
        progress.setValue(1)
        qApp.processEvents()
        if progress.wasCanceled():
            return
        shots_stats = self._layerLineStats(shots_layer, self.shotsAzimuth, self.shotsDx, self.shotsDy)

        progress.setLabelText("Calculating sail lines statistics...")
        progress.setValue(2)
        qApp.processEvents()
        if progress.wasCanceled():
            return
        sail_stats = self._layerLineStats(sail_layer, self.sailAzimuth, self.sailDx, self.sailDy)

        progress.setLabelText("Building report...")
        progress.setValue(3)
        qApp.processEvents()
        if progress.wasCanceled():
            return

        nodes_area = self._polygonAreaKm2('pol2')
        shots_area = self._polygonAreaKm2('polshot')

        def fmt(v, nd=2):
            return ("%.*f" % (nd, v)) if v is not None else "N/A"

        def fmt_int(v):
            return ("%d" % v) if v is not None else "N/A"

        def fmt_density(n, area):
            return ("%.2f" % (n / area)) if (area is not None and area > 0) else "N/A"

        def fmt_hours(h):
            # hours, with days in parentheses (1 day = 24 h)
            return ("%.2f h (%.2f days)" % (h, h / 24.0)) if h is not None else "N/A"

        def source_note(stats):
            if stats is None:
                return ""
            az = "azimuth given" if stats.get('azimuth_source') == 'informado' else "azimuth estimated"
            dxs = "X given" if stats.get('dx_source') == 'informado' else "X measured"
            dys = "Y given" if stats.get('dy_source') == 'informado' else "Y measured"
            return " (%s; %s; %s)" % (az, dxs, dys)

        def fmt_direction(stats):
            # "Direcao da linha (azimute, 0 = Norte, sentido horario)",
            # informed (entered via _askLineGeometry / Design generation)
            # or estimated geometrically from the loaded layer.
            if stats is None or stats.get('azimuth_deg') is None:
                return "N/A"
            src = "informado" if stats.get('azimuth_source') == 'informado' else "estimado"
            return "%.1f&deg; (%s)" % (stats['azimuth_deg'], src)

        html = []
        if _logoImage() is not None:
            html.append(
                '<table width="100%%" cellspacing="0" cellpadding="0"><tr>'
                '<td valign="middle"><h1>Survey Report</h1></td>'
                '<td align="right" valign="middle"><img src="%s" height="70"/></td>'
                '</tr></table>' % REPORT_LOGO_URL)
        else:
            html.append("<h1>Survey Report</h1>")
        html.append("<p>Project: %s -- OBN Design v%s<br/>Generated on: %s</p>"
                     % (APP_PROJECT, APP_VERSION,
                        QDateTime.currentDateTime().toString("yyyy-MM-dd HH:mm")))

        # Blending time -- pop interval divided by vessel speed, same
        # formula as the Shooting Diagram's "Blending". Computed from the
        # persisted Shots Grid (Design) parameters (shot spacing / number
        # of sources), like the other Survey Design items -- so it's
        # always available here even if no 'shots' layer is loaded (the
        # Shots section below shows the layer-measured equivalent,
        # "Contamination time", once a shots layer is loaded).
        pop = (self.shotsDesignDx / self.shotsDesignNSources
               if self.shotsDesignNSources else self.shotsDesignDx)
        blend_s = pop / speed_ms if speed_ms else None

        html.append("<h2>Survey Design</h2>"
            "<p><b>Design Parameters</b></p><ul>"
            "<li>Maximum offset: %.1f m</li>"
            "<li>Record length: %.1f s</li>"
            "<li>Sample rate: %.2f ms</li>"
            "<li>Number of sources: %d</li>"
            "<li>Blending time (pop / source vessel speed): %s s</li>"
            "</ul>"
            "<p><b>Survey Operation Parameters</b></p><ul>"
            "<li>Source vessel speed: %.2f kn</li>"
            "<li>Line-change time (source vessel): %.1f min</li>"
            "<li>Shooting standby: %.1f %% of total time</li>"
            "</ul>" % (self.surveyMaxOffset, self.surveyRecordLength, self.surveySampleRate,
                       self.shotsDesignNSources, fmt(blend_s),
                       speed_kn, turn_min, self.surveyStandbyPct))

        html.append("<h2>Nodes</h2>")
        if nodes_stats is None:
            html.append("<p><i>'nodes' layer not loaded -- section not calculated.</i></p>")
        else:
            html.append("<ul>"
                "<li>Nodes polygon area: %s km&sup2;</li>"
                "<li>Number of nodes: %d</li>"
                "<li>Node density: %s nodes/km&sup2;</li>"
                "<li>Receiver line direction (azimuth): %s</li>"
                "<li>Node spacing -- X axis (along line): %s m</li>"
                "<li>Node spacing -- Y axis (between lines): %s m%s</li>"
                "<li>Number of node lines: %d</li>"
                "<li>Nodes per line -- max: %s, min: %s</li>"
                "<li>Total node line length: %s km</li>"
                "<li>Average line length: %s km</li>"
                "</ul>" % (fmt(nodes_area), nodes_stats['n_points'],
                           fmt_density(nodes_stats['n_points'], nodes_area),
                           fmt_direction(nodes_stats),
                           fmt(nodes_stats['avg_dx']), fmt(nodes_stats['avg_dy']), source_note(nodes_stats),
                           nodes_stats['n_lines'],
                           fmt_int(nodes_stats['max_pts_line']), fmt_int(nodes_stats['min_pts_line']),
                           fmt(nodes_stats['total_km']),
                           fmt(nodes_stats['avg_length_km'])))

        html.append("<h2>Sources (Shots)</h2>")
        if shots_stats is None:
            html.append("<p><i>'shots' layer not loaded -- section not calculated.</i></p>")
        else:
            # layer-measured equivalent of Blending time above (pop / vessel
            # speed), using the actual loaded shots layer's spacing
            contam_s = (shots_stats['avg_dx'] / speed_ms
                        if (shots_stats['avg_dx'] is not None and speed_ms) else None)
            # Number of sources (flip-flop/flip-flap-flop) actually used
            # by the loaded shots layer: self.shotsNSources when known
            # (set when the layer was generated by Design > Generate
            # Shots, or entered when loaded manually via the Layers
            # menu), falling back to the Design (Computations) default
            # otherwise, since that's the best available estimate.
            if self.shotsNSources:
                n_sources_used = self.shotsNSources
                n_sources_note = "informado/gerado"
            else:
                n_sources_used = self.shotsDesignNSources
                n_sources_note = "padrao de Design (Computations)"
            html.append("<ul>"
                "<li>Shots polygon area: %s km&sup2;</li>"
                "<li>Number of shots: %d</li>"
                "<li>Shot density: %s shots/km&sup2;</li>"
                "<li>Shot line direction (azimuth): %s</li>"
                "<li>Number of sources (flip-flop/flip-flap-flop): %s (%s)</li>"
                "<li>Shot spacing -- X axis (shot interval, pop): %s m</li>"
                "<li>Shot spacing -- Y axis (between shot lines): %s m%s</li>"
                "<li>Number of shot lines: %d</li>"
                "<li>Shots per line -- max: %s, min: %s</li>"
                "<li>Total shot line length: %s km</li>"
                "<li>Average line length: %s km</li>"
                "<li>Contamination time (pop / vessel speed): %s s</li>"
                "</ul>" % (fmt(shots_area), shots_stats['n_points'],
                           fmt_density(shots_stats['n_points'], shots_area),
                           fmt_direction(shots_stats),
                           fmt_int(n_sources_used), n_sources_note,
                           fmt(shots_stats['avg_dx']), fmt(shots_stats['avg_dy']), source_note(shots_stats),
                           shots_stats['n_lines'],
                           fmt_int(shots_stats['max_pts_line']), fmt_int(shots_stats['min_pts_line']),
                           fmt(shots_stats['total_km']),
                           fmt(shots_stats['avg_length_km']), fmt(contam_s)))

        html.append("<h2>Fold</h2>")
        node_dx = nodes_stats['avg_dx'] if nodes_stats is not None else None
        node_dy = nodes_stats['avg_dy'] if nodes_stats is not None else None
        if nodes_stats is None or not node_dx or not node_dy:
            html.append("<p><i>'nodes' layer not loaded (or its X/Y spacing is unknown) -- "
                "fold table not calculated.</i></p>")
        else:
            # Nominal fold estimate, listed at 1000 m offset steps up to
            # the configured Survey maximum offset (always ending exactly
            # at that value, even if it isn't a multiple of 1000 m):
            #   Foldx = offset / (2 * node dx)
            #   Foldy = offset / (2 * node dy)
            #   Fold  = PI * Foldx * Foldy
            offset_max = self.surveyMaxOffset
            offset_steps = []
            step = 1000.0
            o = step
            while o < offset_max - 1e-9:
                offset_steps.append(o)
                o += step
            offset_steps.append(offset_max)

            rows = []
            for off in offset_steps:
                foldx = off / (2.0 * node_dx)
                foldy = off / (2.0 * node_dy)
                fold = math.pi * foldx * foldy
                rows.append("<tr><td>0 - %.0f</td><td>%.1f</td><td>%.1f</td>"
                    "<td>%.1f</td></tr>" % (off, foldx, foldy, fold))

            html.append("<p>Fold = PI &times; Foldx &times; Foldy, com Foldx = offset / "
                "(2 &times; node dx) e Foldy = offset / (2 &times; node dy) -- "
                "node dx = %s m, node dy = %s m (Nodes, acima).</p>"
                % (fmt(node_dx), fmt(node_dy)))
            html.append("<table border='1' cellspacing='0' cellpadding='4'>"
                "<tr><th>Offset range (m)</th><th>Foldx</th><th>Foldy</th><th>Fold</th></tr>"
                + "".join(rows) + "</table>")

        html.append("<h2>Sail Lines</h2>")
        if sail_stats is None:
            html.append("<p><i>'sail' layer not loaded -- section not calculated.</i></p>")
        else:
            sail_hours = sail_stats['total_km'] / speed_kmh if speed_kmh else None
            n_turns = max(sail_stats['n_lines'] - 1, 0)
            turn_hours = n_turns * turn_min / 60.0
            total_hours = (sail_hours or 0.0) + turn_hours
            standby_hours = total_hours * self.surveyStandbyPct / 100.0
            html.append("<ul>"
                "<li>Number of sail line points: %d</li>"
                "<li>Spacing -- X axis (pop, between points on the line): %s m</li>"
                "<li>Spacing -- Y axis (between sail lines): %s m%s</li>"
                "<li>Number of sail lines: %d</li>"
                "<li>Total sail line length: %s km</li>"
                "<li>Average sail line length: %s km</li>"
                "<li>Total sail line transit time, at %.1f kn: %s</li>"
                "<li>Number of line changes: %d</li>"
                "<li>Total line-change time, at %.1f min/change: %s</li>"
                "<li>Total estimated time (transit + line changes): %s</li>"
                "<li>Shooting standby, %.1f %%: %s</li>"
                "<li><b>Total estimated time incl. standby: %s</b></li>"
                "</ul>" % (sail_stats['n_points'],
                           fmt(sail_stats['avg_dx']), fmt(sail_stats['avg_dy']), source_note(sail_stats),
                           sail_stats['n_lines'], fmt(sail_stats['total_km']),
                           fmt(sail_stats['avg_length_km']), speed_kn, fmt_hours(sail_hours),
                           n_turns, turn_min, fmt_hours(turn_hours), fmt_hours(total_hours),
                           self.surveyStandbyPct, fmt_hours(standby_hours),
                           fmt_hours(total_hours + standby_hours)))

            # per-line breakdown -- line NUMBER here is just the
            # sequential position (1..n) in the geometric clustering
            # order (see _layerLineStats), not the file's own 'l'
            # attribute, since that isn't trusted for line identity.
            sail_line_km = sail_stats.get('line_lengths_km') or []
            if sail_line_km:
                html.append(_reportLineTable('sail', 'Sail lines -- length per line',
                                             sail_line_km, sail_stats.get('points_per_line')))

        html.append("<h2>OBN Lines</h2>")
        if nodes_stats is None:
            html.append("<p><i>'nodes' layer not loaded -- section not calculated.</i></p>")
        else:
            node_line_km = nodes_stats.get('line_lengths_km') or []
            if not node_line_km:
                html.append("<p><i>No node lines found.</i></p>")
            else:
                html.append(_reportLineTable('nodes', 'OBN (node) lines -- length per line',
                                             node_line_km, nodes_stats.get('points_per_line')))

        html.append("<h2>Shot Lines</h2>")
        if shots_stats is None:
            html.append("<p><i>'shots' layer not loaded -- section not calculated.</i></p>")
        else:
            shot_line_km = shots_stats.get('line_lengths_km') or []
            if not shot_line_km:
                html.append("<p><i>No shot lines found.</i></p>")
            else:
                html.append(_reportLineTable('shots', 'Shot lines -- length per line',
                                             shot_line_km, shots_stats.get('points_per_line')))

        progress.setValue(4)

        if nodes_stats is None and shots_stats is None and sail_stats is None:
            QMessageBox.warning(self, title,
                "No nodes, shots, or sail layer is loaded -- nothing to put in the report.")
            return

        report_html = _reportAddToc("\n".join(html))

        # Show the report in its own window right away -- doesn't depend
        # on whether the PDF save below succeeds.
        self._showReportWindow(title, report_html)

        # Saved straight to output_dir under the persisted filename (no
        # "Save as" dialog asked) -- same one-click convention as the
        # Nodes/Shots/Sail outputs; change the name via Survey Report
        # (Parameters) > Output filename (PDF).
        report_name = self.surveyReportFilename
        if getattr(self, 'currentProjectPath', None):
            # one report per project -- two projects in the same folder
            # never overwrite each other's report
            stem = os.path.splitext(os.path.basename(self.currentProjectPath))[0]
            report_name = "%s_%s" % (stem, report_name)
        path = os.path.join(self.output_dir, report_name)

        # HTML copy next to the PDF, so Computations > Open Last Survey
        # Report can show it again instantly, without recalculating
        html_path = os.path.splitext(path)[0] + '.html'
        try:
            stamp = QDateTime.currentDateTime().toString("yyyy-MM-dd HH:mm")
            with open(html_path, 'w', encoding='utf-8') as f:
                f.write("<!-- OBN Design Survey Report, %s -->\n" % stamp)
                f.write("<p style='color:#666'><i>Calculado em %s</i></p>\n" % stamp)
                f.write(report_html)
            self.lastReportPath = html_path
            self._saveParams()
        except Exception:
            pass

        try:
            doc = _ReportDocument()
            # PDF: every per-line table in full, with its caption
            doc.setHtml(_REPORT_COLLAPSE_RE.sub(
                lambda m: "<p>%s:</p>%s" % (m.group(2), m.group(3)), report_html))
            printer = QPrinter(QPrinter.HighResolution)
            printer.setOutputFormat(QPrinter.PdfFormat)
            printer.setOutputFileName(path)
            doc.print_(printer)
        except Exception as e:
            QMessageBox.warning(self, title, "Error generating PDF: %s" % str(e))
            return

        QMessageBox.information(self, title, "Survey Report saved to:\n%s" % path)

    def computeFoldMap(self):
        """Compute the Fold Map using a single parameter dialog."""

        # Bin X / Bin Y, separately -- same as NODESQC's _computeFold.
        # Default: the last values used (fold_bin_x/fold_bin_y), else
        # Shots dx/2 x Shots dy/2 (NODESQC's 'auto' bin), else 25 x 25 m.
        default_bin_x = self.foldBinX
        default_bin_y = self.foldBinY
        if not default_bin_x or not default_bin_y:
            shots_layer = next((x for x in lay if x.name() == 'shots'), None)
            shots_stats = self._layerLineStats(shots_layer, self.shotsAzimuth, self.shotsDx, self.shotsDy)
            sdx = shots_stats.get('avg_dx') if shots_stats else None
            sdy = shots_stats.get('avg_dy') if shots_stats else None
            default_bin_x = default_bin_x or (min(max(sdx / 2.0, 1.0), 100000.0) if sdx else 25.0)
            default_bin_y = default_bin_y or (min(max(sdy / 2.0, 1.0), 100000.0) if sdy else 25.0)

        dialog = QDialog(self)
        dialog.setWindowTitle("Fold Map")
        dialog.setMinimumWidth(340)
        form = QFormLayout(dialog)
        form.setContentsMargins(10, 10, 10, 10)
        form.setVerticalSpacing(6)

        info = QLabel(
            "<b>Parametros do Fold Map</b><br>"
            "Ajuste os valores abaixo e clique em <b>Calcular Fold</b>."
        )
        info.setWordWrap(True)
        form.addRow(info)

        # Campos numericos simples (sem sliders), para permitir o preenchimento direto.
        binx_box, binx_edit = _numericEdit(default_bin_x, 0.1, 100000.0, 2, 'm', dialog)
        form.addRow('Bin X:', binx_box)
        biny_box, biny_edit = _numericEdit(default_bin_y, 0.1, 100000.0, 2, 'm', dialog)
        form.addRow('Bin Y:', biny_box)

        min_box, min_edit = _numericEdit(0.0, 0.0, 1000000.0, 1, 'm', dialog)
        form.addRow('Offset minimo:', min_box)

        max_box, max_edit = _numericEdit(float(self.surveyMaxOffset or 6000.0), 0.0, 1000000.0, 1, 'm', dialog)
        form.addRow('Offset maximo:', max_box)

        hint = QLabel(
            "Bin X e Bin Y sao independentes (como no NODESQC). Na primeira vez "
            "sao sugeridos a partir do espacamento dos shots (dx/2 x dy/2); "
            "depois ficam os ultimos valores usados.")
        hint.setWordWrap(True)
        form.addRow(hint)

        buttons = QDialogButtonBox(
            QDialogButtonBox.Ok | QDialogButtonBox.Cancel, parent=dialog)
        buttons.button(QDialogButtonBox.Ok).setText('Calcular Fold')
        buttons.button(QDialogButtonBox.Cancel).setText('Cancelar')
        buttons.accepted.connect(dialog.accept)
        buttons.rejected.connect(dialog.reject)
        form.addRow(buttons)

        if dialog.exec_() != QDialog.Accepted:
            return

        try:
            bin_x = _readNumericEdit(binx_edit, 0.1, 100000.0)
            bin_y = _readNumericEdit(biny_edit, 0.1, 100000.0)
            min_offset = _readNumericEdit(min_edit, 0.0, 1000000.0)
            max_offset = _readNumericEdit(max_edit, 0.0, 1000000.0)
        except ValueError as exc:
            QMessageBox.warning(self, 'Fold Map', str(exc))
            return

        if min_offset >= max_offset:
            QMessageBox.warning(self, "Fold Map",
                "Offset minimo deve ser menor que o offset maximo.")
            return

        xmin = ymin = None
        fold_grid = {}   # (col, row) -> fold count
        for mx, my, offset, azimuth in self.getSourceReceiverPairs(
                min_offset, max_offset, "Calculando fold map..."):
            if xmin is None:
                if self.cmp_extent is None:
                    QMessageBox.warning(self, "Fold Map",
                        "Extensao da area (nodes/shots) desconhecida -- nao foi possivel binar os resultados.")
                    return
                xmin, xmax, ymin, ymax = self.cmp_extent
            # round(), not floor -- aligned with NODESQC's _computeFold:
            # each midpoint is snapped to the NEAREST bin/grid node
            # (col, row), not floored into the cell it falls inside. The
            # bin polygon built below is centered on that node to match
            # (xmin + col*bin_x +/- bin_x/2, same in Y with bin_y), not
            # anchored at its lower-left corner as with floor()/int().
            col = int(round((mx - xmin) / bin_x))
            row = int(round((my - ymin) / bin_y))
            key = (col, row)
            fold_grid[key] = fold_grid.get(key, 0) + 1

        if self.pairs_error:
            QMessageBox.warning(self, "Fold Map", self.pairs_error)
            return
        if self.pairs_canceled:
            QMessageBox.information(self, "Fold Map", "Calculo cancelado.")
            return
        if not fold_grid:
            QMessageBox.information(self, "Fold Map",
                "Nenhum par fonte-receptor encontrado na faixa de offset [%s, %s] m."
                % (min_offset, max_offset))
            return

        fold_layer = QgsVectorLayer(
            "Polygon?crs=%s&field=fold:integer" % self._crsParam(), "fold_map", "memory")
        prov = fold_layer.dataProvider()
        feats = []
        half_x = bin_x / 2.0
        half_y = bin_y / 2.0
        for (col, row), count in fold_grid.items():
            # cell centered on the (col, row) grid node itself -- see the
            # round()-based indexing above -- not anchored at its
            # lower-left corner
            cx = xmin + col * bin_x
            cy = ymin + row * bin_y
            x0, x1 = cx - half_x, cx + half_x
            y0, y1 = cy - half_y, cy + half_y
            ring = [QgsPointXY(x0, y0), QgsPointXY(x1, y0),
                    QgsPointXY(x1, y1), QgsPointXY(x0, y1), QgsPointXY(x0, y0)]
            geom = QgsGeometry.fromPolygonXY([ring])
            feat = QgsFeature()
            feat.setGeometry(geom)
            feat.setAttributes([count])
            feats.append(feat)
        prov.addFeatures(feats)
        fold_layer.updateExtents()

        self.foldLastMinOffset = min_offset
        self.foldLastMaxOffset = max_offset
        self.foldBinX = bin_x
        self.foldBinY = bin_y
        self._saveParams()   # remember the bin for the next Fold Map
        self.applyFoldRenderer(fold_layer)

        self.replaceLayerInLay('fold_map', fold_layer)
        self.actShowFoldLayer.setChecked(True)
        self.showVisibleMapLayers()

        # auto-show the color scale legend together with the fold map, so
        # the user doesn't have to remember to turn it on manually every
        # time a new fold map is calculated
        self.actShowFoldLegend.setChecked(True)
        self.toggleFoldLegend(True)

        # Persist the calculated fold layer to output_dir/RASTER (the
        # project's RASTER subfolder -- see _rasterDir) as a GeoPackage,
        # timestamped so successive Fold Map runs don't overwrite each
        # other -- see loadFoldRaster() (Layers > raster files > Load
        # Fold Raster...) to bring one back onto the map later, and
        # manageRasters() (Layers > raster files > Manage Rasters...) to
        # clean up old ones so the folder doesn't fill up over time.
        save_note = ""
        try:
            fold_save_path = os.path.join(self._rasterDir(),
                "fold_map_%s.gpkg" % QDateTime.currentDateTime().toString("yyyyMMdd_HHmmss"))
            write_result = QgsVectorFileWriter.writeAsVectorFormat(
                fold_layer, fold_save_path, "UTF-8", fold_layer.crs(), "GPKG")
            err_code = write_result[0] if isinstance(write_result, tuple) else write_result
            if err_code == QgsVectorFileWriter.NoError:
                save_note = "\n\nCamada salva em: %s" % fold_save_path
                self.lastFoldPath = fold_save_path
                self._saveParams()
                # small sidecar with the offsets/bin used, so reloading
                # this fold later (Load Fold Raster / the fold OUT button)
                # still knows Xmin/Xmax for the theoretical max fold
                try:
                    with open(os.path.splitext(fold_save_path)[0] + '.json', 'w') as f:
                        json.dump({'min_offset': min_offset, 'max_offset': max_offset,
                                   'bin_x': bin_x, 'bin_y': bin_y}, f, indent=2)
                except Exception:
                    pass
            else:
                save_note = "\n\n(nao foi possivel salvar a camada em disco)"
        except Exception:
            save_note = "\n\n(nao foi possivel salvar a camada em disco)"

        fold_values = list(fold_grid.values())
        cache_note = ("" if self.pairs_from_cache else
                     "\n\nCache CMP salvo em: %s" % self.cmp_file)
        QMessageBox.information(self, "Fold Map",
            "Fold calculado (offset %s - %s m, bin %g x %g m): %d bins, "
            "fold minimo = %d, fold maximo = %d%s%s"
            % (min_offset, max_offset, bin_x, bin_y, len(fold_grid),
               min(fold_values), max(fold_values),
               cache_note, save_note))

    def loadFoldRaster(self):
        """ Layers > raster files > Load Fold Raster... -- loads a
        previously calculated Fold Map (.gpkg, saved by computeFoldMap
        into output_dir/RASTER -- see _rasterDir) back onto the map,
        without recalculating it. Same effect as Computations > Fold Map
        itself, minus the calculation: applies the fold color renderer,
        replaces whatever 'fold_map' layer is currently loaded, checks
        View > fold map layer, and auto-shows the color scale legend. """
        path, _ = QFileDialog.getOpenFileName(self, 'Load Fold Raster', self._rasterDir(),
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if not path:
            return

        if self._loadFoldFile(path, "Load Fold Raster"):
            QMessageBox.information(self, "Load Fold Raster", "Fold Map carregado de:\n%s" % path)

    def _loadFoldFile(self, path, title):
        """ Load a saved fold_map_*.gpkg onto the map (renderer, View
        checkbox, legend) -- shared by Load Fold Raster and the fold OUT
        toolbar button. Reads the .json sidecar (if any) for the offsets
        used, so the theoretical max fold matches that computation.
        Returns True on success. """
        layer = QgsVectorLayer(path, 'fold_map', 'ogr')
        if not layer.isValid():
            QMessageBox.warning(self, title,
                "Nao foi possivel abrir o arquivo como uma camada de Fold Map:\n%s" % path)
            return False
        if layer.fields().indexFromName('fold') < 0:
            QMessageBox.warning(self, title,
                "O arquivo foi aberto, mas nao tem o campo 'fold' esperado -- "
                "nao parece ser um Fold Map calculado por este programa:\n%s" % path)
            return False

        self.foldLastMinOffset = None
        self.foldLastMaxOffset = None
        sidecar = os.path.splitext(path)[0] + '.json'
        if os.path.exists(sidecar):
            try:
                with open(sidecar) as f:
                    meta = json.load(f)
                self.foldLastMinOffset = float(meta.get('min_offset', 0.0))
                self.foldLastMaxOffset = float(meta['max_offset'])
            except Exception:
                pass

        self.applyFoldRenderer(layer)
        self.replaceLayerInLay('fold_map', layer)
        self.actShowFoldLayer.setChecked(True)
        self.showVisibleMapLayers()

        self.actShowFoldLegend.setChecked(True)
        self.toggleFoldLegend(True)
        self.lastFoldPath = path
        self._saveParams()
        return True

    def quickLoadLastFold(self):
        """ Toolbar fold OUT button: load the most recent
        fold_map_*.gpkg in output_dir/RASTER (newest by the timestamp in
        its name, which sorts chronologically), no dialog. """
        title = "Load last Fold Map"
        # A project remembers its OWN last fold (saved in the project
        # .json when it was calculated/loaded) -- never another
        # project's newer file that happens to share the RASTER folder.
        if self.lastFoldPath:
            if os.path.exists(self.lastFoldPath):
                QApplication.setOverrideCursor(Qt.WaitCursor)
                try:
                    ok = self._loadFoldFile(self.lastFoldPath, title)
                finally:
                    QApplication.restoreOverrideCursor()
                if ok:
                    self.statusbar.showMessage("Fold Map do projeto carregado de %s"
                                               % self.lastFoldPath, 6000)
                return
            QMessageBox.warning(self, title,
                "O ultimo Fold Map deste projeto nao existe mais:\n%s\n\n"
                "Calcule o Fold Map de novo (Computations > Fold Map)." % self.lastFoldPath)
            return
        if self.currentProjectPath:
            QMessageBox.warning(self, title,
                "Nenhum Fold Map foi calculado ainda neste projeto.\n\n"
                "Calcule em Computations > Fold Map.")
            return
        # no project open: fall back to the newest file in RASTER
        raster_dir = self._rasterDir()
        try:
            files = sorted(f for f in os.listdir(raster_dir)
                           if f.startswith("fold_map_") and f.lower().endswith(".gpkg"))
        except OSError:
            files = []
        if not files:
            QMessageBox.warning(self, title,
                "Nenhum Fold Map salvo em:\n%s\n\nCalcule o Fold Map antes." % raster_dir)
            return
        path = os.path.join(raster_dir, files[-1])
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            ok = self._loadFoldFile(path, title)
        finally:
            QApplication.restoreOverrideCursor()
        if ok:
            self.statusbar.showMessage("Fold Map carregado de %s" % path, 6000)

    def manageGpkgOut(self):
        """ Layers > Design output (GPKG_out) > Manage GPKG_out... --
        lists every file under output_dir/GPKG_out (subfolders per
        project included: GeoPackages, cmp_cache.cmp...) with size and
        date, and deletes the selected ones after a confirmation. A file
        that is loaded on the map has its layer unloaded first (same as
        Layer Order > Delete); a deleted CMP cache in use is dropped
        (self.cmp_file = None). GeoPackage -wal/-shm/-journal leftovers
        go too, and subfolders left empty are removed. """
        title = "Manage GPKG_out"
        root = self._gpkgDir()
        files = []
        for d, _subs, names in os.walk(root):
            for n in names:
                if n.endswith(('-wal', '-shm', '-journal')):
                    continue
                files.append(os.path.join(d, n))
        files.sort(key=lambda f: os.path.relpath(f, root).lower())
        if not files:
            QMessageBox.information(self, title, "Nenhum arquivo em:\n%s" % root)
            return

        dlg = QDialog(self)
        dlg.setWindowTitle(title)
        dlg.resize(640, 420)
        vbox = QVBoxLayout(dlg)
        vbox.addWidget(QLabel(
            "Arquivos gerados em (output_dir/GPKG_out):\n%s\n\n"
            "Selecione um ou mais e clique em Delete para apaga-los do disco. "
            "Camadas carregadas no mapa a partir deles sao descarregadas antes." % root))
        listWidget = QListWidget(dlg)
        listWidget.setSelectionMode(QAbstractItemView.ExtendedSelection)

        def _fill():
            listWidget.clear()
            total = 0
            for f in files:
                try:
                    size = os.path.getsize(f)
                    total += size
                    mtime = QDateTime.fromSecsSinceEpoch(int(os.path.getmtime(f))).toString(
                        "yyyy-MM-dd HH:mm")
                    label = "%s  (%.1f MB, %s)" % (os.path.relpath(f, root), size / 1048576.0, mtime)
                except OSError:
                    label = os.path.relpath(f, root)
                it = QListWidgetItem(label)
                it.setData(Qt.UserRole, f)
                listWidget.addItem(it)
            totalLabel.setText("%d arquivo(s), %.1f MB no total" % (len(files), total / 1048576.0))

        totalLabel = QLabel()
        vbox.addWidget(listWidget)
        vbox.addWidget(totalLabel)
        _fill()

        def _loadedKeysFor(path):
            real = os.path.realpath(path)
            keys = []
            for key, src in list((getattr(self, 'layerSourceFile', {}) or {}).items()):
                if src and os.path.realpath(src) == real:
                    keys.append(key)
            for x in list(lay):
                try:
                    s = str(x.source()).split('|')[0].split('?')[0]
                    if s.startswith('file://'):
                        s = s[len('file://'):]
                    if os.path.isfile(s) and os.path.realpath(s) == real and x.name() not in keys:
                        keys.append(x.name())
                except Exception:
                    pass
            return keys

        def _delete():
            items = listWidget.selectedItems()
            if not items:
                return
            paths = [it.data(Qt.UserRole) for it in items]
            names = [os.path.relpath(p, root) for p in paths]
            loaded = sorted(set(k for p in paths for k in _loadedKeysFor(p)))
            msg = "Apagar %d arquivo(s) do disco?\n\n%s" % (len(paths), "\n".join(names))
            if loaded:
                msg += ("\n\nCamadas no mapa que serao descarregadas: %s"
                        % ", ".join(LAYER_ORDER_LABELS.get(k, k) for k in loaded))
            if QMessageBox.question(dlg, title, msg, QMessageBox.Yes | QMessageBox.No,
                                    QMessageBox.No) != QMessageBox.Yes:
                return
            for k in loaded:
                self._unloadLayer(k)
            if loaded:
                self.showVisibleMapLayers()
            errors = []
            forgot = False
            for p in paths:
                try:
                    if getattr(self, 'cmp_file', None) and \
                            os.path.realpath(self.cmp_file) == os.path.realpath(p):
                        self.cmp_file = None
                    os.remove(p)
                    for suf in ('-wal', '-shm', '-journal'):
                        if os.path.exists(p + suf):
                            os.remove(p + suf)
                    files.remove(p)
                    for k, meta in list(self.designLayerPaths.items()):
                        if (meta or {}).get('path') and \
                                os.path.realpath(meta['path']) == os.path.realpath(p):
                            del self.designLayerPaths[k]
                            forgot = True
                except OSError as e:
                    errors.append("%s: %s" % (os.path.relpath(p, root), e))
            # subfolders left empty
            for d, _subs, _names in sorted(os.walk(root), key=lambda w: -len(w[0])):
                if d != root:
                    try:
                        os.rmdir(d)
                    except OSError:
                        pass
            if forgot:
                self._saveParams()
            _fill()
            if errors:
                QMessageBox.warning(dlg, title,
                    "Alguns arquivos nao puderam ser apagados:\n" + "\n".join(errors))

        btnRow = QHBoxLayout()
        deleteBtn = QPushButton("Delete")
        deleteBtn.clicked.connect(_delete)
        btnRow.addWidget(deleteBtn)
        btnRow.addStretch()
        closeBtn = QPushButton("Close")
        closeBtn.clicked.connect(dlg.close)
        btnRow.addWidget(closeBtn)
        vbox.addLayout(btnRow)
        dlg.exec_()

    def manageRasters(self):
        """ Layers > raster files > Manage Rasters... -- lists the
        fold_map_*.gpkg files saved to output_dir/RASTER by computeFoldMap
        (see _rasterDir / the "Camada salva em" note there) and lets the
        user delete the old ones, so the project folder doesn't keep
        filling up every time a new Fold Map is calculated. Only touches
        files on disk -- doesn't unload the fold map currently on the map
        (use View > Layer Order... > Delete for that; use Load Fold
        Raster... right above this in the menu to bring a saved one back
        onto the map). """
        raster_dir = self._rasterDir()
        pattern_prefix, pattern_suffix = "fold_map_", ".gpkg"
        try:
            candidates = sorted(
                f for f in os.listdir(raster_dir)
                if f.startswith(pattern_prefix) and f.lower().endswith(pattern_suffix)
            )
        except OSError as e:
            QMessageBox.warning(self, "Manage Rasters",
                "Nao foi possivel ler a pasta RASTER do projeto:\n%s" % e)
            return

        if not candidates:
            QMessageBox.information(self, "Manage Rasters",
                "Nenhum arquivo de Fold Map salvo em:\n%s" % raster_dir)
            return

        dlg = QDialog(self)
        dlg.setWindowTitle("Manage Rasters")
        vbox = QVBoxLayout(dlg)
        vbox.addWidget(QLabel(
            "Fold Map salvos em (output_dir/RASTER):\n%s\n\n"
            "Selecione um ou mais arquivos e clique em Delete para apaga-los do disco."
            % raster_dir))

        listWidget = QListWidget(dlg)
        listWidget.setSelectionMode(QAbstractItemView.ExtendedSelection)
        for fname in candidates:
            full_path = os.path.join(raster_dir, fname)
            try:
                size_kb = os.path.getsize(full_path) / 1024.0
                mtime = QDateTime.fromSecsSinceEpoch(int(os.path.getmtime(full_path))).toString(
                    "yyyy-MM-dd HH:mm:ss")
                label = "%s  (%.1f KB, %s)" % (fname, size_kb, mtime)
            except OSError:
                label = fname
            item = QListWidgetItem(label)
            item.setData(Qt.UserRole, full_path)
            listWidget.addItem(item)
        vbox.addWidget(listWidget)

        btnRow = QHBoxLayout()
        deleteBtn = QPushButton("Delete")
        btnRow.addWidget(deleteBtn)
        btnRow.addStretch()
        vbox.addLayout(btnRow)

        def _deleteSelected():
            items = listWidget.selectedItems()
            if not items:
                return
            names = [os.path.basename(it.data(Qt.UserRole)) for it in items]
            reply = QMessageBox.question(dlg, "Manage Rasters",
                "Apagar %d arquivo(s) do disco?\n\n%s" % (len(items), "\n".join(names)),
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
            if reply != QMessageBox.Yes:
                return
            errors = []
            for it in items:
                full_path = it.data(Qt.UserRole)
                try:
                    os.remove(full_path)
                    # GeoPackage often has a companion -wal/-shm/-gpkg-journal
                    # file left over from an open connection -- clean those
                    # up too if present, best-effort.
                    for suffix in ('-wal', '-shm', '-journal'):
                        extra = full_path + suffix
                        if os.path.exists(extra):
                            os.remove(extra)
                    sidecar = os.path.splitext(full_path)[0] + '.json'
                    if os.path.exists(sidecar):
                        os.remove(sidecar)
                except OSError as e:
                    errors.append("%s: %s" % (os.path.basename(full_path), e))
                else:
                    row = listWidget.row(it)
                    listWidget.takeItem(row)
            if errors:
                QMessageBox.warning(dlg, "Manage Rasters",
                    "Alguns arquivos nao puderam ser apagados:\n" + "\n".join(errors))
        deleteBtn.clicked.connect(_deleteSelected)

        closeBtn = QDialogButtonBox(QDialogButtonBox.Close, dlg)
        closeBtn.rejected.connect(dlg.close)
        closeBtn.button(QDialogButtonBox.Close).clicked.connect(dlg.close)
        vbox.addWidget(closeBtn)

        dlg.exec_()

    def _snapsDir(self):
        """ <output_dir>/SNAPS -- the project folder's subfolder
        snapshots (camera.png/rolo.png) are saved to/read from, same
        convention as RASTER for the calculated Fold Map (see
        _rasterDir): "the project folder" means output_dir throughout
        this app. Recomputed fresh from output_dir on every call (so
        changing File > Output Directory immediately relocates future
        snapshots too), created on demand, and any failure to create it
        is raised (OSError) rather than swallowed -- see takeSnapshot/
        manageSnapshots, which catch it and report it instead of
        failing silently. self.snapsDir just tracks the last resolved
        value so it's written out to the project JSON by
        _buildParamsDict -- it is deliberately never read back in as an
        override (see _applyParams), or output_dir changes would stop
        having any effect once a stale path was recorded once. """
        snaps_dir = os.path.join(self.output_dir, "SNAPS")
        os.makedirs(snaps_dir, exist_ok=True)
        self.snapsDir = snaps_dir
        return snaps_dir

    def _rasterDir(self):
        """ <output_dir>/RASTER -- the project subfolder the calculated
        Fold Map is saved to/read from (see computeFoldMap/loadFoldRaster/
        manageRasters), created on demand if it doesn't exist yet. """
        raster_dir = os.path.join(self.output_dir, "RASTER")
        try:
            os.makedirs(raster_dir, exist_ok=True)
        except OSError:
            pass
        return raster_dir

    def _gpkgDir(self):
        """ <output_dir>/GPKG_out -- the project subfolder every Design-
        generated vector layer (Nodes Grid, Shots Grid, and the Sail
        Lines derived from it) is ALSO saved to, as a GeoPackage,
        alongside the plain "x y s l" .txt file each already gets
        (nodesOutputFilename/shotsOutputFilename/sail.txt). Kept apart
        from GPKG_in (see _gpkgInDir), where the INPUT layers live
        (bathymetry, nodes/shots received from outside, polygons...), so
        what the app generated never gets mixed up with what was given
        to it. Same output_dir convention as RASTER (Fold Map) and SNAPS
        (snapshots), see _rasterDir/_snapsDir. Created on demand. Older
        projects used a single GPKG/ subfolder -- see _designGpkgPath
        for the read-only fallback to it. """
        gpkg_dir = os.path.join(self.output_dir, GPKG_OUT_SUBDIR)
        try:
            os.makedirs(gpkg_dir, exist_ok=True)
        except OSError:
            pass
        return gpkg_dir

    def _gpkgInDir(self):
        """ <input_dir>/GPKG_in -- where the INPUT GeoPackages/rasters
        are expected (bathymetry, nodes, shots, sail, polygons, bloco,
        ring fence, obstructions): every Load layers > GeoPackage dialog
        (and the bathymetry raster one) opens here. Only a default
        starting folder -- any file elsewhere can still be picked.
        Created on demand; falls back to input_dir if it can't be. """
        gpkg_in = os.path.join(self.input_dir, GPKG_IN_SUBDIR)
        try:
            os.makedirs(gpkg_in, exist_ok=True)
        except OSError:
            return self.input_dir
        return gpkg_in

    def _projectGpkgOutDir(self):
        """ Where Design layers are written: GPKG_out/<project name>/
        when a project is open (so two projects sharing the same working
        folder never overwrite each other's nodes/shots/sail), plain
        GPKG_out/ otherwise. Created on demand. """
        base = self._gpkgDir()
        if getattr(self, 'currentProjectPath', None):
            stem = os.path.splitext(os.path.basename(self.currentProjectPath))[0]
            d = os.path.join(base, stem)
            try:
                os.makedirs(d, exist_ok=True)
                return d
            except OSError:
                pass
        return base

    def _designGpkgPath(self, layer_name):
        """ Path of THIS project's saved Design GeoPackage for
        `layer_name` ('nodes'/'shots'/'sail'): the one recorded in the
        project when it was generated/loaded. With a project open and
        nothing recorded, returns None -- never another project's file.
        With no project open: GPKG_out/<name>.gpkg (or the legacy
        GPKG/<name>.gpkg from before the GPKG_in/GPKG_out split). """
        meta = self.designLayerPaths.get(layer_name)
        if meta and meta.get('path'):
            # only a file inside the CURRENT output_dir's GPKG_out (or the
            # legacy GPKG/) counts -- a path recorded when the project
            # pointed elsewhere would load a file that isn't in GPKG_out
            if self._insideGpkgOut(meta['path']):
                return meta['path']
            return None
        if getattr(self, 'currentProjectPath', None):
            return None
        path = os.path.join(self._gpkgDir(), "%s.gpkg" % layer_name)
        if not os.path.exists(path):
            legacy = os.path.join(self.output_dir, GPKG_LEGACY_SUBDIR, "%s.gpkg" % layer_name)
            if os.path.exists(legacy):
                return legacy
        return path

    def _insideGpkgOut(self, path):
        """ True if path is under output_dir/GPKG_out or the legacy
        output_dir/GPKG folder. """
        try:
            real = os.path.realpath(path)
            for d in (os.path.join(self.output_dir, GPKG_OUT_SUBDIR),
                      os.path.join(self.output_dir, GPKG_LEGACY_SUBDIR)):
                d = os.path.realpath(d)
                if real == d or real.startswith(d + os.sep):
                    return True
        except Exception:
            pass
        return False

    def _recordedDesignPathOutside(self, layer_name):
        """ The path this project recorded for layer_name when it lies
        OUTSIDE the current GPKG_out (see _designGpkgPath), else None --
        so the message can say why it wasn't loaded. """
        meta = self.designLayerPaths.get(layer_name) or {}
        p = meta.get('path')
        return p if p and not self._insideGpkgOut(p) else None

    def _recordDesignLayer(self, layer_name, path, meta=None):
        """ Remember, in the project, which file is this project's
        `layer_name` design layer and the geometry it was made with
        (azimuth, dx, dy, n. sources), so reloading it later restores
        exactly that -- not whatever the Design parameters say now. """
        if meta is not None:
            meta = dict(meta)
        elif layer_name == 'nodes':
            meta = {'azimuth': self.nodesAzimuth, 'dx': self.nodesDx, 'dy': self.nodesDy}
        elif layer_name == 'shots':
            meta = {'azimuth': self.shotsAzimuth, 'dx': self.shotsDx, 'dy': self.shotsDy,
                    'n_sources': self.shotsNSources}
        elif layer_name == 'sail':
            meta = {'azimuth': self.sailAzimuth, 'dx': self.sailDx, 'dy': self.sailDy,
                    'n_sources': self.shotsNSources}
        else:
            return
        meta['path'] = path
        self.designLayerPaths[layer_name] = meta
        self._saveParams()

    def _writeDesignGpkgNoMap(self, layer_name, rows, txt_path):
        """ Save a just-calculated Design layer as this project's
        GPKG_out/<project>/<layer_name>.gpkg WITHOUT loading it on the
        map: straight from the rows with GDAL (fast); if GDAL's Python
        bindings aren't there, through a temporary (never added to the
        map) layer read from the .txt just written. Returns the path or
        None. """
        path = os.path.join(self._projectGpkgOutDir(), "%s.gpkg" % layer_name)
        if _writeGridRowsGpkg(path, rows, self.projectCRS, layer_name):
            return path
        try:
            uri = ("file://" + txt_path + "?delimiter=%s&crs=%s&spatialIndex=no&LField=%s&SField=%s&xField=%s&yField=%s"
                   % ("  ", self._crsParam(), "L", "S", "X", "Y"))
            tmp = QgsVectorLayer(uri, layer_name, "delimitedtext")
            if not tmp.isValid():
                return None
            res = QgsVectorFileWriter.writeAsVectorFormat(tmp, path, "UTF-8", tmp.crs(), "GPKG")
            err = res[0] if isinstance(res, tuple) else res
            return path if err == QgsVectorFileWriter.NoError else None
        except Exception:
            return None

    def _dropStaleDesignLayers(self, keys):
        """ A new Design run makes whatever nodes/shots/sail were on
        the map out of date: remove them (and the CMP cache built from
        them) instead of leaving old geometry on screen. """
        removed = False
        for key in keys:
            if any(x.name() == key for x in lay):
                self._unloadLayer(key)
                removed = True
        if removed:
            self.cmp_file = None
            self.cmp_max_offset = None
            self.cmp_extent = None
            self.showVisibleMapLayers()
        return removed

    def _applyRecordedGeometry(self, layer_name):
        """ After loading this project's design layer, override the
        session geometry (set from the Design parameters by the loaders)
        with the values recorded when the file was generated, if any. """
        meta = self.designLayerPaths.get(layer_name) or {}
        def _g(k):
            v = meta.get(k)
            return v if isinstance(v, (int, float)) else None
        if layer_name == 'nodes':
            if _g('azimuth') is not None: self.nodesAzimuth = _g('azimuth')
            if _g('dx'): self.nodesDx = _g('dx')
            if _g('dy'): self.nodesDy = _g('dy')
        elif layer_name == 'shots':
            if _g('azimuth') is not None: self.shotsAzimuth = _g('azimuth')
            if _g('dx'): self.shotsDx = _g('dx')
            if _g('dy'): self.shotsDy = _g('dy')
            if _g('n_sources'): self.shotsNSources = int(_g('n_sources'))
        elif layer_name == 'sail':
            if _g('azimuth') is not None: self.sailAzimuth = _g('azimuth')
            if _g('dx'): self.sailDx = _g('dx')
            if _g('dy'): self.sailDy = _g('dy')

    def _noDesignLayerMsg(self, friendly):
        return ("Este projeto ainda nao tem %s gerado/registrado.\n\n"
                "Gere pelo Design (Generate Nodes/Shots), ou carregue o arquivo certo uma "
                "vez por Load layers > Design output > %s... -- a partir dai o projeto "
                "lembra dele." % (friendly, friendly))

    def _originTagForPath(self, source):
        """ 'GPKG_in' / 'GPKG_out' if `source` (a layer source string or
        file path, possibly with a '|layername=...' suffix) lives inside
        that project subfolder, '' otherwise. The legacy GPKG/ folder
        only ever held Design output, so it counts as GPKG_out. """
        if not source:
            return ''
        path = os.path.realpath(str(source).split('|')[0])
        for tag, base, sub in (
                (GPKG_OUT_SUBDIR, self.output_dir, GPKG_OUT_SUBDIR),
                (GPKG_OUT_SUBDIR, self.output_dir, GPKG_LEGACY_SUBDIR),
                (GPKG_IN_SUBDIR, self.input_dir, GPKG_IN_SUBDIR)):
            folder = os.path.realpath(os.path.join(base, sub))
            if path == folder or path.startswith(folder + os.sep):
                return tag
        return ''

    def _exportDesignLayerToGpkg(self, layer, layer_name):
        """ Save `layer` (a just-generated/reloaded Design layer --
        nodes/shots/sail) as <output_dir>/GPKG_out/<layer_name>.gpkg,
        OVERWRITING any previous GeoPackage of the same name: this
        always mirrors the CURRENT design, not a history of every run
        (unlike the timestamped Fold Map rasters in RASTER -- there's
        no equivalent need here, since regenerating nodes/shots/sail
        already replaces the layer/.txt file the same way).

        Called right after designNodesGrid/_onShotsSailGenFinished
        successfully write+load the .txt version -- this GPKG export
        is a convenience copy on top of that, never a replacement for
        it, and its own failure is reported (returns None) but never
        raised -- the generation itself already succeeded. """
        if layer is None or not layer.isValid():
            return None
        try:
            gpkg_path = os.path.join(self._projectGpkgOutDir(), "%s.gpkg" % layer_name)
            write_result = QgsVectorFileWriter.writeAsVectorFormat(
                layer, gpkg_path, "UTF-8", layer.crs(), "GPKG")
            err_code = write_result[0] if isinstance(write_result, tuple) else write_result
            if err_code == QgsVectorFileWriter.NoError:
                self.layerOrigin[layer_name] = GPKG_OUT_SUBDIR
                self._recordDesignLayer(layer_name, gpkg_path)
                return gpkg_path
        except Exception:
            pass
        return None

    def loadAllDesignLayersFromGpkg(self):
        """ Design > Load Design Layer (GPKG_out) > All (Nodes + Shots +
        Sail) -- loads all three Design-generated layers at once from
        their auto-saved GPKG copies in output_dir/GPKG_out (nodes.gpkg,
        shots.gpkg, sail.gpkg), with NO file dialog and NO azimuth/dx/
        dy/n_sources questions: since these are already-generated
        Design layers, their real geometry is exactly known from the
        survey's own stored Design parameters (Nodes Grid / Shots Grid
        (Design)) -- so it's taken from there directly instead of
        asking, same idea as _resolveNodesGeometry/_resolveShotsGeometry
        but unconditional (not only when a project is open). Sail
        Lines' azimuth/dx/dy are derived from the Shots Grid (Design)
        parameters the same way Design > Generate Shots derives them
        when it computes Sail Lines itself (see _computeSailLinesFromShots):
        azimuth = shots azimuth, dx = pop (shots point spacing), dy =
        n_sources * shots line spacing. Any layer whose GPKG file isn't
        there yet is just skipped (reported at the end), the other(s)
        still load normally. """
        title = "Load Design Layers (GPKG_out)"
        gpkg_dir = self._gpkgDir()
        specs = [
            ('nodes', 'Nodes', self.actShowNodesLayer),
            ('shots', 'Shots', self.actShowShotsLayer),
            ('sail', 'Sail Lines', self.actShowSailLayer),
        ]
        loaded = []
        missing = []
        for layer_name, friendly_name, view_checkbox in specs:
            path = self._designGpkgPath(layer_name)
            layer = QgsVectorLayer(path, layer_name, 'ogr') if (path and os.path.exists(path)) else None
            if layer is None or not layer.isValid():
                missing.append(friendly_name)
                continue
            self.replaceLayerInLay(layer_name, layer)
            if view_checkbox is not None:
                view_checkbox.setChecked(True)
            loaded.append(friendly_name)

        self.showVisibleMapLayers()

        if 'Nodes' in loaded:
            self.nodesAzimuth = self.nodesDesignAzimuth
            self.nodesDx = self.nodesDesignDx
            self.nodesDy = self.nodesDesignDy
        if 'Shots' in loaded:
            self.shotsAzimuth = self.shotsDesignAzimuth
            self.shotsDx = self.shotsDesignDx
            self.shotsDy = self.shotsDesignDy
            self.shotsNSources = self.shotsDesignNSources
        if 'Sail Lines' in loaded:
            self.sailAzimuth = self.shotsDesignAzimuth
            self.sailDx = self.shotsDesignDx / max(1, self.shotsDesignNSources)   # pop
            self.sailDy = self.shotsDesignNSources * self.shotsDesignDy
        for key, friendly in (('nodes', 'Nodes'), ('shots', 'Shots'), ('sail', 'Sail Lines')):
            if friendly in loaded:
                self._applyRecordedGeometry(key)

        msg = []
        if loaded:
            msg.append("Carregado(s) de %s:\n%s" % (gpkg_dir, ", ".join(loaded)))
        if missing:
            msg.append("Nao encontrado(s) (gere via Design antes):\n%s" % ", ".join(missing))
        if msg:
            (QMessageBox.information if loaded else QMessageBox.warning)(
                self, title, "\n\n".join(msg))
        else:
            QMessageBox.warning(self, title, "Nenhum arquivo GPKG encontrado em:\n%s" % gpkg_dir)

    def quickLoadDesignLayer(self, layer_name):
        """ Toolbar quick-load: load GPKG_out/<layer_name>.gpkg (nodes/
        shots/sail) straight onto the map -- no file dialog, no
        azimuth/spacing questions (geometry comes from the Design
        parameters, exactly like Load layers > Design output > All), and
        no popup on success, just a status-bar message. """
        friendly = {'nodes': 'Nodes', 'shots': 'Shots', 'sail': 'Sail Lines'}.get(layer_name, layer_name)
        path = self._designGpkgPath(layer_name)
        if not path:
            fora = self._recordedDesignPathOutside(layer_name)
            if fora:
                QMessageBox.warning(self, "Load %s (GPKG_out)" % friendly,
                    "O projeto aponta para um arquivo fora do GPKG_out atual:\n%s\n\n"
                    "GPKG_out atual: %s\n\nNada foi carregado. Gere a camada pelo Design "
                    "de novo, ou carregue esse arquivo por Layers > GeoPackage."
                    % (fora, self._gpkgDir()))
            else:
                QMessageBox.warning(self, "Load %s (GPKG_out)" % friendly, self._noDesignLayerMsg(friendly))
            return
        if not os.path.exists(path):
            QMessageBox.warning(self, "Load %s (GPKG_out)" % friendly,
                "Arquivo deste projeto nao encontrado:\n%s\n\nGere a camada pelo Design de novo." % path)
            return
        layer = QgsVectorLayer(path, layer_name, 'ogr')
        if not layer.isValid():
            QMessageBox.warning(self, "Load %s (GPKG_out)" % friendly,
                "Nao foi possivel abrir o arquivo:\n%s" % path)
            return
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            self.replaceLayerInLay(layer_name, layer)
            view_checkbox = {
                'nodes': self.actShowNodesLayer,
                'shots': self.actShowShotsLayer,
                'sail': self.actShowSailLayer,
            }.get(layer_name)
            if view_checkbox is not None:
                view_checkbox.setChecked(True)
            if layer_name == 'nodes':
                self.nodesAzimuth = self.nodesDesignAzimuth
                self.nodesDx = self.nodesDesignDx
                self.nodesDy = self.nodesDesignDy
            elif layer_name == 'shots':
                self.shotsAzimuth = self.shotsDesignAzimuth
                self.shotsDx = self.shotsDesignDx
                self.shotsDy = self.shotsDesignDy
                self.shotsNSources = self.shotsDesignNSources
            elif layer_name == 'sail':
                self.sailAzimuth = self.shotsDesignAzimuth
                self.sailDx = self.shotsDesignDx / max(1, self.shotsDesignNSources)   # pop
                self.sailDy = self.shotsDesignNSources * self.shotsDesignDy
            self._applyRecordedGeometry(layer_name)
            self.showVisibleMapLayers()
            self._saveParams()
        finally:
            QApplication.restoreOverrideCursor()
        self.statusbar.showMessage("%s carregado de %s (%d pontos)"
            % (friendly, path, layer.featureCount()), 6000)

    def loadDesignLayerFromGpkg(self, layer_name, friendly_name):
        """ Design > Load Design Layer (GPKG_out) > Nodes/Shots/Sail Lines...
        -- reload a Design-generated layer from its auto-saved
        GeoPackage copy in output_dir/GPKG_out (see
        _exportDesignLayerToGpkg/_gpkgDir), e.g. after reopening the
        project without the .txt/in-memory layer still around. The
        file dialog defaults straight into that GPKG folder (unlike
        Layers > GeoPackage's own Nodes/Shots/Sail Lines loaders, which
        open in input_dir and accept any .gpkg from anywhere) --
        otherwise this does the same replaceLayerInLay + View-checkbox
        + geometry-resolution steps as those, so Survey Report/CMP/etc.
        pick up dx/dy/azimuth the same as any other load path. """
        default_path = self._designGpkgPath(layer_name)
        start_path = default_path if (default_path and os.path.exists(default_path)) else self._projectGpkgOutDir()
        path, _ = QFileDialog.getOpenFileName(self, 'Load %s (GPKG_out)' % friendly_name, start_path,
            GEOPACKAGE_FILE_FILTER, options=QFileDialog.DontUseNativeDialog)
        if not path:
            return

        layer = QgsVectorLayer(path, layer_name, 'ogr')
        if not layer.isValid():
            QMessageBox.warning(self, friendly_name, "Nao foi possivel abrir o arquivo:\n%s" % path)
            return

        self.replaceLayerInLay(layer_name, layer)
        view_checkbox = {
            'nodes': self.actShowNodesLayer,
            'shots': self.actShowShotsLayer,
            'sail': self.actShowSailLayer,
        }.get(layer_name)
        if view_checkbox is not None:
            view_checkbox.setChecked(True)
        self.showVisibleMapLayers()

        if layer_name == 'nodes':
            # a GPKG reload of an already-generated Design layer always
            # has exactly known geometry -- taken straight from Nodes
            # Grid (Design)'s stored parameters, unconditionally (not
            # only when a project is open, unlike _resolveNodesGeometry),
            # so this never asks
            self.nodesAzimuth = self.nodesDesignAzimuth
            self.nodesDx = self.nodesDesignDx
            self.nodesDy = self.nodesDesignDy
        elif layer_name == 'shots':
            self.shotsAzimuth = self.shotsDesignAzimuth
            self.shotsDx = self.shotsDesignDx
            self.shotsDy = self.shotsDesignDy
            self.shotsNSources = self.shotsDesignNSources
        elif layer_name == 'sail':
            # same as _resolveNodesGeometry/_resolveShotsGeometry, but
            # unconditional -- a GPKG reload of an already-generated
            # Design layer always has exactly known geometry, so it's
            # taken straight from Shots Grid (Design)'s stored
            # parameters (azimuth = shots azimuth, dx = pop, dy =
            # n_sources * shots line spacing -- the same relationship
            # Design > Generate Shots itself uses, see
            # _computeSailLinesFromShots) instead of ever asking
            self.sailAzimuth = self.shotsDesignAzimuth
            self.sailDx = self.shotsDesignDx / max(1, self.shotsDesignNSources)   # pop
            self.sailDy = self.shotsDesignNSources * self.shotsDesignDy

        # this file is now THIS project's layer (Design output buttons
        # will reload it from here on)
        self._recordDesignLayer(layer_name, path)

        QMessageBox.information(self, friendly_name, "%s carregado de:\n%s" % (friendly_name, path))

    def takeSnapshot(self):
        """ View > Take Snapshot / toolbar camera.png -- saves the
        current map canvas as a PNG into the project's SNAPS subfolder
        (see _snapsDir -- output_dir/SNAPS, same as RASTER for the Fold
        Map), created on demand, timestamped so successive
        snapshots never overwrite each other. An optional label can be
        typed in and is appended to the filename, purely to make
        browsing easier later in Manage Snapshots (rolo.png) -- it's
        not stored anywhere else; dismissing that prompt with Cancel
        (or Esc) still takes the snapshot, just without a label -- it
        does NOT abort (an earlier version of this made Cancel skip the
        snapshot entirely, which is why nothing seemed to get saved). """
        label, _ok_label = QInputDialog.getText(self, "Take Snapshot",
            "Rotulo opcional para este snapshot (deixe em branco/Cancel se nao quiser um):")

        try:
            snaps_dir = self._snapsDir()
        except OSError as e:
            QMessageBox.warning(self, "Take Snapshot",
                "Nao foi possivel criar/acessar a pasta SNAPS:\n%s" % e)
            return

        timestamp = QDateTime.currentDateTime().toString("yyyyMMdd_HHmmss")
        safe_label = "".join(c if (c.isalnum() or c in ('-', '_')) else '_'
                              for c in label.strip())[:60].strip('_')
        fname = "snap_%s%s.png" % (timestamp, ("_" + safe_label) if safe_label else "")
        path = os.path.join(snaps_dir, fname)

        try:
            self.map_canvas.saveAsImage(path)
        except Exception as e:
            QMessageBox.warning(self, "Take Snapshot",
                "Nao foi possivel salvar o snapshot:\n%s" % e)
            return

        if not os.path.exists(path):
            QMessageBox.warning(self, "Take Snapshot",
                "Nao foi possivel salvar o snapshot em:\n%s" % path)
            return

        self.statusbar.showMessage("Snapshot salvo em %s" % path, 5000)
        QMessageBox.information(self, "Take Snapshot", "Snapshot salvo em:\n%s" % path)

    def manageSnapshots(self):
        """ View > Manage Snapshots... / toolbar rolo.png -- browses the
        PNGs saved to the project's SNAPS subfolder (see _snapsDir/
        takeSnapshot/camera.png), with a thumbnail per entry so it
        reads like a camera roll. Delete removes the selected file(s)
        from disk. Selecting exactly two snapshots (Ctrl/Shift-click)
        shows a big preview that flips between the two every time the
        space bar is pressed -- a quick blink comparison to spot what
        changed between two acquisition-geometry snapshots. """
        try:
            snaps_dir = self._snapsDir()
        except OSError as e:
            QMessageBox.warning(self, "Manage Snapshots",
                "Nao foi possivel criar/acessar a pasta SNAPS:\n%s" % e)
            return
        try:
            files = sorted(
                f for f in os.listdir(snaps_dir)
                if f.lower().endswith('.png')
            )
        except OSError as e:
            QMessageBox.warning(self, "Manage Snapshots",
                "Nao foi possivel ler a pasta de snapshots:\n%s" % e)
            return

        if not files:
            QMessageBox.information(self, "Manage Snapshots",
                "Nenhum snapshot salvo em:\n%s\n\n"
                "Use o botao da camera (Take Snapshot) para tirar um." % snaps_dir)
            return

        # Small QDialog subclass (instead of monkey-patching
        # keyPressEvent on a plain QDialog instance) so the space-bar
        # blink-compare below is a real, reliably-dispatched Qt event
        # override.
        class _SnapshotDialog(QDialog):
            def __init__(self_d, parent):
                super().__init__(parent)
                self_d.onSpace = None

            def keyPressEvent(self_d, event):
                if event.key() == Qt.Key_Space and self_d.onSpace is not None:
                    self_d.onSpace()
                    event.accept()
                else:
                    super().keyPressEvent(event)

        dlg = _SnapshotDialog(self)
        dlg.setWindowTitle("Manage Snapshots")
        dlg.resize(900, 600)
        outer = QVBoxLayout(dlg)
        hbox = QHBoxLayout()
        outer.addLayout(hbox)

        leftBox = QVBoxLayout()
        leftLabel = QLabel("Snapshots em (SNAPS):\n%s" % snaps_dir)
        leftLabel.setWordWrap(True)
        leftBox.addWidget(leftLabel)

        listWidget = QListWidget(dlg)
        listWidget.setSelectionMode(QAbstractItemView.ExtendedSelection)
        listWidget.setIconSize(QSize(110, 80))
        for fname in files:
            full_path = os.path.join(snaps_dir, fname)
            thumb = QPixmap(full_path).scaled(110, 80, Qt.KeepAspectRatio, Qt.SmoothTransformation)
            item = QListWidgetItem(QIcon(thumb), fname)
            item.setData(Qt.UserRole, full_path)
            listWidget.addItem(item)
        leftBox.addWidget(listWidget)

        hintLabel = QLabel("Selecione ate 2 snapshots (Ctrl/Shift-click). Com 2 selecionados, "
            "clique na pre-visualizacao a direita e aperte a barra de espaco para alternar "
            "entre elas.")
        hintLabel.setWordWrap(True)
        leftBox.addWidget(hintLabel)

        btnRow = QHBoxLayout()
        deleteBtn = QPushButton("Delete")
        btnRow.addWidget(deleteBtn)
        btnRow.addStretch()
        leftBox.addLayout(btnRow)

        hbox.addLayout(leftBox, 1)

        previewLabel = QLabel("Selecione um ou dois snapshots para pre-visualizar.")
        previewLabel.setAlignment(Qt.AlignCenter)
        previewLabel.setMinimumSize(420, 420)
        previewLabel.setFrameShape(QFrame.Box)
        previewLabel.setFocusPolicy(Qt.StrongFocus)
        hbox.addWidget(previewLabel, 2)

        compare_state = {'paths': [], 'index': 0}

        def _updatePreview():
            paths = compare_state['paths']
            if not paths:
                previewLabel.setPixmap(QPixmap())
                previewLabel.setText("Selecione um ou dois snapshots para pre-visualizar.")
                return
            idx = compare_state['index'] % len(paths)
            pix = QPixmap(paths[idx])
            if pix.isNull():
                previewLabel.setText("Nao foi possivel abrir a imagem.")
                return
            previewLabel.setText("")
            scaled = pix.scaled(previewLabel.size(), Qt.KeepAspectRatio, Qt.SmoothTransformation)
            previewLabel.setPixmap(scaled)
            if len(paths) == 2:
                previewLabel.setToolTip("%s  (barra de espaco para alternar, %d/2)"
                    % (os.path.basename(paths[idx]), idx + 1))
            else:
                previewLabel.setToolTip(os.path.basename(paths[idx]))

        def _toggleCompare():
            if len(compare_state['paths']) == 2:
                compare_state['index'] = 1 - compare_state['index']
                _updatePreview()
        dlg.onSpace = _toggleCompare

        def _onSelectionChanged():
            items = listWidget.selectedItems()
            compare_state['paths'] = [it.data(Qt.UserRole) for it in items[:2]]
            compare_state['index'] = 0
            _updatePreview()
            if items:
                previewLabel.setFocus()
        listWidget.itemSelectionChanged.connect(_onSelectionChanged)

        def _deleteSelected():
            items = listWidget.selectedItems()
            if not items:
                return
            names = [it.text() for it in items]
            reply = QMessageBox.question(dlg, "Manage Snapshots",
                "Apagar %d snapshot(s) do disco?\n\n%s" % (len(items), "\n".join(names)),
                QMessageBox.Yes | QMessageBox.No, QMessageBox.No)
            if reply != QMessageBox.Yes:
                return
            errors = []
            for it in items:
                full_path = it.data(Qt.UserRole)
                try:
                    os.remove(full_path)
                except OSError as e:
                    errors.append("%s: %s" % (it.text(), e))
                else:
                    row = listWidget.row(it)
                    listWidget.takeItem(row)
            compare_state['paths'] = []
            compare_state['index'] = 0
            _updatePreview()
            if errors:
                QMessageBox.warning(dlg, "Manage Snapshots",
                    "Alguns arquivos nao puderam ser apagados:\n" + "\n".join(errors))
        deleteBtn.clicked.connect(_deleteSelected)

        buttons = QDialogButtonBox(QDialogButtonBox.Close, dlg)
        buttons.rejected.connect(dlg.close)
        buttons.button(QDialogButtonBox.Close).clicked.connect(dlg.close)
        outer.addWidget(buttons)

        dlg.exec_()

    def computeAzimuthMap(self):
        """ Compute an azimuth map (mean source-receiver azimuth per CMP bin)
        from the 'nodes' (receivers) and 'shots' (sources) layers. """

        bin_size, ok1 = QInputDialog.getDouble(self, "Azimuth Map",
            "Tamanho do bin (m):", 100.0, 1.0, 100000.0, 1)
        if not ok1:
            return

        min_offset, ok2 = QInputDialog.getDouble(self, "Azimuth Map",
            "Offset minimo (m):", 0.0, 0.0, 1000000.0, 1)
        if not ok2:
            return

        max_offset, ok3 = QInputDialog.getDouble(self, "Azimuth Map",
            "Offset maximo (m):", 6000.0, 0.0, 1000000.0, 1)
        if not ok3:
            return

        if min_offset >= max_offset:
            QMessageBox.warning(self, "Azimuth Map",
                "Offset minimo deve ser menor que o offset maximo.")
            return

        xmin = ymin = None
        # (col, row) -> [sum_sin, sum_cos, count]  (circular accumulation)
        azimuth_grid = {}
        for mx, my, offset, azimuth in self.getSourceReceiverPairs(
                min_offset, max_offset, "Calculando mapa de azimute..."):
            if xmin is None:
                if self.cmp_extent is None:
                    QMessageBox.warning(self, "Azimuth Map",
                        "Extensao da area (nodes/shots) desconhecida -- nao foi possivel binar os resultados.")
                    return
                xmin, xmax, ymin, ymax = self.cmp_extent
            col = int((mx - xmin) / bin_size)
            row = int((my - ymin) / bin_size)
            key = (col, row)
            rad = math.radians(azimuth)
            if key not in azimuth_grid:
                azimuth_grid[key] = [0.0, 0.0, 0]
            acc = azimuth_grid[key]
            acc[0] += math.sin(rad)
            acc[1] += math.cos(rad)
            acc[2] += 1

        if self.pairs_error:
            QMessageBox.warning(self, "Azimuth Map", self.pairs_error)
            return
        if self.pairs_canceled:
            QMessageBox.information(self, "Azimuth Map", "Calculo cancelado.")
            return
        if not azimuth_grid:
            QMessageBox.information(self, "Azimuth Map",
                "Nenhum par fonte-receptor encontrado na faixa de offset [%s, %s] m."
                % (min_offset, max_offset))
            return

        azimuth_layer = QgsVectorLayer(
            "Polygon?crs=%s&field=azimuth:double" % self._crsParam(), "azimuth_map", "memory")
        prov = azimuth_layer.dataProvider()
        feats = []
        mean_azimuths = []
        for (col, row), (sum_sin, sum_cos, count) in azimuth_grid.items():
            mean_az = math.degrees(math.atan2(sum_sin / count, sum_cos / count))
            if mean_az < 0:
                mean_az += 360.0
            mean_azimuths.append(mean_az)

            x0 = xmin + col * bin_size
            y0 = ymin + row * bin_size
            x1 = x0 + bin_size
            y1 = y0 + bin_size
            ring = [QgsPointXY(x0, y0), QgsPointXY(x1, y0),
                    QgsPointXY(x1, y1), QgsPointXY(x0, y1), QgsPointXY(x0, y0)]
            geom = QgsGeometry.fromPolygonXY([ring])
            feat = QgsFeature()
            feat.setGeometry(geom)
            feat.setAttributes([mean_az])
            feats.append(feat)
        prov.addFeatures(feats)
        azimuth_layer.updateExtents()

        self.applyAzimuthRenderer(azimuth_layer)

        self.replaceLayerInLay('azimuth_map', azimuth_layer)
        self.actShowAzimuthLayer.setChecked(True)
        self.showVisibleMapLayers()

        cache_note = ("" if self.pairs_from_cache else
                     "\n\nCache CMP salvo em: %s" % self.cmp_file)
        QMessageBox.information(self, "Azimuth Map",
            "Azimute calculado (offset %s - %s m): %d bins, azimute medio min = %d, max = %d graus%s"
            % (min_offset, max_offset, len(azimuth_grid), round(min(mean_azimuths)), round(max(mean_azimuths)), cache_note))

    def computeFoldRose(self):
        """ Compute the fold (trace count) distribution binned by azimuth
        sector and offset ring, from the 'nodes' (receivers) and 'shots'
        (sources) layers, and show it as an offset-azimuth polar diagram
        (rings = offset, color = fold count). """

        n_sectors, ok0 = QInputDialog.getInt(self, "Fold Rose",
            "Numero de setores de azimute:", 16, 4, 72, 4)
        if not ok0:
            return

        n_rings, ok1 = QInputDialog.getInt(self, "Fold Rose",
            "Numero de faixas (aneis) de offset:", 6, 1, 50, 1)
        if not ok1:
            return

        min_offset, ok2 = QInputDialog.getDouble(self, "Fold Rose",
            "Offset minimo (m):", 0.0, 0.0, 1000000.0, 1)
        if not ok2:
            return

        max_offset, ok3 = QInputDialog.getDouble(self, "Fold Rose",
            "Offset maximo (m):", 6000.0, 0.0, 1000000.0, 1)
        if not ok3:
            return

        if min_offset >= max_offset:
            QMessageBox.warning(self, "Fold Rose",
                "Offset minimo deve ser menor que o offset maximo.")
            return

        sector_width = 360.0 / n_sectors
        ring_width = (max_offset - min_offset) / n_rings

        counts = [[0] * n_sectors for _ in range(n_rings)]   # counts[ring][sector]
        for mx, my, offset, azimuth in self.getSourceReceiverPairs(
                min_offset, max_offset, "Calculando fold rose..."):
            sector = int(azimuth / sector_width) % n_sectors
            ring = int((offset - min_offset) / ring_width)
            if ring >= n_rings:
                ring = n_rings - 1
            counts[ring][sector] += 1

        if self.pairs_error:
            QMessageBox.warning(self, "Fold Rose", self.pairs_error)
            return
        if self.pairs_canceled:
            QMessageBox.information(self, "Fold Rose", "Calculo cancelado.")
            return
        if sum(sum(r) for r in counts) == 0:
            QMessageBox.information(self, "Fold Rose",
                "Nenhum par fonte-receptor encontrado na faixa de offset [%s, %s] m."
                % (min_offset, max_offset))
            return

        self.showFoldRoseDialog(counts, n_sectors, n_rings, min_offset, max_offset)

    def showFoldRoseDialog(self, counts, n_sectors, n_rings, min_offset, max_offset):
        """ Display the fold-by-azimuth/offset counts as a polar heatmap:
        angle = azimuth, radius = offset ring, color = fold count. """

        try:
            import matplotlib
            matplotlib.use('Qt5Agg')
            from matplotlib.backends.backend_qt5agg import FigureCanvasQTAgg as FigureCanvas
            from matplotlib.figure import Figure
            import numpy as np
        except ImportError as e:
            QMessageBox.warning(self, "Fold Rose",
                "Nao foi possivel carregar o matplotlib (backend Qt5) neste ambiente Python do QGIS:\n"
                f"{e}\n\n"
                "Fedora: sudo dnf install python3-matplotlib python3-matplotlib-qt5\n"
                "Outros sistemas: pip install matplotlib (no mesmo Python usado pelo QGIS).")
            return

        fig = Figure(figsize=(6.5, 6.5))

        ax = fig.add_subplot(111, projection='polar')
        ax.set_theta_zero_location('N')
        ax.set_theta_direction(-1)

        theta_edges = np.radians(np.linspace(0.0, 360.0, n_sectors + 1))
        r_edges = np.linspace(min_offset, max_offset, n_rings + 1)
        Theta, R = np.meshgrid(theta_edges, r_edges)
        C = np.array(counts)   # shape (n_rings, n_sectors)

        mesh = ax.pcolormesh(Theta, R, C, cmap='jet', shading='flat')
        fig.colorbar(mesh, ax=ax, pad=0.1, label='Fold')

        ax.set_title("Fold por azimute x offset (%d setores, %d aneis)"
                     % (n_sectors, n_rings), va='bottom')

        self._showFigureWindow(fig, FigureCanvas,
                               "Fold Rose - offset %s - %s m" % (min_offset, max_offset))

    def _showFigureWindow(self, fig, FigureCanvas, title):
        """ Show a matplotlib figure (Shooting Diagram, Fold Rose) in its
        own window:
        - a normal top-level window (Qt.Window with minimize/maximize/
          close), NOT a modal QDialog -- GNOME attaches a modal dialog
          to the main window, so its minimize/maximize buttons did
          nothing; the main window also stays usable meanwhile;
        - opens at 85% of the screen, with the matplotlib zoom/pan
          toolbar;
        - the fonts grow with the window (see _scaleFigureFonts): fixed
          point sizes looked small once the window was enlarged. """
        win = QDialog(self)
        win.setWindowFlags(Qt.Window | Qt.WindowTitleHint | Qt.WindowSystemMenuHint |
                           Qt.WindowMinMaxButtonsHint | Qt.WindowCloseButtonHint)
        win.setAttribute(Qt.WA_DeleteOnClose, True)
        win.setModal(False)
        win.setWindowTitle(title)
        layout = QVBoxLayout(win)
        canvas = FigureCanvas(fig)
        try:
            from matplotlib.backends.backend_qt5agg import NavigationToolbar2QT as NavigationToolbar
            layout.addWidget(NavigationToolbar(canvas, win))
        except Exception:
            pass
        layout.addWidget(canvas)

        # fonts scale with the canvas size, relative to the figure's own
        # natural size (figsize x dpi), never below their original size
        import matplotlib.text as mtext
        ref_w, ref_h = fig.get_size_inches() * fig.dpi
        tick_ids = set()
        axes_ticks = []
        for ax in fig.axes:
            labels = ax.get_xticklabels() + ax.get_yticklabels()
            tick_ids.update(id(t) for t in labels)
            base = labels[0].get_fontsize() if labels else 10.0
            axes_ticks.append((ax, base))
        texts = [(t, t.get_fontsize()) for t in fig.findobj(mtext.Text)
                 if id(t) not in tick_ids and t.get_text()]

        def _scaleFigureFonts(event=None):
            w, h = canvas.width(), canvas.height()
            if w <= 0 or h <= 0:
                return
            f = max(1.0, min(w / float(ref_w), h / float(ref_h)))
            for t, base in texts:
                t.set_fontsize(base * f)
            for ax, base in axes_ticks:
                ax.tick_params(labelsize=base * f)
        canvas.mpl_connect('resize_event', _scaleFigureFonts)

        screen = self.screen().availableGeometry() if hasattr(self, 'screen') else None
        if screen is not None and screen.width() > 0:
            win.resize(int(screen.width() * 0.85), int(screen.height() * 0.85))
        else:
            win.resize(1200, 950)
        # keep a reference while it's open (non-modal: nothing else holds it)
        if not hasattr(self, '_figureWindows'):
            self._figureWindows = []
        self._figureWindows.append(win)
        win.finished.connect(lambda *_a, w=win: self._figureWindows.remove(w)
                             if w in self._figureWindows else None)
        win.show()
        win.raise_()
        win.activateWindow()

    def _foldNodeSpacing(self):
        """ (dx, dy) of the node grid used for the theoretical fold:
        the loaded nodes layer's spacing if known, else Nodes Grid
        (Design). """
        dx = self.nodesDx if self.nodesDx else self.nodesDesignDx
        dy = self.nodesDy if self.nodesDy else self.nodesDesignDy
        return float(dx or 0.0), float(dy or 0.0)

    def theoreticalMaxFold(self):
        """ Maximum theoretical fold of the survey:
            pi * (Xmax^2 - Xmin^2) / (4 * node_dx * node_dy)
        i.e. (Xmax / (2*d))^2 * pi for Xmin = 0 and a d x d node grid
        (8000 m, 400 x 400 m -> 100*pi = 314). Xmax/Xmin are the offsets
        of the last Fold Map computation (or Survey Report max offset).
        Returns (fold, xmin, xmax, dx, dy); fold is None if it can't be
        computed. """
        xmax = self.foldLastMaxOffset if self.foldLastMaxOffset else self.surveyMaxOffset
        xmin = self.foldLastMinOffset or 0.0
        dx, dy = self._foldNodeSpacing()
        if not xmax or dx <= 0 or dy <= 0 or xmax <= xmin:
            return None, xmin, xmax, dx, dy
        fold = math.pi * (xmax ** 2 - xmin ** 2) / (4.0 * dx * dy)
        return fold, xmin, xmax, dx, dy

    def _foldRange(self, vmin_data, vmax_data):
        """ (min, max, step) for the fold color classes, following
        self.foldRangeMode. """
        mode = self.foldRangeMode
        if mode == 'manual':
            lo, hi, step = self.foldRangeMin, self.foldRangeMax, self.foldRangeStep
        elif mode == 'data':
            step = _niceStep(float(vmax_data) - float(vmin_data))
            lo = math.floor(float(vmin_data) / step) * step
            hi = math.ceil(float(vmax_data) / step) * step
        else:   # theoretical
            fold_th = self.theoreticalMaxFold()[0]
            if fold_th is None:
                lo, hi = float(vmin_data), float(vmax_data)
            else:
                lo, hi = 0.0, float(math.ceil(fold_th))
            step = _niceStep(hi - lo)
        if hi <= lo:
            hi = lo + 1.0
        if step <= 0:
            step = _niceStep(hi - lo)
        # never more than FOLD_MAX_CLASSES classes
        if (hi - lo) / step > FOLD_MAX_CLASSES:
            step = (hi - lo) / float(FOLD_MAX_CLASSES)
        return lo, hi, step

    def _foldClasses(self, vmin_data, vmax_data):
        """ List of (lower, upper, QColor, label) classes. The first/last
        class are stretched to cover data below min / above max (shown
        as '< x' / '>= x'), so no bin is ever left without a color. """
        lo, hi, step = self._foldRange(vmin_data, vmax_data)
        anchors = list(FOLD_COLOR_SCALES.get(self.foldColorScale,
            FOLD_COLOR_SCALES[FOLD_COLOR_SCALE_DEFAULT]))
        if self.foldScaleReverse:
            anchors.reverse()
        edges = [lo]
        while edges[-1] + step < hi - 1e-9:
            edges.append(edges[-1] + step)
        edges.append(hi)
        n = len(edges) - 1

        def _fmt(v):
            return ("%d" % round(v)) if abs(v - round(v)) < 1e-6 or step >= 1 else ("%.1f" % v)

        classes = []
        for i in range(n):
            lower, upper = edges[i], edges[i + 1]
            color = _interpRamp(anchors, i / float(max(1, n - 1)))
            label = "%s - %s" % (_fmt(lower), _fmt(upper))
            if i == 0 and vmin_data < lower:
                label = "< %s" % _fmt(upper)
                lower = vmin_data
            if i == n - 1 and vmax_data > upper:
                label = ">= %s" % _fmt(edges[i])
                upper = vmax_data
            classes.append((lower, upper, color, label))
        return classes

    def applyFoldRenderer(self, layer):
        """ Graduated color renderer on the 'fold' field: color scale
        (self.foldColorScale) + range/interval from Layer Preferences >
        Fold Map Layer > Color scale (default: 0 .. theoretical maximum
        fold of the survey, see theoreticalMaxFold). """
        values = [f['fold'] for f in layer.getFeatures(
            QgsFeatureRequest().setFlags(QgsFeatureRequest.NoGeometry))]
        values = [v for v in values if v is not None]
        if not values:
            values = [0]
        vmin, vmax = float(min(values)), float(max(values))
        self.foldDataRange = (vmin, vmax)

        # "grid" here means the black outline around each bin cell --
        # with it off, use a hairline outline in the cell's own fill
        # color so adjacent cells still don't show antialiasing seams,
        # but no visible grid pattern
        show_grid = getattr(self, 'foldShowGrid', True)
        ranges = []
        self.foldRanges = []
        for lower, upper, color, label in self._foldClasses(vmin, vmax):
            symbol = QgsFillSymbol.createSimple({
                'color': color.name(),
                'outline_color': 'black' if show_grid else color.name(),
                'outline_width': '0.1' if show_grid else '0.05'})
            ranges.append(QgsRendererRange(lower, upper, symbol, label))
            self.foldRanges.append((lower, upper, color, label))

        renderer = QgsGraduatedSymbolRenderer('fold', ranges)
        layer.setRenderer(renderer)
        layer.setOpacity(self.foldOpacity)
        layer.triggerRepaint()

        if hasattr(self, 'actShowFoldLegend') and self.actShowFoldLegend.isChecked():
            self.updateFoldLegend()

    def setFoldTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparência do Fold Map",
            "Opacidade (%):", int(self.foldOpacity * 100), 0, 100, 5)
        if not ok:
            return
        self.foldOpacity = opacity_pct / 100.0
        self._saveParams()
        fold_layer = next((x for x in lay if x.name() == 'fold_map'), None)
        if fold_layer:
            fold_layer.setOpacity(self.foldOpacity)
            fold_layer.triggerRepaint()
            self.map_canvas.refresh()
        else:
            QMessageBox.information(self, "Fold Map", "Calcule o Fold Map primeiro.")

    def setFoldColorScale(self):
        """ Layer Preferences > Fold Map Layer > Color scale (Ctrl+B):
        color scale + range of the classes -- maximum theoretical fold
        (default), data min/max, or manual min/max/interval. """
        dlg = QDialog(self)
        dlg.setWindowTitle("Escala de cor do Fold Map")
        dlg.setMinimumWidth(460)
        vbox = QVBoxLayout(dlg)
        form = QFormLayout()
        vbox.addLayout(form)

        names = list(FOLD_COLOR_SCALES.keys())
        scaleCombo = QComboBox(dlg)
        scaleCombo.addItems(names)
        if self.foldColorScale in names:
            scaleCombo.setCurrentIndex(names.index(self.foldColorScale))
        form.addRow("Escala:", scaleCombo)

        reverseChk = QCheckBox("Inverter escala", dlg)
        reverseChk.setChecked(bool(self.foldScaleReverse))
        form.addRow("", reverseChk)

        rampLabel = QLabel(dlg)
        rampLabel.setFixedHeight(22)
        form.addRow("", rampLabel)

        modeCombo = QComboBox(dlg)
        for m, txt in FOLD_RANGE_MODES:
            modeCombo.addItem(txt, m)
        modes = [m for m, _ in FOLD_RANGE_MODES]
        modeCombo.setCurrentIndex(modes.index(self.foldRangeMode) if self.foldRangeMode in modes else 0)
        form.addRow("Faixa:", modeCombo)

        fold_th, xmin, xmax, ndx, ndy = self.theoreticalMaxFold()
        if fold_th is not None:
            th_txt = ("Fold teorico = &pi; &middot; (%g&sup2; &minus; %g&sup2;) / (4 &middot; %g &middot; %g)"
                      " = <b>%.1f</b>" % (xmax, xmin, ndx, ndy, fold_th))
        else:
            th_txt = ("Fold teorico indisponivel (falta offset maximo ou espacamento "
                      "dos nodes) -- usando min/max do mapa.")
        data_rng = getattr(self, 'foldDataRange', None)
        if data_rng:
            th_txt += "<br>Mapa calculado: min = %.0f, max = %.0f" % data_rng
        thLabel = QLabel(th_txt, dlg)
        thLabel.setWordWrap(True)
        form.addRow("", thLabel)

        minSpin = QDoubleSpinBox(dlg); minSpin.setRange(0.0, 1e7); minSpin.setDecimals(1)
        maxSpin = QDoubleSpinBox(dlg); maxSpin.setRange(0.0, 1e7); maxSpin.setDecimals(1)
        stepSpin = QDoubleSpinBox(dlg); stepSpin.setRange(0.1, 1e7); stepSpin.setDecimals(1)
        form.addRow("Minimo:", minSpin)
        form.addRow("Maximo:", maxSpin)
        form.addRow("Intervalo:", stepSpin)
        nLabel = QLabel(dlg)
        form.addRow("Classes:", nLabel)

        dmin, dmax = data_rng if data_rng else (0.0, (fold_th or 100.0))

        def _syncFields():
            mode = modeCombo.currentData()
            manual = (mode == 'manual')
            for w in (minSpin, maxSpin, stepSpin):
                w.setEnabled(manual)
            if not manual:
                saved = self.foldRangeMode
                self.foldRangeMode = mode
                lo, hi, st = self._foldRange(dmin, dmax)
                self.foldRangeMode = saved
                for w, v in ((minSpin, lo), (maxSpin, hi), (stepSpin, st)):
                    w.blockSignals(True); w.setValue(v); w.blockSignals(False)
            _updatePreview()

        def _updatePreview():
            lo, hi, st = minSpin.value(), maxSpin.value(), stepSpin.value()
            n = int(math.ceil((hi - lo) / st - 1e-9)) if hi > lo and st > 0 else 0
            n_eff = min(n, FOLD_MAX_CLASSES)
            nLabel.setText("%d%s" % (n_eff, ("  (limitado a %d)" % FOLD_MAX_CLASSES) if n > FOLD_MAX_CLASSES else ""))
            anchors = list(FOLD_COLOR_SCALES[scaleCombo.currentText()])
            if reverseChk.isChecked():
                anchors.reverse()
            w = max(rampLabel.width(), 300)
            pix = QPixmap(w, 20)
            painter = QPainter(pix)
            k = max(1, n_eff)
            for i in range(k):
                c = _interpRamp(anchors, i / float(max(1, k - 1)))
                x0 = int(i * w / k); x1 = int((i + 1) * w / k)
                painter.fillRect(x0, 0, x1 - x0, 20, c)
            painter.end()
            rampLabel.setPixmap(pix)

        modeCombo.currentIndexChanged.connect(lambda _i: _syncFields())
        scaleCombo.currentIndexChanged.connect(lambda _i: _updatePreview())
        reverseChk.toggled.connect(lambda _c: _updatePreview())
        for w in (minSpin, maxSpin, stepSpin):
            w.valueChanged.connect(lambda _v: _updatePreview())

        if self.foldRangeMode == 'manual':
            minSpin.setValue(self.foldRangeMin)
            maxSpin.setValue(self.foldRangeMax)
            stepSpin.setValue(self.foldRangeStep)
        _syncFields()

        buttons = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel, dlg)
        buttons.accepted.connect(dlg.accept)
        buttons.rejected.connect(dlg.reject)
        vbox.addWidget(buttons)

        if dlg.exec_() != QDialog.Accepted:
            return
        mode = modeCombo.currentData()
        if mode == 'manual' and maxSpin.value() <= minSpin.value():
            QMessageBox.warning(self, "Fold Map", "O maximo precisa ser maior que o minimo.")
            return

        self.foldColorScale = scaleCombo.currentText()
        # the color scale NAME is still not persisted (resets to
        # FOLD_COLOR_SCALE_DEFAULT next time the app opens, per user
        # request); the range/interval/reverse settings are.
        self.foldScaleReverse = reverseChk.isChecked()
        self.foldRangeMode = mode
        if mode == 'manual':
            self.foldRangeMin = minSpin.value()
            self.foldRangeMax = maxSpin.value()
            self.foldRangeStep = stepSpin.value()
        self._saveParams()

        fold_layer = next((x for x in lay if x.name() == 'fold_map'), None)
        if fold_layer:
            self.applyFoldRenderer(fold_layer)
            self.map_canvas.refresh()
        else:
            QMessageBox.information(self, "Fold Map",
                "Escala salva. Ela sera aplicada quando o Fold Map for calculado.")

    def toggleFoldLegend(self, checked):
        self.foldLegendVisible = checked
        self._saveParams()
        if checked:
            self.updateFoldLegend()
        else:
            self.foldLegendWidget.hide()

    def toggleFoldGrid(self, checked):
        """ Show/hide the black outline around each fold bin cell -- with
        it on, the fold map looks like a grid of colored cells; with it
        off, a smoother continuous-looking color surface. """
        self.foldShowGrid = checked
        self._saveParams()
        fold_layer = next((x for x in lay if x.name() == 'fold_map'), None)
        if fold_layer:
            self.applyFoldRenderer(fold_layer)
            self.map_canvas.refresh()

    def setFoldLegendVisible(self, visible):
        """ Turn the fold legend on/off -- the x on the legend, the
        right-click option on the Fold Map in ACTIVE LAYERS, and the
        legend button (actShowFoldLegend) all go through here so they
        stay in step. """
        if hasattr(self, 'actShowFoldLegend'):
            self.actShowFoldLegend.setChecked(bool(visible))
        self.toggleFoldLegend(bool(visible))

    def _foldBinOfLayer(self, layer):
        """ (bin_x, bin_y) of a fold_map layer, read from its first cell
        (works for a fold just computed or loaded from a .gpkg). """
        try:
            for f in layer.getFeatures(QgsFeatureRequest().setLimit(1)):
                bb = f.geometry().boundingBox()
                return bb.width(), bb.height()
        except Exception:
            pass
        return None, None

    def _buildFoldLegendPixmap(self):
        """ Paint the fold legend in the style of NODESQC's
        _buildLegendPixmap + _buildFoldInfoPixmap: title, vertical color
        bar with a tick + value at each class limit (lowest at the
        bottom), and below it the "Mapa de Fold" panel with the bin and
        offset range of the fold on the map.
        Every class gets the SAME height on the bar (the classes are not
        evenly spaced in value -- e.g. 0-75-150-225-860 -- and a bar
        proportional to the values squeezed the small ones together),
        and all widths come from the font metrics, so nothing is cut or
        overlaps whatever the screen's font scaling. """
        ranges = self.foldRanges
        pad, tick_gap, bar_w, close_w = 8, 5, 22, 20
        title = "Fold Map"
        title_font = QFont("Sans Serif", 9, QFont.Bold)
        body_font = QFont("Sans Serif", 9)
        title_fm = QFontMetrics(title_font)
        body_fm = QFontMetrics(body_font)

        # info rows (bin + offset), as NODESQC's _foldRasterInfoText
        rows = []
        fold_layer = next((x for x in lay if x.name() == 'fold_map'), None)
        bx, by = self._foldBinOfLayer(fold_layer) if fold_layer else (None, None)
        if bx and by:
            rows.append("Bin: %g x %g m" % (round(bx, 2), round(by, 2)))
        if self.foldLastMaxOffset:
            rows.append("Offset: %g-%g m" % (self.foldLastMinOffset or 0.0, self.foldLastMaxOffset))

        ticks = [ranges[0][0]] + [r[1] for r in ranges]
        tick_texts = ["%d" % round(v) for v in ticks]
        tick_w = max(body_fm.width(t) for t in tick_texts)
        block_h = max(18, body_fm.height() + 4)
        bar_h = block_h * len(ranges)

        title_h = title_fm.height()
        bar_y = pad + title_h + 8 + body_fm.ascent() // 2
        scale_h = bar_y + bar_h + body_fm.height() // 2 + pad
        width = max(pad + bar_w + tick_gap + tick_w + pad,
                    pad + title_fm.width(title) + close_w)
        info_h = 0
        if rows:
            width = max(width, pad + max([title_fm.width("Mapa de Fold")] +
                                         [body_fm.width(r) for r in rows]) + pad)
            info_h = pad + title_h + 3 + len(rows) * (body_fm.height() + 3) + pad
        gap = 6 if rows else 0
        height = scale_h + gap + info_h

        pm = QPixmap(width, height)
        pm.fill(Qt.transparent)
        p = QPainter(pm)
        try:
            p.setRenderHint(QPainter.TextAntialiasing)
            bg = QColor(255, 255, 255, 225)
            p.fillRect(0, 0, width, scale_h, bg)
            p.setFont(title_font)
            p.setPen(QColor(20, 20, 20))
            p.drawText(pad, pad + title_fm.ascent(), title)

            bar_x = pad
            n = len(ranges)
            for k, (lower, upper, color, label) in enumerate(ranges):
                y_top = bar_y + (n - 1 - k) * block_h      # class 0 at the bottom
                p.fillRect(bar_x, y_top, bar_w, block_h, color)
            p.setPen(QColor(60, 60, 60))
            p.drawRect(bar_x, bar_y, bar_w, bar_h)

            p.setFont(body_font)
            for k, text in enumerate(tick_texts):
                y = bar_y + (n - k) * block_h               # limit k: bottom of class k
                p.drawLine(bar_x + bar_w, y, bar_x + bar_w + 3, y)
                p.drawText(bar_x + bar_w + tick_gap, y + body_fm.ascent() // 2 - 1, text)

            if rows:
                iy = scale_h + gap
                p.fillRect(0, iy, width, info_h, bg)
                y = iy + pad + title_fm.ascent()
                p.setFont(title_font)
                p.setPen(QColor(20, 20, 20))
                p.drawText(pad, y, "Mapa de Fold")
                y += title_fm.descent() + 3
                p.setFont(body_font)
                for r in rows:
                    y += body_fm.ascent()
                    p.drawText(pad, y, r)
                    y += body_fm.descent() + 3
        finally:
            p.end()
        return pm

    def updateFoldLegend(self):
        # Nothing to show yet -- no "Fold map ainda nao foi calculado"
        # placeholder either: just stay hidden until there's an actual
        # fold map, same as every other layer-not-there case fixed
        # earlier (no message on canvas, no popup).
        if not self.foldLegendVisible or not self.foldRanges:
            self.foldLegendWidget.hide()
            return
        self.foldLegendWidget.setPixmap(self._buildFoldLegendPixmap())
        self.foldLegendWidget.adjustSize()
        self.foldLegendWidget.show()
        self.foldLegendWidget.raise_()
        self._positionFoldLegend()

    def _foldLegendDragged(self, new_pos):
        """ _DraggableLegend dragged: remember where (fraction of the
        canvas, so it stays put when the window is resized). """
        cw, ch = max(self.map_canvas.width(), 1), max(self.map_canvas.height(), 1)
        self._foldLegendPos = (min(max(new_pos.x() / cw, 0.0), 1.0),
                               min(max(new_pos.y() / ch, 0.0), 1.0))
        self._positionFoldLegend()

    def _positionFoldLegend(self):
        """ Fold legend: where the user dragged it, else pinned to the
        top-right corner of the map canvas, with a small margin. """
        w = getattr(self, 'foldLegendWidget', None)
        if not w:
            return
        cw, ch = self.map_canvas.width(), self.map_canvas.height()
        pos = getattr(self, '_foldLegendPos', None)
        if pos:
            x = min(max(int(pos[0] * cw), 0), max(cw - w.width(), 0))
            y = min(max(int(pos[1] * ch), 0), max(ch - w.height(), 0))
            w.move(x, y)
            return
        margin = 10
        w.move(max(cw - w.width() - margin, 0), margin)

    def applyAzimuthRenderer(self, layer):
        """ Apply a graduated color-wheel renderer on the 'azimuth' field
        (values in degrees, 0-360), using 8 compass sectors. """

        n_classes = 8
        step = 360.0 / n_classes

        ranges = []
        self.azimuthRanges = []
        for i in range(n_classes):
            lower = i * step
            upper = 360.0 if i == n_classes - 1 else (i + 1) * step
            hue = int(round((lower + upper) / 2.0)) % 360
            color = QColor.fromHsv(hue, 200, 230)
            symbol = QgsFillSymbol.createSimple({
                'color': color.name(),
                'outline_color': 'black',
                'outline_width': '0.1'})
            label = "%d - %d graus" % (round(lower), round(upper))
            ranges.append(QgsRendererRange(lower, upper, symbol, label))
            self.azimuthRanges.append((lower, upper, color, label))

        renderer = QgsGraduatedSymbolRenderer('azimuth', ranges)
        layer.setRenderer(renderer)
        layer.setOpacity(self.azimuthOpacity)
        layer.triggerRepaint()

        if hasattr(self, 'actShowAzimuthLegend') and self.actShowAzimuthLegend.isChecked():
            self.updateAzimuthLegend()

    def setAzimuthTransparency(self):
        opacity_pct, ok = QInputDialog.getInt(self, "Transparência do Azimuth Map",
            "Opacidade (%):", int(self.azimuthOpacity * 100), 0, 100, 5)
        if not ok:
            return
        self.azimuthOpacity = opacity_pct / 100.0
        self._saveParams()
        azimuth_layer = next((x for x in lay if x.name() == 'azimuth_map'), None)
        if azimuth_layer:
            azimuth_layer.setOpacity(self.azimuthOpacity)
            azimuth_layer.triggerRepaint()
            self.map_canvas.refresh()
        else:
            QMessageBox.information(self, "Azimuth Map", "Calcule o Azimuth Map primeiro.")

    def toggleAzimuthLegend(self, checked):
        self.azimuthLegendVisible = checked
        self._saveParams()
        if checked:
            self.updateAzimuthLegend()
            self.azimuthLegendDock.show()
        else:
            self.azimuthLegendDock.hide()
        # note: see the matching comment in toggleFoldLegend() -- the logo
        # reposition is handled by azimuthLegendDock.visibilityChanged

    def updateAzimuthLegend(self):
        # clear previous legend rows
        while self.azimuthLegendLayout.count():
            item = self.azimuthLegendLayout.takeAt(0)
            w = item.widget()
            if w:
                w.deleteLater()

        if not self.azimuthRanges:
            # nothing computed yet -- same as the fold legend, stay
            # hidden instead of showing a placeholder message
            self.azimuthLegendDock.hide()
            return

        for lower, upper, color, label in self.azimuthRanges:
            row_widget = QWidget()
            row_layout = QHBoxLayout()
            row_layout.setContentsMargins(2, 2, 2, 2)
            swatch = QLabel()
            swatch.setFixedSize(20, 14)
            swatch.setStyleSheet("background-color: %s; border: 1px solid black;" % color.name())
            row_layout.addWidget(swatch)
            row_layout.addWidget(QLabel(label))
            row_widget.setLayout(row_layout)
            self.azimuthLegendLayout.addWidget(row_widget)
        self.azimuthLegendLayout.addStretch()
