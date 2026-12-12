from PyQt5.QtWidgets import (QMainWindow,QAction, QMenu, QHBoxLayout, QVBoxLayout,
qApp, QApplication, QLabel, QPushButton,QLCDNumber, QSlider, QGridLayout,
QFileDialog, QTextEdit, QFrame, QActionGroup,QMessageBox, QColorDialog, QStatusBar)
from qgis.gui import QgsMapToolIdentify

from PyQt5.QtCore import pyqtSignal, Qt
from PyQt5.QtGui import QColor
from qgis.core import (QgsGeometry, QgsPointXY, QgsRectangle, QgsWkbTypes,
                       QgsFeatureRequest, QgsSpatialIndex)
from qgis.gui import QgsMapToolEmitPoint, QgsRubberBand
import math


class ConnectTool(QgsMapToolEmitPoint):
    """ Map tool to connect points."""

    line_complete = pyqtSignal(QgsPointXY, QgsPointXY)

    def __init__(self, canvas):
        self.canvas = canvas
        QgsMapToolEmitPoint.__init__(self, canvas)
        self.start_point = None
        self.end_point = None
        self.rubberband = None

    def canvasMoveEvent(self, event):
        if self.start_point:
            point = self.toMapCoordinates(event.pos())
            if self.rubberband:
                self.rubberband.reset()
            else:
                # QGIS 3 takes the geometry type here -- the old
                # QGIS 2 form (canvas, False) raises TypeError, which
                # inside a Qt event handler aborts the whole app
                self.rubberband = QgsRubberBand(self.canvas, QgsWkbTypes.LineGeometry)
                self.rubberband.setColor(QColor(Qt.blue))
                self.rubberband.setWidth(2)
            # set the geometry for the rubberband
            points = [self.start_point, point]
            self.rubberband.setToGeometry(QgsGeometry.fromPolylineXY(points),
                                          None)

    def canvasPressEvent(self, e):
        if self.start_point is None:
            self.start_point = self.toMapCoordinates(e.pos())
        else:
            self.end_point = self.toMapCoordinates(e.pos())
            # kill the rubberband
            if self.rubberband:
                self.rubberband.reset()
            # line is done, emit a signal
            self.line_complete.emit(self.start_point, self.end_point)
            # reset the points
            self.start_point = None
            self.end_point = None


class infoTool(QgsMapToolIdentify):

    def __init__(self, canvas):
        self.windows = canvas
        QgsMapToolIdentify.__init__(self, canvas)

    def canvasReleaseEvent(self, event):
        # Look at EVERY vector layer under the click (TopDownAll), not
        # only the topmost one: with nodes/shots/polygons drawn above the
        # Fold Map, TopDownStopAtFirst never reached the fold bin. Shows
        # the topmost POINT feature (node/shot) as before, plus the Fold
        # Map bin under the click (fold, bin size and center).
        clicked = self.toMapCoordinates(event.pos())
        try:
            results = self.identify(event.x(), event.y(),
                                    self.TopDownAll, self.VectorLayer)
        except Exception:
            results = []

        def _is_fold(r):
            lyr = r.mLayer
            return (lyr.name() == 'fold_map' or
                    (lyr.fields().indexFromName('fold') >= 0 and
                     lyr.geometryType() == QgsWkbTypes.PolygonGeometry))

        point_res = next((r for r in results
                          if r.mLayer.geometryType() == QgsWkbTypes.PointGeometry), None)
        # the identify search radius catches the neighboring bins too:
        # take the bin that CONTAINS the click (else the nearest one)
        fold_hits = [r for r in results if _is_fold(r)]
        click_geom = QgsGeometry.fromPointXY(clicked)
        fold_res = next((r for r in fold_hits
                         if r.mFeature.geometry().contains(click_geom)), None)
        if fold_res is None and fold_hits:
            fold_res = min(fold_hits, key=lambda r: r.mFeature.geometry().distance(click_geom))

        sections = []
        if point_res is not None:
            sections.append(self._pointInfo(point_res.mLayer, point_res.mFeature))
        if fold_res is not None:
            sections.append(self._foldInfo(fold_res.mFeature))
        if not sections and results:
            # some other feature (e.g. a polygon) -- name + attributes
            r = results[0]
            attrs = ["%s: %s" % (f.name(), r.mFeature.attribute(f.name()))
                     for f in r.mLayer.fields()
                     if r.mFeature.attribute(f.name()) not in (None, "")]
            sections.append("\n".join(["Camada: %s" % r.mLayer.name()] +
                                       (attrs or ["(sem atributos)"])))
        if not sections:
            sections.append("Nenhuma feicao encontrada.")
        sections.append("X/Y clicado: %0.3f, %0.3f" % (clicked.x(), clicked.y()))
        QMessageBox.information(self.windows, "Info", "\n\n".join(sections))

    def _foldInfo(self, feature):
        """ Fold Map bin under the click: fold count, bin size and the
        bin's center (cells are centered on the grid node, see
        computeFoldMap). """
        rows = ["Fold Map"]
        try:
            rows.append("Fold: %s" % feature.attribute('fold'))
        except (KeyError, IndexError, ValueError):
            pass
        geom = feature.geometry()
        if geom and not geom.isEmpty():
            bb = geom.boundingBox()
            rows.append("Bin: %g x %g m" % (round(bb.width(), 2), round(bb.height(), 2)))
            c = bb.center()
            rows.append("Centro do bin: %0.3f, %0.3f" % (c.x(), c.y()))
        return "\n".join(rows)

    def _pointInfo(self, layer, feature):
        """ Node/shot info (line/station, point id, record, X/Y,
        elevation, code, raw UKOOA record). """
        geometry = feature.geometry()
        info = ["Camada: %s" % layer.name()]

        # Older OBN layers use L/S.  UKOOA/SPS layers use line/sequence.
        # Do NOT call feature.attribute("L") blindly: QGIS raises KeyError
        # when the field does not exist.  Look up the field name first,
        # case-insensitively, so Info also works with imported layers.
        field_names = [f.name() for f in layer.fields()]
        field_map = {name.lower(): name for name in field_names}

        def _attr(*names):
            for name in names:
                real_name = field_map.get(name.lower())
                if real_name is not None:
                    try:
                        value = feature.attribute(real_name)
                    except (KeyError, IndexError, ValueError):
                        continue
                    if value not in (None, ""):
                        return value
            return None

        line = _attr("L", "line")
        station = _attr("S", "station", "sequence")
        point_id = _attr("point_id")
        record = _attr("record")
        elev = _attr("elev")
        code = _attr("code")

        if line is not None or station is not None:
            info.append("Line/Sequence: %s, %s" % (line, station))
        if point_id is not None:
            info.append("Point ID: %s" % point_id)
        if record is not None:
            info.append("Record: %s" % record)

        X = Y = None
        if geometry and not geometry.isEmpty():
            # asPoint() only works on single points -- a multipoint (or
            # anything else) would raise and, inside a Qt event handler,
            # abort the whole app; use the centroid then
            try:
                pt = geometry.asPoint()
            except Exception:
                pt = geometry.centroid().asPoint()
            X, Y = pt.x(), pt.y()
        else:
            X = _attr("x_ukooa", "X")
            Y = _attr("y_ukooa", "Y")

        if X is not None and Y is not None:
            try:
                info.append("X/Y: %0.3f, %0.3f" % (float(X), float(Y)))
            except (TypeError, ValueError):
                info.append("X/Y: %s, %s" % (X, Y))

        if elev is not None:
            info.append("Elevation: %s" % elev)
        if code is not None:
            info.append("Code: %s" % code)

        # Always show the raw UKOOA record when available; this makes it
        # possible to verify the imported fields without opening the table.
        raw = _attr("raw")
        if raw is not None:
            info.append("Raw: %s" % raw)
        return "\n".join(info)


class RectSelectTool(QgsMapToolEmitPoint):
    """ Map tool to select a rectangular area by click-and-drag. Emits
    area_selected(QgsRectangle, ctrl_held) with the map-coordinates
    extent when the mouse button is released -- ctrl_held is whether
    the Ctrl key was held at that moment (used by Edit's Select Rect to
    know whether to keep the tool active for chaining more selections;
    ignored by callers -- like countInArea -- that only take the
    rect). """

    area_selected = pyqtSignal(QgsRectangle, bool)

    def __init__(self, canvas):
        self.canvas = canvas
        QgsMapToolEmitPoint.__init__(self, canvas)
        self.start_point = None
        self.rubberband = None

    def canvasPressEvent(self, e):
        self.start_point = self.toMapCoordinates(e.pos())
        if self.rubberband:
            self.rubberband.reset(QgsWkbTypes.PolygonGeometry)
        else:
            self.rubberband = QgsRubberBand(self.canvas, QgsWkbTypes.PolygonGeometry)
            self.rubberband.setColor(QColor(255, 0, 0, 60))
            self.rubberband.setWidth(1)

    def canvasMoveEvent(self, e):
        if self.start_point is None or self.rubberband is None:
            return
        current = self.toMapCoordinates(e.pos())
        self._updateRubberband(self.start_point, current)

    def canvasReleaseEvent(self, e):
        if self.start_point is None:
            return
        end_point = self.toMapCoordinates(e.pos())
        rect = QgsRectangle(self.start_point, end_point)
        if self.rubberband:
            self.rubberband.reset(QgsWkbTypes.PolygonGeometry)
        self.start_point = None
        ctrl_held = bool(e.modifiers() & Qt.ControlModifier)
        self.area_selected.emit(rect, ctrl_held)

    def _updateRubberband(self, p1, p2):
        points = [
            QgsPointXY(p1.x(), p1.y()),
            QgsPointXY(p2.x(), p1.y()),
            QgsPointXY(p2.x(), p2.y()),
            QgsPointXY(p1.x(), p2.y()),
            QgsPointXY(p1.x(), p1.y()),
        ]
        self.rubberband.setToGeometry(QgsGeometry.fromPolygonXY([points]), None)


class CircleSelectTool(QgsMapToolEmitPoint):
    """ Map tool to select a circular area by click-and-drag: press at
    the center, drag out to set the radius, release. Emits
    circle_selected(center, radius, ctrl_held) with the center
    (QgsPointXY) and radius (map units, float) -- the caller filters
    points by plain distance-from-center, same idea as RectSelectTool's
    rect.contains() but circular. ctrl_held mirrors RectSelectTool/
    PointPickTool (used by Edit's Select to know whether to keep the
    tool active for chaining more selections). """

    circle_selected = pyqtSignal(QgsPointXY, float, bool)

    def __init__(self, canvas):
        self.canvas = canvas
        QgsMapToolEmitPoint.__init__(self, canvas)
        self.center = None
        self.rubberband = None

    def canvasPressEvent(self, e):
        self.center = self.toMapCoordinates(e.pos())
        if self.rubberband:
            self.rubberband.reset(QgsWkbTypes.PolygonGeometry)
        else:
            self.rubberband = QgsRubberBand(self.canvas, QgsWkbTypes.PolygonGeometry)
            self.rubberband.setColor(QColor(255, 0, 0, 60))
            self.rubberband.setWidth(1)

    def canvasMoveEvent(self, e):
        if self.center is None or self.rubberband is None:
            return
        current = self.toMapCoordinates(e.pos())
        radius = math.hypot(current.x() - self.center.x(), current.y() - self.center.y())
        self._updateRubberband(radius)

    def canvasReleaseEvent(self, e):
        if self.center is None:
            return
        current = self.toMapCoordinates(e.pos())
        radius = math.hypot(current.x() - self.center.x(), current.y() - self.center.y())
        if self.rubberband:
            self.rubberband.reset(QgsWkbTypes.PolygonGeometry)
        center = self.center
        self.center = None
        ctrl_held = bool(e.modifiers() & Qt.ControlModifier)
        self.circle_selected.emit(center, radius, ctrl_held)

    def _updateRubberband(self, radius):
        n = 48
        points = [
            QgsPointXY(self.center.x() + radius * math.cos(2 * math.pi * i / n),
                       self.center.y() + radius * math.sin(2 * math.pi * i / n))
            for i in range(n + 1)
        ]
        self.rubberband.setToGeometry(QgsGeometry.fromPolygonXY([points]), None)


class PolygonDrawTool(QgsMapToolEmitPoint):
    """ Map tool to draw a free polygon: each left click adds a vertex
    (the rubber band follows the mouse to the next one); right click,
    double click or Enter closes it, Backspace removes the last vertex,
    Esc cancels. Emits polygon_drawn(QgsGeometry) with the closed
    polygon (needs at least 3 distinct vertices). """

    polygon_drawn = pyqtSignal(QgsGeometry)

    def __init__(self, canvas):
        self.canvas = canvas
        QgsMapToolEmitPoint.__init__(self, canvas)
        self.points = []
        self.rubberband = None

    def _rb(self):
        if self.rubberband is None:
            self.rubberband = QgsRubberBand(self.canvas, QgsWkbTypes.PolygonGeometry)
            self.rubberband.setColor(QColor(255, 0, 0, 60))
            self.rubberband.setStrokeColor(QColor(255, 0, 0, 200))
            self.rubberband.setWidth(1)
        return self.rubberband

    def _reset(self):
        self.points = []
        if self.rubberband:
            self.rubberband.reset(QgsWkbTypes.PolygonGeometry)

    def _update(self, floating=None):
        pts = list(self.points) + ([floating] if floating is not None else [])
        if not pts:
            self._rb().reset(QgsWkbTypes.PolygonGeometry)
            return
        self._rb().setToGeometry(QgsGeometry.fromPolygonXY([pts + [pts[0]]]), None)

    def _finish(self):
        pts = []
        for p in self.points:          # drop repeated clicks on the same spot
            if not pts or (p.x(), p.y()) != (pts[-1].x(), pts[-1].y()):
                pts.append(p)
        self._reset()
        if len(pts) >= 3:
            self.polygon_drawn.emit(QgsGeometry.fromPolygonXY([pts + [pts[0]]]))

    def canvasPressEvent(self, e):
        if e.button() == Qt.RightButton:
            self._finish()
        elif e.button() == Qt.LeftButton:
            self.points.append(self.toMapCoordinates(e.pos()))
            self._update()

    def canvasDoubleClickEvent(self, e):
        # the first click of the double click already added this vertex
        self._finish()

    def canvasMoveEvent(self, e):
        if self.points:
            self._update(self.toMapCoordinates(e.pos()))

    def keyPressEvent(self, e):
        if e.key() == Qt.Key_Escape:
            self._reset()
        elif e.key() in (Qt.Key_Backspace, Qt.Key_Delete):
            if self.points:
                self.points.pop()
                self._update()
        elif e.key() in (Qt.Key_Return, Qt.Key_Enter):
            self._finish()
        else:
            e.ignore()

    def deactivate(self):
        self._reset()
        QgsMapToolEmitPoint.deactivate(self)


class PointPickTool(QgsMapToolEmitPoint):
    """ Map tool to pick the single closest point feature to a click, on
    a given layer (set via setLayer() before use) -- used by Edit's
    "Select Point" mode to toggle points in/out of a running selection
    one at a time (the toggling itself happens in the slot connected to
    point_picked; this tool just reports which feature, if any, was
    close enough to the click).

    Picking is a nearest-feature search, with a pixel-tolerance cutoff
    -- converted to map units from the canvas's current scale -- so a
    click far from any point picks nothing instead of always grabbing
    the nearest one. The search itself is pre-filtered to the small
    bounding box around the click (+/- tol) using a QgsSpatialIndex
    (a real in-memory R-tree, built once per layer and cached -- see
    setLayer/_spatialIndex) instead of scanning every feature in the
    layer -- important on a big shots layer (tens of thousands of
    points), where a full per-click scan was the main reason
    single-point selection felt slow. A plain QgsFeatureRequest.
    setFilterRect() alone turned out to still cost roughly O(total
    features) in practice for this app's delimited-text layers, so the
    index is built and owned here rather than relied on from the
    provider. """

    # emits (picked feature's fid, or None; whether Ctrl was held) --
    # ctrl_held is used by Edit's Select Pt to know whether to keep the
    # tool active for picking more points in a row
    point_picked = pyqtSignal(object, bool)

    PICK_TOLERANCE_PX = 10

    def __init__(self, canvas):
        self.canvas = canvas
        QgsMapToolEmitPoint.__init__(self, canvas)
        self.layer = None
        self._index = None

    def setLayer(self, layer):
        # Rebuild the cached index only when the layer object actually
        # changes (Delete/Move/Undo/reload always hand in a brand-new
        # QgsVectorLayer even when the name is unchanged, and Edit's
        # Active Layer switch calls setLayer with a different layer) --
        # calling setLayer again with the SAME layer object (e.g. Edit's
        # Select re-picking Point mode without anything having changed)
        # keeps the existing index instead of rebuilding for nothing.
        if layer is not self.layer:
            self._index = None
        self.layer = layer

    def canvasReleaseEvent(self, e):
        ctrl_held = bool(e.modifiers() & Qt.ControlModifier)
        if self.layer is None or not self.layer.isValid():
            self.point_picked.emit(None, ctrl_held)
            return
        click_pt = self.toMapCoordinates(e.pos())
        tol = self.PICK_TOLERANCE_PX * self.canvas.mapUnitsPerPixel()

        if self._index is None:
            index = QgsSpatialIndex()
            for f in self.layer.getFeatures():
                geom = f.geometry()
                if geom and not geom.isEmpty():
                    index.insertFeature(f)
            self._index = index

        bbox = QgsRectangle(click_pt.x() - tol, click_pt.y() - tol,
                             click_pt.x() + tol, click_pt.y() + tol)
        candidate_ids = self._index.intersects(bbox)

        best_fid = None
        best_dist = None
        if not candidate_ids:
            self.point_picked.emit(None, ctrl_held)
            return
        request = QgsFeatureRequest().setFilterFids(candidate_ids)
        for feat in self.layer.getFeatures(request):
            geom = feat.geometry()
            if not geom or geom.isEmpty():
                continue
            pt = geom.asPoint()
            d = math.hypot(pt.x() - click_pt.x(), pt.y() - click_pt.y())
            if d <= tol and (best_dist is None or d < best_dist):
                best_dist = d
                best_fid = feat.id()
        self.point_picked.emit(best_fid, ctrl_held)


class MoveSelectionTool(QgsMapToolEmitPoint):
    """ Map tool to move a set of points by click-and-drag, used by
    Edit's "Move Selected" mode. The drag does NOT need to start
    exactly on one of the points -- press anywhere on the canvas, drag,
    release: the drag's map-coordinate delta (dx, dy) is what gets
    applied (by the caller, via move_complete) to every point that was
    given to setPoints() beforehand. A live rubber-band preview (the
    given points, offset by the drag so far) is shown while dragging,
    so the user sees the move before committing it on release. """

    move_complete = pyqtSignal(float, float)

    def __init__(self, canvas):
        self.canvas = canvas
        QgsMapToolEmitPoint.__init__(self, canvas)
        self.start_point = None
        self.points = []          # QgsPointXY, the selection's positions when the drag started
        self.rubberband = None

    def setPoints(self, points):
        self.points = points

    def canvasPressEvent(self, e):
        if not self.points:
            return
        self.start_point = self.toMapCoordinates(e.pos())
        if self.rubberband:
            self.rubberband.reset(QgsWkbTypes.PointGeometry)
        else:
            self.rubberband = QgsRubberBand(self.canvas, QgsWkbTypes.PointGeometry)
            self.rubberband.setColor(QColor(255, 140, 0))
            self.rubberband.setIconSize(12)

    def canvasMoveEvent(self, e):
        if self.start_point is None or not self.points:
            return
        current = self.toMapCoordinates(e.pos())
        dx = current.x() - self.start_point.x()
        dy = current.y() - self.start_point.y()
        self.rubberband.reset(QgsWkbTypes.PointGeometry)
        # Same batching as the Edit selection highlight (mapMenu.py's
        # _refreshEditSelectionHighlight): doUpdate=True on every point
        # forces a repaint per point, which -- called on every mouse-move
        # while dragging a big selection -- made the drag preview crawl.
        # Only the last point needs to trigger the repaint.
        n = len(self.points)
        for i, p in enumerate(self.points):
            self.rubberband.addPoint(QgsPointXY(p.x() + dx, p.y() + dy), i == n - 1)

    def canvasReleaseEvent(self, e):
        if self.start_point is None:
            return
        current = self.toMapCoordinates(e.pos())
        dx = current.x() - self.start_point.x()
        dy = current.y() - self.start_point.y()
        if self.rubberband:
            self.rubberband.reset(QgsWkbTypes.PointGeometry)
        self.start_point = None
        if abs(dx) > 1e-9 or abs(dy) > 1e-9:
            self.move_complete.emit(dx, dy)
