def Map(app):
    from mapMenu import MainWindow

    # GNOME on Wayland ignores the window icon set by the program: the
    # taskbar/Alt-Tab icon comes from the .desktop launcher whose name
    # matches this id (~/.local/share/applications/obn-design.desktop).
    # MainWindow keeps that launcher's Icon= line in step with the
    # "icon" key of the params/project JSON (see _syncDesktopIcon).
    app.setDesktopFileName('obn-design')

    # set up QGIS
    app.setPrefixPath("/usr", True)
    app.initQgis()

    # set the main window and show it (maximized: uses the whole screen)
    mw = MainWindow()
    mw.showMaximized()
    app.exec_()
