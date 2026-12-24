# `python-atFunctions` Read-Only Adapter

This folder contains the pure-Python read-only adapter used to validate Earth occultation
and elevation angles for `Fermi/GBM`, `Swift/BAT`, `Konus-Wind`, and `Suzaku/WAM`.

**Third-party binaries are NOT redistributed here.** Install `python-atFunctions` (0.3.0)
and `leapsec.fits` from ISAS/JAXA DARTS and NASA HEASARC:
- https://darts.isas.jaxa.jp/software/python-atFunctions
- https://heasarc.gsfc.nasa.gov/lheasoft/

Set `HEADAS` to your HEASoft core directory containing `refdata/leapsec.fits`, and add your
`python-atFunctions` build directory to `PYTHONPATH`.
