# Third-Party Notices and Data Attributions

The original code, documentation, and formal verification scripts authored by
Miguel Elías Flores are licensed under `LicenseRef-MITNC-1.0` (see `LICENSE`).
**No institutional endorsement** by ISAS/JAXA, NASA, UKSSDC, Ioffe Institute,
LVK/GWOSC, NIST, or any university is implied.

## External Software Dependencies (Not Redistributed in Binary Form)
- **Lean 4 (`v4.37.0-rc1`) & Mathlib4** — Apache License 2.0.
- **`python-atFunctions` (0.3.0; module `VERSION` 0.2.1)** — ISAS/JAXA DARTS.
- **HEASoft (`6.37.1` headers / `leapsec.fits`)** — NASA HEASARC.
- **Physika 0.2.0 (`voyager-so/physika`)** — MIT or Apache-2.0 (used only for illustrative
  3D rigid-body kinematics in the companion 30 s videos). Embedded component notices:

```
Physika includes Jolt Physics 5.7.0 (https://github.com/jrouwe/JoltPhysics), licensed under MIT.

Physika modifies PhysicsSystem.cpp for resolved CCD contact reporting,
ContactConstraintManager.cpp for solved contact impulses and support geometry,
EPAPenetrationDepth.h to stop expansion at floating-point precision,
MeshShape.cpp to bound compressed triangles and refine ray intersections, and
MotionProperties.cpp to accept positive principal moments at any scale.

Copyright 2021 Jorrit Rouwe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

Physika includes Manifold 3.5.5 (Apache-2.0). Its src/tri_dist.h
contains modified distance routines from NVIDIA PhysX.

BSD 3-Clause License

Copyright (c) 2008-2025, NVIDIA Corporation
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:

 * Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.

 * Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in the
   documentation and/or other materials provided with the distribution.

 * Neither the name of NVIDIA CORPORATION nor the names of its
   contributors may be used to endorse or promote products derived
   from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS "AS IS" AND ANY
EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR
PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR
CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,
EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,
PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR
PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY
OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

Physika includes xxHash 0.8.3 (https://github.com/Cyan4973/xxHash).
Header File
Copyright (C) 2012-2023 Yann Collet

BSD 2-Clause License (https://www.opensource.org/licenses/bsd-license.php)

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

* Redistributions of source code must retain the above copyright
notice, this list of conditions and the following disclaimer.
* Redistributions in binary form must reproduce the above
copyright notice, this list of conditions and the following disclaimer
in the documentation and/or other materials provided with the
distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

Physika uses yyjson 0.12.0 (https://github.com/ibireme/yyjson).

MIT License

Copyright (c) 2020 YaoYuan <ibireme@gmail.com>

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Physika includes intx 0.9.0 (https://github.com/chfast/intx).
Copyright 2019 Pawel Bylica. Licensed under the Apache License, Version 2.0.
```

- **HZV Universal Codec v2.0.0 (`Copyright 2026 Miguel Elías Flores`)** — **Apache License 2.0**
  (`HZ-Video + VIDA Forge v2.0 + ANTIVIDA + HZA2 Universal Audio`). Used to master and stress-test
  the vertical `9:16` Instagram Reel MP4 (`--preset instagram --profile master`). Note that
  lossy H.264/HZV delivery is explicitly reported as lossy (never claimed lossless). **No native
  binaries** (`.dll`, `.cubin`, `.ptx`, `.pyd`, `.exe`, `.so`, `.dylib`) or `.hzv` raw archives
  are redistributed in this release.

## Public Scientific Data Archives
- **NASA HEASARC / Fermi-GBM & Swift-BAT** — Public archival GRB products.
- **Konus-Wind (Ioffe Institute / NASA GCN)** — Public light curve archives.
- **ISAS/JAXA DARTS / Suzaku-WAM** — Public archival event and EHK/MKF metadata.
- **UKSSDC / Swift-XRT Light Curve Repository** — University of Leicester.
- **Gravitational Wave Open Science Center (GWOSC / LVK)** — CC-BY-4.0 / public strain.
- **NIST Bell-Test Dataset (Shalm et al.)** — Public U.S. government research data.
- **Sekatski et al. (Zenodo 7245446)** — Public quantum optics photon-counting records.
