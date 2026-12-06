#!/bin/bash
# rebuild K4D9U3 after uv-range fix (NU^2 = 9 pair bits), after the K4D9Q queue (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "qbuild.sh" >/dev/null || pgrep -f "devk_full.sh K4D9Q" >/dev/null; do sleep 30; done
./devk_full.sh K4D9U3.Check K4D9U3.Cert K4D9U3.PathSpec K4D9U3.Bits K4D9U3.TabSpec K4D9U3.UpSpec K4D9U3.CertX K4D9U3.WFB K4D9U3.CtxT K4D9U3.UPathG K4D9U3.UPathS K4D9U3.World K4D9U3.WF K4D9U3.R1 K4D9U3.W K4D9U3.Count K4D9U3.Sound K4D9U3.QH K4D9U3.R6 K4D9U3.R6B K4D9U3.Box K4D9U3.Aut
