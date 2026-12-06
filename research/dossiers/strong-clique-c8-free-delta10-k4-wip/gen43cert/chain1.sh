#!/bin/bash
# wait for buildW, then build X (6,·) modules and both Graphs. native, Neon review pending.
G=/workspace/research/STRC6/k4d10/gen43cert
while pgrep -f "buildW.sh" >/dev/null; do sleep 20; done
cd $G && ./buildM.sh K4D10X.Defs K4D10X.Var @$G/../w60d10/S_MODULES.txt K4D10X.Graph K4D10W.Abs K4D10W.Graph
