#!/bin/bash
# Compile one extra KGLow module from lean/kglow_src into /tmp/K4D10/kglow_olean (KGen oleans on the path). native.
L=/workspace/research/STRC6/k4d10/lean
NEED=1000 SETUP=1 KGN=1 SRC=$L/kglow_src ODIR=/tmp/K4D10/kglow_olean $L/cK.sh KGLow.$1 > /tmp/K4D10/devKG_$1.out 2>&1
rg -v "^gate|linter|Hint|^$" /tmp/K4D10/devKG_$1.out | rg -B2 -A12 "error|rc=|VmHWM" | head -60
