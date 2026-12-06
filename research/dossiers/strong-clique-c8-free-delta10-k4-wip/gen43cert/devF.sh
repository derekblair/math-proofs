#!/bin/bash
# Compile one K4D10F dev module (KGen + KGLow oleans) via cK.sh; prints errors. One Lean at a time (runner flock).
# native, Neon review pending.
cd /workspace/research/STRC6/k4d10/lean && NEED=1000 SETUP=1 KGN=1 KGL=1 ./cK.sh $1 > /tmp/K4D10/devF.out 2>&1
rg -v "^gate|linter|Hint|Omit it|^$|\[apply\]" /tmp/K4D10/devF.out | rg -B2 -A${3:-14} "error|rc=" | head -${2:-80}
