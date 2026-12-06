#!/bin/bash
# one monitor entry: counts + procs + any failure lines, appended to LOG.md
cd /workspace/research/STRC6/k4d9/lean_probe
o=$(./mon2.sh | grep -v "build9 start" | grep -v "DONE Sat Dec  5 05:2" | tr '\n' ' ')
echo "$o"; echo "- monitor: $o" >> /workspace/research/LOG.md
