#!/bin/bash
# Round 39: try branching priorities on the hard IP certificates (sb model, 20k cap), sequential, 1 CPU.
for pr in lnze enzl nlze; do
  for i in 177 63; do
    prlimit --as=3000000000 env SB=1 PRIO=$pr ONLY=$i OMP_NUM_THREADS=1 /var/tmp/e934/venv_opt/bin/python prove37.py ip 0 0 20000 2>&1 | sed "s/^/$pr /"
  done
done
