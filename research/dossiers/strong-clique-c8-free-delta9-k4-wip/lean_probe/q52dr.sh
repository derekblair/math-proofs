#!/bin/bash
# q52dr: resume of q52d after the B7–B10 tab omega fix: RESUME=1 devk over build52_list.txt (built modules skipped). Appends to devk_52d.log.
cd /workspace/research/STRC6/k4d9/lean_probe
export RESUME=1
./devk.sh $(cat build52_list.txt) && echo "52D ALL OK $(date)" || echo "52D STOP $(date)"
