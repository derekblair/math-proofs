#!/bin/bash
# (5,2) bands E <= 3 (K4D9W52.Le3) and E <= 4 (K4D9Y tree + Graph); serial devk.sh (c.sh gate/flock), RESUME (native)
cd /workspace/research/STRC6/k4d9/lean_probe
export RESUME=1
./devk.sh $(cat build52a_list.txt) && echo "52A ALL OK $(date)"
