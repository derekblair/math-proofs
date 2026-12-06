#!/bin/bash
cd /workspace/research/STRC6/k4d9/lean_probe
echo "$(date +%H:%M) 55=$(grep -c '^rc=0' devk_B55.log) 52d=$(grep -c '^rc=0' devk_52d.log) B1=$(tail -1 build9_buildB1.log | cut -f1) mem=$(awk '/MemAvail/{print int($2/1024)}' /proc/meminfo)"
echo "procs: $(pgrep -f '[q]Pipe_v4.sh' | wc -l)pipe $(pgrep -f '[q]52dr.sh' | wc -l)q52d $(pgrep -f '[q]D6v3.sh' | wc -l)D6 $(pgrep -f '[q]L43.sh' | wc -l)L43 $(pgrep -f '[q]D5v4.sh' | wc -l)D5 $(pgrep -f '[q]Finalv4.sh' | wc -l)Fin $(pgrep -f "[b]uild9.sh" | wc -l)b9 $(pgrep -f "[q]D7b2.sh" | wc -l)D7b"
grep -hE "STOP|FAILED|DONE|gone|reemit" devk_B55.log ../nu3/q34/qPipe_v4.log qD6v3.log qL43.log qD5v4.log qFinalv4.log qD7b2.log 2>/dev/null | tail -4
grep -h "^rc=" devk_B55.log devk_52d.log | grep -v "^rc=0" | tail -2
grep -v $'\trc=0' build9_buildB1.log | tail -1 | cut -c1-100
tail -2 devk_52d.log | grep -iE "stop|fail|done"
