#!/bin/bash
# K4D9 build queue (native): waits for the running build9.sh to exit, then runs build9.sh on each list file named in
# queue9.txt (one per line), in order, skipping lists already marked done in queue9.done. Restartable. One Lean at a time
# (build9.sh -> c.sh). Never edit while running (atomic mv).
P=/workspace/research/STRC6/k4d9/lean_probe; cd $P
while pgrep -f "build9.sh" > /dev/null; do sleep 30; done
while read -r L; do
  [ -z "$L" ] && continue
  grep -qx "$L" queue9.done 2>/dev/null && continue
  ./build9.sh $P/$L $P/build9_${L%_list.txt}.log || { echo "$(date '+%F %T %Z') STOP $L" >> queue9.done.log; exit 1; }
  echo "$L" >> queue9.done; echo "$(date '+%F %T %Z') done $L" >> queue9.done.log
done < queue9.txt
