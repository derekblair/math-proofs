#!/bin/bash
# poll VmHWM (kB) of lean processes writing to /tmp/K4D10 until $1 exits; print max
max=0
while kill -0 $1 2>/dev/null; do
  for p in $(pgrep -f "bin/lean -R . -o /tmp/K4D10"); do
    h=$(awk '/VmHWM/{print $2}' /proc/$p/status 2>/dev/null); [ -n "$h" ] && [ "$h" -gt "$max" ] && max=$h
  done; sleep 0.2
done; echo "VmHWM_MiB=$((max/1024))"
