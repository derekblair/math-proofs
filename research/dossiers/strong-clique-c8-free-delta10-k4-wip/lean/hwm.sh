#!/bin/bash
# poll VmHWM (kB) of the lean process(es) DESCENDED FROM $1 until $1 exits; print max.
# VERDICT5 E3 fix (2026-12-02): the old version matched any lean writing to /tmp/K4D10, so while our runner waited on the
# flock it recorded another module's VmHWM. Now only lean processes whose ancestor chain contains $1 are counted.
max=0; root=$1
desc(){ local p=$1; while [ -n "$p" ] && [ "$p" -gt 1 ]; do [ "$p" = "$root" ] && return 0
  p=$(awk '{print $4}' /proc/$p/stat 2>/dev/null); done; return 1; }
while kill -0 $root 2>/dev/null; do
  for p in $(pgrep -f "bin/lean "); do
    desc $p || continue
    h=$(awk '/VmHWM/{print $2}' /proc/$p/status 2>/dev/null); [ -n "$h" ] && [ "$h" -gt "$max" ] && max=$h
  done; sleep 0.2
done; echo "VmHWM_MiB=$((max/1024))"
