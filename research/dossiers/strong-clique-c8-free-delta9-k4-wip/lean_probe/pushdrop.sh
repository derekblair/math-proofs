#!/bin/bash
# pushdrop <waitpattern> <log> <AxModule> <msg>: when the waited job ends and <log> shows rc=0 for <AxModule> (axiom audit
# passed: standard axioms only), sync to the draft PR and push (draft, never merge); record in LOG.md
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "$1" >/dev/null; do sleep 60; done
if grep -q "^rc=0 $3\$" "$2"; then
  out=$(bash ../sync_pr.sh "$4" 2>&1 | tail -3)
  echo "- $(date '+%H:%M') PUSHDROP $3: $out" >> /workspace/research/LOG.md; echo "$out"
else echo "- $(date '+%H:%M') PUSHDROP $3: not built, no push" >> /workspace/research/LOG.md; fi
