#!/bin/bash
# exp06 detached runner (restartable: resumes from the jsonl). Args: ORBITS D OUT TLIMIT
cd "$(dirname "$0")"
while true; do e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p'); [ -n "$e" ] && [ "$e" -ge 2000 ] && break; echo "gate eff=$e waiting"; sleep 30; done
echo "=== $(date '+%F %T %Z') start $*"; ulimit -v 1500000; nice -n 19 python3 -u satw.py "$@"; echo "=== $(date '+%F %T %Z') exit $?"
