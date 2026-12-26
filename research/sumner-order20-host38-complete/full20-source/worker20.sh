#!/usr/bin/env bash
set -euo pipefail
src="${N20_SOURCE:?}"; data="${N20_WORK:?}"; mode="${N20_MODE:-batch}"; rev="${N20_REV:?}"
L="${1:?}"; a="${2:?}"; b="${3:?}"; g="${4:?}"; sk="${5:?}"
cd "$data"; D="runs/L$L-$a"
mkdir -p "$D"
exec 9>"$D/owner.lock"; flock -n -x 9 || { echo "already owned $D" >&2; exit 3; }
if [[ -f "$D/manifest.json" ]]; then
 python3 "$src/commit20.py" resume "$D" "$L" "$a" "$b" "$g" "$sk" "$rev" "$mode"
 exit 0
fi
if (( $(df -Pk . | awk 'NR==2{print $4}') < 3145728 )); then echo "DISK BUDGET $D" >&2; exit 5; fi
if (( $(awk '/MemAvailable/{print $2}' /proc/meminfo) < 2097152 )); then echo "RAM BUDGET $D" >&2;exit 6;fi
bounded() {
 local cap="$1"; shift
 local remain="$(( ${N20_DEADLINE:?} - $(date +%s) ))"
 (( remain>0 )) || return 124
 if (( remain<cap )); then cap="$remain"; fi
 timeout "${cap}s" "$@"
}
bounded 180 python3 "$src/measure.py" streamed-prefix python3 "$src/stream-full20.py" "$L" "$sk" "$D" "$src/bin" "$mode" \
  > "$D/stream.json" 2> "$D/stream.time"
bounded 180 "$src/bin/deadline-$L" "$sk" "$D/$L.hall" > "$D/narrow.txt" 2> "$D/enhanced.log"
if (( $(wc -l <"$D/narrow.txt")>25000 ));then
 printf '%s\n' 'width6 raw cap 25000: preserve exact range and split later' > "$D/deferred.txt"
 python3 "$src/commit20.py" deferred "$D" "$L" "$a" "$b" "$g" "$sk" "$rev" "$mode"
 exit 0
fi
dr=adaptive20.js; [[ "$mode" == cold ]] && dr=adaptive20-cold.js
if ! KERNEL="$src/adaptive15.js" SKEL="$sk" SKCOUNT="$((b-a))" SEATS=38 MAX=6 WIDTHS=3,4,5,6 IN="$D/narrow.txt" OUT="$D/open.ndjson" \
 bounded 600 python3 "$src/measure.py" actual-width6 node --max-old-space-size=1000 "$src/$dr" >"$D/adaptive.log" 2>"$D/adaptive.time";then
 printf '%s\n' 'width6 error/timeout: no certificate claimed' > "$D/deferred.txt"
 python3 "$src/commit20.py" deferred "$D" "$L" "$a" "$b" "$g" "$sk" "$rev" "$mode"
 exit 0
fi
python3 "$src/commit20.py" commit "$D" "$L" "$a" "$b" "$g" "$sk" "$rev" "$mode"
