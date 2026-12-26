#!/usr/bin/env bash
set -euo pipefail
L="${1:?}"; a="${2:?}"; b="${3:?}"; g="${4:?}"; sk="${5:?}"
cd "${ORDER19_WORK:?}"
src="${ORDER19_SOURCE:?}"
stem="runs/L$L-$a"
[[ -f "$stem.done" ]] && sha256sum --quiet -c "$stem.sha256" && exit 0
if (( $(df -Pk . | awk 'NR==2{print $4}') < 3145728 )); then echo DISK-BUDGET >&2; exit 3; fi
if (( $(awk '/MemAvailable/{print $2}' /proc/meminfo) < 1572864 )); then echo MEMORY-BUDGET >&2; exit 4; fi
"$src/bin-cold/leaf-$L" "$sk" 36 > "$stem.raw" 2> "$stem.coarse.log"
"$src/bin/score-$L" "$sk" "$stem.raw" > "$stem.score" 2> "$stem.score.log"
"$src/bin/hall-$L" "$sk" "$stem.score" > "$stem.hall" 2> "$stem.hall.log"
open_num="$(wc -l <"$stem.hall")"
printf 'l=%s start=%s stop=%s grouped=%s after_hall=%s\n' "$L" "$a" "$b" "$g" "$open_num" > "$stem.meta"
if (( open_num > 25000 )); then echo "ADAPTIVE-BUDGET raw=$open_num" > "$stem.deferred"
else
  if ! KERNEL="$src/../adaptive15.js" SKEL="$sk" SKCOUNT="$((b-a))" SEATS=36 MAX=6 WIDTHS=3,4,5,6 IN="$stem.hall" OUT="$stem.open" \
     timeout 480s node --max-old-space-size=1000 "$src/adaptive19-cold.js" > "$stem.ada.log" 2> "$stem.ada.progress"; then
     echo ADAPTIVE-TIMEOUT-OR-ERROR > "$stem.deferred"
  fi
fi
files=("$sk" "$stem.raw" "$stem.coarse.log" "$stem.score" "$stem.score.log" "$stem.hall" "$stem.hall.log" "$stem.meta")
if [[ -f "$stem.deferred" ]]; then files+=("$stem.deferred");else files+=("$stem.ada.log" "$stem.open");fi
sha256sum "${files[@]}" > "$stem.sha256.tmp"
mv "$stem.sha256.tmp" "$stem.sha256"
printf 'L%s %s %s\n' "$L" "$a" "$b" > "$stem.done"
