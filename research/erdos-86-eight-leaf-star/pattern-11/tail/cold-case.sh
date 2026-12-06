#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sector="$1"; shift
common=(--mod4 --direct-count)
case "$sector" in
 p8)
  mode="$1"; i="$2"; tag="$3"
  args=(4 11 "${common[@]}" "--near-origin=$i" --origin-component-extensions=8)
  if [[ "$mode" = size ]];then args+=("--component-size=$tag"); l="size-$i-8-$tag"
  else args+=(--component-size=5 "--component-sig=$tag"); l="sig-$i-${tag//,/-}";fi;;
 p6)
  i="$1"; s="$2"; d="$3"; expect="$4"; l="p6-$i-${s//,/-}-d${d//,/-}"
  args=(4 11 "${common[@]}" "--near-origin=$i" --origin-component-extensions=6 "--component-sig=$s" "--root-degree=$d");;
 contact)
  [[ "$*" == 71 || "$*" == 77 ]]
  l="contact-1-$1"
  args=(4 11 "${common[@]}" --near-origin=1 "--origin-contact=$1");;
 *) exit 2;;
esac
mkdir -p proof
l="proof/$l"
python3 geom13_14.py "$l.cnf" "${args[@]}" >"$l.census"
if [[ "$sector" = p6 ]];then grep -q "^extension census $expect " "$l.census";fi
set +e
"$CADICAL" --no-binary --lrat "$l.cnf" "$l.lrat.gz" >"$l.log" 2>"$l.stderr"
code="$?"
set -e
printf '%s\n' "$code" >"$l.rc"
test "$code" = 20
gzip -cd "$l.lrat.gz" | ./rup "$l.cnf" >"$l.verify"
grep -q '^verified RUP additions ' "$l.verify"
if [[ "$l" == proof/size-1-8-4 || "$l" == proof/p6-1-2-4-0-1-3-3-3-4-d1-4 || "$l" == proof/contact-1-77 ]];then
 python3 verify_lrat.py "$l.cnf" "$l.lrat.gz" >"$l.python-verify"
 test "$(cat "$l.verify")" = "$(cut -d' ' -f2- "$l.python-verify")"
fi
sha256sum "$l.cnf" >"$l.fresh.sha256"
gzip -cd "$l.lrat.gz"|sha256sum|sed "s@ -\$@ $l.lrat@" >>"$l.fresh.sha256"
rm -f -- "$l.cnf" "$l.lrat.gz"
