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
python3 geom13_14.py "$l.cnf" "${args[@]}" | tee "$l.census"
if [[ "$sector" = p6 ]];then grep -q "^extension census $expect " "$l.census";fi
if [[ "${GENERATE_ONLY:-0}" != 1 ]];then
 set +e
 "${CADICAL:-cadical}" --no-binary --lrat "$l.cnf" "$l.lrat.gz" >"$l.log"
 code="$?"
 set -e
 test "$code" = 20
 python3 verify_lrat.py "$l.cnf" "$l.lrat.gz" | tee "$l.verify"
 gzip -cd "$l.lrat.gz"|sha256sum|sed "s@ -\$@ $l.lrat@" >"$l.recovered.sha256"
fi
sha256sum "$l.cnf" >>"$l.recovered.sha256"
if [[ "${KEEP_GENERATED:-0}" != 1 ]];then rm -f -- "$l.cnf" "$l.lrat.gz"; fi
