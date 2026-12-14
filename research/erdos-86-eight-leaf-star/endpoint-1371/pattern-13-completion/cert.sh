#!/usr/bin/env bash
set -eu
kind="$1"; m="$2"; tag="$3"; l="proof/$kind-$m-$tag"
args=(--mod4 --direct-count "--internal=$m")
case "$kind" in
 touch) args+=("--touch=$tag");;
 bridge) args+=("--bridges=$tag");;
 exts) args+=("--bridges=$tag" --extensions);;
 contact) args+=(--bridges=0 "--contacts=$tag");;
 isolated) args+=(--bridges=0 --contacts=0 --isolated-extensions);;
 anycontact) args+=(--bridges=0 "--one-contact=$tag");;
 *) exit 2;;
esac
rm -f -- "$l.verify"
python3 geom13_14.py "$l.cnf" 4 13 "${args[@]}" >"$l.generate"
set +e
"${CADICAL:-cadical}" --lrat --no-binary "$l.cnf" "$l.lrat" >"$l.log"
code="$?"
set -e
echo "$code" >"$l.rc"
if [[ "$code" == 20 ]]; then python3 verify_lrat.py "$l.cnf" "$l.lrat" >"$l.verify";else rm -f "$l.lrat"; exit 1;fi
