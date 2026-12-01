#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
node arithmetic.js >"$w/arithmetic.log"
cmp ARITHMETIC.log "$w/arithmetic.log"
python3 - "$w" <<'PY'
import pathlib,sys
p=pathlib.Path("refine-cap.js").read_text()
assert p.count("[3,4,5,6,7,8]")==1
pathlib.Path(sys.argv[1],"refine-seven.js").write_text(p.replace("[3,4,5,6,7,8]","[7]"))
PY
for row in '13 22 4 4' '12 20 4 5' '11 19 4 6'; do
 set -- $row
 node mask-cap.js "$1" "$2" "$3" "$4" --residue >"$w/roster"
 if node --jitless refine-cap.js "$2" <"$w/roster" >"$w/first.log"; then status=0; else status=$?; fi
 cmp "CAP$1.log" "$w/first.log"
 if [ "$1" -eq 13 ]; then
  test "$status" -eq 0
 else
  test "$status" -eq 1
  python3 - "$w" <<'PY'
import pathlib,sys,json
p=pathlib.Path(sys.argv[1])
r=json.loads((p/"first.log").read_text())
assert len(r["unresolved"])!=0 and len(r["unresolved"])==1
(p/"sole.json").write_text(json.dumps(r["unresolved"][0])+"\n")
PY
  node --jitless "$w/refine-seven.js" "$2" --wide <"$w/sole.json" >"$w/seven.log"
  cmp "CAP$1-SEVEN.log" "$w/seven.log"
 fi
 echo "Exact reduced branch cap order $1 in host $2: PASS"
done
