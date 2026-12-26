#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=../sumner-deficit17-order28-high-inward
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
python3 - "$src" "$w" <<'PY'
import pathlib,sys
s=pathlib.Path(sys.argv[1],"refine-cap.js").read_text()
assert s.count("[3,4,5,6,7,8]")==1
pathlib.Path(sys.argv[2],"seven.js").write_text(s.replace("[3,4,5,6,7,8]","[7]"))
PY
for row in '12 21 6 10' '13 23 5 11'; do
 set -- $row
 node "$src/mask-cap.js" "$1" "$2" "$3" "$4" --residue >"$w/r"
 if node --jitless "$src/refine-cap.js" "$2" <"$w/r" >"$w/first"; then status=0; else status=$?; fi
 test "$status" -eq 1
 python3 - "$w" <<'PY'
import pathlib,sys,json
p=pathlib.Path(sys.argv[1])
rows=json.loads((p/"first").read_text())["unresolved"]
(p/"rows.ndjson").write_text("".join(json.dumps(r)+"\n" for r in rows))
PY
 if node --jitless "$w/seven.js" "$2" --wide <"$w/rows.ndjson" >"$w/last"; then status=0; else status=$?; fi
 test "$status" -eq 1
 python3 - "$w" "$1" <<'PY'
import pathlib,sys,json
p=pathlib.Path(sys.argv[1])
key=sys.argv[2]
assert json.loads((p/"last").read_text())==json.loads(pathlib.Path("cap"+key+"-width7.json").read_text())
print("EXACT REMAINING BRANCH ROSTER "+key+": PASS")
PY
done
