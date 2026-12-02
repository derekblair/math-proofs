#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
a=$(mktemp -d ./tailtest19.XXXXXX)
b=$a/mid
d=$a/tail
python3 snapshot.py control19 --bin ./shard --strict
cp -a control19 "$b"
rm "$b/cursors/46"
./shard run 19 "$b" 46 100000
python3 tail.py init "$b" "$d"
python3 driver.py "$d" --workers 2 --seconds 120 --budget 2000000
M=$(python3 snapshot.py control19 --bin ./shard --strict | tail -1)
T=$(python3 tail.py audit "$b" "$d" --strict | tail -1)
echo "$M"
echo "$T"
for k in nodes leaves prep; do
 test "$(sed -E "s/.* $k=([0-9]+).*/\1/" <<<"$M")" = "$(sed -E "s/.* $k=([0-9]+).*/\1/" <<<"$T")"
done
echo "EXACT SPLIT NONZERO-LEAF CONTROL PASSED $a"
