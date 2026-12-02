#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
a=$(mktemp -d ./tailtest.XXXXXX)
b=$a/mid
c=$a/ref
d=$a/tail
./shard init 17 "$b" 32
for i in $(seq 0 31); do ./shard run 17 "$b" "$i" 200 >/dev/null; done
cp -a "$b" "$c"
python3 tail.py init "$b" "$d"
if python3 tail.py audit "$b" "$d" --strict >/dev/null; then exit 1; else test $? -eq 2; fi
python3 driver.py "$c" --workers 4 --seconds 120 --budget 4000000
python3 driver.py "$d" --workers 4 --seconds 120 --budget 2000000
M=$(python3 snapshot.py "$c" --bin ./shard --strict | tail -1)
T=$(python3 tail.py audit "$b" "$d" --strict | tail -1)
echo "$M"
echo "$T"
for k in nodes leaves prep; do
 test "$(sed -E "s/.* $k=([0-9]+).*/\1/" <<<"$M")" = "$(sed -E "s/.* $k=([0-9]+).*/\1/" <<<"$T")"
done
echo "EXACT SPLIT CONTROL PASSED $a"
