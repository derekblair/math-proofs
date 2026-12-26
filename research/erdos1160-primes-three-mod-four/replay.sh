#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
(cd odd-order-of-two; sha256sum -c SOURCE.sha256)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 odd-order-of-two/small-c.py >"$d/small"
diff -u odd-order-of-two/SMALL-C.log "$d/small"
node odd-order-of-two/finite.js >"$d/odd"
python3 odd-order-of-two/tail.py >>"$d/odd"
diff -u odd-order-of-two/REPLAY.log "$d/odd"
node finite.js >"$d/all"
diff -u REPLAY.log "$d/all"
echo ERDOS1160-PRIMES-THREE-MOD-FOUR-REPLAY-PASS
