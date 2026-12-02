#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
dest="${1:?use a new scratch directory}"
mkdir -p "$dest"; dest="$(cd "$dest" && pwd)"
export LC_ALL=C
cd "$src"
sha256sum --quiet -c PREDECESSOR-REPLAY.sha256
python3 census19.py > "$dest/SIGNED-INDEPENDENT19.log"
cmp "$dest/SIGNED-INDEPENDENT19.log" CENSUS19.log
bash start19-prep.sh "$dest"
bash start19-branches.sh "$dest" "$src/ORDER18-COLD.log"
for d in "$dest"/runs/*.deferred; do
  [[ -f "$d" ]] || continue
  stem="${d##*/}"; stem="${stem#L}"; stem="${stem%.deferred}"
  l="${stem%-*}"; a="${stem#*-}"
  bash resolve-deferred19.sh "$dest" "$l" "$a"
done
python3 verify19-prefix.py "$dest" > "$dest/VERIFIED-PREFIX.log"
cmp "$dest/VERIFIED-PREFIX.log" EXPECTED-PREFIX.log
bash narrow19.sh "$dest" 7 > "$dest/VERIFIED-WIDTH7.log"
cmp "$dest/VERIFIED-WIDTH7.log" EXPECTED-WIDTH7.log
python3 check-last19.py "$dest" > "$dest/VERIFIED-TERMINALS.log"
cmp "$dest/VERIFIED-TERMINALS.log" LAST19-ROWS.log
bash narrow19.sh "$dest" 8 > "$dest/VERIFIED-WIDTH8.log"
cmp "$dest/VERIFIED-WIDTH8.log" EXPECTED-WIDTH8.log
test ! -s "$dest/NARROW8-OPEN.ndjson"
cd "$dest"
sha256sum --quiet -c "$src/EXPECTED-INPUTS19.sha256"
sha256sum --quiet -c "$src/EXPECTED-OUTPUTS19.sha256"
echo 'ORDER19-HOST36 PRIMARY CERTIFICATES REPLAYED'
