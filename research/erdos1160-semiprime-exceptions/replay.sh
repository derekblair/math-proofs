#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
(
 cd soluble
 sha256sum -c SOURCE.sha256
 node tiny15.js; node tiny21.js
 node finite15.js; node finite21.js
 python3 tail15.py; python3 tail21.py; python3 mesh.py
)
(
 cd nonsoluble-class2
 sha256sum -c SOURCE.sha256
 x=$(mktemp)
 trap 'rm -f "$x"' EXIT HUP INT TERM
 node control.js > "$x"
 cmp "$x" REPLAY.log
 cat "$x"
)
