#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
for i in onto tail; do
 (cd "$i"; sha256sum -c SOURCE.sha256; node control.js | diff - REPLAY.log)
done
echo 'exact onto-displacement and all-metabelian prefix/tail controls passed'
