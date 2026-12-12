#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
(cd envelope; python3 check.py |cmp - ENVELOPE.log; python3 triangulation.py |cmp - TRIANGULATION.log)
(cd barrier; python3 check.py |cmp - EXACT.log)
(cd double14; python3 check.py |cmp - EXACT.log)
echo ROOT-EG-T13-ENVELOPE-AND-BOTH-BARRIERS-PASS
