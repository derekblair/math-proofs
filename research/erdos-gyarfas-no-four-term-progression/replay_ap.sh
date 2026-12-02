#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 controls_ap.py
python3 ap_domains.py --raw > AP_RAW.replay
python3 ap_domains.py > AP_REMAIN.replay
cmp AP_RAW.replay AP_RAW.txt
cmp AP_REMAIN.replay AP_REMAIN.txt
python3 cover4fast.py < AP_REMAIN.replay |tee AP_COVER.replay
cmp AP_COVER.replay AP4FAST.log
python3 - <<'PY'
from pathlib import Path
S=Path('AP_COVER.replay').read_text().splitlines()
assert len(S)==13 and all(x.split()[-2]=='False' for x in S)
assert sum(int(x.split()[-1]) for x in S)==3032
print('All exact-four progressions excluded: 20 domains, 3,032 cover states')
PY
