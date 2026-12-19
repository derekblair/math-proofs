#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
printf '%s\n' '4ee7ab57c4d76e6dfb161fbb52061d0f939e33b46866b471e4b4b7a4600c2b30  control.js' '7fa4e0c173fdfa88f215d478cda2eb6ff7ed6256f2340f73b75776685c2ff017  codegree-control.js' '7477fa983ef523a91ea3baf67f56ee0b8e690937fdb70ebe916b6b235de9b89d  CODEGREE.log' '55fd33c09de671903602c1f9add245e296025b724bda697a3f267187ee365463  roster.js' | sha256sum -c -
unset STATUS STATUS_SET SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL
env SKLOG=1 STATUS_SET=300,030,330 node control.js | diff -u LAST.log -
node roster.js < LAST.log | diff -u ROSTER.log -
node codegree-control.js | diff -u CODEGREE.log -
