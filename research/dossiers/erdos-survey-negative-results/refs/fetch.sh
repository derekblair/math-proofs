#!/bin/bash
# [HP] polite read-only fetch of erdosproblems.com pages (1 req / 1.5 s)
cd /workspace/research/HIGHPROFILE/erdos/refs
while read n; do [ -s pages/$n.html ] && continue; curl -s -A "Mozilla/5.0 (research reader)" "https://www.erdosproblems.com/$n" -o pages/$n.html; sleep 1.5; done < open_ids.txt
echo DONE
