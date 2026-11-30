#!/bin/sh
set -eu
cd "$(dirname "$0")"
for b in 1940 2956 4920 5010 6324 6801 6921 13571 14467; do
    echo "mask $b"
    python3 distinct.py "$b" --skeletons 2>&1
done
