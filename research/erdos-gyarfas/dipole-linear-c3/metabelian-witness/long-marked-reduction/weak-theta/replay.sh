#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 verify_weak_theta.py
python3 verify_handcuff_small.py
