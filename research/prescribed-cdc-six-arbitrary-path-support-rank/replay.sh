#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Partitions.lean | diff -u PARTITION-LEAN.log -
"${LEAN:-lean}" ScalarTwig.lean | diff -u SCALAR-TWIG-LEAN.log -
python3 support-control.py | diff -u SUPPORT.log -
echo 'Support-only marked-path rank controls verified'
