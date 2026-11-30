#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]; cat=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
printf '%s  %s\n' 223aed0affa3e5e5084c17cfa982d0b89f26a2dfad7c0da78c2d1050f9fd2a05 "$cat" | sha256sum -c -
python3 vertical-bridge.py "$cat" | diff -u VERTICAL-BRIDGE.log -
"${LEAN:-lean}" VerticalBridge.lean | diff -u VERTICAL-BRIDGE-LEAN.log -
echo 'Two V lines: local geometry, projected bits and literal controls verified'
