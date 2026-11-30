#!/bin/sh
set -eu
cd "$(dirname "$0")"
for m in controls ring2 ring extreme2 extreme3 packing; do python3 "$m.py";done
