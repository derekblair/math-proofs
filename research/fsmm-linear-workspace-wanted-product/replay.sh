#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$dir"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 lazy.py
python3 integrated.py
python3 adjoint.py
