#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cd "$d"
python3 emit-lean-transfer.py > "$t/BandedTransferCertificate.lean"
cmp BandedTransferCertificate.lean "$t/BandedTransferCertificate.lean"
python3 fixed-transfer.py 40
cd -P "$OLDPWD"
lake env lean --version
lake env lean --root="$d" "$d/BandedTransferCertificate.lean"
