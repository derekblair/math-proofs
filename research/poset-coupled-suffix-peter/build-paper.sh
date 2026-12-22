#!/usr/bin/env bash
set -euo pipefail
paper_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd -- "$paper_dir/../.." && pwd)"
profile_dir="$repo_root/.verify-317/libreoffice-profile"
mkdir -p -- "$profile_dir"
libreoffice "-env:UserInstallation=file://$profile_dir" \
  --headless --nologo --norestore \
  --convert-to pdf:writer_pdf_Export --outdir "$paper_dir" "$paper_dir/paper.html"
test -s "$paper_dir/paper.pdf"
