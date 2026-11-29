#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python3 - "$src/seven_matching_skeleton_degree7.cpp" <<'PY'
import sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
old = '  L.swap(D);'
assert s.count(old) == 1
add = """
  for (auto const& a : L) {
    std::cerr << m;
    for (int i=0;i<2*m;++i) std::cerr << ' ' << a[i];
    std::cerr << '\\n';
  }
"""
Path('skeleton.cpp').write_text(s.replace(old, old+add))
PY
cxx="${CXX:-c++}"
"$cxx" -std=c++17 -O3 skeleton.cpp -o skeleton
"$cxx" -std=c++17 -O3 "$src/matching-support/completions.cpp" -o completions
./skeleton > skeleton.log 2> banks.txt
./completions 4 < banks.txt > charts.txt 2> charts.log
grep -Fx 'total 103098 unique 2637' charts.log >&2
usage() { echo 'usage: replay-four-integrated-lean.sh LO HI [--emit]' >&2; exit 2; }
[[ $# == 2 || ( $# == 3 && "$3" == --emit ) ]] || usage
emit() {
  bash "$src/matching-support/replay-four-pilots-lean.sh" stock --emit
  for m in C8ShardedAtlas C8FastChartBank C8RegularPairedScopes C8PairedStockAnchor \
    C8RegularPairedData C8MatchingFourDispatch C8MatchingFourCoverage C8MatchingFourIdentity; do
    sed '/^import /d' "$src/$m.lean"
  done
  case "$1:$2" in
    0:288|288:576) ;; # Preserve the exact earlier checked inputs.
    *) sed '/^import /d' "$src/C8MatchingFourCheckedShard.lean" ;;
  esac
  python3 -B "$src/matching-support/emit_k4_integrated_shards.py" charts.txt "$1" "$2"
}
if [[ $# == 3 ]]; then
  emit "$1" "$2"
else
  if [[ "${LEAN:-lean}" == */* ]]; then lean_bin="$(realpath "$LEAN")"; else lean_bin="${LEAN:-lean}"; fi
  emit "$1" "$2" | "$lean_bin" --stdin
fi
