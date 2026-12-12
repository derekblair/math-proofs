#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mode="${1:-}"
case "$mode" in atlas[0-9]|atlas1[0-4]|exception[0-4]) ;; *) exit 2;; esac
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
emit() {
  bash "$src/matching-support/replay-four-pilots-lean.sh" stock --emit
  if [[ "$mode" == atlas* ]]; then
    for m in C8ShardedAtlas C8FastChartBank C8MatchingFourAtlasCore C8MatchingFourAssemble; do
      sed '/^import /d' "$src/$m.lean"
    done
    "$cxx" -std=c++17 -O3 "$src/matching-support/export_atlas_cover.cpp" -o export_atlas
    ./export_atlas 4 charts.txt < banks.txt > atlas.cert
    python3 -B "$src/matching-support/emit_tree_atlas.py" 4 "${mode#atlas}" --limit 120 \
      --seeds banks.txt --charts charts.txt --cert atlas.cert
  else
    for m in C8SingletonCharge C8FixedContactDual C8SingleExteriorDual C8PairedCoverReplay C8RegularPairedScopes; do
      sed '/^import /d' "$src/$m.lean"
    done
    python3 -B "$src/matching-support/k4_pair_branch.py" charts.txt branches.json >&2
    cat "$src/C8MatchingFourForced286.inc"
    chosen_scopes() {
      case "$mode" in
        exception0) printf '%s\n' '1 6' '1 7' '1 8' '2 6' '2 7' '286 6' ;;
        exception1) printf '%s\n' '557 6' '557 7' '557 8' '690 6' '690 7' '690 8' '691 6' '691 7' '691 8' ;;
        exception2) printf '%s\n' '704 6' '704 7' '704 8' '1717 6' '1717 7' '1717 8' ;;
        exception3) printf '%s\n' '1772 6' '1772 7' '1821 6' '1860 6' '1860 7' '1860 8' ;;
        exception4) printf '%s\n' '2342 6' '2571 6' '2621 6' '2621 7' '2625 6' '2625 7' ;;
      esac
    }
    while read -r row cap; do
      python3 -B "$src/matching-support/emit_k4_early_lean.py" charts.txt branches.json "$row" "$cap"
    done < <(chosen_scopes)
  fi
}
case "$#" in
  1)
    if [[ "${LEAN:-lean}" == */* ]]; then lean_bin="$(realpath "$LEAN")"; else lean_bin="${LEAN:-lean}"; fi
    emit | "$lean_bin" --stdin ;;
  2) [[ "$2" == --emit ]] || exit 2; emit ;;
  *) exit 2 ;;
esac
