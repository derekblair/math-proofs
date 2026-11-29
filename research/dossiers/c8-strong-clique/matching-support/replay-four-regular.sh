#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mode="${1:-}"
case "$mode" in route-pilot|stock-shards) ;; *) exit 2;; esac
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
  for m in C8RegularPairedScopes C8PairedStockAnchor C8RegularPairedData C8MatchingFourDispatch; do
    sed '/^import /d' "$src/$m.lean"
  done
  if [[ "$mode" == route-pilot ]]; then
    sed '/^import /d' "$src/C8MatchingFourCoverage.lean"
    python3 -B "$src/matching-support/emit_k4_regular_checked.py" charts.txt 0 72
    python3 - <<'PY'
from pathlib import Path
rows=Path('charts.txt').read_text().splitlines()
read=lambda i:list(map(int,rows[i].split(';')[0].split()[2:]))
print('''
namespace C8Skeleton.ContactMask
set_option maxHeartbeats 0
set_option maxRecDepth 30000
''')
print('def testRoutingBank : FourExceptions := ⟨'+', '.join(str([read(i) for i in ids]) for ids in ([0,1,2],[0,1,2],[0,1]))+'⟩')
print('''
theorem testAllRouted : pairedNumericRows0To72.all (fourRowRouted testRoutingBank) = true := by
  decide +kernel
#print axioms testAllRouted
end C8Skeleton.ContactMask
''')
PY
  else
    python3 - "$src/matching-support/emit_k4_regular_checked.py" <<'PY'
from subprocess import check_output
import sys
start,end=288,432
domains=[(s,min(end,s+12)) for s in range(start,end,12)]
for s,e in domains:
    print(check_output(['python3','-B',sys.argv[1],'charts.txt',str(s),str(e)],text=True))
print('namespace C8Skeleton.ContactMask')
print(f'def regularShards{start}To{end} : List PairedRowData :=')
print('  '+' ++ '.join(f'pairedNumericRows{s}To{e}' for s,e in domains))
print(f'theorem regularShardsCheck{start}To{end} : regularShards{start}To{end}.all regularRowCheck = true := by')
print(f'  simp only [regularShards{start}To{end}, List.all_append,')
print('    '+', '.join(f'pairedNumericCheck{s}To{e}' for s,e in domains)+', Bool.true_and]')
print(f'#print axioms regularShardsCheck{start}To{end}')
print('end C8Skeleton.ContactMask')
PY
  fi
}
case "$#" in
  1)
    if [[ "${LEAN:-lean}" == */* ]]; then
      lean_bin="$(realpath "$LEAN")"
    else
      lean_bin="${LEAN:-lean}"
    fi
    emit | "$lean_bin" --stdin ;;
  2) [[ "$2" == --emit ]] || exit 2; emit ;;
  *) exit 2 ;;
esac
