#!/usr/bin/env bash
# Verify the exact MatrixExponent Part 1 file family in a fresh object directory.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
lake_cmd=(lake)
if [[ "$#" -eq 0 ]]; then
  root="$(cd "$(dirname "$0")/../.." && pwd -P)"
  mathlib="$root/.lake/packages/mathlib"
  lake_root="$root"
elif [[ "$#" -eq 3 && "$1" = --cached-checkout ]]; then
  root="$(cd "$2" && pwd -P)"
  mathlib="$(cd "$3" && pwd -P)"
  lake_root="$mathlib"
else
  echo 'Usage: verify.sh [--cached-checkout LEAN_SOURCE_ROOT MATHLIB_ROOT]' >&2
  exit 2
fi
expected_toolchain=leanprover/lean4:v4.35.0
expected_mathlib=56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(cat "$root/lean-toolchain")" = "$expected_toolchain"
test "$(cat "$lake_root/lean-toolchain")" = "$expected_toolchain"
test "$(git -C "$mathlib" rev-parse HEAD)" = "$expected_mathlib"
export ELAN_TOOLCHAIN="$expected_toolchain"
if [[ "$#" -eq 0 ]]; then
  # Reuse installed packages without letting Lake reconcile their remote URLs.
  # Every revision must match before the ignored path override is written.
  python3 - "$root" <<'PY'
import json
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1])
manifest = json.loads((root / 'lake-manifest.json').read_text())
packages_dir = (root / manifest.get('packagesDir', '.lake/packages')).resolve()
overrides = []
for package in manifest['packages']:
    if package['type'] != 'git':
        raise SystemExit('Expected pinned git package: ' + package['name'])
    checkout = packages_dir / package['name']
    if not checkout.is_dir():
        raise SystemExit('Missing installed package: ' + str(checkout))
    head = subprocess.check_output(
        ['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip()
    print('DEPENDENCY', package['name'], head, flush=True)
    if head != package['rev']:
        raise SystemExit('Package pin mismatch: ' + package['name'])
    source = checkout / package['subDir'] if package.get('subDir') else checkout
    overrides.append(dict(type='path', name=package['name'],
        scope=package.get('scope', ''), dir=str(source),
        configFile=package['configFile'], manifestFile=package['manifestFile'],
        inherited=package.get('inherited', False)))
relative = '.lake/matrix-exponent-packages.json'
subprocess.run(['git', 'check-ignore', '--quiet', relative], cwd=root, check=True)
override = root / relative
if override.is_symlink():
    raise SystemExit('Refusing symlink for local package overrides: ' + str(override))
override.write_text(json.dumps(dict(version=manifest['version'], packages=overrides),
                               indent=2) + '\n')
print('PACKAGE_OVERRIDES', relative, flush=True)
PY
  lake_cmd+=(--packages=.lake/matrix-exponent-packages.json)
fi
version="$(cd "$lake_root" && "${lake_cmd[@]}" env lean --version)"
case "$version" in 'Lean (version 4.35.0,'*) ;; *) printf 'Unexpected Lean version: %s\n' "$version" >&2; exit 1 ;; esac
base_path="$(cd "$lake_root" && "${lake_cmd[@]}" env printenv LEAN_PATH)"
test -n "$base_path"
printf 'MATHLIB %s\n%s\n' "$expected_mathlib" "$version"
cd "$root"
sources=()
while read -r expected rel; do
  actual="$(git hash-object "$rel")"
  test "$actual" = "$expected"
  printf 'SOURCE %s %s\n' "$actual" "$rel"
  sources+=("$rel")
done <<'PINNED_SOURCES'
fda36ad26e76fcfd47c708a010ebfb279a29ca48 Mathproofs/MatrixExponent.lean
477a42366d9770fde41b958b4f178a062c8e44c2 Mathproofs/MatrixExponent/Acceptance.lean
dbbf11dbb7c32a08a8639b1226a445f7dfbb3948 Mathproofs/MatrixExponent/AdjacentAcceptance.lean
73ffcd45cec7050e0f4cafb9a70a483f05bec7e7 Mathproofs/MatrixExponent/ComparatorBridge.lean
c782ef0abee1339122f0acd50d77f0b624476511 Mathproofs/MatrixExponent/CompareExchange.lean
828551a08727b13baff7bfd82a0c92ba1a3327b9 Mathproofs/MatrixExponent/IndexedLayer.lean
852ac87eee2d485ee7161406b536524ff333e776 Mathproofs/MatrixExponent/LayerComposition.lean
e12bd1b85e2a834969b6bb58cbe02dd19233e7ec Mathproofs/MatrixExponent/LayerNetwork.lean
df36d346b953dd8f4549b726d5040398ac143455 Mathproofs/MatrixExponent/LayerOutput.lean
248ba2429c44f18fd3a747e0b870109f96966411 Mathproofs/MatrixExponent/LayeredSorting.lean
3190e97fbd8ee0a2e23db158609ab3029b4a058a Mathproofs/MatrixExponent/Network.lean
67e6f628c82c903b9735342f5ceec9a9f1f43b93 Mathproofs/MatrixExponent/Regression.lean
943a743c6b992d45404fed501f85132fe48e85fe Mathproofs/MatrixExponent/ScheduledLayer.lean
58c537474e8427b67bae181c54eebedeade41be1 Mathproofs/MatrixExponent/Sorting.lean
bc8e38126b8c2ff51183e973b0ad411020cc42b3 Mathproofs/MatrixExponent/UpperBound.lean
dfd822deee8ef7861c6a8508142d9601d204828d Mathproofs/MatrixExponent/WordComparator.lean
dc636a8f522e8843effb80a075db1a9f67b9a391 Mathproofs/MatrixExponent/WordSwap.lean
PINNED_SOURCES
modules=(
  Mathproofs.MatrixExponent.Sorting
  Mathproofs.MatrixExponent.LayeredSorting
  Mathproofs.MatrixExponent.Network
  Mathproofs.MatrixExponent.WordComparator
  Mathproofs.MatrixExponent.ComparatorBridge
  Mathproofs.MatrixExponent.WordSwap
  Mathproofs.MatrixExponent.CompareExchange
  Mathproofs.MatrixExponent.LayerNetwork
  Mathproofs.MatrixExponent.IndexedLayer
  Mathproofs.MatrixExponent.ScheduledLayer
  Mathproofs.MatrixExponent.LayerOutput
  Mathproofs.MatrixExponent.LayerComposition
  Mathproofs.MatrixExponent.AdjacentAcceptance
  Mathproofs.MatrixExponent.Acceptance
  Mathproofs.MatrixExponent.UpperBound
  Mathproofs.MatrixExponent.Regression
  Mathproofs.MatrixExponent
)
python3 - "${sources[@]}" -- "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

separator = sys.argv.index('--')
pinned = sys.argv[1:separator]
compiled = [module.replace('.', '/') + '.lean' for module in sys.argv[separator+1:]]
actual = {str(path) for path in Path('Mathproofs/MatrixExponent').rglob('*.lean')}
actual.add('Mathproofs/MatrixExponent.lean')
if len(pinned) != len(set(pinned)) or len(compiled) != len(set(compiled)):
    raise SystemExit('Duplicate source pin or module entry')
if set(pinned) != actual or set(compiled) != actual:
    raise SystemExit('Family inventory mismatch: actual=' + repr(sorted(actual)) +
                     '; pinned=' + repr(sorted(pinned)) + '; compiled=' + repr(sorted(compiled)))
for source in sorted(actual):
    prohibited = re.findall(
        r'\b(?:sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by)\b',
        Path(source).read_text())
    if prohibited:
        raise SystemExit('Prohibited proof token in ' + source + ': ' + repr(prohibited))
print('SOURCE_AUDIT', len(actual), 'files; exact inventory; no prohibited proof tokens')
PY
objs="$(mktemp -d "${TMPDIR:-/tmp}/matrix-exponent-verify.XXXXXXXX")"
trap 'rm -rf -- "$objs"' EXIT
for module in "${modules[@]}"; do
  rel="$(printf '%s' "$module" | tr . /)"
  mkdir -p "$objs/$(dirname "$rel")"
  printf 'BUILD %s\n' "$module"
  rc=0
  LEAN_PATH="$objs:$base_path" lean --trust=0 -DwarningAsError=true \
    -o "$objs/$rel.olean" "$rel.lean" || rc=$?
  printf 'EXIT %s %d\n' "$module" "$rc"
  test "$rc" -eq 0 || exit "$rc"
done
printf 'terminal %s strict Lean module checks\n' "${#modules[@]}"
# Anonymous examples are checked during source compilation; Lean does not export
# them. Audit all exported family declarations, including private helper names.
LEAN_PATH="$objs:$base_path" lean --stdin --trust=0 -DwarningAsError=true <<'LEAN'
import Mathproofs.MatrixExponent
import Lean.Util.CollectAxioms

run_cmd do
  let env ← Lean.getEnv
  let names := env.constants.fold (init := #[]) fun names name _ =>
    if (`Mathproofs.MatrixExponent).isPrefixOf (Lean.privateToUserName name) then
      names.push name
    else names
  if names.isEmpty then
    throwError "No MatrixExponent declarations found for axiom audit"
  for name in names do
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "Nonstandard axiom {axiomName} used by {name}"
  Lean.logInfo m!"AXIOM_AUDIT {names.size} exported family declarations; standard axioms only"
LEAN
printf 'EXIT family axiom audit 0\n'
