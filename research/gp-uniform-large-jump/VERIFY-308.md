# PR #308 independent verification

VERDICT: PASS

Verified on bakkie, 2026-12-09, against author head
`bf1d5c6a0d091a96d522bd072d98ddfc7522303f` on
`cleveland/gp-uniform-large-jump-high-spoke`.
The five author files are unchanged. The mathematical verification passes;
PDF production remains for the coordinator because no working TeX engine is
present locally. This report does not assert that the verified-proof-plus-PDF
merge bar is already satisfied.

## Fresh build and toolchain

The actual repository pin is `lean/lean-toolchain`:
`leanprover/lean4:v4.35.0`. There is no root-level `lean-toolchain`.
The installed compiler reports:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

All three modules import only `Std`; they neither import Mathlib nor one
another. They are research files outside the Lake library targets. Each source
was elaborated and kernel-checked from scratch, producing a new `.olean` in
an initially empty, ignored local evidence directory. No toolchain, dependency,
cache, or package was installed or downloaded. No repository-wide suite ran.

Commands below ran from the worktree root. `LEAN` abbreviates
`/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`.

```sh
LEAN=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
mkdir -p .lake/verify-308b
"$LEAN" -o .lake/verify-308b/HighSpokeEven.olean research/gp-uniform-large-jump/HighSpokeEven.lean
"$LEAN" -o .lake/verify-308b/HighSpokeOdd.olean research/gp-uniform-large-jump/HighSpokeOdd.lean
"$LEAN" -o .lake/verify-308b/Parameters.olean research/gp-uniform-large-jump/Parameters.lean
LEAN_PATH=.lake/verify-308b "$LEAN" .lake/verify-308b/AxiomAudit.lean
node research/gp-uniform-large-jump/replay.cjs
```

| Check | Exit code | Result |
|---|---:|---|
| Fresh `HighSpokeEven.lean` build | 0 | PASS; 5 unused-variable warnings |
| Fresh `HighSpokeOdd.lean` build | 0 | PASS; 5 unused-variable warnings |
| Fresh `Parameters.lean` build | 0 | PASS |
| Fresh-import axiom audit of every theorem | 0 | PASS |
| Author replay | 0 | PASS |

The unused-variable warnings are advisory; there are no build errors or
placeholder-proof warnings. Raw logs, fresh compiled modules, scan data,
replay JSON, and TeX detection output are retained locally in
`.lake/verify-308b/` and are not committed.

## Declaration and forbidden-token audit

Counts are explicit source declarations, excluding generated equation lemmas,
imported declarations, and `#print` commands.

| Module | Theorems | Definitions | Abbreviations | Total |
|---|---:|---:|---:|---:|
| `HighSpokeEven` | 21 | 4 | 4 | 29 |
| `HighSpokeOdd` | 20 | 4 | 4 | 28 |
| `Parameters` | 4 | 0 | 6 | 10 |
| **Total: 3 modules** | **45** | **8** | **14** | **67** |

Each path module's four definitions include the noncomputable `pathFn`.
The complete three Lean source files contain zero whole-word occurrences of
`sorry`, `admit`, `native_decide`, or `axiom`: in particular, zero axiom
declarations. The README mentions forbidden constructs only to disclaim their
use. The JavaScript replay does not introduce any Lean declarations.

## Axiom audit

The source already prints axioms for 37 theorems, including every headline
result. The independent audit imports the three newly built modules and runs
`#print axioms` on **all 45 theorems**, including the eight otherwise unprinted
helpers. Its input is reproducible without editing the author files:

```sh
python3 - <<'PYTHON'
from pathlib import Path
import re
root = Path('research/gp-uniform-large-jump')
lines = ['import HighSpokeEven', 'import HighSpokeOdd', 'import Parameters']
for file in sorted(root.glob('*.lean')):
    namespace = ''
    for line in file.read_text().splitlines():
        if line.startswith('namespace '):
            namespace = line.split()[1]
        match = re.match(r'theorem\s+(\w+)', line)
        if match:
            lines.append('#print axioms ' + namespace + '.' + match[1])
Path('.lake/verify-308b/AxiomAudit.lean').write_text('\n'.join(lines) + '\n')
PYTHON
LEAN_PATH=.lake/verify-308b "$LEAN" .lake/verify-308b/AxiomAudit.lean
```

Every dependency set is a subset of
`{propext, Classical.choice, Quot.sound}`: 33 theorems use all three and
12 use only `propext` and `Quot.sound`. There are no extra axioms, including
no `sorryAx` or native decision certificate axiom. Complete output:

```text
'HighSpoke.ranges' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.functional' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.injective' depends on axioms: [propext, Quot.sound]
'HighSpoke.consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.total' depends on axioms: [propext, Quot.sound]
'HighSpoke.coverage' depends on axioms: [propext, Quot.sound]
'HighSpoke.all_spokes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.threshold' depends on axioms: [propext, Quot.sound]
'HighSpoke.b20_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.high_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.omitted_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.omitted_inner' depends on axioms: [propext, Quot.sound]
'HighSpoke.only_spokes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.fair_balance_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.exists_pair' depends on axioms: [propext, Quot.sound]
'HighSpoke.pathFn_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.pathFn_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.pathFn_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.pathFn_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.pathFn_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpoke.pathFn_spoke' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.ranges' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.functional' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.injective' depends on axioms: [propext, Quot.sound]
'HighSpokeOdd.consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.total' depends on axioms: [propext, Quot.sound]
'HighSpokeOdd.coverage' depends on axioms: [propext, Quot.sound]
'HighSpokeOdd.all_spokes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.threshold' depends on axioms: [propext, Quot.sound]
'HighSpokeOdd.high_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.omitted_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.omitted_inner' depends on axioms: [propext, Quot.sound]
'HighSpokeOdd.only_spokes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.fair_balance_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.exists_pair' depends on axioms: [propext, Quot.sound]
'HighSpokeOdd.pathFn_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.pathFn_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.pathFn_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.pathFn_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.pathFn_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighSpokeOdd.pathFn_spoke' depends on axioms: [propext, Classical.choice, Quot.sound]
'GPParamsEven.parameterization' depends on axioms: [propext, Classical.choice, Quot.sound]
'GPParamsEven.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'GPParamsEven.only_petersen' depends on axioms: [propext, Classical.choice, Quot.sound]
'GPParamsOdd.parameterization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Statement fidelity

**PASS.** An independent source reviewer checked the README against the
statements and the 28 even / 32 odd affine pieces. The formal statements imply
the advertised high-spoke Hamilton-path result; they are not a weaker surrogate.

1. **Parameters.** For odd `m` with `r = m - 2*k > 0`, the even theorem covers
   `k >= r + 3`, and the odd theorem covers `k > r`. `GPParamsEven.parameterization`
   and `GPParamsOdd.parameterization` prove that every such pair has the exact
   positive/nonnegative integer parameters required by the path modules.
   The duplicated `K`, `R`, and `M` formulas agree definitionally across the
   parameter and path files. No coprimality or square-root hypothesis appears
   in either path theorem. The excluded even case is `r = k - 1`.
2. **Hamilton semantics.** `HighSpoke.high_path` and `HighSpokeOdd.high_path`
   prove totality on integer positions `[0, 2*m)`, valid vertex labels, a unique
   vertex at each position, injection, coverage of both layers, and adjacency
   at every consecutive position. On labels whose validity is proved,
   `Adj` is precisely the spoke or normalized outer/inner GP rim relation,
   including both wrap directions. The six coordinate properties establish
   a Hamilton path through exactly the actual `2*m` vertices.
3. **Exact retained spokes.** `all_spokes` gives each label in `[r,m)`;
   `only_spokes` rules out labels below `r`; `ranges` rules out labels outside
   the graph. Injection prevents repeated use. Thus exactly `m-r = 2*k`
   spokes occur, and `threshold` proves `2*m-1 <= 3*(m-r)`.
   The exact finite cardinality follows mathematically from these formal
   membership statements; there is no separate Lean cardinality theorem.
   `only_spokes` is a separate theorem, not a conjunct of `high_path`.
4. **Path function.** Both files additionally provide `pathFn` and prove
   vertex validity, injection, surjection onto the valid two-layer labels,
   consecutive adjacency, and a consecutive path-edge witness for every
   retained spoke. The choice-defined function is noncomputable; the
   literal JavaScript generator is the executable construction. There is
   no Mathlib `SimpleGraph` wrapper, as the README explicitly states.
5. **Boundary and named family.** `GPParamsEven.only_petersen` proves that
   `m = 3*k - 1`, even `k >= 2`, and `k^2 + 1 = m*q` force `m=5,k=2`.
   `HighSpoke.b20_parameters` proves the displayed polynomial parameter
   identities for every integer `t >= 0`, not merely a finite sample.
6. **Fair-traversal scope.** The kernel checks the high paths and the integer
   multiplicity identity `fair_balance_arithmetic`. Graph automorphism
   averaging, the one-spoke low path, and assembly of an actual fair family
   are written/external consequences, not imported formal theorems of these
   modules. The README explicitly discloses this boundary. The manuscript
   keeps it explicit and calls the selected averaging family `2m automorphic
   images`: these selected maps need not themselves form a group. There is
   no claim to unrestricted Gillibert or all odd vertex-transitive GP graphs.

The README says the author checked Lean 4.36. This run independently verifies
compatibility with the actual repository pin, 4.35.0. That version discrepancy
is documentation provenance, not a failed build or a statement-fidelity gap.
The author's source has not been revised.

## Replay result and limits

The unchanged author script exited 0 under Node.js v26.8.2. Its integer checks validate literal
path length, label range, unique vertices, normalized GP adjacency, spoke
count, and construction endpoints. For the odd construction it explicitly
checks the contracted endpoints; for the even construction it fixes the
start and checks the final endpoint. Results reproduce the README:

| Check | Result |
|---|---|
| Eligible odd `m <= 801`, even `k` | 13,267 pairs |
| Eligible odd `m <= 801`, odd `k` | 13,333 pairs |
| Total vertex occurrences in that sweep | 28,497,644 |
| `b=20` residue family | `t=0,...,11`, all pass |
| First named case | `(m,k,s)=(1361,614,1228)` |
| Last named test | `(m,k,s)=(222241,100032,200064)` |
| Normalized square-minus-one pairs through `m=10,000` | 1,593 |
| Large-jump pairs in that root census | 526: 262 even `k`, 264 odd `k` |
| Affine expansion versus literal generator, `m <= 151` | 925 pairs, 189,350 positions, exact equality |

The affine comparison uses tables embedded in `replay.cjs`; it does not parse
or import the Lean source. Its transcription was checked in the source
review. All replay results are finite executable checks, independent
supporting evidence rather than the universal Lean proof. The root census
counts the Petersen boundary case; it does not run the high-path generator
on that excluded boundary. No unsupported extrapolation is used.

## Paper and prior art

`paper.tex` gives the theorem, GP definitions, the two compressed constructions,
expansion argument, explicitly scoped fair-traversal consequence, formal
verification summary, and prior-art note. The note credits:

- Ming-Chih Kao, v1.18.0 (2026-11-29),
  [NOTE, sections 9.1 and 9.4](https://github.com/koolkao/gillibert-fair-traversal-abelian/blob/83cd7f03e4e65f6dc8d8a5129acd3402f8efe239/NOTE.md):
  the high-spoke reduction and the listed `b=20, a=31 mod 40` gap.
- Earlier internal [PR #286](https://github.com/derekblair/math-proofs/pull/286),
  opened 2026-12-03, whose
  [residue-31 account](https://github.com/derekblair/math-proofs/blob/64b425ecccbd6ffe7c623fda99cc2e034767cb43/research/fair-traversal-odd-petersen-2500/RESIDUE31.md)
  reports a written strip-transfer proof and explicitly no Lean verification.

The external `FTGPC.ft_of_path` statement in Kao's pinned
[FTGPCert.lean](https://github.com/koolkao/gillibert-fair-traversal-abelian/blob/83cd7f03e4e65f6dc8d8a5129acd3402f8efe239/FTGPCert.lean#L142)
was inspected as prior-art context but not built in this run. No priority
claim is made for the residue class or for solving the full conjecture.

**PDF status: NOT BUILT LOCALLY; coordinator compilation required.**
The declared `~/.local/bin/tectonic` is a broken symlink to
`/usr/lib/chatgpt/resources/tectonic/tectonic`. The installed app's native
`detect_tectonic.py --json` and `detect_texlive.py --json` both exited 3
(`missing`), finding neither app/bundled/PATH Tectonic nor a TeX Live engine
in PATH or known managed/system locations. Installed-package and binary
searches likewise found no working alternative. Poppler is present, but
it cannot compile LaTeX. No TeX installation was attempted, as instructed.
The source has been reviewed; typesetting, PDF rendering and visual review
remain unperformed. A coordinator with an existing engine can run
`tectonic paper.tex` in this directory and then inspect every rendered page.

## Findings and disposition

No verification failures: all three fresh builds and all 45 theorem axiom
checks pass; forbidden proof token count is zero; statement fidelity and
replay pass. Non-blocking findings are the stale author-version wording,
unused-variable warnings, and the documented boundaries between coordinate
proofs, executable replay, and the external fair-traversal reduction.
The absent local TeX engine is the brief's permitted source-only handoff;
the coordinator must compile and inspect the PDF before using the stated
merge bar. Only this report and `paper.tex` are added to the branch.
