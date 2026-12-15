# Replaying the strong-clique packet

**Checked 14 December 2026 PST.** The table in
[RELEASE-PACKET.md](RELEASE-PACKET.md#declaration-index) has the pinned
source links. The checks below do not depend on the tip of a moving branch.

| Evidence | What ran for this packet |
|---|---|
| T01–T05 | Verified the 123-file SHA-256 digest and equality of proof sources at the audited commit and #157 merge. Recompiled Imports, Profile and the degree-six witness. The full exact-profile result rests on the [recorded 123-module build and kernel replay](https://github.com/derekblair/math-proofs/blob/da5b02b57332d8bb6ef0ba17f49e68acb5c378a1/VERIFY-157.md). No second full profile replay here. |
| T06–T10 | Fresh #185 and #148 two-module replays, #171 standalone and the new isomorphism on both original sources. |
| T11–T15, T25, T31 | Fresh 61-module #226 build with both audits, byte-identical axiom output. |
| T17–T20, T30 | Fresh 79-module #214 chain including #188, #204, #208 and the #281 source. The LD7 axiom output matched. |
| T21 | Fresh #177 Lean compilation and separate import probe. Python comparison exact. |
| T16, T26–T29, T32 | Historical checks only. See [#220 review](../strong-clique-c2k-free-general-k-lean/audit/REVIEW-MP220.md), the [13](../strong-clique-c8-free-delta13-k4-lean/audit/VERIFY_NATIVE.md), [12](../strong-clique-c8-free-delta12-k4-lean/audit/VERIFY_NATIVE.md) and [11](../strong-clique-c8-free-delta11-k4-lean/audit/VERIFY_NATIVE.md) records and [#269](https://github.com/derekblair/math-proofs/blob/6aaa8362938ce9fbd4c2410632aff8c89512b166/research/dossiers/strong-clique-c8-free-delta10-k4-wip/README.md). No release conclusion needs these weaker results. |
| T22–T24 | Inspected the signatures and the [four](../strong-clique-c6-free-delta4/README.md), [five](../strong-clique-c6-free-delta5/README.md) and [six](../strong-clique-c6-free-delta6-k3-sat-lean/README.md) certificate records. No SAT replay or unconditional inference from them. |

## Inputs

Use Bash on Linux with Git, Python 3, GNU coreutils, Elan and these **existing**
compiled Lake dependency trees. Set `PKG33`, `PKG34` and `PKG35` to the
absolute `.lake/packages` directories of projects with the revisions below,
including their matching transitive dependencies. The commands use them
read-only. The `mathlib` directory in each must be a Git checkout. No
revision substitutes for another.

| Variable | Lean | Mathlib |
|---|---|---|
| PKG33 | 4.33.1 | `0df444a360eaa60ab8c11dca51a86af692955474` |
| PKG34 | 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| PKG35 | 4.35.0 | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

Run from an existing `derekblair/math-proofs` repository with full
history. Use one shell for the following blocks. If the PR commits are
missing, first run `git fetch origin master refs/pull/171/head refs/pull/177/head refs/pull/410/head refs/pull/411/head`.
Keep the output directory until all desired blocks finish. Use your
host's build lock where applicable.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=2
R=$(mktemp -d "$PWD/strong-replay.XXXXXXXX")
D=research/dossiers/even-cycle-strong-clique
N=335ac12848b89d4312b9e6ede108da8ab6497860
S=c8cec2d7c635ef5e67f8679d77d8278278858c02
P=da5b02b57332d8bb6ef0ba17f49e68acb5c378a1
J=d07694461fc06a40e417fdf09cc62a88ad5baa9c
U=cde0700bbc61b4a6f5a598285bbd78178ca46348
F=9ab489ab73a57509dbcb0bba3cbeef01f373c80a
G=f11e351d4c33063b288ae31b13aa1549c1d0bcd4
Q=39c82b555d1fc492188e332b6a87308621a2ac1b
for pin in "$N" "$S" "$P" "$J" "$U" "$F" "$G" "$Q"; do
  git cat-file -e "$pin^{commit}"
done
release_libs() {
  test "$(git -C "$1/mathlib" rev-parse HEAD)" = "$2" || return 1
  test -f "$1/mathlib/.lake/build/lib/lean/Mathlib.olean" || return 1
  local dirs
  dirs=$(printf '%s:' "$1"/*/.lake/build/lib/lean)
  printf '%s' "${dirs%:}"
}
LP33=$(release_libs "$PKG33" 0df444a360eaa60ab8c11dca51a86af692955474)
LP34=$(release_libs "$PKG34" d13f23b723b8a846827a245b89c10fc7d3f11612)
LP35=$(release_libs "$PKG35" 56a005855ea17e0b0958f73ec801ae140b0a1679)
L33=$(lean +leanprover/lean4:v4.33.1 --print-prefix)/bin/lean
L34=$(lean +leanprover/lean4:v4.34.1 --print-prefix)/bin/lean
L35=$(lean +leanprover/lean4:v4.35.0 --print-prefix)/bin/lean
for tool in "$L33" "$L34" "$L35"; do "$tool" --version; done
git archive "$N" "$D"/{NOTE.md,c8-profile.svg,BoundaryIso.lean} | tar -x -C "$R"
git archive "$J" "$D" | tar -x -C "$R"
git archive "$U" research/dossiers/c6-strong-clique | tar -x -C "$R"
git archive "$P" lean/MathProofs/C8StrongClique{,.lean} VERIFY-157.md \
  preprints/c8-strong-clique/paper.tex | tar -x -C "$R"
git archive "$S" 'research/dossiers/strong-clique-*/lean/*' | tar -x -C "$R"
T="$R/research/dossiers"
git diff --exit-code "$G" "$S" -- research/dossiers/strong-clique-c2k-free-delta-2k-2/lean
git diff --exit-code "$F" "$S" -- research/dossiers/strong-clique-c2k-free-delta-2k-2-Fk/lean
git diff --exit-code af2b50b00b67d46378a5523c90479a5df0ffa771 "$P" \
  -- lean/MathProofs/C8StrongClique{,.lean}
git show "$Q:preprints/strong-clique-c2k-free-series/SERIES-NOTE.html" > "$R/series.html"
(
  cd "$R"
  sha256sum -c <<'SUMS'
a8e79a43de6a652d950a41f64ca92fb7d1572e3c498081dac683332ac06c7520  research/dossiers/even-cycle-strong-clique/NOTE.md
196ebe5d4be44790ec048a667a80548a0cbba28887985c21ae3554e1b00512fc  research/dossiers/even-cycle-strong-clique/c8-profile.svg
839500954f89ac3472356e5a872eeb5ca3e70bee926237ce348bd7bf266e2678  research/dossiers/even-cycle-strong-clique/BoundaryIso.lean
2093bd96270b450f62c022b7d3d580e7251901066a803a2b44e1b05ac8649bc6  series.html
64e8c75865d77ebae200877a2dab669889f5d269974f46bbafcce4dbc777fa19  VERIFY-157.md
c8c9230162935554362be446fffc42836f51e1bf9561a811346b54b5c84ec328  preprints/c8-strong-clique/paper.tex
f3df3be7203805988e9b002abd5a2c53e2ed656f000ccba87f201f81e0564c4a  lean/MathProofs/C8StrongClique/Final.lean
a97597f28959624c61024b55d97922f53e9f712e90fda5fb75a15dcb1a6fec95  research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean
663e049ea39f9dba90d2b66ab8d0710381b1d2e7c945ada1091d106d6cde256c  research/dossiers/c6-strong-clique/C6Sharp.lean
SUMS
  find lean/MathProofs/C8StrongClique{,.lean} -type f -name '*.lean' -print0 |
    LC_ALL=C sort -z | xargs -0 sha256sum > c8.sources
  test "$(wc -l < c8.sources)" = 123
  echo 'fa79b904dbda6436fe2161f14c3dfc8b22276b8d6ca50c5a5dc25e0b7e9c76ef  c8.sources' | sha256sum -c -
)
```

Expect all three Git comparisons to be silent and all hash checks to say
`OK`. The #157 record checked `af2b50b00b67d46378a5523c90479a5df0ffa771`.
The empty diff and matching manifest tie that replay to the merge.

## Boundary and identification

```bash
(
  export MATHLIB_LEAN_PATH="$LP33" LEAN="$L33"
  mkdir "$R/fk"
  OUT="$R/fk" bash "$T"/strong-clique-c2k-free-delta-2k-2-Fk/lean/replay.sh
  bash "$T"/strong-clique-c2k-free-delta-2k-2/lean/replay.sh
)
(
  cd "$R/$D"
  sha256sum -c SHA256SUMS
  cp "$T"/strong-clique-c2k-free-delta-2k-2-Fk/lean/FkDisproof.lean .
  export LEAN_PATH="$PWD:$LP34"
  for m in OneChordCounterexample FkDisproof; do
    "$L34" -j1 --trust=0 -o "$m.olean" "$m.lean" > "$m.log"
  done
  grep 'OneChordFamily.boundary_counterexample' OneChordCounterexample.log
  "$L34" -j1 --trust=0 -DwarningAsError=true BoundaryIso.lean
)
```

The two original drivers should each print `axioms identical to the recorded run`.
For the cross-check, compile #185's graph file anew with #171's compiler.
The unmodified inputs have linter or deprecation warnings. The final two
declarations should each print `depends on axioms: [propext, Classical.choice, Quot.sound]`.
The isomorphism imports no copied predicate or assumed correspondence.

## Six-cycles from five

```bash
(
  cd "$T/c6-strong-clique"
  sha256sum -c SHA256SUMS
  python3 -B c6_simplify.py > replay.new
  diff -u exact-replay.log replay.new
  export LEAN_PATH="$PWD:$LP34"
  "$L34" -j2 --trust=0 -o C6Sharp.olean C6Sharp.lean > check.log
  "$L34" -j1 --trust=0 --stdin <<'LEAN'
import C6Sharp
#check @C6Skeleton.strong_clique_c6_upper
#check @C6Skeleton.strong_clique_c6_attains
#print axioms C6Skeleton.strong_clique_c6_upper
#print axioms C6Skeleton.strong_clique_c6_attains
LEAN
)
```

Expect an empty diff, exit 0, the two T21 types (including `5 ≤ Δ`)
and the same three axioms on both. The file produced linter warnings.
All 99 axiom reports in this build used subsets of those three.
The chart log has SHA-256 `4c5d8962779eeb1992801beb7ced7f609ae5d7e51b8d26b3addc8157caa3b16c`.

## Large degree and the original six-cycle chain

```bash
(
  A="$T/strong-clique-c2k-free-general-k-4k-woodall-lean/lean"
  python3 -B "$A/replay_kgl.py" --lean "$L33" --mathlib-path "$LP33" \
    --src "$A" --out "$R/general" --audit "$A"/audit/{AuditTypes,CheckAxioms}.lean
  cmp "$A/axioms.out" "$R/general/CheckAxioms.out"
  B="$T/strong-clique-c6-free-delta7-k3-lean/lean"
  MATHLIB_LEAN_PATH="$LP33" LEAN="$L33" OUT="$R/seven" bash "$B/replay.sh"
  cd "$R"
  sha256sum -c <<'SUMS'
3116dc635980d612877c07e6335a616a8f71f1ea63162ca2c41744a530216392  general/CheckAxioms.out
41d86cdebbe6a28f6258173e3af87bdf33b6ca638c03acc788ca096660a5ca38  seven/axioms_replay.out
SUMS
)
```

Expect `REPLAY OK`, silent `cmp`, the identical-axioms message and two
`OK` lines. These rebuilds are limited to the two dossier dependency
chains. The 61-module build also checks the threshold examples, stability,
uniqueness and Woodall theorem types.

## Eight-cycles

For the quick check run the following block.

```bash
(
  cd "$R"
  export LEAN_PATH="$R/quick:$LP35"
  mkdir -p quick/MathProofs/C8StrongClique
  for m in Imports Profile C8DegreeSixWitness; do
    p="MathProofs/C8StrongClique/$m"
    "$L35" -j1 --trust=0 -DwarningAsError=true -R lean -o "quick/$p.olean" "lean/$p.lean"
  done
  "$L35" -j1 --trust=0 --stdin <<'LEAN'
import MathProofs.C8StrongClique.Profile
import MathProofs.C8StrongClique.C8DegreeSixWitness
#eval (List.range 11).map C8Profile.target
#print axioms C8Deg6Witness.card
#print axioms C8Deg6Witness.strong_edges
#print axioms C8Deg6Witness.c8_free
LEAN
)
```

Expect `[0, 1, 5, 10, 14, 19, 23, 28, 35, 42, 49]` and the standard
three axioms. Evaluating the target checks its definition only.

For an independent full replay **of the profile alone**, the following
orders only its 123 local imports. It uses the 4.35.0 installation's
`leanchecker`. The last command may take considerable time.

```bash
(
  cd "$R"
  mkdir -p profile/MathProofs/C8StrongClique
  export LEAN_PATH="$R/profile:$LP35"
  awk '/^import MathProofs[.]/ {
    dep=$2; gsub(/[.]/,"/",dep)
    src=FILENAME; sub(/^lean\//,"",src); sub(/[.]lean$/,"",src)
    print dep,src
  }' lean/MathProofs/C8StrongClique{.lean,/*.lean} | tsort > order
  test "$(wc -l < order)" = 123
  while read -r p; do
    "$L35" -j2 --trust=0 -DwarningAsError=true -R lean \
      -o "profile/$p.olean" "lean/$p.lean"
  done < order
  "$L35" -j1 --trust=0 --stdin <<'LEAN'
import MathProofs.C8StrongClique
#check C8Profile.exact_profile
#print axioms C8Profile.exact_profile
LEAN
  LEAN_NUM_THREADS=1 "$(dirname "$L35")/leanchecker" --verbose MathProofs.C8StrongClique
)
```

The recorded result is `C8Profile.exact_profile (d : ℕ) : IsGreatest (C8Profile.sizes d) (C8Profile.target d)`,
only the standard three axioms, and a successful kernel replay of all
123 local modules. No full-repository build is needed.
