# Verification of PR #146 · Strict balance inside designated antichains

**PASS for the designated-antichain headline.** Lean proves the full finite-poset statement below at the repository pin. The fresh scoped build, kernel replay and declaration audit succeeded. The two independent paper builds produced the same PDF.

[Draft PR](https://github.com/derekblair/math-proofs/pull/146) · [Preprint](preprints/designated-antichain-balance/paper.pdf) · [Proof map](lean/docs/designated-antichain-balance.md) · [Lean umbrella](lean/MathProofs/DesignatedAntichainBalance.lean) · [Original dossier](research/reports/2026-11-29-designated-antichain-balance/)

## What was checked

Let `T` be a prescribed antichain in an `n`-element partial order. Choose a linear extension uniformly. A distinguishing outsider is comparable with at least one member of `T`. It omits the members incomparable with it. If each such outsider omits at most one label and `|T| ≥ 4`, there are distinct `x,y ∈ T` for which

$$
\min\{\Pr[x\prec y],\Pr[y\prec x]\} \geq \frac13 + \frac{10}{3(n+4)^2}.
$$

This is [`four_cap_one_balance`](lean/MathProofs/DesignatedAntichainBalance/FourCapOne.lean). No hypothesis restricts the relations of neutral outsiders beyond the partial order. The [seven-element witness](lean/MathProofs/DesignatedAntichainBalance/Witnesses.lean) has 18 extensions and three designated labels with no strict pair inside the triple. It establishes sharpness of the label threshold. There is no assertion that the displayed margin is optimal.

The [original handoff](research/reports/2026-11-29-designated-antichain-balance/README.md) at `183ebd69c6c2c2be6c0a47d1f4cd08afd05c03e8` had 21 standalone Lean files targeting 4.34.1, 22 Markdown files, 24 Python files, one JavaScript file, two C++ files and two JSON files. It checked supporting finite instances and algebra under supplied constraints, including perimeter scores, endpoint inequalities, moment certificates and selected extension counts. The reductions from arbitrary posets, the marked-gap geometry and the applicability of those certificates to the extension distribution were written arguments. Searches and numerical replays supplied further examples. The 72 files have the same tree object `e07f1866ee815258ee1ad81ef2510e8f0158b94e` at both ends of the verification.

The integrated family derives the extension counts and analytic hypotheses inside Lean. It includes the following extensions of the headline.

* Four labels also suffice for distinct omission sets disjoint separately on each side, without a size cap. The explicit excess is `1 / (18 choose(n,4) choose(n−4,⌊(n−4)/2⌋))`.
* Caps (2,2), (2,1) or its dual, and (k,0) or its dual require at most 10, 7 and `2k+1` labels respectively, for `k ≥ 1`. For (2,2), six suffice with at most four distinct nonempty omission types pooled across both sides.
* Under caps (2,2), count the unordered intersecting pairs of distinct types separately on each side. With `q` conflicts, `q+4` labels suffice. The first three budgets have sharp thresholds 4, 5 and 6. [TypeConflicts](lean/MathProofs/DesignatedAntichainBalance/TypeConflicts.lean) verifies the type counts in the same orders that supply the lower bounds. Counting flagged graph edges alone would miss the distinction.
* The sorted-front optimum on `2k` labels is `k/(3k−2)` before dilution. The nine-label mixtures and the six-label product example have certified minimum scores. The four-twin tilt obstruction evaluates all 24 words from positive endpoint weights. These are claims about specific relaxed models.
* For unilateral triples in canonical order, `β` denotes the baseline probability and `M = 6/β`. The pin bound `p ≤ 1/9 + 13,447,298β` is uniform. The two-star family tends to `1/9` as `β → 0`. Lean also proves the eighth-root estimate at `M ≥ 2⁶⁴`. In the two sole-pair split case with neither triple internally balanced, both cross orientations for a chosen pair exceed `3/8`. A single pin at most `29β/120` for the opposite baseline suffices for strict balance.

## Reproducing the checks

The clean build used the committed Lean sources in `31dbd2cfc15d4d74ff0edc8e0aeba2912d1c2e74`. The [master integration](https://github.com/derekblair/math-proofs/commit/31dbd2cfc15d4d74ff0edc8e0aeba2912d1c2e74) includes `f0a66022fe9b7eec848bc0075aabe561c883d7dc`. The verification receipt and manuscript may follow the checked source commit. Compare the source and pin files with the following commands from the repository root.

```bash
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
src=31dbd2cfc15d4d74ff0edc8e0aeba2912d1c2e74
base=f0a66022fe9b7eec848bc0075aabe561c883d7dc
git merge-base --is-ancestor "$base" "$src"
git diff --exit-code "$base" "$src" -- lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
git diff --exit-code 183ebd69c HEAD -- research/reports/2026-11-29-designated-antichain-balance
git diff --exit-code "$src" HEAD -- lean/MathProofs/DesignatedAntichainBalance{,.lean} lean/Mathproofs.lean
```

Each comparison exited 0. Hooks were disabled throughout. The dossier's Python, JavaScript and C++ sources were read as data only. None were run or compiled. No replay result was imported as an axiom.

The builds used the workshop volume, a shared exclusive `flock` on `/tmp/dominic-lean-build.lock` and `df` before building, with a 100 GiB root free-space floor. The toolchain reported `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. All nine dependency checkouts matched their manifest commits, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. No package update or new installation was needed.

### Clean build

This is a build of the family and its complete repository import closure. It uses the Lean compiler directly on the repository package with warnings promoted to errors. The 10 shared modules and 21 family modules were rebuilt from source, with only the toolchain and pinned external package artifacts reused. The aggregate import in `lean/Mathproofs.lean` was checked separately as source. Unrelated repository families are outside this local build.

In the Bash commands below, `WORKSHOP` is a scratch directory on the build volume, `TC` is the installed Lean 4.35.0 toolchain, and `PKGS` is the prepared Lake packages directory. Use a new empty output directory. The module list is in dependency order.

```bash
set -euo pipefail
exec 9>/tmp/dominic-lean-build.lock
flock 9
df -h / "$WORKSHOP"
test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
cert=$(mktemp -d "$WORKSHOP/fresh.XXXXXX")
mkdir "$cert/src" "$cert/out"
git archive "$src" lean | tar -xf - -C "$cert/src"
export PATH="$TC/bin:$PATH" LEAN_SYSROOT="$TC"
export LEAN_PATH="$cert/out:$TC/lib/lean"
for name in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli; do
  LEAN_PATH="$LEAN_PATH:$PKGS/$name/.lake/build/lib/lean"
done
lean --version
cd "$cert/src/lean"
export PKGS
python3 - <<'PY'
import json, os, subprocess
from pathlib import Path
for p in json.load(open('lake-manifest.json'))['packages']:
    pkg = Path(os.environ['PKGS']) / p['name']
    rev = subprocess.check_output(['git','-C',pkg,'rev-parse','HEAD'],text=True).strip()
    assert rev == p['rev']
PY
scope=(MathProofs/DesignatedAntichainBalance.lean MathProofs/DesignatedAntichainBalance/*.lean)
sha256sum "${scope[@]}" > "$cert/digests"
if grep -nE 'sorry|admit|native_decide|decide *\+kernel|set_option|^axiom|^opaque|implemented_by|@\[extern|^unsafe' "${scope[@]}"; then
  exit 3
else
  test "$?" = 1
fi
cat > "$cert/modules" <<'MODULES'
MathProofs.PosetSharedMiddle.Statement
MathProofs.PosetPairShuffle
MathProofs.PosetSharedMiddle.Extension
MathProofs.PosetSharedMiddle.Imposed
MathProofs.PosetSharedMiddle.Balance
MathProofs.PosetSharedMiddle.ACPP.PrekopaLeindler
MathProofs.PosetSharedMiddle.ACPP.Cavalieri
MathProofs.PosetSharedMiddle.ACPP.BrunnMinkowski
MathProofs.PosetSharedMiddle.ACPP.ChainVolume
MathProofs.PosetSharedMiddle.ACPP.OrderSlice
MathProofs.DesignatedAntichainBalance.Basic
MathProofs.DesignatedAntichainBalance.Perimeter
MathProofs.DesignatedAntichainBalance.EndpointTilt
MathProofs.DesignatedAntichainBalance.Witnesses
MathProofs.DesignatedAntichainBalance.MarkedGapPolytope
MathProofs.DesignatedAntichainBalance.MarkedGap
MathProofs.DesignatedAntichainBalance.FourCapOne
MathProofs.DesignatedAntichainBalance.OmissionRamsey
MathProofs.DesignatedAntichainBalance.FourDisjointCert
MathProofs.DesignatedAntichainBalance.FourDisjoint
MathProofs.DesignatedAntichainBalance.UnilateralPinCert
MathProofs.DesignatedAntichainBalance.MarkedNine
MathProofs.DesignatedAntichainBalance.RegularHammock
MathProofs.DesignatedAntichainBalance.UnilateralPin
MathProofs.DesignatedAntichainBalance.SplitSix
MathProofs.DesignatedAntichainBalance.UnilateralPinLimit
MathProofs.DesignatedAntichainBalance.Main
MathProofs.DesignatedAntichainBalance.FourTypes
MathProofs.DesignatedAntichainBalance.RelaxedFront
MathProofs.DesignatedAntichainBalance.TypeConflicts
MathProofs.DesignatedAntichainBalance
MODULES
while read -r m; do
  f=${m//.//}
  mkdir -p "$cert/out/$(dirname "$f")"
  nice -n 10 lean -DwarningAsError=true -R . -o "$cert/out/$f.olean" \
    -i "$cert/out/$f.ilean" "$f.lean"
done < "$cert/modules"
cd "$cert"
```

The toolchain and pin checks exited 0. The scan of 36,749 lines in 21 files exited 1, the expected result for zero matches. Every compiler invocation exited 0. The clean compile ran from 20:26:22 to 20:34:12 UTC on 13 December 2026 with no warnings. All 21 module digests matched the worktree using `sha256sum -c "$cert/digests"` from `lean/` (exit 0). The SHA-256 of that digest list was `3a2a3aa22d87b81cd4c16119dadf208d590888cdb75585446a1666043f87fdad`.

### Kernel replay and axiom audit

The following audit ran from `$cert` with the isolated `LEAN_PATH` above. The declaration filter uses the declaring module, so it also checks private names and generated declarations outside the public namespace. The allowlist is enforced transitively with `Lean.collectAxioms`.

<details>
<summary>Audit.lean and exact commands</summary>

```bash
cat > Audit.lean <<'LEAN'
import MathProofs.DesignatedAntichainBalance
import Lean

open DesignatedAntichainBalance

#print axioms exists_canonical_order_or_margin
#print axioms twin_prob_before_eq_half
#print axioms unbiasedOn_baseline
#print axioms baseline_prob_ge_pow
#print axioms baseline_prob_ge_choose
#print axioms weighted_perimeter_balance
#print axioms sparse_perimeter_balance
#print axioms cap_one_sided_lower_balance
#print axioms cap_one_sided_upper_balance
#print axioms cap_one_sided_triple_balance
#print axioms cap_two_two_ten_balance
#print axioms cap_two_one_seven_balance
#print axioms cap_one_two_seven_balance
#print axioms relaxed_nine_obstruction
#print axioms relaxed_one_sided_sharp
#print axioms abstract_four_twin_tilt_obstruction
#print axioms endpoint_tilt_pq_twins
#print axioms endpoint_tilt_three_one_sided
#print axioms endpoint_tilt_five_twins
#print axioms actual_lower_bound_pr
#print axioms witness_n7_k0
#print axioms witness_n11_k1
#print axioms witness_n15_k2
#print axioms witness_n14_pairOnly
#print axioms witness_n16_five
#print axioms witness_n17_uniform
#print axioms witness_n21_uniform
#print axioms volume_orderPolytope
#print axioms card_linExt_addSlot1
#print axioms card_linExt_addSlot2
#print axioms gapSurvival_logConcave
#print axioms prob_all_gap_ge_prod
#print axioms expect_gap_mul_ge
#print axioms marked_gap_all_moment_harmonic
#print axioms marked_gap_rank1_product
#print axioms marked_gap_rank2_harmonic
#print axioms marked_gap_sq_le_two_sq_mean
#print axioms marked_gap_quad_envelope
#print axioms marked_gap_reverse_moment
#print axioms marked_gap_rank2_two
#print axioms four_cap_one_balance
#print axioms four_cap_one_strict_balance
#print axioms indep_four_omission_balance
#print axioms ramsey_R33_six
#print axioms ramsey_R34_nine
#print axioms triangle_free_nine_balance
#print axioms bipartite_seven_balance
#print axioms two_matchings_seven_balance
#print axioms FourDisjointCert.dualList_ok
#print axioms FourDisjointCert.branchList_ok
#print axioms FourDisjointCert.fourDisjoint_profile_sound
#print axioms four_disjoint_omissions_balance
#print axioms four_disjoint_omissions_strict_balance
#print axioms indep_four_flagged_balance
#print axioms overlap_budget_balance
#print axioms conflict_count_balance
#print axioms UnilateralPinCert.certTree_ok
#print axioms UnilateralPinCert.unilateralPinM21_cert_sound
#print axioms marked_gap_addSlot2_competition
#print axioms second_slot_competition
#print axioms reverse_moment_bound
#print axioms heavy_first_budget_le_two
#print axioms S9_obstruction
#print axioms M9_not_realizable
#print axioms S9_not_realizable
#print axioms card_linExt_prefixPoset_exact
#print axioms hammock_word_count_eq
#print axioms hammock_swap_ratio_le
#print axioms regular_hammock_five_balance
#print axioms regular_hammock_six_balance
#print axioms six_product_weight_obstruction
#print axioms six_product_weight_not_realizable
#print axioms marked_gap_addSlot2_first_competition
#print axioms uniNorm_pin_le_ninth_rate
#print axioms unilateral_pin_le_ninth_add_rate
#print axioms unilateral_pin_limsup_le_one_ninth
#print axioms unilateral_pin_sharp_limit_one_ninth
#print axioms prob_le_two_mul_prob_before_of_unbiased
#print axioms twoStar_baseline_prob_le
#print axioms twoStar_baseline_tendsto_zero
#print axioms twoStar_canonical_majorities
#print axioms exists_unilateral_canonical_order
#print axioms sole_pair_is_01
#print axioms unilateral_pair_free_pin_lt_eighth
#print axioms unilateral_pin_deficit_29_120
#print axioms unilateral_pin_medium_M21
#print axioms unilateral_pin_high_M2500
#print axioms unilateral_pin_high_M_2pow24
#print axioms twoStar_isUnilateralTriple
#print axioms twoStar_prob_01
#print axioms twoStar_prob_02
#print axioms twoStar_prob_12
#print axioms twoStar_not_strictBalance
#print axioms twoStar_pin_prob
#print axioms twoStar_pin_tendsto_one_ninth
#print axioms private_cohort_common_gate_pin_le
#print axioms split_six_cross_bias_eq
#print axioms split_six_cross_bias_le
#print axioms split_six_cross_margin
#print axioms split_six_pair_free_cross
#print axioms split_six_small_pin_balance_left
#print axioms split_six_small_pin_balance_right
#print axioms split_six_pair_free_balance
#print axioms split_six_unomitted_left_balance
#print axioms split_six_unomitted_right_balance
#print axioms split_six_mixed_medium_balance_left
#print axioms split_six_mixed_medium_balance_right
#print axioms split_six_mixed_high_M_balance_left
#print axioms split_six_mixed_high_M_balance_right
#print axioms split_six_both_high_M_balance
#print axioms split_six_mixed_private_cohort_balance_left
#print axioms split_six_mixed_private_cohort_balance_right
#print axioms headline_balance_thresholds
#print axioms headline_unilateral_pin_bounds

#print axioms noFourNearCanonicalMajorities
#print axioms relaxed_front_witness
#print axioms relaxed_front_upper
#print axioms six_four_types_balance
#print axioms type_conflict_balance
#print axioms type_conflict_sharp
#print axioms unilateral_pin_dossier_rate

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let root := `MathProofs.DesignatedAntichainBalance
  let mut names : Array String := #[]
  let mut used : Array Name := #[]
  let mut unexpected := 0
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx]!
    unless root.isPrefixOf mod do continue
    names := names.push n.toString
    for ax in (← Lean.collectAxioms n) do
      unless used.contains ax do used := used.push ax
      unless allowed.contains ax do
        unexpected := unexpected + 1
        IO.println s!"Unexpected dependency {mod} {n} {ax}"
  IO.FS.writeFile "constants.txt" (String.intercalate "\n" (names.qsort (· < ·)).toList ++ "\n")
  IO.println s!"COLLECT_AXIOMS_SUMMARY checked={names.size} non_standard={unexpected} distinct_axioms={used.toList}"
  if names.isEmpty || unexpected != 0 then throwError "Axiom check failed"
LEAN
nice -n 10 lean -DwarningAsError=true Audit.lean > axioms.txt
if leanchecker MathProofs.DesignatedAntichainBalance.NoSuchModule146 > negative.txt 2>&1; then
  exit 5
else
  test "$?" = 1
fi
LEAN_NUM_THREADS=3 nice -n 10 leanchecker --verbose MathProofs.DesignatedAntichainBalance \
  2>&1 | tee replay.txt
test "$(grep -c '^replaying MathProofs.DesignatedAntichainBalance' replay.txt)" = 21
```

</details>

The audit exited 0. SHA-256 of `axioms.txt` was `dc7d198ed554e632103f8fb497da50fc2385639274806143e9062b1dba51218d`. All 121 named `#print axioms` commands resolved. The exhaustive scan found only `propext`, `Classical.choice` and `Quot.sound`.

```text
COLLECT_AXIOMS_SUMMARY checked=4410 non_standard=0 distinct_axioms=[propext, Classical.choice, Quot.sound]
```

The nonexistent-module control exited 1 as expected. The positive replay ran from 20:35:20 to 20:37:47 UTC, exited 0 and its module names matched the complete set of 21 scoped modules.

<details>
<summary>Control and replay output</summary>

```text
uncaught exception: Could not find any oleans for: MathProofs.DesignatedAntichainBalance.NoSuchModule146
replaying MathProofs.DesignatedAntichainBalance.RelaxedFront
replaying MathProofs.DesignatedAntichainBalance.FourDisjointCert
replaying MathProofs.DesignatedAntichainBalance.Basic
replaying MathProofs.DesignatedAntichainBalance.RegularHammock
replaying MathProofs.DesignatedAntichainBalance.FourDisjoint
replaying MathProofs.DesignatedAntichainBalance.MarkedNine
replaying MathProofs.DesignatedAntichainBalance.UnilateralPinLimit
replaying MathProofs.DesignatedAntichainBalance.EndpointTilt
replaying MathProofs.DesignatedAntichainBalance.UnilateralPin
replaying MathProofs.DesignatedAntichainBalance.UnilateralPinCert
replaying MathProofs.DesignatedAntichainBalance.SplitSix
replaying MathProofs.DesignatedAntichainBalance.OmissionRamsey
replaying MathProofs.DesignatedAntichainBalance.MarkedGap
replaying MathProofs.DesignatedAntichainBalance.Perimeter
replaying MathProofs.DesignatedAntichainBalance.Main
replaying MathProofs.DesignatedAntichainBalance.TypeConflicts
replaying MathProofs.DesignatedAntichainBalance.MarkedGapPolytope
replaying MathProofs.DesignatedAntichainBalance.FourTypes
replaying MathProofs.DesignatedAntichainBalance.Witnesses
replaying MathProofs.DesignatedAntichainBalance.FourCapOne
replaying MathProofs.DesignatedAntichainBalance
```

</details>

<details>
<summary>Full #print axioms output</summary>

```text
'DesignatedAntichainBalance.exists_canonical_order_or_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twin_prob_before_eq_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.unbiasedOn_baseline' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.baseline_prob_ge_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.baseline_prob_ge_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.weighted_perimeter_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.sparse_perimeter_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.cap_one_sided_lower_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.cap_one_sided_upper_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.cap_one_sided_triple_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.cap_two_two_ten_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.cap_two_one_seven_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.cap_one_two_seven_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.relaxed_nine_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.relaxed_one_sided_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.abstract_four_twin_tilt_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.endpoint_tilt_pq_twins' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.endpoint_tilt_three_one_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.endpoint_tilt_five_twins' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.actual_lower_bound_pr' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.witness_n7_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.witness_n11_k1' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.witness_n15_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.witness_n14_pairOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.witness_n16_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.witness_n17_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.witness_n21_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.volume_orderPolytope' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.card_linExt_addSlot1' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.card_linExt_addSlot2' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.gapSurvival_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.prob_all_gap_ge_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.expect_gap_mul_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.marked_gap_all_moment_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.marked_gap_rank1_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.marked_gap_rank2_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.marked_gap_sq_le_two_sq_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.marked_gap_quad_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.marked_gap_reverse_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.marked_gap_rank2_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.four_cap_one_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.four_cap_one_strict_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.indep_four_omission_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.ramsey_R33_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.ramsey_R34_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.triangle_free_nine_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.bipartite_seven_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.two_matchings_seven_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.FourDisjointCert.dualList_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.FourDisjointCert.branchList_ok' depends on axioms: [propext]
'DesignatedAntichainBalance.FourDisjointCert.fourDisjoint_profile_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.four_disjoint_omissions_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.four_disjoint_omissions_strict_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.indep_four_flagged_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.overlap_budget_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.conflict_count_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.UnilateralPinCert.certTree_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.UnilateralPinCert.unilateralPinM21_cert_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.marked_gap_addSlot2_competition' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.second_slot_competition' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.reverse_moment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.heavy_first_budget_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.S9_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.M9_not_realizable' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.S9_not_realizable' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.card_linExt_prefixPoset_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.hammock_word_count_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.hammock_swap_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.regular_hammock_five_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.regular_hammock_six_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.six_product_weight_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.six_product_weight_not_realizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.marked_gap_addSlot2_first_competition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.uniNorm_pin_le_ninth_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.unilateral_pin_le_ninth_add_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.unilateral_pin_limsup_le_one_ninth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.unilateral_pin_sharp_limit_one_ninth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.prob_le_two_mul_prob_before_of_unbiased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.twoStar_baseline_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_baseline_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_canonical_majorities' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.exists_unilateral_canonical_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.sole_pair_is_01' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.unilateral_pair_free_pin_lt_eighth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.unilateral_pin_deficit_29_120' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.unilateral_pin_medium_M21' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.unilateral_pin_high_M2500' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.unilateral_pin_high_M_2pow24' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_isUnilateralTriple' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_prob_01' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_prob_02' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_prob_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_not_strictBalance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_pin_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.twoStar_pin_tendsto_one_ninth' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.private_cohort_common_gate_pin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.split_six_cross_bias_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.split_six_cross_bias_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.split_six_cross_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.split_six_pair_free_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.split_six_small_pin_balance_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.split_six_small_pin_balance_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.split_six_pair_free_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.split_six_unomitted_left_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.split_six_unomitted_right_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.split_six_mixed_medium_balance_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.split_six_mixed_medium_balance_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.split_six_mixed_high_M_balance_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.split_six_mixed_high_M_balance_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.split_six_both_high_M_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.split_six_mixed_private_cohort_balance_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.split_six_mixed_private_cohort_balance_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'DesignatedAntichainBalance.headline_balance_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.headline_unilateral_pin_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.noFourNearCanonicalMajorities' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.relaxed_front_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.relaxed_front_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.six_four_types_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.type_conflict_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.type_conflict_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DesignatedAntichainBalance.unilateral_pin_dossier_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

### Paper

Two independent directories each received only the [TeX source](preprints/designated-antichain-balance/paper.tex). Both used the installed `alexgshaw/overfull-hbox:20251031` image (ID `sha256:67fe0ccc0ff2305d6fcb3652977d377b901bb7bd96904b6765835935574992e1`), without pulling, network access or shell escape. The following equivalent recipe uses a new scratch directory for each run.

```bash
# From the repository root, in the shared build slot
df -h / "$WORKSHOP"
root=$(mktemp -d "$WORKSHOP/pdf.XXXXXX")
for run in a b; do
  mkdir "$root/$run"
  cp preprints/designated-antichain-balance/paper.tex "$root/$run/"
  docker run --pull=never --rm --network=none --cap-drop=ALL \
    -v "$(realpath "$root/$run"):/work" -w /work -e SOURCE_DATE_EPOCH=1797120000 \
    alexgshaw/overfull-hbox:20251031 sh -ec \
    'for pass in 1 2; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex >pass$pass.txt; done'
done
cmp "$root/a/paper.pdf" "$root/b/paper.pdf"
cmp "$root/a/paper.pdf" preprints/designated-antichain-balance/paper.pdf
sha256sum preprints/designated-antichain-balance/paper.{tex,pdf}
pdfinfo "$root/a/paper.pdf"
pdffonts "$root/a/paper.pdf"
pdftoppm -scale-to 720 -png "$root/a/paper.pdf" "$root/page"
```

All four pdfLaTeX passes, both comparisons and the metadata and rendering commands exited 0. 12 pages were inspected. Each final log reported 11 underfull horizontal boxes from loose line spacing, with no overfull boxes, missing references or LaTeX warnings. All 23 fonts were embedded Type 1 fonts. The 100 distinct family identifiers typeset with `\lean` resolve in the fresh declaration list. The other references are `PosetSharedMiddle.prob` and the three standard axioms.

| File | SHA-256 |
|---|---|
| `paper.tex` | `6429caea8efaab3652340e0428a7a60eb43dd9bf5f54ba623242be5895875873` |
| `paper.pdf` | `f18cdaa3a3b08a877c7a63d858555f3a55109b295bd0d5c717246635336ccdb3` |

## Limits of the result

* **Open mathematical cases.** The general 1/3–2/3 conjecture is outside the result. For actual cap-(2,2) posets the unconditional threshold is only bounded between 6 and 10. Sizes 6–9, general split six and the exact threshold at conflict budget three are unresolved here. The stronger arbitrary-geometry mixed estimate is missing for `21 < M < 2500`. The value `1/9` is a sharp limit. The paper gives no universal finite `1/9` bound.
* **Other written arguments.** The formalization does not package the star-cut factorization and its realizability or minimum-degree analysis, the no-neutral Stanley rank inequality `Q_I C ≤ S_I²`, the separate stretched-chain result, or every auxiliary variant of the ordered-template comparisons and atom-cone search. The four-type proof uses a two-label cover and the disjoint-omission theorem. It does not assert the dossier's particular independent-set-or-twins dichotomy. The finite witness statements give the displayed caps, totals and failures of strict balance. Extra profile refinements such as pair-only uniform types for the 14-, 17- and 21-element examples and every individual orientation tally are outside those statements.
* **Unverified by execution.** The census through ambient size 13, the alternative 19-element height-three witness, the 67-element negative-correlation example, the 1,646-extension fixture, star-cut enumeration and numerical search histories have no replay-based verification here. Where the paper states an exact count or inequality it relies on the integrated Lean proof.
* **CI.** The local verdict above is scoped to this family. The separate [GitHub Actions workflow](https://github.com/derekblair/math-proofs/actions/workflows/lean_action_ci.yml) runs the repository package on pushes and pull requests. Consult the [checks for the current draft head](https://github.com/derekblair/math-proofs/pull/146/checks) for its status.
