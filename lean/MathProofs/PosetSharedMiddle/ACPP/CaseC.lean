import MathProofs.PosetSharedMiddle.ACPP.CaseD
import MathProofs.PosetSharedMiddle.ACPP.PackedMono

/-!
# ACPP v2, Lemma 2.3 (Case C), by the proof of ACPP v2, Appendix A

* `bftLemma61`: [BFT95, Lemma 6.1], `P[f(z) < f(x)] ≥ 3/22` when `x ∥ z` and
  `h(z) ≤ h(x) + 2`.
* `bftLemma62`: [BFT95, Lemma 6.2], `P[f(x) - f(y) ≥ 2] + P[f(y) - f(z) ≥ 2] ≥ 1/11` in Case C.
* `acppLemma23_of_packing`: **ACPP v2, Lemma 2.3** from Lemma 2.1 (`KahnLinial`) and the
  packing lemma (`KSPacking`), following ACPP v2, Appendix A step by step.

The analysis of the packed height function (the formulas (A.2), the monotonicity lemma
[BFT95, Lemma 2.3], Claims A.1 and A.2, and (A.7)) is in `Packed.lean` and
`PackedMono.lean`. ACPP's Appendix A cites [BFT95, Lemma 6.2] without proof. BFT prove
Lemma 6.2 from Lemma 6.1, which they derive from the packing lemma, and we follow their
proofs. In BFT's proof of Lemma 6.2, adjacent swaps show that `z, y, x` consecutive is as
likely as `y, z, x` consecutive and as `z, x, y` consecutive, and a linear extension with `z`
below `x` in which `z, y, x` are not consecutive has a gap of at least `2`. BFT conclude with
`P[z, y, x consecutive] ≤ P[f(z) < f(x)]/3`, the three events being disjoint; we use instead
that `y, z, x` and `z, x, y` consecutive each have a gap of `2`, which gives the same bound.
-/

namespace PosetSharedMiddle

variable {α : Type} [PartialOrder α] [Fintype α]

/-! ### Probability helpers -/

/-- `P[f(y) < f(x)] = P[f(x) = f(y) + 1] + P[f(x) - f(y) ≥ 2]`. -/
theorem prob_before_eq_add (x y : α) :
    (prob fun L : LinExt α => L.Before y x) =
      (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1) +
        prob fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ L.1 x := by
  rw [← prob_or_of_disjoint fun L h => by omega]
  exact prob_congr fun L => by
    show (L.1 y : ℕ) < L.1 x ↔ _
    omega

/-- Lemma 2.1 in the form used by ACPP v2, Appendix A: if `h(x) ≤ h(y)` and
`δ(P; x, y) ≤ 67/242`, then `δ(P; x, y) = P[f(y) < f(x)]`, so `P[f(y) < f(x)] ≤ 67/242`. -/
theorem prob_before_le_of_pairBalance_le (hKL : KahnLinial) {x y : α} (hxy : x ≠ y)
    (hh : height x ≤ height y) (hb : pairBalance x y ≤ 67 / 242) :
    (prob fun L : LinExt α => L.Before y x) ≤ 67 / 242 := by
  have h1 := exp_le_prob_before hKL hxy hh
  have h2 := exp_neg_one_gt
  unfold pairBalance at hb
  rcases min_le_iff.mp hb with h | h
  · linarith
  · exact h

/-! ### The packing lemma, read through the height formulas -/

/-- The packing lemma (`KSPacking`) with the height formulas (`IsPacked.exists_level`): for
`x ∥ y` with `B = P[f(y) < f(x)] ≤ 67/242` and `t = P[f(x) = f(y) + 1]/B`, we have
`0 < B`, `0 < t ≤ 1`, and `h(y) - h(x) ≥ H(B, t)`, where `H(B, t) = packPhi l B t` for a level
`l` of `(B, t)`. -/
theorem packing_bound (hKS : KSPacking) {x y : α} (hxy : Incomp x y) {B t : ℝ}
    (hBdef : B = prob fun L : LinExt α => L.Before y x)
    (htdef : t = (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1) / B)
    (hB : B ≤ 67 / 242) :
    0 < B ∧ 0 < t ∧ t ≤ 1 ∧ ∃ l, PackLevel l B t ∧ packPhi l B t ≤ height y - height x := by
  subst hBdef htdef
  obtain ⟨a, b, hP, hH⟩ := hKS α x y hxy hB
  obtain ⟨l, hl, hlH⟩ := hP.exists_level
  exact ⟨hP.1, hP.2.1, hP.2.2.1, l, hl, by rw [← hlH]; exact hH⟩

/-! ### [BFT95, Lemmas 6.1 and 6.2] -/

/-- **[BFT95, Lemma 6.1]**: if `x ∥ z` and `h(z) ≤ h(x) + 2`, then `P[f(z) < f(x)] ≥ 3/22`.
BFT's proof: otherwise `h(z) - h(x) ≥ H(B, θ) ≥ H(B, 1) > 2`, by the packing lemma, the
monotonicity lemma and the formulas for `H(B, 1)`. -/
theorem bftLemma61 (hKS : KSPacking) {x z : α} (hxz : Incomp x z)
    (hh : height z ≤ height x + 2) : 3 / 22 ≤ prob fun L : LinExt α => L.Before z x := by
  by_contra hlt
  have hlt' := not_le.mp hlt
  obtain ⟨hB0, ht0, ht1, l, hl, hH⟩ := packing_bound hKS hxz rfl rfl (by linarith)
  obtain ⟨l₁, hl₁⟩ := exists_packLevel hB0 one_pos (by rw [packLam_zero]; linarith)
  have h1 := packPhi_anti hB0 (by linarith) l ht0 ht1 hl hl₁
  have h2 := two_lt_packPhi_one hB0 hlt' hl₁
  linarith

/-- **[BFT95, Lemma 6.2]** (Case C): `P[f(x) - f(y) ≥ 2] + P[f(y) - f(z) ≥ 2] ≥ 1/11`.
By Lemma 6.1, `P[f(z) < f(x)] ≥ 3/22`. A linear extension with `f(z) < f(x)` and both gaps at
most `1` has `z, y, x` consecutive; adjacent swaps show that `z, y, x` consecutive is as
likely as `y, z, x` consecutive and as `z, x, y` consecutive, and these have
`f(x) - f(y) = 2`, resp. `f(y) - f(z) = 2`. So the sum is at least `(2/3) · (3/22)`. -/
theorem bftLemma62 (hKS : KSPacking) {x y z : α} (hT : IsBFTTriple x y z)
    (hC : CaseC x y z) :
    1 / 11 ≤ (prob fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ L.1 x) +
      prob fun L : LinExt α => (L.1 z : ℕ) + 2 ≤ L.1 y := by
  obtain ⟨hxy, hxz, hyz⟩ := hC
  obtain ⟨hxy', hxz', hyz', -, -, -, hzx⟩ := hT
  have hE := bftLemma61 hKS hxz hzx
  -- `z, y, x` consecutive.
  have hs1 : (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 z + 1 ∧ (L.1 x : ℕ) = L.1 y + 1) =
      prob fun L : LinExt α => (L.1 z : ℕ) = L.1 y + 1 ∧ (L.1 x : ℕ) = L.1 z + 1 := by
    refine prob_eq_of_swap hyz.symm (fun L h => h.1) (fun L hadj h => ?_) (fun L h => h.1)
      (fun L hadj h => ?_)
    · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hyz.symm hadj
      have h4 := h3 x hxz' hxy'
      omega
    · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hyz.symm.symm hadj
      have h4 := h3 x hxy' hxz'
      omega
  have hs2 : (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 z + 1 ∧ (L.1 x : ℕ) = L.1 y + 1) =
      prob fun L : LinExt α => (L.1 x : ℕ) = L.1 z + 1 ∧ (L.1 y : ℕ) = L.1 x + 1 := by
    refine prob_eq_of_swap hxy.symm (fun L h => h.2) (fun L hadj h => ?_) (fun L h => h.2)
      (fun L hadj h => ?_)
    · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hxy.symm hadj
      have h4 := h3 z hyz'.symm hxz'.symm
      omega
    · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hxy.symm.symm hadj
      have h4 := h3 z hxz'.symm hyz'.symm
      omega
  -- `y, z, x` and `z, x, y` consecutive have a gap `2`.
  have hg1 : (prob fun L : LinExt α => (L.1 z : ℕ) = L.1 y + 1 ∧ (L.1 x : ℕ) = L.1 z + 1) ≤
      prob fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ L.1 x :=
    prob_mono fun L h => by omega
  have hg2 : (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 z + 1 ∧ (L.1 y : ℕ) = L.1 x + 1) ≤
      prob fun L : LinExt α => (L.1 z : ℕ) + 2 ≤ L.1 y :=
    prob_mono fun L h => by omega
  -- `f(z) < f(x)` is covered by `z, y, x` consecutive and the two gap events.
  have hcov1 : (prob fun L : LinExt α => L.Before z x) ≤ prob fun L : LinExt α =>
      ((L.1 y : ℕ) = L.1 z + 1 ∧ (L.1 x : ℕ) = L.1 y + 1) ∨
        ((L.1 y : ℕ) + 2 ≤ L.1 x ∨ (L.1 z : ℕ) + 2 ≤ L.1 y) := by
    refine prob_mono fun L h => ?_
    have h' : (L.1 z : ℕ) < L.1 x := h
    have n1 := pos_ne_of_ne L hxy'
    have n2 := pos_ne_of_ne L hyz'
    omega
  have hcov2 := prob_or_le
    (fun L : LinExt α => (L.1 y : ℕ) = L.1 z + 1 ∧ (L.1 x : ℕ) = L.1 y + 1)
    (fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ L.1 x ∨ (L.1 z : ℕ) + 2 ≤ L.1 y)
  have hcov3 := prob_or_le (fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ L.1 x)
    (fun L : LinExt α => (L.1 z : ℕ) + 2 ≤ L.1 y)
  linarith

/-! ### ACPP v2, Lemma 2.3 -/

/-- **ACPP v2, Lemma 2.3** (Case C), from Lemma 2.1 and the packing lemma, by the proof of
ACPP v2, Appendix A. Suppose `δ(P; x, y), δ(P; y, z) ≤ 67/242`; by Lemma 2.1,
`p = P[f(y) < f(x)]` and `p' = P[f(z) < f(y)]` are at most `67/242`. With
`t = P[f(x) = f(y) + 1]/p` and `t' = P[f(y) = f(z) + 1]/p'`, (A.1) is Lemma 6.2, (A.5) is the
packing lemma, and Claim A.1 gives `p, p' ≥ 65/242`. If `t ≤ v_p` (or `t' ≤ v_{p'}`), (A.7)
gives `h(z) - h(x) ≥ 5 - 11 · 67/242 + 1/12 > 2`; otherwise Claim A.2 and (A.1) give
`h(z) - h(x) > 5 - 11 · 67/242 + 1/22 = 2`. Both contradict `h(z) ≤ h(x) + 2`. -/
theorem acppLemma23_of_packing (hKL : KahnLinial) (hKS : KSPacking) : ACPPLemma23 := by
  intro β _ _ x y z hT hC
  by_contra hcon
  have hmax := not_lt.mp hcon
  have h62 := bftLemma62 hKS hT hC
  obtain ⟨hxy, -, hyz⟩ := hC
  obtain ⟨hxy', -, hyz', -, hhxy, hhyz, hhzx⟩ := hT
  have hp := prob_before_le_of_pairBalance_le hKL hxy' hhxy ((le_max_left _ _).trans hmax)
  have hp' := prob_before_le_of_pairBalance_le hKL hyz' hhyz ((le_max_right _ _).trans hmax)
  obtain ⟨hp0, ht0, ht1, l, hl, hH⟩ := packing_bound hKS hxy rfl rfl hp
  obtain ⟨hp0', ht0', ht1', l', hl', hH'⟩ := packing_bound hKS hyz rfl rfl hp'
  -- (A.1): `p(1 - t) + p'(1 - t') ≥ 1/11`.
  have hsplit := prob_before_eq_add x y
  have hsplit' := prob_before_eq_add y z
  set p := prob fun L : LinExt β => L.Before y x with hpdef
  set p' := prob fun L : LinExt β => L.Before z y with hp'def
  set t := (prob fun L : LinExt β => (L.1 x : ℕ) = L.1 y + 1) / p with htdef
  set t' := (prob fun L : LinExt β => (L.1 y : ℕ) = L.1 z + 1) / p' with ht'def
  have hpt : p * (1 - t) = prob fun L : LinExt β => (L.1 y : ℕ) + 2 ≤ L.1 x := by
    rw [htdef, mul_sub, mul_one, mul_div_cancel₀ _ hp0.ne']
    linarith
  have hpt' : p' * (1 - t') = prob fun L : LinExt β => (L.1 z : ℕ) + 2 ≤ L.1 y := by
    rw [ht'def, mul_sub, mul_one, mul_div_cancel₀ _ hp0'.ne']
    linarith
  -- (A.5) with Claim A.1: `p + p' ≥ 6/11`, so `p, p' ≥ 65/242`.
  have hA1 := claimA1 hp0 hp ht0 ht1 hl
  have hA1' := claimA1 hp0' hp' ht0' ht1' hl'
  have hp65 : 65 / 242 ≤ p := by linarith
  have hp65' : 65 / 242 ≤ p' := by linarith
  by_cases hv : p * packLam 2 t ≤ 1
  · have := packPhi_ge_of_le_vq (by linarith) hp ht0 ht1 hl hv
    linarith
  by_cases hv' : p' * packLam 2 t' ≤ 1
  · have := packPhi_ge_of_le_vq (by linarith) hp' ht0' ht1' hl' hv'
    linarith
  obtain ⟨hc, hcs⟩ := claimA2 hp0 hp ht0 ht1 (not_le.mp hv) hl
  obtain ⟨hc', hcs'⟩ := claimA2 hp0' hp' ht0' ht1' (not_le.mp hv') hl'
  rcases ht1.lt_or_eq with htl | hteq
  · have := hcs htl
    linarith
  rcases ht1'.lt_or_eq with htl' | hteq'
  · have := hcs' htl'
    linarith
  rw [hteq, sub_self, mul_zero] at hpt
  rw [hteq', sub_self, mul_zero] at hpt'
  linarith

end PosetSharedMiddle
