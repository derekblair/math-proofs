import MathProofs.FranklHeightSix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poonen's weight-share criterion and a pure kernel-`rfl` branch-and-bound verifier

Formalizes the weight-function and hypercube-share framework of Poonen (1992), Bošnjak–Marković
(2008, Lemma 2.1), and Marić–Živković–Vučković (2012, Sections 2–3):

* `exists_majority_of_sum_share_nonneg`: if `∑ A ∈ G, setShare S w A ≥ 0` for nonnegative
  weights `w` with positive total weight on `S`, then some `x ∈ S` lies in at least `|G| / 2`
  members of `G`.
* `sum_setShare_eq_sum_fibers`: partitions `G` into `S`-hypercube slices `slice G S K` indexed by
  `K = A \ S`, each union-closed and closed under unions with any member of `G` contained in `S`.
* `ssn` and `ssn_sound`: a pure `Nat` bitmask branch-and-bound checker over negative-share subsets
  of `Fin m` (`m ≤ 6`) with one-pass closure `ic` (Marić et al. Proposition 1.2) and optional
  forced/forbidden bitmasks. Its checks reduce purely in the Lean kernel by `rfl`.
-/

namespace FranklHeightSix

namespace Poonen

open Finset

/-! ### 1. Weight-share criterion and hypercube slicing -/

section WeightShare

variable {α : Type*} [DecidableEq α]

/-- Doubled share `2 * w(A ∩ S) - w(S)` of a set `A` with respect to weight `w` on `S`. -/
def setShare (S : Finset α) (w : α → ℕ) (A : Finset α) : ℤ :=
  2 * ∑ a ∈ A ∩ S, (w a : ℤ) - ∑ a ∈ S, (w a : ℤ)

/-- **Weight-share lemma (Bošnjak–Marković Lemma 2.1 / Marić et al. Lemma 2).**
If `∑ A ∈ G, setShare S w A ≥ 0` and `w` has positive total weight on `S`, then some `x ∈ S`
satisfies `|G| ≤ 2 * freq G x`. -/
theorem exists_majority_of_sum_share_nonneg {G : Finset (Finset α)} {S : Finset α} {w : α → ℕ}
    (hw : 0 < ∑ a ∈ S, w a) (hsum : 0 ≤ ∑ A ∈ G, setShare S w A) :
    ∃ x ∈ S, G.card ≤ 2 * freq G x := by
  by_contra hno
  push Not at hno
  have h1 : ∑ A ∈ G, ∑ a ∈ A ∩ S, (w a : ℤ) = ∑ a ∈ S, (w a : ℤ) * (freq G a : ℤ) := by
    calc
      ∑ A ∈ G, ∑ a ∈ A ∩ S, (w a : ℤ)
          = ∑ A ∈ G, ∑ a ∈ S, if a ∈ A then (w a : ℤ) else 0 := by
            refine sum_congr rfl fun A _ => ?_
            rw [← sum_filter]
            refine sum_congr ?_ fun _ _ => rfl
            ext a; simp [and_comm]
      _ = ∑ a ∈ S, ∑ A ∈ G, if a ∈ A then (w a : ℤ) else 0 := Finset.sum_comm
      _ = ∑ a ∈ S, (w a : ℤ) * (freq G a : ℤ) := by
            refine sum_congr rfl fun a _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
            rfl
  have h2 : ∑ A ∈ G, setShare S w A =
      ∑ a ∈ S, (w a : ℤ) * (2 * (freq G a : ℤ) - (G.card : ℤ)) := by
    simp only [setShare, sum_sub_distrib, ← Finset.mul_sum, h1, sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  have hlt : ∑ a ∈ S, (w a : ℤ) * (2 * (freq G a : ℤ) - (G.card : ℤ)) < 0 := by
    obtain ⟨a₀, ha₀, hwa₀⟩ : ∃ a₀ ∈ S, 0 < w a₀ := by
      by_contra h0; push Not at h0
      have : ∑ a ∈ S, w a = 0 := sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (h0 a ha)
      omega
    have hle : ∀ a ∈ S, (w a : ℤ) * (2 * (freq G a : ℤ) - (G.card : ℤ)) ≤ 0 := fun a ha => by
      have := hno a ha
      have hneg : 2 * (freq G a : ℤ) - (G.card : ℤ) < 0 := by omega
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
    have hst : (w a₀ : ℤ) * (2 * (freq G a₀ : ℤ) - (G.card : ℤ)) < 0 := by
      have := hno a₀ ha₀
      have hneg : 2 * (freq G a₀ : ℤ) - (G.card : ℤ) < 0 := by omega
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.2 hwa₀) hneg
    calc
      ∑ a ∈ S, (w a : ℤ) * (2 * (freq G a : ℤ) - (G.card : ℤ))
          < ∑ _a ∈ S, (0 : ℤ) := sum_lt_sum hle ⟨a₀, ha₀, hst⟩
      _ = 0 := sum_const_zero
  linarith

/-- The projection of the `S`-hypercube with base `K` onto `S`: `{A ∩ S | A ∈ G, A \ S = K}`. -/
def slice (G : Finset (Finset α)) (S K : Finset α) : Finset (Finset α) :=
  (G.filter (fun A => A \ S = K)).image (· ∩ S)

theorem mem_slice {G : Finset (Finset α)} {S K X : Finset α} :
    X ∈ slice G S K ↔ ∃ A ∈ G, A \ S = K ∧ A ∩ S = X := by
  simp [slice, and_assoc]

theorem slice_subset_powerset (G : Finset (Finset α)) (S K : Finset α) :
    slice G S K ⊆ S.powerset := by
  intro X hX
  obtain ⟨A, -, -, rfl⟩ := mem_slice.1 hX
  exact mem_powerset.2 inter_subset_right

theorem slice_nonempty {G : Finset (Finset α)} {S K : Finset α} (hK : K ∈ G.image (· \ S)) :
    (slice G S K).Nonempty := by
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hK
  exact ⟨A ∩ S, mem_slice.2 ⟨A, hA, rfl, rfl⟩⟩

theorem slice_unionClosed {G : Finset (Finset α)} (hcl : UnionClosed G) (S K : Finset α) :
    UnionClosed (slice G S K) := by
  intro X hX Y hY
  obtain ⟨A, hA, hAK, rfl⟩ := mem_slice.1 hX
  obtain ⟨B, hB, hBK, rfl⟩ := mem_slice.1 hY
  refine mem_slice.2 ⟨A ∪ B, hcl A hA B hB, ?_, ?_⟩
  · rw [union_sdiff_distrib, hAK, hBK, union_idempotent]
  · rw [union_inter_distrib_right]

theorem slice_closed_with {G : Finset (Finset α)} (hcl : UnionClosed G) {S K A₀ : Finset α}
    (hA₀ : A₀ ∈ G) (hsub : A₀ ⊆ S) {X : Finset α} (hX : X ∈ slice G S K) :
    X ∪ A₀ ∈ slice G S K := by
  obtain ⟨A, hA, hAK, rfl⟩ := mem_slice.1 hX
  refine mem_slice.2 ⟨A ∪ A₀, hcl A hA A₀ hA₀, ?_, ?_⟩
  · rw [union_sdiff_distrib, hAK, sdiff_eq_empty_iff_subset.2 hsub, union_empty]
  · rw [union_inter_distrib_right, inter_eq_left.2 hsub]

/-- Sum of `setShare S w` over `G` equals the sum over all nonempty `S`-hypercube slices. -/
theorem sum_setShare_eq_sum_slices (G : Finset (Finset α)) (S : Finset α) (w : α → ℕ) :
    ∑ A ∈ G, setShare S w A =
      ∑ K ∈ G.image (· \ S), ∑ X ∈ slice G S K, setShare S w X := by
  rw [← sum_fiberwise_of_maps_to (g := (· \ S)) fun A hA => mem_image_of_mem _ hA]
  refine sum_congr rfl fun K _ => ?_
  unfold slice
  rw [sum_image]
  · refine sum_congr rfl fun A _ => ?_
    simp [setShare, inter_assoc]
  · intro A hA B hB hAB
    have hAK := (mem_filter.1 hA).2
    have hBK := (mem_filter.1 hB).2
    ext a
    have h1 := Finset.ext_iff.1 hAB a
    have h2 := Finset.ext_iff.1 (hAK.trans hBK.symm) a
    simp only [mem_inter, mem_sdiff] at h1 h2
    tauto

/-- Share additivity across a split `S ⊆ U` into `S` and `U \ S`. -/
theorem setShare_split {U S : Finset α} (hSU : S ⊆ U) (w : α → ℕ) (A : Finset α) :
    setShare U w A = setShare S w (A ∩ S) + setShare (U \ S) w (A \ S) := by
  unfold setShare
  have hU : ∑ a ∈ U, (w a : ℤ) = ∑ a ∈ S, (w a : ℤ) + ∑ a ∈ U \ S, (w a : ℤ) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hSU]
  have hA : ∑ a ∈ A ∩ U, (w a : ℤ) =
      ∑ a ∈ A ∩ S, (w a : ℤ) + ∑ a ∈ A ∩ (U \ S), (w a : ℤ) := by
    rw [← sum_union]
    · congr 1
      ext a; simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · intro ⟨haA, haU⟩
        by_cases haS : a ∈ S
        · exact Or.inl ⟨haA, haS⟩
        · exact Or.inr ⟨haA, haU, haS⟩
      · rintro (⟨haA, haS⟩ | ⟨haA, haU, -⟩)
        · exact ⟨haA, hSU haS⟩
        · exact ⟨haA, haU⟩
    · rw [disjoint_left]
      intro a ha1 ha2
      exact (mem_sdiff.1 (mem_inter.1 ha2).2).2 (mem_inter.1 ha1).2
  have hAS : A ∩ S ∩ S = A ∩ S := by rw [inter_assoc, inter_self]
  have hAsU : (A \ S) ∩ (U \ S) = A ∩ (U \ S) := by
    ext a; simp only [mem_inter, mem_sdiff]; tauto
  rw [hU, hA, hAS, hAsU]; ring

/-- Weighted hypercube-slice decomposition (Bošnjak–Marković 2008, Section 2):
for `S ⊆ U`, summing `setShare U w` over `G` decomposes into slice shares on `S` plus
slice cardinalities weighted by `setShare (U \ S) w K`. -/
theorem sum_setShare_eq_sum_slices_weighted (G : Finset (Finset α)) {U S : Finset α}
    (hSU : S ⊆ U) (w : α → ℕ) :
    ∑ A ∈ G, setShare U w A =
      ∑ K ∈ G.image (· \ S),
        ((∑ X ∈ slice G S K, setShare S w X) +
          ((slice G S K).card : ℤ) * setShare (U \ S) w K) := by
  rw [← sum_fiberwise_of_maps_to (g := (· \ S)) fun A hA => mem_image_of_mem _ hA]
  refine sum_congr rfl fun K _ => ?_
  have hinj : Set.InjOn (· ∩ S) (G.filter fun A => A \ S = K) := by
    intro A hA B hB hAB
    have hAK := (mem_filter.1 hA).2
    have hBK := (mem_filter.1 hB).2
    ext a
    have h1 := Finset.ext_iff.1 hAB a
    have h2 := Finset.ext_iff.1 (hAK.trans hBK.symm) a
    simp only [mem_inter, mem_sdiff] at h1 h2
    tauto
  have hcard : (slice G S K).card = (G.filter fun A => A \ S = K).card := by
    unfold slice
    exact card_image_of_injOn hinj
  have hsumS : ∑ X ∈ slice G S K, setShare S w X =
      ∑ A ∈ G.filter (fun A => A \ S = K), setShare S w (A ∩ S) := by
    unfold slice
    rw [sum_image hinj]
  rw [hsumS, hcard]
  have hconst : ((G.filter fun A => A \ S = K).card : ℤ) * setShare (U \ S) w K =
      ∑ _A ∈ G.filter (fun A => A \ S = K), setShare (U \ S) w K := by
    rw [sum_const, nsmul_eq_mul]
  rw [hconst, ← sum_add_distrib]
  refine sum_congr rfl fun A hA => ?_
  rw [setShare_split hSU w A, (mem_filter.1 hA).2]

/-- **Poonen's criterion (Marić et al. Theorem 1).** If every nonempty `𝒜`-closed union-closed
subfamily `B ⊆ 2^S` has `∑ X ∈ B, setShare S w X ≥ 0`, then every union-closed `G ⊇ 𝒜` has an
element in `S` with frequency at least `|G| / 2`. -/
theorem exists_majority_of_slice_nonneg {G 𝒜 : Finset (Finset α)} {S : Finset α} {w : α → ℕ}
    (hcl : UnionClosed G) (hsub : 𝒜 ⊆ G) (hAS : ∀ A ∈ 𝒜, A ⊆ S) (hw : 0 < ∑ a ∈ S, w a)
    (hslice : ∀ B : Finset (Finset α), B ⊆ S.powerset → B.Nonempty → UnionClosed B →
      (∀ X ∈ B, ∀ A ∈ 𝒜, X ∪ A ∈ B) → 0 ≤ ∑ X ∈ B, setShare S w X) :
    ∃ x ∈ S, G.card ≤ 2 * freq G x := by
  refine exists_majority_of_sum_share_nonneg hw ?_
  rw [sum_setShare_eq_sum_slices]
  exact Finset.sum_nonneg fun K hK => hslice (slice G S K) (slice_subset_powerset G S K)
    (slice_nonempty hK) (slice_unionClosed hcl S K)
    fun X hX A hA => slice_closed_with hcl (hsub hA) (hAS A hA) hX

end WeightShare

/-! ### 2. Bitmask encoding of subsets of `Fin m` -/

/-- Encode a subset `s ⊆ Fin m` as a natural-number bitmask `< 2 ^ m`. -/
def encFin {m : ℕ} (s : Finset (Fin m)) : ℕ :=
  ∑ i ∈ s, 2 ^ i.val

theorem testBit_two_pow_add_of_false {a x : ℕ} (hx : x.testBit a = false) (j : ℕ) :
    (2 ^ a + x).testBit j = (decide (a = j) || x.testBit j) := by
  by_cases hlt : j < a
  · rw [Nat.testBit_two_pow_add_gt hlt]
    have hne : a ≠ j := by omega
    simp [hne]
  · have hmod : (x / 2 ^ a) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hx
      simp only [decide_eq_false_iff_not] at hx
      omega
    have hdiva : (2 ^ a + x) / 2 ^ a = 1 + x / 2 ^ a := by
      have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
      rw [add_comm, Nat.add_div_right _ hpos, add_comm]
    by_cases heq : a = j
    · subst heq
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiva]
      have h1 : (1 + x / 2 ^ a) % 2 = 1 := by omega
      simp [h1]
    · obtain ⟨d, rfl⟩ : ∃ d, j = a + (d + 1) := ⟨j - a - 1, by omega⟩
      have hne : a ≠ a + (d + 1) := by omega
      simp only [hne, decide_false, Bool.false_or]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (2 ^ a + x) / 2 ^ (a + (d + 1)) = x / 2 ^ (a + (d + 1)) := by
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiva]
        rw [Nat.pow_succ, mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hstep : (1 + x / 2 ^ a) / 2 = (x / 2 ^ a) / 2 := by omega
        rw [hstep]
      rw [hdiv]

theorem testBit_encFin {m : ℕ} (s : Finset (Fin m)) (j : ℕ) :
    (encFin s).testBit j = if h : j < m then decide (⟨j, h⟩ ∈ s) else false := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [encFin, sum_empty, Nat.zero_testBit]
    split_ifs <;> simp
  | insert a t ha ih =>
    have hfalse : (encFin t).testBit a.val = false := by
      rw [ih a.val]
      simp [a.isLt, ha]
    rw [encFin, sum_insert ha]
    change (2 ^ a.val + encFin t).testBit j = _
    rw [testBit_two_pow_add_of_false hfalse j, ih j]
    split_ifs with hj
    · by_cases hja : a.val = j
      · have : (⟨j, hj⟩ : Fin m) = a := Fin.ext hja.symm
        subst this; simp
      · simp [hja, Fin.ext_iff, Ne.symm hja]
    · have : a.val ≠ j := fun h => hj (h ▸ a.isLt)
      simp [this]

theorem encFin_lt {m : ℕ} (s : Finset (Fin m)) : encFin s < 2 ^ m := by
  refine Nat.lt_pow_two_of_testBit (encFin s) fun j hj => ?_
  rw [testBit_encFin]
  simp [show ¬ j < m by omega]

theorem encFin_union {m : ℕ} (s t : Finset (Fin m)) :
    encFin (s ∪ t) = Nat.lor (encFin s) (encFin t) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [show (Nat.lor (encFin s) (encFin t)).testBit j =
      ((encFin s).testBit j || (encFin t).testBit j) from Nat.testBit_lor _ _ _]
  rw [testBit_encFin, testBit_encFin, testBit_encFin]
  split_ifs with hj
  · by_cases hs : (⟨j, hj⟩ : Fin m) ∈ s <;> by_cases ht : (⟨j, hj⟩ : Fin m) ∈ t <;> simp [hs, ht]
  · rfl

theorem encFin_inj {m : ℕ} {s t : Finset (Fin m)} (h : encFin s = encFin t) : s = t := by
  ext i
  have := congrArg (fun n => n.testBit i.val) h
  simpa [testBit_encFin, i.isLt] using this

theorem encFin_empty {m : ℕ} : encFin (∅ : Finset (Fin m)) = 0 := rfl

theorem encFin_singleton {m : ℕ} (i : Fin m) : encFin ({i} : Finset (Fin m)) = 2 ^ i.val := by
  simp [encFin]

/-- Pull back a subset `X ⊆ S` along an injection `e : Fin m → α` into `Finset (Fin m)`. -/
def pullFin {α : Type*} [DecidableEq α] {m : ℕ} (e : Fin m → α) (X : Finset α) :
    Finset (Fin m) :=
  univ.filter fun i => e i ∈ X

theorem pullFin_union {α : Type*} [DecidableEq α] {m : ℕ} (e : Fin m → α) (X Y : Finset α) :
    pullFin e (X ∪ Y) = pullFin e X ∪ pullFin e Y := by
  ext i; simp [pullFin, mem_union]

theorem pullFin_injOn {α : Type*} [DecidableEq α] {m : ℕ} {e : Fin m → α}
    {X Y : Finset α} (hX : X ⊆ univ.image e) (hY : Y ⊆ univ.image e)
    (h : pullFin e X = pullFin e Y) : X = Y := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hX ha)
    have hi : i ∈ pullFin e X := mem_filter.2 ⟨mem_univ _, ha⟩
    rw [h] at hi
    exact (mem_filter.1 hi).2
  · intro ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hY ha)
    have hi : i ∈ pullFin e Y := mem_filter.2 ⟨mem_univ _, ha⟩
    rw [← h] at hi
    exact (mem_filter.1 hi).2

theorem sum_weight_pullFin {α : Type*} [DecidableEq α] {m : ℕ} {e : Fin m → α}
    (he : Function.Injective e) (w : Fin m → ℕ) (wf : α → ℕ)
    (hwf : ∀ i, wf (e i) = w i) (X : Finset α) :
    ∑ a ∈ X ∩ univ.image e, (wf a : ℤ) = ∑ i ∈ pullFin e X, (w i : ℤ) := by
  have heq : X ∩ univ.image e = (pullFin e X).image e := by
    ext a; simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter, pullFin]
    constructor
    · rintro ⟨ha, i, rfl⟩; exact ⟨i, ha, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
  rw [heq, sum_image fun i _ j _ hij => he hij]
  exact sum_congr rfl fun i _ => by rw [hwf i]

/-! ### 3. Pure kernel-`rfl` branch-and-bound verifier (`ssn`) -/

/-- Test whether bit `x` is set in bitmask `g`. -/
@[inline] def hasBit (g x : ℕ) : Bool :=
  !Nat.beq (Nat.land g (Nat.shiftLeft 1 x)) 0

theorem hasBit_eq_testBit (g x : ℕ) : hasBit g x = g.testBit x := by
  unfold hasBit
  have h1 : Nat.shiftLeft 1 x = 2 ^ x := by simp [Nat.shiftLeft_eq]
  rw [h1]
  cases hb : g.testBit x
  · have h0 : Nat.land g (2 ^ x) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      change (g &&& 2 ^ x).testBit k = (0 : ℕ).testBit k
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hxk : x = k
      · subst hxk; simp [hb]
      · simp [hxk]
    change (!Nat.beq (Nat.land g (2 ^ x)) 0) = false
    rw [h0]; rfl
  · have hne : Nat.land g (2 ^ x) ≠ 0 := by
      intro h0
      have := congrArg (fun n => n.testBit x) h0
      change (g &&& 2 ^ x).testBit x = (0 : ℕ).testBit x at this
      rw [Nat.testBit_and, Nat.testBit_two_pow, hb, Nat.zero_testBit] at this
      simp at this
    change (!Nat.beq (Nat.land g (2 ^ x)) 0) = true
    cases hq : Nat.beq (Nat.land g (2 ^ x)) 0
    · rfl
    · exact (hne (Nat.eq_of_beq_eq_true hq)).elim

/-- Add single code `x` to bitmask state `(g, el, sp, sn)` if absent. -/
def addMask (shP shN : ℕ → ℕ) (x g : ℕ) (el : List ℕ) (sp sn : ℕ) :
    ℕ × List ℕ × ℕ × ℕ :=
  let bx := Nat.shiftLeft 1 x
  if Nat.beq (Nat.land g bx) 0 then
    (Nat.lor g bx, x :: el, sp + shP x, sn + shN x)
  else
    (g, el, sp, sn)

/-- Add all `Nat.lor u v` (`v ∈ vs`) to bitmask state `(g, el, sp, sn)`. -/
def addOrList (shP shN : ℕ → ℕ) (u : ℕ) :
    List ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ × List ℕ × ℕ × ℕ
  | [], g, el, sp, sn => (g, el, sp, sn)
  | v :: vs, g, el, sp, sn =>
    let uv := Nat.lor u v
    let buv := Nat.shiftLeft 1 uv
    if Nat.beq (Nat.land g buv) 0 then
      addOrList shP shN u vs (Nat.lor g buv) (uv :: el) (sp + shP uv) (sn + shN uv)
    else
      addOrList shP shN u vs g el sp sn

/-- One-pass insert-and-close `ic_A x G = G ∪ {x} ∪ {x ∪ a | a ∈ A} ∪ {x ∪ u | u ∈ G}`. -/
def ic (A : List ℕ) (shP shN : ℕ → ℕ) (x g : ℕ) (el : List ℕ) (sp sn : ℕ) :
    ℕ × List ℕ × ℕ × ℕ :=
  let (g1, el1, sp1, sn1) := addMask shP shN x g el sp sn
  let (g2, el2, sp2, sn2) := addOrList shP shN x A g1 el1 sp1 sn1
  addOrList shP shN x el g2 el2 sp2 sn2

/-- Upper bound on the remaining negative-share magnitude outside `g`. -/
def remNegSum (g : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_, bx, nx) :: ys =>
    let r := remNegSum g ys
    if Nat.beq (Nat.land g bx) 0 then nx + r else r

/-- Pure kernel-`rfl` branch-and-bound checker verifying `∑ x ∈ B, (shP x - shN x) ≥ tp - tn`
for every nonempty `A`-closed union-closed code family `B ⊇ G` avoiding `forbid`. -/
def ssn (A : List ℕ) (shP shN : ℕ → ℕ) (forbid tp tn : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → List ℕ → ℕ → ℕ → Bool
  | [], g, _, sp, sn =>
    if Nat.beq g 0 then Nat.ble tp tn else Nat.ble (sn + tp) (sp + tn)
  | (x, bx, nx) :: xs, g, el, sp, sn =>
    if Nat.ble (sn + remNegSum g ((x, bx, nx) :: xs) + tp) (sp + tn) then true
    else if Nat.beq (Nat.land g bx) 0 then
      let (g1, el1, sp1, sn1) := ic A shP shN x g el sp sn
      let ok1 :=
        if Nat.beq (Nat.land g1 forbid) 0 then
          ssn A shP shN forbid tp tn xs g1 el1 sp1 sn1
        else true
      if ok1 then ssn A shP shN forbid tp tn xs g el sp sn
      else false
    else
      ssn A shP shN forbid tp tn xs g el sp sn

/-- Close a list of initial forced codes into a starting state `(g, el, sp, sn)`. -/
def initState (A : List ℕ) (shP shN : ℕ → ℕ) : List ℕ → ℕ × List ℕ × ℕ × ℕ
  | [] => (0, [], 0, 0)
  | x :: xs =>
    let (g, el, sp, sn) := initState A shP shN xs
    ic A shP shN x g el sp sn

/-! ### 4. Soundness proof of `ssn` -/

/-- State invariant: `(g, el, sp, sn)` faithfully encodes `G : Finset ℕ`. -/
structure StateInv (shP shN : ℕ → ℕ) (G : Finset ℕ) (g : ℕ) (el : List ℕ) (sp sn : ℕ) : Prop where
  bit : ∀ x, x ∈ G ↔ g.testBit x = true
  mem : ∀ x, x ∈ el ↔ x ∈ G
  sum : (sp : ℤ) - (sn : ℤ) = ∑ x ∈ G, ((shP x : ℤ) - (shN x : ℤ))

theorem stateInv_empty (shP shN : ℕ → ℕ) : StateInv shP shN ∅ 0 [] 0 0 :=
  ⟨fun _ => by simp, fun _ => by simp, by simp⟩

theorem land_shiftLeft_eq_zero_iff (g x : ℕ) :
    Nat.beq (Nat.land g (Nat.shiftLeft 1 x)) 0 = true ↔ g.testBit x = false := by
  have h := hasBit_eq_testBit g x
  unfold hasBit at h
  cases hb : Nat.beq (Nat.land g (Nat.shiftLeft 1 x)) 0
  · rw [hb] at h; simp [← h]
  · rw [hb] at h; simp [← h]

theorem addMask_inv {shP shN : ℕ → ℕ} {G : Finset ℕ} {x g : ℕ} {el : List ℕ} {sp sn : ℕ}
    (h : StateInv shP shN G g el sp sn) :
    let r := addMask shP shN x g el sp sn
    StateInv shP shN (insert x G) r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  dsimp only [addMask]
  cases hbeq : Nat.beq (Nat.land g (Nat.shiftLeft 1 x)) 0
  · have hmem : x ∈ G := (h.bit x).2 (by
      have hne : g.testBit x ≠ false := fun hf => by
        have ht := (land_shiftLeft_eq_zero_iff g x).2 hf
        rw [hbeq] at ht; exact Bool.false_ne_true ht
      cases ht : g.testBit x
      · exact (hne ht).elim
      · rfl)
    simpa [hbeq, insert_eq_of_mem hmem] using h
  · have hnot : x ∉ G := fun hx => by
      have h1 := (h.bit x).1 hx
      have h2 := (land_shiftLeft_eq_zero_iff g x).1 hbeq
      rw [h1] at h2; cases h2
    simp only [↓reduceIte]
    refine ⟨fun y => ?_, fun y => ?_, ?_⟩
    · rw [mem_insert, h.bit y]
      change y = x ∨ g.testBit y = true ↔ (g ||| 1 <<< x).testBit y = true
      rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    · simp [List.mem_cons, h.mem]
    · rw [sum_insert hnot, ← h.sum]
      push_cast; ring

theorem addOrList_inv {shP shN : ℕ → ℕ} {u : ℕ} :
    ∀ (vs : List ℕ) {G : Finset ℕ} {g : ℕ} {el : List ℕ} {sp sn : ℕ},
      StateInv shP shN G g el sp sn →
      let r := addOrList shP shN u vs g el sp sn
      StateInv shP shN (G ∪ (vs.map (Nat.lor u)).toFinset) r.1 r.2.1 r.2.2.1 r.2.2.2
  | [], G, g, el, sp, sn, h => by simpa [addOrList] using h
  | v :: vs, G, g, el, sp, sn, h => by
    have hstep :
        let r1 := addMask shP shN (Nat.lor u v) g el sp sn
        addOrList shP shN u (v :: vs) g el sp sn =
          addOrList shP shN u vs r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 := by
      dsimp only [addOrList, addMask]
      split_ifs <;> rfl
    rw [hstep]
    have h1 := addMask_inv (x := Nat.lor u v) h
    have h2 := addOrList_inv (u := u) vs h1
    have heq : insert (Nat.lor u v) G ∪ (vs.map (Nat.lor u)).toFinset =
        G ∪ ((v :: vs).map (Nat.lor u)).toFinset := by
      ext y; simp [mem_union, mem_insert]
    rwa [heq] at h2

/-- Closure set produced by `ic A x G`. -/
def icSet (A : List ℕ) (x : ℕ) (G : Finset ℕ) : Finset ℕ :=
  insert x G ∪ (A.map (Nat.lor x)).toFinset ∪ G.image (Nat.lor x)

theorem ic_inv {A : List ℕ} {shP shN : ℕ → ℕ} {G : Finset ℕ} {x g : ℕ} {el : List ℕ} {sp sn : ℕ}
    (h : StateInv shP shN G g el sp sn) :
    let r := ic A shP shN x g el sp sn
    StateInv shP shN (icSet A x G) r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  dsimp only [ic]
  have h1 := addMask_inv (x := x) h
  have h2 := addOrList_inv (u := x) A h1
  have h3 := addOrList_inv (u := x) el h2
  have heq : (el.map (Nat.lor x)).toFinset = G.image (Nat.lor x) := by
    ext y; simp [h.mem]
  rwa [heq] at h3

theorem icSet_subset {A : List ℕ} {B G : Finset ℕ} {x : ℕ}
    (hGB : G ⊆ B) (hxB : x ∈ B)
    (huc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (hA : ∀ y ∈ B, ∀ a ∈ A, Nat.lor y a ∈ B) :
    icSet A x G ⊆ B := by
  intro y hy
  simp only [icSet, mem_union, mem_insert, List.mem_toFinset, List.mem_map, mem_image] at hy
  rcases hy with ((rfl | hyG) | ⟨a, haA, rfl⟩) | ⟨u, huG, rfl⟩
  · exact hxB
  · exact hGB hyG
  · exact hA x hxB a haA
  · exact huc x hxB u (hGB huG)

theorem subset_icSet (A : List ℕ) (x : ℕ) (G : Finset ℕ) : G ⊆ icSet A x G := by
  intro y hy; simp [icSet, hy]

theorem mem_icSet_self (A : List ℕ) (x : ℕ) (G : Finset ℕ) : x ∈ icSet A x G := by
  simp [icSet]

theorem lor_assoc_nat (a b c : ℕ) : Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := by
  apply Nat.eq_of_testBit_eq; intro k
  change ((a ||| b) ||| c).testBit k = (a ||| (b ||| c)).testBit k
  simp [Nat.testBit_or, Bool.or_assoc]

theorem lor_comm_nat (a b : ℕ) : Nat.lor a b = Nat.lor b a := by
  apply Nat.eq_of_testBit_eq; intro k
  change (a ||| b).testBit k = (b ||| a).testBit k
  simp [Nat.testBit_or, Bool.or_comm]

theorem lor_self_nat (a : ℕ) : Nat.lor a a = a := by
  apply Nat.eq_of_testBit_eq; intro k
  change (a ||| a).testBit k = a.testBit k
  simp

theorem icSet_closed {A : List ℕ} {G : Finset ℕ} {x : ℕ}
    (hA_uc : ∀ a ∈ A, ∀ b ∈ A, Nat.lor a b ∈ A)
    (hG_uc : ∀ u ∈ G, ∀ v ∈ G, Nat.lor u v ∈ G)
    (hG_A : ∀ u ∈ G, ∀ a ∈ A, Nat.lor u a ∈ G) :
    (∀ u ∈ icSet A x G, ∀ v ∈ icSet A x G, Nat.lor u v ∈ icSet A x G) ∧
    (∀ u ∈ icSet A x G, ∀ a ∈ A, Nat.lor u a ∈ icSet A x G) := by
  have mem_iff : ∀ y, y ∈ icSet A x G ↔
      y = x ∨ y ∈ G ∨ (∃ a ∈ A, Nat.lor x a = y) ∨ (∃ u ∈ G, Nat.lor x u = y) := by
    intro y; simp [icSet]
  have hleft : ∀ u, u ∈ icSet A x G → Nat.lor x u ∈ icSet A x G := by
    intro u hu
    rw [mem_iff] at hu ⊢
    rcases hu with rfl | huG | ⟨a, ha, rfl⟩ | ⟨v, hv, rfl⟩
    · left; exact lor_self_nat u
    · right; right; right; exact ⟨u, huG, rfl⟩
    · right; right; left; exact ⟨a, ha, by rw [← lor_assoc_nat, lor_self_nat]⟩
    · right; right; right; exact ⟨v, hv, by rw [← lor_assoc_nat, lor_self_nat]⟩
  have hwithG : ∀ u ∈ G, ∀ v ∈ icSet A x G, Nat.lor u v ∈ icSet A x G := by
    intro u hu v hv
    rw [mem_iff] at hv ⊢
    rcases hv with rfl | hvG | ⟨a, ha, rfl⟩ | ⟨w, hw, rfl⟩
    · right; right; right; exact ⟨u, hu, lor_comm_nat v u⟩
    · right; left; exact hG_uc u hu v hvG
    · right; right; right
      refine ⟨Nat.lor u a, hG_A u hu a ha, ?_⟩
      rw [lor_comm_nat x, lor_assoc_nat, lor_comm_nat a x, ← lor_assoc_nat]
    · right; right; right
      refine ⟨Nat.lor u w, hG_uc u hu w hw, ?_⟩
      rw [lor_comm_nat x, lor_assoc_nat, lor_comm_nat w x, ← lor_assoc_nat]
  have hwithA : ∀ u ∈ icSet A x G, ∀ a ∈ A, Nat.lor u a ∈ icSet A x G := by
    intro u hu a ha
    rw [mem_iff] at hu ⊢
    rcases hu with rfl | huG | ⟨b, hb, rfl⟩ | ⟨w, hw, rfl⟩
    · right; right; left; exact ⟨a, ha, rfl⟩
    · right; left; exact hG_A u huG a ha
    · right; right; left; exact ⟨Nat.lor b a, hA_uc b hb a ha, (lor_assoc_nat x b a).symm⟩
    · right; right; right; exact ⟨Nat.lor w a, hG_A w hw a ha, (lor_assoc_nat x w a).symm⟩
  refine ⟨fun u hu v hv => ?_, hwithA⟩
  rw [mem_iff] at hu
  rcases hu with rfl | huG | ⟨a, ha, rfl⟩ | ⟨w, hw, rfl⟩
  · exact hleft v hv
  · exact hwithG u huG v hv
  · rw [lor_assoc_nat, lor_comm_nat a v]
    exact hleft _ (hwithA v hv a ha)
  · rw [lor_assoc_nat]
    exact hleft _ (hwithG w hw v hv)

theorem sum_neg_le_remNegSum {shN : ℕ → ℕ} {G : Finset ℕ} {g : ℕ}
    (hbit : ∀ x, x ∈ G ↔ g.testBit x = true) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (S : Finset ℕ),
      (∀ x ∈ S, x ∉ G ∧ ∃ bx, (x, bx, shN x) ∈ L ∧ bx = Nat.shiftLeft 1 x) →
      ∑ x ∈ S, shN x ≤ remNegSum g L
  | [], S, hS => by
    have hSe : S = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨-, bx, hm, -⟩ := hS x hx
      exact List.not_mem_nil hm
    simp [hSe, remNegSum]
  | (y, by_, ny) :: ys, S, hS => by
    dsimp only [remNegSum]
    by_cases hyS : y ∈ S
    · obtain ⟨hyG, bx, hmem, hbx⟩ := hS y hyS
      have htest : g.testBit y = false := by
        cases ht : g.testBit y
        · rfl
        · exact (hyG ((hbit y).2 ht)).elim
      have hS' : ∀ x ∈ S.erase y,
          x ∉ G ∧ ∃ bx', (x, bx', shN x) ∈ ys ∧ bx' = Nat.shiftLeft 1 x := by
        intro x hx
        obtain ⟨hxy, hxS⟩ := mem_erase.1 hx
        obtain ⟨hxG, bx', hm', hbx'⟩ := hS x hxS
        rcases List.mem_cons.1 hm' with heq | hm''
        · cases heq; exact (hxy rfl).elim
        · exact ⟨hxG, bx', hm'', hbx'⟩
      have ih := sum_neg_le_remNegSum hbit ys (S.erase y) hS'
      by_cases hcond : by_ = Nat.shiftLeft 1 y ∧ ny = shN y
      · rcases hcond with ⟨rfl, rfl⟩
        have hbeq : Nat.beq (Nat.land g (Nat.shiftLeft 1 y)) 0 = true :=
          (land_shiftLeft_eq_zero_iff g y).2 htest
        simp only [hbeq, ↓reduceIte]
        have hadd := add_sum_erase S shN hyS
        omega
      · have hS2 : ∀ x ∈ S, x ∉ G ∧ ∃ bx', (x, bx', shN x) ∈ ys ∧ bx' = Nat.shiftLeft 1 x := by
          intro x hx
          obtain ⟨hxG, bx', hm', hbx'⟩ := hS x hx
          rcases List.mem_cons.1 hm' with heq | hm''
          · cases heq; exact (hcond ⟨hbx', rfl⟩).elim
          · exact ⟨hxG, bx', hm'', hbx'⟩
        have ih2 := sum_neg_le_remNegSum hbit ys S hS2
        split_ifs <;> omega
    · have hS' : ∀ x ∈ S, x ∉ G ∧ ∃ bx', (x, bx', shN x) ∈ ys ∧ bx' = Nat.shiftLeft 1 x := by
        intro x hx
        obtain ⟨hxG, bx', hm', hbx'⟩ := hS x hx
        rcases List.mem_cons.1 hm' with heq | hm''
        · cases heq; exact (hyS hx).elim
        · exact ⟨hxG, bx', hm'', hbx'⟩
      have ih := sum_neg_le_remNegSum hbit ys S hS'
      split_ifs <;> omega

theorem land_forbid_eq_zero {B : Finset ℕ} {g forbid : ℕ}
    (hG : ∀ x, g.testBit x = true → x ∈ B)
    (hforb : ∀ x ∈ B, forbid.testBit x = false) :
    Nat.beq (Nat.land g forbid) 0 = true := by
  have h0 : Nat.land g forbid = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    change (g &&& forbid).testBit k = (0 : ℕ).testBit k
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hg : g.testBit k
    · rfl
    · rw [hforb k (hG k hg)]; rfl
  rw [h0]; rfl

/-- **Main soundness theorem of `ssn`.** -/
theorem ssn_sound {A : List ℕ} {shP shN : ℕ → ℕ} {forbid tp tn : ℕ}
    (hA_uc : ∀ a ∈ A, ∀ b ∈ A, Nat.lor a b ∈ A)
    {B : Finset ℕ} (hBne : B.Nonempty)
    (hB_uc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (hB_A : ∀ x ∈ B, ∀ a ∈ A, Nat.lor x a ∈ B)
    (hB_forb : ∀ x ∈ B, forbid.testBit x = false) :
    ∀ (L : List (ℕ × ℕ × ℕ)) {G : Finset ℕ} {g : ℕ} {el : List ℕ} {sp sn : ℕ},
      StateInv shP shN G g el sp sn →
      G ⊆ B →
      (∀ u ∈ G, ∀ v ∈ G, Nat.lor u v ∈ G) →
      (∀ u ∈ G, ∀ a ∈ A, Nat.lor u a ∈ G) →
      (∀ x ∈ B \ G, (shP x : ℤ) - (shN x : ℤ) < 0 →
        shP x = 0 ∧ (x, Nat.shiftLeft 1 x, shN x) ∈ L) →
      ssn A shP shN forbid tp tn L g el sp sn = true →
      (tp : ℤ) - (tn : ℤ) ≤ ∑ x ∈ B, ((shP x : ℤ) - (shN x : ℤ))
  | [], G, g, el, sp, sn, hinv, hGB, _, _, hcov, hchk => by
    dsimp only [ssn] at hchk
    have hrest : 0 ≤ ∑ x ∈ B \ G, ((shP x : ℤ) - (shN x : ℤ)) :=
      Finset.sum_nonneg fun x hx => by
        by_contra hlt; push Not at hlt
        have := (hcov x hx hlt).2; simp at this
    have hsplit : ∑ x ∈ B, ((shP x : ℤ) - (shN x : ℤ)) =
        ∑ x ∈ G, ((shP x : ℤ) - (shN x : ℤ)) + ∑ x ∈ B \ G, ((shP x : ℤ) - (shN x : ℤ)) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hGB]
    rw [hsplit, ← hinv.sum]
    cases hg0 : Nat.beq g 0
    · simp only [hg0, Bool.false_eq_true, ↓reduceIte] at hchk
      have hle := Nat.le_of_ble_eq_true hchk
      omega
    · simp only [hg0, ↓reduceIte] at hchk
      have hle := Nat.le_of_ble_eq_true hchk
      have hg : g = 0 := Nat.eq_of_beq_eq_true hg0
      have hGe : G = ∅ := eq_empty_of_forall_notMem fun x hx => by
        have := (hinv.bit x).1 hx; rw [hg, Nat.zero_testBit] at this; simp at this
      have hsp : (sp : ℤ) - (sn : ℤ) = 0 := by rw [hinv.sum, hGe, sum_empty]
      omega
  | (x, bx, nx) :: xs, G, g, el, sp, sn, hinv, hGB, hGuc, hGA, hcov, hchk => by
    dsimp only [ssn] at hchk
    by_cases hprune : Nat.ble (sn + remNegSum g ((x, bx, nx) :: xs) + tp) (sp + tn) = true
    · have hle := Nat.le_of_ble_eq_true hprune
      set N := (B \ G).filter fun y => (shP y : ℤ) - (shN y : ℤ) < 0
      have hN_le : ∑ y ∈ N, shN y ≤ remNegSum g ((x, bx, nx) :: xs) :=
        sum_neg_le_remNegSum hinv.bit _ N fun y hy => by
          obtain ⟨hyBG, hneg⟩ := mem_filter.1 hy
          exact ⟨(mem_sdiff.1 hyBG).2, Nat.shiftLeft 1 y, (hcov y hyBG hneg).2, rfl⟩
      have hrest : -(remNegSum g ((x, bx, nx) :: xs) : ℤ) ≤
          ∑ y ∈ B \ G, ((shP y : ℤ) - (shN y : ℤ)) := by
        have hpart : ∑ y ∈ B \ G, ((shP y : ℤ) - (shN y : ℤ)) =
            ∑ y ∈ N, ((shP y : ℤ) - (shN y : ℤ)) +
            ∑ y ∈ (B \ G).filter (fun y => ¬ ((shP y : ℤ) - (shN y : ℤ) < 0)),
              ((shP y : ℤ) - (shN y : ℤ)) := by
          rw [← sum_filter_add_sum_filter_not (B \ G) (fun y => (shP y : ℤ) - (shN y : ℤ) < 0)]
        have hpos : 0 ≤ ∑ y ∈ (B \ G).filter (fun y => ¬ ((shP y : ℤ) - (shN y : ℤ) < 0)),
            ((shP y : ℤ) - (shN y : ℤ)) := Finset.sum_nonneg fun y hy => by
          have := (mem_filter.1 hy).2; omega
        have hNeq : ∑ y ∈ N, ((shP y : ℤ) - (shN y : ℤ)) = -((∑ y ∈ N, shN y : ℕ) : ℤ) := by
          push_cast [Nat.cast_sum]
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun y hy => ?_
          obtain ⟨hyBG, hneg⟩ := mem_filter.1 hy
          have h0 := (hcov y hyBG hneg).1
          simp [h0]
        rw [hpart, hNeq]
        omega
      have hsplit : ∑ y ∈ B, ((shP y : ℤ) - (shN y : ℤ)) =
          ∑ y ∈ G, ((shP y : ℤ) - (shN y : ℤ)) + ∑ y ∈ B \ G, ((shP y : ℤ) - (shN y : ℤ)) := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hGB]
      rw [hsplit, ← hinv.sum]
      omega
    · simp only [Bool.eq_false_iff.2 hprune, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hgx : Nat.beq (Nat.land g bx) 0
      · simp only [hgx, Bool.false_eq_true, ↓reduceIte] at hchk
        refine ssn_sound hA_uc hBne hB_uc hB_A hB_forb xs hinv hGB hGuc hGA ?_ hchk
        intro y hyBG hneg
        obtain ⟨h0, hm⟩ := hcov y hyBG hneg
        refine ⟨h0, ?_⟩
        rcases List.mem_cons.1 hm with heq | hm'
        · rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, -⟩
          have hyG : y ∈ G := (hinv.bit y).2 (by
            have hne : g.testBit y ≠ false := fun hf => by
              have ht := (land_shiftLeft_eq_zero_iff g y).2 hf
              rw [hgx] at ht; exact Bool.false_ne_true ht
            cases ht : g.testBit y
            · exact (hne ht).elim
            · rfl)
          exact ((mem_sdiff.1 hyBG).2 hyG).elim
        · exact hm'
      · simp only [hgx, ↓reduceIte] at hchk
        by_cases hxB : x ∈ B
        · have hinv1 := ic_inv (A := A) (x := x) hinv
          have hG1B : icSet A x G ⊆ B := icSet_subset hGB hxB hB_uc hB_A
          obtain ⟨hG1uc, hG1A⟩ := icSet_closed hA_uc hGuc hGA
          have hforb1 : Nat.beq (Nat.land (ic A shP shN x g el sp sn).1 forbid) 0 = true :=
            land_forbid_eq_zero (fun k hk => hG1B ((hinv1.bit k).2 hk)) hB_forb
          simp only [hforb1, ↓reduceIte] at hchk
          have hok1 : ssn A shP shN forbid tp tn xs (ic A shP shN x g el sp sn).1
              (ic A shP shN x g el sp sn).2.1 (ic A shP shN x g el sp sn).2.2.1
              (ic A shP shN x g el sp sn).2.2.2 = true := by
            cases h1 : ssn A shP shN forbid tp tn xs (ic A shP shN x g el sp sn).1
                (ic A shP shN x g el sp sn).2.1 (ic A shP shN x g el sp sn).2.2.1
                (ic A shP shN x g el sp sn).2.2.2
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hchk
            · rfl
          refine ssn_sound hA_uc hBne hB_uc hB_A hB_forb xs hinv1 hG1B hG1uc hG1A ?_ hok1
          intro y hy hneg
          obtain ⟨hyB, hyG1⟩ := mem_sdiff.1 hy
          have hyBG : y ∈ B \ G := mem_sdiff.2 ⟨hyB, fun h => hyG1 (subset_icSet A x G h)⟩
          obtain ⟨h0, hm⟩ := hcov y hyBG hneg
          refine ⟨h0, ?_⟩
          rcases List.mem_cons.1 hm with heq | hm'
          · rcases Prod.mk.inj heq with ⟨rfl, -⟩
            exact (hyG1 (mem_icSet_self A y G)).elim
          · exact hm'
        · have hok2 : ssn A shP shN forbid tp tn xs g el sp sn = true := by
            split_ifs at hchk <;> exact hchk
          refine ssn_sound hA_uc hBne hB_uc hB_A hB_forb xs hinv hGB hGuc hGA ?_ hok2
          intro y hyBG hneg
          obtain ⟨h0, hm⟩ := hcov y hyBG hneg
          refine ⟨h0, ?_⟩
          rcases List.mem_cons.1 hm with heq | hm'
          · rcases Prod.mk.inj heq with ⟨rfl, -⟩
            exact (hxB (mem_sdiff.1 hyBG).1).elim
          · exact hm'

theorem initState_inv {A : List ℕ} {shP shN : ℕ → ℕ}
    (hA_uc : ∀ a ∈ A, ∀ b ∈ A, Nat.lor a b ∈ A)
    {B : Finset ℕ} (hB_uc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (hB_A : ∀ x ∈ B, ∀ a ∈ A, Nat.lor x a ∈ B) :
    ∀ (init : List ℕ), (∀ x ∈ init, x ∈ B) →
      let r := initState A shP shN init
      ∃ G : Finset ℕ, StateInv shP shN G r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
        G ⊆ B ∧ (∀ u ∈ G, ∀ v ∈ G, Nat.lor u v ∈ G) ∧
        (∀ u ∈ G, ∀ a ∈ A, Nat.lor u a ∈ G)
  | [], _ => ⟨∅, stateInv_empty shP shN, empty_subset _, fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  | x :: xs, hinit => by
    obtain ⟨G, hinv, hGB, hGuc, hGA⟩ :=
      initState_inv hA_uc hB_uc hB_A xs fun y hy => hinit y (List.mem_cons_of_mem _ hy)
    refine ⟨icSet A x G, ic_inv hinv,
      icSet_subset hGB (hinit x (List.mem_cons_self ..)) hB_uc hB_A,
      icSet_closed hA_uc hGuc hGA⟩

/-- Top-level wrapper for checking `∑ x ∈ B, (shP x - shN x) ≥ tp - tn` via `initState` + `ssn`. -/
def checkSSN (A : List ℕ) (shP shN : ℕ → ℕ) (init : List ℕ) (forbid tp tn : ℕ)
    (neg : List (ℕ × ℕ × ℕ)) : Bool :=
  let (g0, el0, sp0, sn0) := initState A shP shN init
  if Nat.beq (Nat.land g0 forbid) 0 then
    ssn A shP shN forbid tp tn neg g0 el0 sp0 sn0
  else true

theorem checkSSN_sound {A : List ℕ} {shP shN : ℕ → ℕ} {init : List ℕ} {forbid tp tn : ℕ}
    {neg : List (ℕ × ℕ × ℕ)}
    (hA_uc : ∀ a ∈ A, ∀ b ∈ A, Nat.lor a b ∈ A)
    {B : Finset ℕ} (hBne : B.Nonempty)
    (hB_uc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (hB_A : ∀ x ∈ B, ∀ a ∈ A, Nat.lor x a ∈ B)
    (hinit : ∀ x ∈ init, x ∈ B)
    (hB_forb : ∀ x ∈ B, forbid.testBit x = false)
    (hcov : ∀ x ∈ B, (shP x : ℤ) - (shN x : ℤ) < 0 →
      shP x = 0 ∧ (x, Nat.shiftLeft 1 x, shN x) ∈ neg)
    (hchk : checkSSN A shP shN init forbid tp tn neg = true) :
    (tp : ℤ) - (tn : ℤ) ≤ ∑ x ∈ B, ((shP x : ℤ) - (shN x : ℤ)) := by
  obtain ⟨G, hinv, hGB, hGuc, hGA⟩ := initState_inv hA_uc hB_uc hB_A init hinit
  have hforb0 : Nat.beq (Nat.land (initState A shP shN init).1 forbid) 0 = true :=
    land_forbid_eq_zero (fun k hk => hGB ((hinv.bit k).2 hk)) hB_forb
  unfold checkSSN at hchk
  simp only [hforb0, ↓reduceIte] at hchk
  exact ssn_sound hA_uc hBne hB_uc hB_A hB_forb neg hinv hGB hGuc hGA
    (fun x hx hneg => hcov x (mem_sdiff.1 hx).1 hneg) hchk

/-- Build the negative-share list for `x ∈ [0, lim)` sorted by given ordering `ord`. -/
def mkNeg (shN : ℕ → ℕ) (ord : List ℕ) : List (ℕ × ℕ × ℕ) :=
  ord.filterMap fun x =>
    let n := shN x
    if Nat.blt 0 n then some (x, Nat.shiftLeft 1 x, n) else none

theorem mem_mkNeg {shN : ℕ → ℕ} {ord : List ℕ} {x : ℕ} (hx : x ∈ ord) (hpos : 0 < shN x) :
    (x, Nat.shiftLeft 1 x, shN x) ∈ mkNeg shN ord := by
  unfold mkNeg
  rw [List.mem_filterMap]
  exact ⟨x, hx, by simp [Nat.blt_eq, hpos]⟩

/-- Transfer a bitmask-code share lower bound over `Fin m` via an injection `e : Fin m → α`
into `exists_majority_of_slice_nonneg`. -/
theorem exists_majority_of_codes_nonneg {α : Type*} [DecidableEq α] {m : ℕ}
    {G 𝒜 : Finset (Finset α)} {e : Fin m → α} (he : Function.Injective e)
    (hcl : UnionClosed G) (hsub : 𝒜 ⊆ G)
    {A : List ℕ}
    (hA_from : ∀ a ∈ A, ∃ X ∈ 𝒜, X ⊆ univ.image e ∧ encFin (pullFin e X) = a)
    {w : Fin m → ℕ} (hw : 0 < ∑ i : Fin m, w i)
    {sh : ℕ → ℤ}
    (hsh : ∀ s : Finset (Fin m),
      sh (encFin s) = 2 * (∑ i ∈ s, (w i : ℤ)) - ∑ i : Fin m, (w i : ℤ))
    (hcodes : ∀ codes : Finset ℕ, (∀ x ∈ codes, x < 2 ^ m) → codes.Nonempty →
      (∀ a ∈ codes, ∀ b ∈ codes, Nat.lor a b ∈ codes) →
      (∀ x ∈ codes, ∀ a ∈ A, Nat.lor x a ∈ codes) →
      0 ≤ ∑ x ∈ codes, sh x) :
    ∃ x ∈ univ.image e, G.card ≤ 2 * freq G x := by
  let wf : α → ℕ := fun a =>
    if h : ∃ i : Fin m, e i = a then w (Classical.choose h) else 0
  have hwf : ∀ i : Fin m, wf (e i) = w i := fun i => by
    have hex : ∃ j : Fin m, e j = e i := ⟨i, rfl⟩
    simp only [wf, hex, ↓reduceDIte]
    congr 1
    exact he (Classical.choose_spec hex)
  have hSsum : ∑ a ∈ univ.image e, wf a = ∑ i : Fin m, w i := by
    rw [sum_image fun i _ j _ hij => he hij]
    exact sum_congr rfl fun i _ => hwf i
  have hSsumZ : ∑ a ∈ univ.image e, (wf a : ℤ) = ∑ i : Fin m, (w i : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hSsum]
  have hA_sub : ∀ X ∈ 𝒜.filter (· ⊆ univ.image e), X ⊆ univ.image e :=
    fun X hX => (mem_filter.1 hX).2
  refine exists_majority_of_slice_nonneg (𝒜 := 𝒜.filter (· ⊆ univ.image e)) hcl
    ((filter_subset _ _).trans hsub) hA_sub (by rwa [hSsum]) ?_
  intro B hBsub hBne hBuc hBA
  let codes : Finset ℕ := B.image fun X => encFin (pullFin e X)
  have hsum_eq : ∑ X ∈ B, setShare (univ.image e) wf X = ∑ x ∈ codes, sh x := by
    unfold codes
    rw [sum_image]
    · refine sum_congr rfl fun X _ => ?_
      rw [setShare, sum_weight_pullFin he w wf hwf, hSsumZ, hsh]
    · intro X hX Y hY hXY
      exact pullFin_injOn (mem_powerset.1 (hBsub hX)) (mem_powerset.1 (hBsub hY)) (encFin_inj hXY)
  rw [hsum_eq]
  refine hcodes codes ?_ (hBne.image _) ?_ ?_
  · intro x hx
    obtain ⟨X, -, rfl⟩ := mem_image.1 hx
    exact encFin_lt _
  · intro x hx y hy
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hx
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨X ∪ Y, hBuc X hX Y hY, ?_⟩
    rw [pullFin_union, encFin_union]
  · intro x hx a ha
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hx
    obtain ⟨Y, hY, hYsub, rfl⟩ := hA_from a ha
    refine mem_image.2 ⟨X ∪ Y, hBA X hX Y (mem_filter.2 ⟨hY, hYsub⟩), ?_⟩
    rw [pullFin_union, encFin_union]

/-- Convenient helper: transfer `checkSSN` over `Fin m` via an injection `e : Fin m → α`
into `exists_majority_of_slice_nonneg` (Poonen's theorem for a family `𝒜` over `Fin m`). -/
theorem exists_majority_of_checkSSN {α : Type*} [DecidableEq α] {m : ℕ}
    {G 𝒜 : Finset (Finset α)} {e : Fin m → α} (he : Function.Injective e)
    (hcl : UnionClosed G) (hsub : 𝒜 ⊆ G)
    {A : List ℕ} (hA_uc : ∀ a ∈ A, ∀ b ∈ A, Nat.lor a b ∈ A)
    (hA_from : ∀ a ∈ A, ∃ X ∈ 𝒜, X ⊆ univ.image e ∧ encFin (pullFin e X) = a)
    {w : Fin m → ℕ} (hw : 0 < ∑ i : Fin m, w i)
    {shP shN : ℕ → ℕ}
    (hsh : ∀ s : Finset (Fin m),
      (shP (encFin s) : ℤ) - (shN (encFin s) : ℤ) =
        2 * (∑ i ∈ s, (w i : ℤ)) - ∑ i : Fin m, (w i : ℤ))
    (hsh0 : ∀ x, (shP x : ℤ) - (shN x : ℤ) < 0 → shP x = 0)
    {ord : List ℕ} (hord : ∀ x, x < 2 ^ m → x ∈ ord)
    (hchk : checkSSN A shP shN [] 0 0 0 (mkNeg shN ord) = true) :
    ∃ x ∈ univ.image e, G.card ≤ 2 * freq G x := by
  refine exists_majority_of_codes_nonneg (sh := fun x => (shP x : ℤ) - (shN x : ℤ))
    he hcl hsub hA_from hw hsh ?_
  intro codes hlt hne huc hA
  have h0 : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 := rfl
  rw [← h0]
  refine checkSSN_sound hA_uc hne huc hA (fun _ h => by simp at h)
    (fun _ _ => Nat.zero_testBit _) ?_ hchk
  intro x hx hneg
  refine ⟨hsh0 x hneg, mem_mkNeg (hord x (hlt x hx)) ?_⟩
  omega

end Poonen

end FranklHeightSix
