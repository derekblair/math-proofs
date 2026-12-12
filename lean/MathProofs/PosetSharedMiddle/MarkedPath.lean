import MathProofs.PosetSharedMiddle.Chain
import MathProofs.PosetSharedMiddle.Binomial
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# The marked-path bound

PR #318, `marked-path/README.md`: let `S` be a set of marked elements of a finite poset.
If an event depends only on the relative order of `S` and is feasible, its probability is
at least `∏_{x ∈ S} H(π(x))^{-1/2}`, where `H(d) = C(2d, d)`.

Proof. Fix a feasible extension `L₀`, list `S` in `L₀`-order as `a₀, …, a_{m-1}`, and
require that whole order. The event contains it, because both depend only on the relative
order of `S`. `chain_count` bounds the cost by `∏ C(oᵢ + nᵢ₊₁, nᵢ₊₁)` with
`nᵢ + oᵢ ≤ π(aᵢ)`. Square it:

  `C(o + n, n)² ≤ H(n) H(o)` (Cauchy–Schwarz on Vandermonde), and
  `H(nᵢ) H(oᵢ) ≤ H(nᵢ + oᵢ) ≤ H(π(aᵢ))`.

Two consequences follow. For range at most `D` the bound is `H(D)^{-m/2}`
(`marked_path_thin`). That bound is at least ACPP v2's `q_m = (D+1)^{-m(D+1)}`, the
bound of their Lemma 3.1 (`marked_path_ge_acpp`).
-/

namespace PosetSharedMiddle

universe u

open Finset

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- Two linear extensions in which a list is a chain order its members the same way. -/
theorem before_iff_of_isChain {L L' : LinExt α} {l : List α} (h : l.IsChain L.Before)
    (h' : l.IsChain L'.Before) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    L.Before x y ↔ L'.Before x y := by
  have : Trans L.Before L.Before L.Before := ⟨LinExt.before_trans⟩
  have : Trans L'.Before L'.Before L'.Before := ⟨LinExt.before_trans⟩
  have hp := List.pairwise_iff_getElem.mp h.pairwise
  have hp' := List.pairwise_iff_getElem.mp h'.pairwise
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact iff_of_true (hp i j hi hj hij) (hp' i j hi hj hij)
  · exact iff_of_false (LinExt.before_irrefl _ _) (LinExt.before_irrefl _ _)
  · exact iff_of_false (LinExt.before_asymm (hp j i hj hi hji))
      (LinExt.before_asymm (hp' j i hj hi hji))

/-- The marked elements listed in the order of a given linear extension. -/
noncomputable def orderedList (L₀ : LinExt α) (S : Finset α) : List α :=
  ((S.map L₀.1.toEmbedding).sort).map L₀.1.symm

theorem mem_orderedList (L₀ : LinExt α) (S : Finset α) {x : α} :
    x ∈ orderedList L₀ S ↔ x ∈ S := by
  simp only [orderedList, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hi
    simpa using hy
  · intro hx
    exact ⟨L₀.1 x, Finset.mem_map_of_mem _ hx, by simp⟩

theorem orderedList_nodup (L₀ : LinExt α) (S : Finset α) : (orderedList L₀ S).Nodup :=
  (Finset.sort_nodup _ _).map L₀.1.symm.injective

theorem orderedList_isChain (L₀ : LinExt α) (S : Finset α) :
    (orderedList L₀ S).IsChain L₀.Before := by
  unfold orderedList
  rw [List.isChain_map]
  have hs := (Finset.sortedLT_sort (S.map L₀.1.toEmbedding)).isChain
  refine hs.imp fun i j hij => ?_
  change L₀.1 (L₀.1.symm i) < L₀.1 (L₀.1.symm j)
  simpa using hij

theorem orderedList_toFinset [DecidableEq α] (L₀ : LinExt α) (S : Finset α) :
    (orderedList L₀ S).toFinset = S := by
  ext x
  simp [mem_orderedList]

/-- Counting form of the marked-path bound: `#ext ≤ #{E} · P` with `P² ≤ ∏ H(π(x))`. -/
theorem marked_path_count {S : Finset α} {E : LinExt α → Prop} (hE : DependsOn S E)
    (hfeas : ∃ L, E L) :
    ∃ P : ℕ, P ^ 2 ≤ ∏ x ∈ S, H (incompDeg x) ∧
      Nat.card (LinExt α) ≤ Nat.card {L : LinExt α // E L} * P := by
  classical
  obtain ⟨L₀, hL₀⟩ := hfeas
  set l := orderedList L₀ S with hl
  obtain ⟨n, o, hcon, hcount⟩ := chain_count l.length l rfl ⟨L₀, orderedList_isChain L₀ S⟩
  refine ⟨∏ i ∈ range (l.length - 1), (o i + n (i + 1)).choose (n (i + 1)), ?_, ?_⟩
  · have hmono : ∏ i ∈ range l.length, H (n i + o i) ≤ ∏ x ∈ S, H (incompDeg x) := by
      rw [Finset.prod_range, ← orderedList_toFinset L₀ S, ← hl,
        List.prod_toFinset _ (orderedList_nodup L₀ S), ← Fin.prod_univ_fun_getElem]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun i _ => H_monotone (hcon i.1 i.2))
    have hext : ∀ g : ℕ → ℕ, (∀ j, 1 ≤ g j) →
        ∏ i ∈ range (l.length - 1), g (i + 1) ≤ ∏ j ∈ range l.length, g j ∧
        ∏ i ∈ range (l.length - 1), g i ≤ ∏ j ∈ range l.length, g j := by
      intro g hg
      rcases Nat.eq_zero_or_pos l.length with h0 | hpos
      · simp [h0]
      · obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel]
        constructor
        · rw [Finset.prod_range_succ']
          exact Nat.le_mul_of_pos_right _ (hg 0)
        · rw [Finset.prod_range_succ]
          exact Nat.le_mul_of_pos_right _ (hg m)
    rw [← Finset.prod_pow]
    calc ∏ i ∈ range (l.length - 1), ((o i + n (i + 1)).choose (n (i + 1))) ^ 2
        ≤ ∏ i ∈ range (l.length - 1), H (n (i + 1)) * H (o i) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
          rw [Nat.add_comm]
          exact choose_sq_le_H _ _
      _ = (∏ i ∈ range (l.length - 1), H (n (i + 1))) * ∏ i ∈ range (l.length - 1), H (o i) :=
          Finset.prod_mul_distrib
      _ ≤ (∏ j ∈ range l.length, H (n j)) * ∏ j ∈ range l.length, H (o j) :=
          Nat.mul_le_mul (hext (fun j => H (n j)) fun _ => H_pos _).1
            (hext (fun j => H (o j)) fun _ => H_pos _).2
      _ = ∏ j ∈ range l.length, H (n j) * H (o j) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ j ∈ range l.length, H (n j + o j) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => H_mul_le _ _
      _ ≤ ∏ x ∈ S, H (incompDeg x) := hmono
  · have hsub : Nat.card {L : LinExt α // l.IsChain L.Before} ≤ Nat.card {L : LinExt α // E L} := by
      refine Nat.card_le_card_of_injective (fun L => ⟨L.1, ?_⟩) ?_
      · refine (hE L.1 L₀ fun x hx y hy => ?_).mpr hL₀
        exact before_iff_of_isChain L.2 (orderedList_isChain L₀ S)
          ((mem_orderedList L₀ S).mpr hx) ((mem_orderedList L₀ S).mpr hy)
      · intro L M e
        have e' := congrArg Subtype.val e
        exact Subtype.ext e'
    exact hcount.trans (Nat.mul_le_mul_right _ hsub)

/-- **Marked-path bound** (PR #318): a feasible event that depends only on the relative
order of `S` has probability at least `∏_{x ∈ S} H(π(x))^{-1/2}`. -/
theorem marked_path {S : Finset α} {E : LinExt α → Prop} (hE : DependsOn S E)
    (hfeas : ∃ L, E L) :
    (Real.sqrt (∏ x ∈ S, (H (incompDeg x) : ℝ)))⁻¹ ≤ prob E := by
  obtain ⟨P, hP, hcount⟩ := marked_path_count hE hfeas
  have hall : (0 : ℝ) < Nat.card (LinExt α) := by exact_mod_cast card_linExt_pos
  have hprodpos : (0 : ℝ) < ∏ x ∈ S, (H (incompDeg x) : ℝ) :=
    Finset.prod_pos fun _ _ => by exact_mod_cast H_pos _
  have hsq : (0 : ℝ) < Real.sqrt (∏ x ∈ S, (H (incompDeg x) : ℝ)) := Real.sqrt_pos.mpr hprodpos
  have hPle : (P : ℝ) ≤ Real.sqrt (∏ x ∈ S, (H (incompDeg x) : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hprodpos.le]
    exact_mod_cast hP
  have hcount' : (Nat.card (LinExt α) : ℝ) ≤ Nat.card {L : LinExt α // E L} * P := by
    exact_mod_cast hcount
  unfold prob
  rw [le_div_iff₀ hall, inv_mul_le_iff₀ hsq]
  calc (Nat.card (LinExt α) : ℝ) ≤ Nat.card {L : LinExt α // E L} * P := hcount'
    _ ≤ Nat.card {L : LinExt α // E L} * Real.sqrt (∏ x ∈ S, (H (incompDeg x) : ℝ)) :=
        mul_le_mul_of_nonneg_left hPle (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

theorem markedPathBound : MarkedPathBound :=
  fun _ _ _ _ _ hE hfeas => marked_path hE hfeas

/-- For range at most `D`, the marked-path bound is `H(D)^{-m/2}`, stated here as
`P[E]² ≥ H(D)^{-m}` with `m = |S|`. -/
theorem marked_path_thin {D : ℕ} (hD : IsThin α D) {S : Finset α} {E : LinExt α → Prop}
    (hE : DependsOn S E) (hfeas : ∃ L, E L) :
    ((H D : ℝ) ^ S.card)⁻¹ ≤ prob E ^ 2 := by
  have h := marked_path hE hfeas
  have hprodpos : (0 : ℝ) < ∏ x ∈ S, (H (incompDeg x) : ℝ) :=
    Finset.prod_pos fun _ _ => by exact_mod_cast H_pos _
  have hle : ∏ x ∈ S, (H (incompDeg x) : ℝ) ≤ (H D : ℝ) ^ S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      fun x _ => by exact_mod_cast H_monotone (hD x)
  calc ((H D : ℝ) ^ S.card)⁻¹ ≤ (∏ x ∈ S, (H (incompDeg x) : ℝ))⁻¹ :=
        inv_anti₀ hprodpos hle
    _ = ((Real.sqrt (∏ x ∈ S, (H (incompDeg x) : ℝ)))⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hprodpos.le]
    _ ≤ prob E ^ 2 := pow_le_pow_left₀ (by positivity) h 2

theorem H_le_acpp (D : ℕ) : H D ≤ (D + 1) ^ (2 * (D + 1)) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · decide
  calc H D ≤ 2 ^ (2 * D) := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ (2 * (D + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ (D + 1) ^ (2 * (D + 1)) := Nat.pow_le_pow_left (by omega) _

/-- The marked-path bound implies the bound `q_m = (D+1)^{-m(D+1)}` of ACPP v2,
Lemma 3.1, for every feasible event that depends on `m` marked elements. -/
theorem marked_path_ge_acpp {D : ℕ} (hD : IsThin α D) {S : Finset α} {E : LinExt α → Prop}
    (hE : DependsOn S E) (hfeas : ∃ L, E L) :
    (((D : ℝ) + 1) ^ (S.card * (D + 1)))⁻¹ ≤ prob E := by
  have h := marked_path_thin hD hE hfeas
  have hq : (0 : ℝ) ≤ (((D : ℝ) + 1) ^ (S.card * (D + 1)))⁻¹ := by positivity
  have hH : ((H D : ℝ) ^ S.card) ≤ (((D : ℝ) + 1) ^ (S.card * (D + 1))) ^ 2 := by
    rw [← pow_mul, show S.card * (D + 1) * 2 = 2 * (D + 1) * S.card by ring, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast H_le_acpp D) _
  have hsq : ((((D : ℝ) + 1) ^ (S.card * (D + 1)))⁻¹) ^ 2 ≤ prob E ^ 2 := by
    rw [inv_pow]
    exact (inv_anti₀ (by exact_mod_cast pow_pos (H_pos D) _) hH).trans h
  exact (pow_le_pow_iff_left₀ hq (prob_nonneg E) two_ne_zero).mp hsq

end PosetSharedMiddle
