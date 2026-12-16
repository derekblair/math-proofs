import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Finset

namespace C19StripRepair

/-! ### Graph definitions and exact local repair reduction for `G ⊠ (G ⊠ C₁₉)` -/

/-- Cyclic distance on `ℤ / nℤ` for representatives `a, b < n`. -/
def circDist (n a b : ℕ) : ℕ :=
  min ((a + n - b) % n) ((b + n - a) % n)

theorem circDist_symm (n a b : ℕ) : circDist n a b = circDist n b a := by
  unfold circDist
  exact min_comm _ _

theorem circDist_self {n a : ℕ} (ha : a < n) : circDist n a a = 0 := by
  unfold circDist
  have h : a + n - a = n := by omega
  rw [h, Nat.mod_self, min_self]

/-- Base circulant graph `G = Circ(ℤ/21; ±1, ±2, ±3)`. -/
def circ21 : SimpleGraph (Fin 21) where
  Adj x y := x ≠ y ∧ circDist 21 x.val y.val < 4
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [circDist_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Closed conflict relation on `H = G ⊠ C₁₉` (`Fin 21 × Fin 19`). -/
def confH (p q : Fin 21 × Fin 19) : Bool :=
  decide (circDist 21 p.1.val q.1.val < 4 ∧ circDist 19 p.2.val q.2.val < 2)

theorem confH_symm (p q : Fin 21 × Fin 19) : confH p q = confH q p := by
  unfold confH
  rw [circDist_symm 21, circDist_symm 19]

/-- Ambient strong product graph `G ⊠ H = Circ(ℤ/21; ±1,±2,±3) ⊠ (Circ(ℤ/21; ±1,±2,±3) ⊠ C₁₉)`. -/
def graphGH : SimpleGraph (Fin 21 × (Fin 21 × Fin 19)) where
  Adj u v := u ≠ v ∧ circDist 21 u.1.val v.1.val < 4 ∧ confH u.2 v.2 = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [circDist_symm]; exact h.2.1,
    by rw [confH_symm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Width-4×2 closed-conflict box anchored at `(x, t)` in `Fin 21 × Fin 19`. -/
def boxContains (x : Fin 21) (t : Fin 19) (p : Fin 21 × Fin 19) : Bool :=
  decide ((p.1.val + 21 - x.val) % 21 < 4 ∧ (p.2.val + 19 - t.val) % 19 < 2)

private theorem block4_clique (k a b : Fin 21)
    (ha : (a.val + 21 - k.val) % 21 < 4) (hb : (b.val + 21 - k.val) % 21 < 4) :
    circDist 21 a.val b.val < 4 := by
  revert k a b
  decide

private theorem block2_clique (k a b : Fin 19)
    (ha : (a.val + 19 - k.val) % 19 < 2) (hb : (b.val + 19 - k.val) % 19 < 2) :
    circDist 19 a.val b.val < 2 := by
  revert k a b
  decide

theorem box_is_confH_clique (x : Fin 21) (t : Fin 19) (p q : Fin 21 × Fin 19)
    (hp : boxContains x t p = true) (hq : boxContains x t q = true) :
    confH p q = true := by
  simp only [boxContains, decide_eq_true_eq] at hp hq
  simp only [confH, decide_eq_true_eq]
  exact ⟨block4_clique x p.1 q.1 hp.1 hq.1, block2_clique t p.2 q.2 hp.2 hq.2⟩

private theorem card_block4_containing (a : Fin 21) :
    (Finset.univ.filter fun k : Fin 21 => (a.val + 21 - k.val) % 21 < 4).card = 4 := by
  revert a
  decide

/-- Every independent set in `Circ(ℤ/21; ±1, ±2, ±3)` has size at most `5`. -/
theorem alpha_circ21_le_five {I : Finset (Fin 21)} (hI : circ21.IsIndepSet (I : Set (Fin 21))) :
    I.card ≤ 5 := by
  have hblock : ∀ k : Fin 21, (I.filter fun a => (a.val + 21 - k.val) % 21 < 4).card ≤ 1 := by
    intro k
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hne
    have ha' := mem_filter.mp ha
    have hb' := mem_filter.mp hb
    exact hI ha'.1 hb'.1 hne ⟨hne, block4_clique k a b ha'.2 hb'.2⟩
  have hdouble :
      (∑ k : Fin 21, (I.filter fun a => (a.val + 21 - k.val) % 21 < 4).card) = 4 * I.card := by
    have h1 : ∀ k : Fin 21,
        (I.filter fun a => (a.val + 21 - k.val) % 21 < 4).card =
          ∑ a ∈ I, if (a.val + 21 - k.val) % 21 < 4 then 1 else 0 := by
      intro k
      rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ a ∈ I,
        (∑ k : Fin 21, if (a.val + 21 - k.val) % 21 < 4 then 1 else 0) = 4 := by
      intro a _
      rw [← Finset.card_filter]
      exact card_block4_containing a
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_le : (∑ k : Fin 21, (I.filter fun a => (a.val + 21 - k.val) % 21 < 4).card) ≤ 21 := by
    calc
      _ ≤ ∑ _k : Fin 21, 1 := Finset.sum_le_sum fun k _ => hblock k
      _ = 21 := by simp
  omega

/-- Fiber multiplicity of a set `S ⊆ G ⊠ H` over a point `p ∈ H`. -/
def fiberMult (S : Finset (Fin 21 × (Fin 21 × Fin 19))) (p : Fin 21 × Fin 19) : ℕ :=
  (Finset.univ.filter fun x : Fin 21 => (x, p) ∈ S).card

theorem sum_fiberMult (S : Finset (Fin 21 × (Fin 21 × Fin 19))) :
    (∑ p : Fin 21 × Fin 19, fiberMult S p) = S.card := by
  have h : ∀ p : Fin 21 × Fin 19,
      fiberMult S p = (S.filter fun u => u.2 = p).card := by
    intro p
    unfold fiberMult
    refine Finset.card_bij (fun x _ => (x, p)) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
    · intro x₁ _ x₂ _ h
      exact congrArg Prod.fst h
    · intro u hu
      obtain ⟨huS, hup⟩ := mem_filter.mp hu
      refine ⟨u.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa [← hup] using huS
      · exact Prod.ext rfl hup.symm
  simp_rw [h]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S)
    (t := (Finset.univ : Finset (Fin 21 × Fin 19))) fun _ _ => mem_univ _).symm

/-- Total load of a multiplicity vector `n` inside the `4 × 2` box anchored at `(x, t)`. -/
def boxLoad (n : Fin 21 × Fin 19 → ℕ) (x : Fin 21) (t : Fin 19) : ℕ :=
  ∑ p : Fin 21 × Fin 19, if boxContains x t p then n p else 0

/-- Every `4 × 2` box contains at most `5` words of any independent set `S` in `G ⊠ H`. -/
theorem box_load_le_five {S : Finset (Fin 21 × (Fin 21 × Fin 19))}
    (hS : graphGH.IsIndepSet (S : Set (Fin 21 × (Fin 21 × Fin 19))))
    (x : Fin 21) (t : Fin 19) :
    boxLoad (fiberMult S) x t ≤ 5 := by
  let S_box := S.filter fun u => boxContains x t u.2 = true
  have hload_eq : boxLoad (fiberMult S) x t = S_box.card := by
    unfold boxLoad
    rw [← Finset.sum_filter]
    have hfib : ∀ p ∈ Finset.univ.filter (fun p => boxContains x t p = true),
        fiberMult S p = (S_box.filter fun u => u.2 = p).card := by
      intro p hp
      have hpbox : boxContains x t p = true := (mem_filter.mp hp).2
      unfold fiberMult
      refine Finset.card_bij (fun a _ => (a, p)) ?_ ?_ ?_
      · intro a ha
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).2, hpbox⟩, rfl⟩
      · intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
      · intro u hu
        obtain ⟨huB, hup⟩ := mem_filter.mp hu
        obtain ⟨huS, _⟩ := mem_filter.mp huB
        refine ⟨u.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext rfl hup.symm⟩
        simpa [← hup] using huS
    rw [Finset.sum_congr rfl hfib]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S_box)
      (t := Finset.univ.filter fun p => boxContains x t p = true) fun u hu =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩).symm
  rw [hload_eq]
  -- Projection S_box → Fin 21 is injective and lands in a circ21-independent set
  have hinj : Set.InjOn Prod.fst (S_box : Set (Fin 21 × (Fin 21 × Fin 19))) := by
    intro u hu v hv hfst
    by_contra hne
    have hu' := mem_filter.mp hu
    have hv' := mem_filter.mp hv
    have hconf : confH u.2 v.2 = true := box_is_confH_clique x t u.2 v.2 hu'.2 hv'.2
    have hdist : circDist 21 u.1.val v.1.val < 4 := by
      rw [hfst, circDist_self v.1.isLt]; decide
    exact hS hu'.1 hv'.1 hne ⟨hne, hdist, hconf⟩
  have hindep : circ21.IsIndepSet ((S_box.image Prod.fst) : Set (Fin 21)) := by
    intro a ha b hb hne hadj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hb)
    have hu' := mem_filter.mp hu
    have hv' := mem_filter.mp hv
    have huv : u ≠ v := fun h => hne (congrArg Prod.fst h)
    have hconf : confH u.2 v.2 = true := box_is_confH_clique x t u.2 v.2 hu'.2 hv'.2
    exact hS hu'.1 hv'.1 huv ⟨huv, hadj.2, hconf⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact alpha_circ21_le_five hindep

/-! ### Explicit 47-word strip seed, 40-anchor repair region, and 277-point unfrozen support `K` -/

/-- The explicit 47-word independent strip `I` in `H = Circ(ℤ/21; ±1,±2,±3) ⊠ C₁₉`
from `strip47.txt`. -/
def strip47List : List (Fin 21 × Fin 19) :=
  [(13, 0), (17, 0), (0, 1), (4, 1), (8, 2), (12, 2), (16, 2), (4, 3), (20, 3),
   (8, 4), (12, 4), (16, 4), (3, 5), (20, 5), (7, 6), (11, 6), (15, 6), (2, 7),
   (19, 7), (6, 8), (10, 8), (14, 8), (1, 9), (18, 9), (5, 10), (9, 10), (13, 10),
   (0, 11), (17, 11), (4, 12), (8, 12), (12, 12), (16, 13), (20, 13), (3, 14),
   (7, 14), (11, 14), (15, 15), (19, 15), (2, 16), (6, 16), (10, 16), (14, 17),
   (18, 17), (1, 18), (5, 18), (9, 18)]

def strip47 : Finset (Fin 21 × Fin 19) := strip47List.toFinset

def inRepairRegion (p : Fin 21 × Fin 19) : Bool :=
  decide ((p.1.val + 21 - 11) % 21 < 18)

def repairAnchors : Finset (Fin 21 × Fin 19) :=
  strip47.filter fun p => inRepairRegion p = true

def frozenAnchors : Finset (Fin 21 × Fin 19) :=
  strip47.filter fun p => inRepairRegion p = false

def seedX : Finset (Fin 21) := {0, 4, 8, 12, 16}

/-- The 235-word independent product seed `{0, 4, 8, 12, 16} × strip47` in `G ⊠ H`. -/
def seedSet : Finset (Fin 21 × (Fin 21 × Fin 19)) :=
  seedX ×ˢ strip47

/-- The 35 frozen vertices `{0, 4, 8, 12, 16} × frozenAnchors` held fixed during the repair. -/
def frozenVerts : Finset (Fin 21 × (Fin 21 × Fin 19)) :=
  seedX ×ˢ frozenAnchors

/-- Computable membership test for the 277-point unfrozen support `K` in `H`. -/
def inK (p : Fin 21 × Fin 19) : Bool :=
  strip47List.all fun q => inRepairRegion q || !confH p q

theorem strip47_card : strip47.card = 47 := by decide
theorem repairAnchors_card : repairAnchors.card = 40 := by decide
theorem frozenAnchors_card : frozenAnchors.card = 7 := by decide
theorem seedX_card : seedX.card = 5 := by decide

theorem seedSet_card : seedSet.card = 235 := by
  rw [seedSet, Finset.card_product, seedX_card, strip47_card]

theorem frozenVerts_card : frozenVerts.card = 35 := by
  rw [frozenVerts, Finset.card_product, seedX_card, frozenAnchors_card]

theorem frozenVerts_subset_seedSet : frozenVerts ⊆ seedSet := by
  intro u hu
  obtain ⟨h1, h2⟩ := mem_product.mp hu
  exact mem_product.mpr ⟨h1, (mem_filter.mp h2).1⟩

theorem seedSet_local_card : (seedSet \ frozenVerts).card = 200 := by
  rw [Finset.card_sdiff_of_subset frozenVerts_subset_seedSet, seedSet_card, frozenVerts_card]

private def countRow (P : Fin 21 × Fin 19 → Bool) (a : Fin 21) : ℕ → ℕ
  | 0 => 0
  | b + 1 => (if P (a, ⟨b % 19, Nat.mod_lt _ (by decide)⟩) then 1 else 0) + countRow P a b

private def countGrid (P : Fin 21 × Fin 19 → Bool) : ℕ → ℕ
  | 0 => 0
  | a + 1 => countRow P ⟨a % 21, Nat.mod_lt _ (by decide)⟩ 19 + countGrid P a

private theorem countRow_eq (P : Fin 21 × Fin 19 → Bool) (a : Fin 21) (k : ℕ) (hk : k ≤ 19) :
    countRow P a k = ∑ b : Fin 19, if b.val < k ∧ P (a, b) = true then 1 else 0 := by
  induction k with
  | zero => simp [countRow]
  | succ k ih =>
    rw [countRow, ih (by omega)]
    let b0 : Fin 19 := ⟨k, hk⟩
    have hb0_mod : (⟨k % 19, Nat.mod_lt _ (by decide)⟩ : Fin 19) = b0 :=
      Fin.ext (Nat.mod_eq_of_lt hk)
    rw [hb0_mod]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ b0)]
    have h0 : (if b0.val < k + 1 ∧ P (a, b0) = true then 1 else 0) =
        if P (a, b0) then 1 else 0 := by
      cases P (a, b0) <;> simp [b0]
    rw [h0]
    refine congrArg ((if P (a, b0) then 1 else 0) + ·) ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ b0)]
    have h0' : (if b0.val < k ∧ P (a, b0) = true then 1 else 0) = 0 := by simp [b0]
    rw [h0', zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b.val ≠ k := fun h => (mem_erase.mp hb).1 (Fin.ext h)
    have hiff : b.val < k + 1 ↔ b.val < k := by omega
    simp [hiff]

private theorem countGrid_eq (P : Fin 21 × Fin 19 → Bool) (k : ℕ) (hk : k ≤ 21) :
    countGrid P k = ∑ a : Fin 21, if a.val < k then
      ∑ b : Fin 19, if P (a, b) = true then 1 else 0 else 0 := by
  induction k with
  | zero => simp [countGrid]
  | succ k ih =>
    rw [countGrid, ih (by omega)]
    let a0 : Fin 21 := ⟨k, hk⟩
    have ha0_mod : (⟨k % 21, Nat.mod_lt _ (by decide)⟩ : Fin 21) = a0 :=
      Fin.ext (Nat.mod_eq_of_lt hk)
    rw [ha0_mod, countRow_eq P a0 19 le_rfl]
    have hrow : (∑ b : Fin 19, if b.val < 19 ∧ P (a0, b) = true then 1 else 0) =
        ∑ b : Fin 19, if P (a0, b) = true then 1 else 0 :=
      Finset.sum_congr rfl fun b _ => by simp [b.isLt]
    rw [hrow]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ a0)]
    have h0 : (if a0.val < k + 1 then ∑ b : Fin 19, if P (a0, b) = true then 1 else 0 else 0) =
        ∑ b : Fin 19, if P (a0, b) = true then 1 else 0 := by simp [a0]
    rw [h0]
    refine congrArg ((∑ b : Fin 19, if P (a0, b) = true then 1 else 0) + ·) ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ a0)]
    have h0' : (if a0.val < k then ∑ b : Fin 19, if P (a0, b) = true then 1 else 0 else 0) = 0 := by
      simp [a0]
    rw [h0', zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : a.val ≠ k := fun h => (mem_erase.mp ha).1 (Fin.ext h)
    have hiff : a.val < k + 1 ↔ a.val < k := by omega
    simp [hiff]

private theorem countKGrid_val : countGrid inK 21 = 277 := rfl

theorem supportK_card : (Finset.univ.filter fun p : Fin 21 × Fin 19 => inK p = true).card = 277 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h := countGrid_eq inK 21 le_rfl
  rw [countKGrid_val] at h
  have hsum : (∑ a : Fin 21, if a.val < 21 then
      ∑ b : Fin 19, if inK (a, b) = true then 1 else 0 else 0) =
      ∑ a : Fin 21, ∑ b : Fin 19, if inK (a, b) = true then 1 else 0 :=
    Finset.sum_congr rfl fun a _ => by simp [a.isLt]
  rw [← hsum, ← h]

private theorem seedX_indep_bool :
    ∀ x ∈ seedX, ∀ y ∈ seedX, x ≠ y → ¬ circDist 21 x.val y.val < 4 := by
  decide

private theorem strip47List_indep :
    (strip47List.all fun p => strip47List.all fun q => (p == q) || !confH p q) = true := rfl

private theorem strip47_indep_bool :
    ∀ p ∈ strip47, ∀ q ∈ strip47, p ≠ q → confH p q = false := by
  intro p hp q hq hne
  have hp' : p ∈ strip47List := List.mem_toFinset.mp hp
  have hq' : q ∈ strip47List := List.mem_toFinset.mp hq
  have hall := List.all_eq_true.mp strip47List_indep p hp'
  have hall2 := List.all_eq_true.mp hall q hq'
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hall2
  exact hall2.resolve_left hne

theorem seedSet_isIndepSet : graphGH.IsIndepSet (seedSet : Set (Fin 21 × (Fin 21 × Fin 19))) := by
  intro u hu v hv hne hadj
  obtain ⟨hu1, hu2⟩ := mem_product.mp (Finset.mem_coe.mp hu)
  obtain ⟨hv1, hv2⟩ := mem_product.mp (Finset.mem_coe.mp hv)
  by_cases h1 : u.1 = v.1
  · have h2 : u.2 ≠ v.2 := fun h => hne (Prod.ext h1 h)
    have hcf := strip47_indep_bool u.2 hu2 v.2 hv2 h2
    rw [hadj.2.2] at hcf
    cases hcf
  · exact seedX_indep_bool u.1 hu1 v.1 hv1 h1 hadj.2.1

private theorem seedX_dominates_all :
    ∀ x : Fin 21, ∃ y ∈ seedX, circDist 21 x.val y.val < 4 := by
  decide

theorem inK_eq_false_iff (p : Fin 21 × Fin 19) :
    inK p = false ↔ ∃ q ∈ frozenAnchors, confH p q = true := by
  unfold inK frozenAnchors strip47
  simp only [List.all_eq_false, Bool.or_eq_true, Bool.not_eq_true', not_or,
    Bool.not_eq_true, Bool.not_eq_false, mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨q, hq, hnotR, hconf⟩
    exact ⟨q, ⟨hq, hnotR⟩, hconf⟩
  · rintro ⟨q, ⟨hq, hnotR⟩, hconf⟩
    exact ⟨q, hq, hnotR, hconf⟩

/-- Any valid repair `S` extending `frozenVerts` has zero local multiplicity outside `K`. -/
theorem repair_outside_K_zero {S : Finset (Fin 21 × (Fin 21 × Fin 19))}
    (hS : graphGH.IsIndepSet (S : Set (Fin 21 × (Fin 21 × Fin 19))))
    (hfr : frozenVerts ⊆ S) (p : Fin 21 × Fin 19) (hp : inK p = false) :
    fiberMult (S \ frozenVerts) p = 0 := by
  unfold fiberMult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  obtain ⟨hxS, hxNotF⟩ := mem_sdiff.mp hx
  obtain ⟨q, hqF, hconf⟩ := (inK_eq_false_iff p).mp hp
  obtain ⟨y, hyX, hdist⟩ := seedX_dominates_all x
  have hyq_fr : (y, q) ∈ frozenVerts := mem_product.mpr ⟨hyX, hqF⟩
  have hyq_S : (y, q) ∈ S := hfr hyq_fr
  have hne : (x, p) ≠ (y, q) := fun heq => hxNotF (heq ▸ hyq_fr)
  exact hS hxS hyq_S hne ⟨hne, hdist, hconf⟩

end C19StripRepair
