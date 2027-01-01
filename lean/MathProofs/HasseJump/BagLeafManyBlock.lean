import MathProofs.HasseJump.BagLeafMany
import Mathlib.Data.Finset.Lattice.Fold

/-! # Aligning arbitrarily many blocks by repeating the last bag

Lengths are indexed from zero, so a block of length one has no
excess. The maximum excess gives a common block even for no inputs.
Each private vertex belongs to just one input. Its interval of
occurrences therefore survives the common padding and union.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Slack

variable {ι : Type} [Fintype ι] {n : ℕ} {B U : Area n} {D : ι → Area n}
  {e q : ι → ℕ} {A : ι → ℕ → Area n}

def excess (e : ι → ℕ) := univ.sup e

theorem excess_ge (e : ι → ℕ) (i : ι) : e i ≤ excess e :=
  Finset.le_sup (mem_univ i)

theorem excess_le (e : ι → ℕ) : excess e ≤ ∑ i, e i :=
  Finset.sup_le fun _ m => single_le_sum (fun _ _ => Nat.zero_le _) m

def joined (B : Area n) (e : ι → ℕ) (A : ι → ℕ → Area n) (j : ℕ) :=
  region B fun i => A i (min j (e i))

theorem mem_joined {x : Fin n} {j : ℕ} :
    x ∈ joined B e A j ↔ x ∈ B ∨ ∃ i, x ∈ A i (min j (e i)) := by
  simp only [joined,region,mem_union,mem_biUnion,mem_univ,true_and]

theorem kept (B : Area n) (A : ι → ℕ → Area n) (i : ι) {j : ℕ} (m : j ≤ e i) :
    j ≤ excess e ∧ A i j ⊆ joined B e A j := by
  refine ⟨m.trans (excess_ge e i),fun _ h => mem_joined.mpr (Or.inr ⟨i,?_⟩)⟩
  rwa [min_eq_left m]

theorem last (B : Area n) (e : ι → ℕ) (A : ι → ℕ → Area n) :
    joined B e A (excess e) = region B (fun i => A i (e i)) := by
  have h : ∀ i, min (excess e) (e i) = e i := fun i => min_eq_right (excess_ge e i)
  simp only [joined,h]

structure Block (U B : Area n) (D : ι → Area n) (e q : ι → ℕ)
    (A : ι → ℕ → Area n) : Prop where
  sub : B ⊆ U
  apart : Apart U D
  inside : ∀ i j, j ≤ e i → A i j ⊆ D i
  mask : ∀ i j, j ≤ e i → A i j ∩ U ⊆ B
  cost : ∀ i j, j ≤ e i → (A i j \ U).card ≤ q i
  interval : ∀ i a b c, a ≤ b → b ≤ c → c ≤ e i → A i a ∩ A i c ⊆ A i b

theorem Block.face (h : Block U B D e q A) (j : ℕ) :
    joined B e A j ∩ U = B := by
  refine Subset.antisymm ?_ (fun _ m => mem_inter.mpr ⟨mem_joined.mpr (.inl m),h.sub m⟩)
  intro x m
  obtain ⟨a,b⟩ := mem_inter.mp m
  rcases mem_joined.mp a with r | ⟨i,r⟩
  · exact r
  exact h.mask i _ (min_le_right _ _) (mem_inter.mpr ⟨r,b⟩)

theorem Block.connected (h : Block U B D e q A) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    joined B e A a ∩ joined B e A c ⊆ joined B e A b := by
  intro x m
  obtain ⟨l,r⟩ := mem_inter.mp m
  by_cases u : x ∈ U
  · have t := mem_inter.mpr ⟨l,u⟩
    rw [h.face] at t
    exact mem_joined.mpr (.inl t)
  have off : x ∉ B := fun m => u (h.sub m)
  obtain ⟨i,p⟩ := (mem_joined.mp l).resolve_left off
  obtain ⟨j,t⟩ := (mem_joined.mp r).resolve_left off
  have eq : i = j := by
    by_contra ne
    exact u (h.apart i j ne (mem_inter.mpr ⟨h.inside i _ (min_le_right _ _) p,
      h.inside j _ (min_le_right _ _) t⟩))
  subst j
  exact mem_joined.mpr (.inr ⟨i,h.interval i (min a (e i)) (min b (e i)) (min c (e i)) (by omega)
    (by omega) (min_le_right _ _) (mem_inter.mpr ⟨p,t⟩)⟩)

theorem Block.charge (h : Block U B D e q A) (j : ℕ) (S : Area n) :
    (joined B e A j \ S).card ≤ (B \ S).card + ∑ i, q i := by
  let f := fun i => A i (min j (e i)) \ U
  have incl : joined B e A j \ S ⊆ (B \ S) ∪ univ.biUnion f := by
    intro x m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    by_cases u : x ∈ U
    · have t := mem_inter.mpr ⟨a,u⟩
      rw [h.face] at t
      exact mem_union_left _ (mem_sdiff.mpr ⟨t,b⟩)
    obtain ⟨i,r⟩ := (mem_joined.mp a).resolve_left (fun z => u (h.sub z))
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨r,u⟩⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (card_biUnion_le.trans
      (sum_le_sum fun i _ => h.cost i _ (min_le_right _ _)))))

theorem Block.fits (h : Block U B D e q A) {K : ℕ} (fit : B.card + ∑ i, q i ≤ K)
    (j : ℕ) (S : Area n) (a : ℕ) :
    (joined B e A j).card ≤ K ∧
    (joined B e A j \ S).card ≤ roundUp a (K - (B ∩ S).card) ((B \ S).card + ∑ i, q i) := by
  have base := h.charge j ∅
  rw [sdiff_empty,sdiff_empty] at base
  exact ⟨base.trans fit,(h.charge j S).trans (le_roundUp _ _ _)⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
