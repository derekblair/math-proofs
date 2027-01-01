import MathProofs.DyadicRank.StoredCutDirectCoords

/-! On either shore, first purchase all coordinates in a group of
strips. Each feature can then use any tuple of those coordinates.
An empty group has a single feature, the empty product. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset Hier
open StoredCut (Scalar Pool Can Priced directShore times stock total)
open scoped Classical
variable {I K V X Y : Type} [CommRing K] {s t : Finset V} {c : V → ℕ}
variable {m k R d e z : ℕ}

def Features (s : Finset V) (c : V → ℕ) (k R : ℕ) (f : V → X → Scalar I K) :=
  ∃ W : Pool I, W.card ≤ (∑ x ∈ s, c x)*(k*R) ∧
    ∀ x ∈ s, ∀ i, Can W (1+k) (f x i)

theorem tupleFeatures (r : Fin m → ℕ)
    (g : (i : Fin m) → Fin (r i) → V → Scalar I K)
    (hm : m ≤ k) (hr : ∀ i, r i ≤ R)
    (hg : ∀ i j, ∀ x ∈ s, Can ∅ (c x) (g i j x)) :
    Features s c k R (fun x (j : (i : Fin m) → Fin (r i)) => ∏ i, g i (j i) x) := by
  obtain ⟨W,hw,he⟩ := directShore r g hm hr hg
  simp only [empty_union] at he
  refine ⟨W,hw,?_⟩
  intro x hx j
  have ht := times univ (fun i => g i (j i) x) (fun i _ => he x hx i (j i))
  rw [card_univ,Fintype.card_fin] at ht
  exact ht.raise (by omega)

theorem stripFeatures (a : Rect V (Scalar I K)) (hl : a.length ≤ k)
    (hw : ∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) :
    Features s c k R (first a) ∧ Features t c k R (second a) := by
  let r := fun i : Fin a.length => (a.get i).length
  have hr (i : Fin a.length) : r i ≤ R := (hw _ (List.get_mem a i)).1
  constructor
  · exact tupleFeatures (s := s) (c := c) r (fun i j => ((a.get i).get j).1) hl hr
      (fun i j => ((hw _ (List.get_mem a i)).2 _ (List.get_mem (a.get i) j)).1)
  · exact tupleFeatures (s := t) (c := c) r (fun i j => ((a.get i).get j).2) hl hr
      (fun i j => ((hw _ (List.get_mem a i)).2 _ (List.get_mem (a.get i) j)).2)

theorem stockFeatures [Fintype X] (U : Pool I) (s : Finset V) (f : V → X → Scalar I K)
    (hx : Fintype.card X ≤ d) (hf : ∀ x ∈ s, ∀ i, Can U z (f x i)) :
    ∃ W : Pool I, W.card ≤ s.card*d*z ∧ ∀ x : ↥s, ∀ i, Can (U ∪ W) 0 (f x i) := by
  obtain ⟨W,hw,he⟩ := stock univ (fun j : ↥s × X => f j.1 j.2)
    (fun j _ => hf j.1 j.1.property j.2)
  rw [card_univ,Fintype.card_prod,Fintype.card_coe] at hw
  exact ⟨W,hw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)),
    fun x i => he (x,i) (mem_univ _)⟩

def Bought (cost : ℕ) (f : X → Y → Scalar I K) :=
  ∃ W : Pool I, W.card ≤ cost ∧ ∀ i j, Can W 0 (f i j)

theorem pairTables [Fintype X] [Fintype Y] {C D : ℕ}
    (hx : Fintype.card X ≤ d) (hy : Fintype.card Y ≤ e)
    (f g : X → Y → Scalar I K) (hf : Bought C f) (hg : Bought D g) :
    Can ∅ (C+D+(1+d*(2+e*2))) (∑ i, ∑ j, f i j * g i j) := by
  obtain ⟨U,hu,ha⟩ := hf
  obtain ⟨W,hw,hb⟩ := hg
  have ht (i : X) : Can (U ∪ W) (1+e*2) (∑ j, f i j * g i j) := by
    have h := total (U := U ∪ W) univ (fun j => f i j * g i j) (fun j _ =>
      ((ha i j).mono subset_union_left le_rfl).mul ((hb i j).mono subset_union_right le_rfl))
    rw [card_univ] at h
    exact h.raise (by omega)
  have hs := total univ (fun i => ∑ j, f i j * g i j) (fun i _ => ht i)
  rw [card_univ] at hs
  have hp : Can (∅ ∪ (U ∪ W)) (1+d*(2+e*2)) (∑ i, ∑ j, f i j * g i j) :=
    hs.mono subset_union_right (Nat.add_le_add_left (Nat.mul_le_mul hx (by omega)) 1)
  exact hp.release ((card_union_le _ _).trans (Nat.add_le_add hu hw))

end DyadicRank.StoredFast
