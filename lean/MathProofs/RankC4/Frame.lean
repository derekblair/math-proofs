import MathProofs.RankC4.Histogram
import Mathlib.Data.Finset.Max

/-! Sparse certification on ordinary adjacency lists. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical

abbrev Adj (X Y : Type) := X → Finset Y

variable {X Y K : Type}

def first [LinearOrder X] (s : Finset X) : Option X :=
  if h : s.Nonempty then some (s.min' h) else none

lemma first_none [LinearOrder X] {s : Finset X} : first s = none ↔ s = ∅ := by
  simp [first]

lemma first_mem [LinearOrder X] {s : Finset X} {x : X} (h : first s = some x) : x ∈ s := by
  unfold first at h
  split at h
  · obtain rfl := Option.some.inj h
    exact min'_mem ..
  · contradiction

structure Frame (K X Y : Type) where
  dim : ℕ
  left : X → Label K dim
  right : Y → Label K dim

variable [Field K] (A : Adj X Y)

def matrix (K : Type) [Field K] (A : Adj X Y) : Matrix X Y K :=
  Matrix.of fun i j => if j ∈ A i then 1 else 0

namespace Frame

def empty (K X Y : Type) [Field K] : Frame K X Y := ⟨0, fun _ => 0, fun _ => 0⟩

variable (b : Frame K X Y)

def pred (i : X) (j : Y) := dot (b.left i) (b.right j)

def rem : Matrix X Y K := Matrix.of (fun i j => matrix K A i j - b.pred i j)

def Exact : Prop := ∀ i j, b.pred i j = matrix K A i j

variable [Fintype K] [Fintype Y]

/-- All listed entries must be one. The remaining entries must account
for the entire zero bin, including when the field is nonbinary. -/
def passes (i : X) : Prop :=
  (∀ j ∈ A i, b.pred i j = 1) ∧
    hist b.dim (freq b.right) (b.left i) 0 + (A i).card = (Fintype.card Y : ℤ)

theorem passes_iff (i : X) : b.passes A i ↔ ∀ j, b.pred i j = matrix K A i j := by
  let Z := univ.filter fun j => b.pred i j = 0
  have hc : hist b.dim (freq b.right) (b.left i) 0 = Z.card := by
    rw [observed]
    simp [Z, pred]
    congr 1
  rw [passes, hc]
  constructor
  · rintro ⟨he,hn⟩ j
    have hs : Z ⊆ (A i)ᶜ := by
      intro a ha
      apply mem_compl.mpr
      intro h
      exact one_ne_zero ((he a h).symm.trans (mem_filter.mp ha).2)
    have hz : Z = (A i)ᶜ := eq_of_subset_of_card_le hs (by rw [card_compl]; omega)
    simp only [matrix, Matrix.of_apply]
    split
    · exact he _ ‹_›
    · exact (mem_filter.mp (show j ∈ Z from hz.symm ▸ mem_compl.mpr ‹_›)).2
  · intro he
    have hz : Z = (A i)ᶜ := by
      ext j
      simp [Z, he, matrix]
    refine ⟨fun j hj => by simp [he, matrix, hj], ?_⟩
    rw [hz, card_compl]
    have := card_le_univ (A i)
    omega

variable [Fintype X] [LinearOrder X] [LinearOrder Y]

def bad := univ.filter fun i => ¬b.passes A i

def mismatch (i : X) := univ.filter fun j => b.rem A i j ≠ 0

def pivot : Option (X × Y) :=
  match first (b.bad A) with
  | none => none
  | some i => (first (b.mismatch A i)).map (fun j => (i,j))

theorem pivot_spec : match b.pivot A with
    | none => b.Exact A
    | some (i,j) => b.rem A i j ≠ 0 := by
  unfold pivot
  cases h : first (b.bad A) with
  | none =>
    have he := first_none.mp h
    change b.Exact A
    intro i
    apply (b.passes_iff A i).mp
    by_contra hn
    exact notMem_empty i (he ▸ (show i ∈ b.bad A by simp [bad, hn]))
  | some i =>
    have hi : ¬b.passes A i := (mem_filter.mp (first_mem h)).2
    dsimp only
    cases h' : first (b.mismatch A i) with
    | some j => exact (mem_filter.mp (first_mem h')).2
    | none =>
      exfalso
      apply hi
      rw [passes_iff]
      intro j
      by_contra hn
      have hm : j ∈ b.mismatch A i := by
        simp [mismatch, rem, sub_ne_zero, Ne.symm hn]
      rw [first_none.mp h'] at hm
      exact notMem_empty j hm

end Frame
end RankC4
