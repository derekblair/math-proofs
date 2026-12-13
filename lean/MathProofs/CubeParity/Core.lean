import Mathlib.Tactic

/-!
# Signed cubes

Each edge has one value at both ends. We count it at the endpoint whose
coordinate in its direction is false. The type of directions is arbitrary,
so replacing an axis by a block requires no choice of numerical labels.
-/

namespace CubeParity

abbrev Vertex (ι : Type) := ι → Bool

variable {ι : Type} [DecidableEq ι]

def flip (i : ι) (x : Vertex ι) : Vertex ι :=
  fun j => if j = i then !(x j) else x j

@[simp] theorem flip_same (i : ι) (x : Vertex ι) : flip i x i = !(x i) := by
  simp [flip]

theorem flip_other {i j : ι} (h : j ≠ i) (x : Vertex ι) : flip i x j = x j := by
  simp [flip, h]

@[simp] theorem flip_flip (i : ι) (x : Vertex ι) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_comm (i j : ι) (x : Vertex ι) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  simp only [flip]; split <;> split <;> rfl

theorem sum_flip [Fintype ι] (i : ι) (f : Vertex ι → ℤ) : (∑ x, f (flip i x)) = ∑ x, f x :=
  Equiv.sum_comp (⟨flip i, flip i, flip_flip i, flip_flip i⟩ : Vertex ι ≃ Vertex ι) f

structure Signing (ι : Type) [DecidableEq ι] where
  edge : Vertex ι → ι → ℤ
  unit : ∀ x i, edge x i = 1 ∨ edge x i = -1
  symm : ∀ x i, edge (flip i x) i = edge x i

/-- The products of the signs on the two paths across a square are opposite. -/
def Fully (A : Signing ι) : Prop :=
  ∀ x i j, i ≠ j → A.edge x i * A.edge (flip i x) j = -(A.edge x j * A.edge (flip j x) i)

/-- Neither colour contains a coordinate square. -/
def Both (A : Signing ι) : Prop :=
  ∀ x i j, i ≠ j → ¬(A.edge x i = A.edge x j ∧ A.edge x i = A.edge (flip i x) j ∧
    A.edge x i = A.edge (flip j x) i)

theorem Fully.both {A : Signing ι} (h : Fully A) : Both A := by
  rintro x i j hij ⟨h₁,h₂,h₃⟩
  have he := h x i j hij
  rw [← h₁, ← h₂, ← h₃] at he
  rcases A.unit x i with h'|h' <;> norm_num [h'] at he

variable [Fintype ι]

def degree (A : Signing ι) (x : Vertex ι) : ℤ := ∑ i, A.edge x i

def score (A : Signing ι) : ℤ := ∑ x, degree A x

def adj (A : Signing ι) (f : Vertex ι → ℤ) (x : Vertex ι) : ℤ :=
  ∑ i, A.edge x i * f (flip i x)

def Two (A : Signing ι) (r : ℤ) : Prop :=
  ∀ x, degree A x = r - 1 ∨ degree A x = r + 1

def positive (A : Signing ι) : ℤ :=
  ∑ x, ∑ i, if x i = false ∧ A.edge x i = 1 then (1 : ℤ) else 0

def negative (A : Signing ι) : ℤ :=
  ∑ x, ∑ i, if x i = false ∧ A.edge x i = -1 then (1 : ℤ) else 0

private theorem four_sign (A : Signing ι) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    4 * (∑ x : Vertex ι, ∑ i, if x i = false ∧ A.edge x i = s then (1 : ℤ) else 0) =
    (Fintype.card ι : ℤ) * Fintype.card (Vertex ι) + s * score A := by
  let C (x : Vertex ι) (i : ι) : ℤ := if x i = false ∧ A.edge x i = s then 1 else 0
  have aux (i : ι) : 4 * (∑ x, C x i) =
      ∑ x, (1 + s * A.edge x i) := by
    have h := sum_flip i (fun x => C x i)
    calc
      _ = 2 * (∑ x, (C x i + C (flip i x) i)) := by
        rw [Finset.sum_add_distrib, h]; ring
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold C
        rw [flip_same, A.symm]
        rcases hs with rfl | rfl <;> rcases A.unit x i with hx | hx <;>
          cases he : x i <;> norm_num [hx]
  change 4 * (∑ x, ∑ i, C x i) = _
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [aux]
  rw [Finset.sum_comm]
  simp [score, degree, Finset.sum_add_distrib, Finset.mul_sum, mul_comm]

theorem four_positive (A : Signing ι) :
    4 * positive A = (Fintype.card ι : ℤ) * Fintype.card (Vertex ι) + score A := by
  simpa only [positive, one_mul] using four_sign A 1 (.inl rfl)

theorem four_negative (A : Signing ι) :
    4 * negative A = (Fintype.card ι : ℤ) * Fintype.card (Vertex ι) - score A := by
  simpa only [negative, neg_one_mul, sub_eq_add_neg] using four_sign A (-1) (.inr rfl)

end CubeParity
