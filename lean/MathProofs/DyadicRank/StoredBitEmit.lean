import MathProofs.DyadicRank.StoredUniformSweep
import MathProofs.DyadicRank.StoredBitRecords

/-! The Section 581 emitter. A gap reserves unrelated array words
before the next operation. Store the four header words as a tuple
indexed by the address of the result. Value and adjoint are separate
views. No search or tangent calculation is needed by the emitter. -/
namespace DyadicRank.StoredBit.Heap
open StoredUniform

structure Op (K : Type) where
  gap : ℕ
  x : ℕ
  y : ℕ
  coeff : Option K

structure Header (K : Type) where
  prev : Option ℕ
  x : ℕ
  y : ℕ
  coeff : Option K

structure Image (K : Type) where
  cursor : ℕ
  top : Option ℕ
  read : ℕ → Header K
  val : ℕ → K

variable {K : Type} [CommRing K]

def dest (a : Op K) (h : Image K) := h.cursor + a.gap + 4

def record (a : Op K) (h : Image K) : Record K :=
  ⟨dest a h, a.x, a.y, a.coeff⟩

def result (a : Op K) (v : ℕ → K) :=
  match a.coeff with
  | none => v a.x * v a.y
  | some c => v a.x + c * v a.y

def push (a : Op K) (h : Image K) : Image K :=
  ⟨dest a h + 2, some (dest a h),
    Function.update h.read (dest a h) ⟨h.top, a.x, a.y, a.coeff⟩,
    Function.update h.val (dest a h) (result a h.val)⟩

/-- Newest operation first. Recursion builds the older suffix first. -/
def emit (base : ℕ) (v : ℕ → K) : List (Op K) → Image K
  | [] => ⟨base, none, fun _ => ⟨none, 0, 0, none⟩, v⟩
  | a :: as => push a (emit base v as)

theorem cursor_eq (base : ℕ) (v : ℕ → K) (as : List (Op K)) :
    (emit base v as).cursor = base + (as.map Op.gap).sum + 6 * as.length := by
  induction as with
  | nil => simp [emit]
  | cons a as ih =>
    simp only [emit, push, dest, List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- The reference list and tangent file are proof witnesses. -/
def records (base : ℕ) (v : ℕ → K) : List (Op K) → List (Record K)
  | [] => []
  | a :: as => record a (emit base v as) :: records base v as

def tangent (base : ℕ) (v d : ℕ → K) : List (Op K) → ℕ → K
  | [] => d
  | a :: as =>
    let h := emit base v as
    Function.update (tangent base v d as) (dest a h)
      (differential h.val (tangent base v d as) (record a h))

def live (base : ℕ) (v : ℕ → K) (I : Finset ℕ) : List (Op K) → Finset ℕ
  | [] => I
  | a :: as => insert (dest a (emit base v as)) (live base v I as)

/-- Only the initial layout and the two source addresses are premises.
Freshness and the derivative recurrence are consequences. -/
def Ready (base : ℕ) (v : ℕ → K) (I : Finset ℕ) : List (Op K) → Prop
  | [] => ∀ i ∈ I, i < base
  | a :: as => Ready base v I as ∧ a.x ∈ live base v I as ∧ a.y ∈ live base v I as

theorem below {base : ℕ} {v : ℕ → K} {I : Finset ℕ} {as : List (Op K)}
    (h : Ready base v I as) : ∀ i ∈ live base v I as, i < (emit base v as).cursor := by
  induction as with
  | nil => exact h
  | cons a as ih =>
    rw [Ready] at h
    intro i hi
    simp only [live, Finset.mem_insert] at hi
    simp only [emit, push, dest]
    rcases hi with rfl | hi
    · unfold dest
      omega
    · have := ih h.1 i hi
      omega

theorem fresh {base : ℕ} {v : ℕ → K} {I : Finset ℕ} {as : List (Op K)}
    (h : Ready base v I as) (a : Op K) :
    dest a (emit base v as) ∉ live base v I as := by
  intro hj
  have := below h _ hj
  unfold dest at this
  omega

end DyadicRank.StoredBit.Heap
