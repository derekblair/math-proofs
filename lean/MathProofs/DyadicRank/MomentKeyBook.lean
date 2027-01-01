import MathProofs.DyadicRank.MomentLevelOutput

/-! Give every distinct nonempty row its representative ID and reserve
one more code for the empty row. The denotation is for the proof.
The compiler uses only the ID table and membership probes. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset MomentLevel
open Route (Input)
variable {n : ℕ}

abbrev Key (n : ℕ) := Option (Fin n)

structure Book (n : ℕ) where
  key : Fin n → Key n
  probe : Fin n → Fin n → Bool

def Book.hit (P : Book n) : Key n → Fin n → Bool
  | none, _ => false
  | some x, y => P.probe x y

def Book.read (P : Book n) (a : Key n) :=
  univ.filter fun y => P.hit a y = true

theorem Book.mem (P : Book n) (a : Key n) (y : Fin n) :
    y ∈ P.read a ↔ P.hit a y = true := by
  simp only [Book.read,mem_filter,mem_univ,true_and]

theorem Book.blank (P : Book n) : P.read none = ∅ := by
  ext y
  simp [P.mem,Book.hit]

def Book.Valid (P : Book n) (a : Key n) := a = none ∨ ∃ x, P.key x = a

def Book.Unique (P : Book n) :=
  ∀ a, P.Valid a → ∀ b, P.Valid b → P.read a = P.read b → a = b

def indexRows (D : Input n) : Book n :=
  let P := (pack D).1
  ⟨fun x => if D x = [] then none else some (P.rowId x), MomentTwin.probe P.store⟩

theorem index_read (D : Input n) (x : Fin n) :
    (indexRows D).read ((indexRows D).key x) = (D x).toFinset := by
  ext y
  rw [Book.mem,List.mem_toFinset]
  by_cases he : D x = []
  · simp [indexRows,he,Book.hit]
  · simp only [indexRows,ite_eq_right he,Book.hit]
    exact hit_pack D x y

theorem index_empty (D : Input n) (x : Fin n)
    (h : (indexRows D).read ((indexRows D).key x) = ∅) :
    (indexRows D).key x = none := by
  rw [index_read] at h
  have he : D x = [] := by
    cases e : D x with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ (D x).toFinset := List.mem_toFinset.mpr (by rw [e]; exact List.mem_cons_self)
      rw [h] at hy
      exact (notMem_empty _ hy).elim
  simp only [indexRows,ite_eq_left he]

theorem index_unique (D : Input n) : (indexRows D).Unique := by
  rintro a (rfl|⟨x,rfl⟩) b (rfl|⟨y,rfl⟩) he
  · rfl
  · exact (index_empty D y (he.symm.trans (Book.blank _))).symm
  · exact index_empty D x (he.trans (Book.blank _))
  · by_cases hx : D x = []
    · have h : (indexRows D).key x = none := by simp only [indexRows,ite_eq_left hx]
      rw [h]
      exact (index_empty D y (he.symm.trans (by rw [h,Book.blank]))).symm
    by_cases hy : D y = []
    · have h : (indexRows D).key y = none := by simp only [indexRows,ite_eq_left hy]
      rw [h]
      exact index_empty D x (he.trans (by rw [h,Book.blank]))
    rw [index_read,index_read] at he
    have hr := (label_pack D x y).mpr (by rw [read_pack,read_pack,he])
    simp only [indexRows,ite_eq_right hx,ite_eq_right hy,hr]

end DyadicRank.MomentKey
