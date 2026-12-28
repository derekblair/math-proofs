import MathProofs.DyadicRank.MomentSepHits

/-! Instead of allocating an output list, retain a first hit and a
second-hit flag. A parallel bit dictionary answers membership probes. -/
noncomputable section
namespace DyadicRank.MomentStream
open MomentSep.Marks (many Image peek mark)
variable {n : ℕ} {xs : List (Fin n)}

structure Index (n : ℕ) where
  first : Option (Fin n)
  several : Bool
  flags : Array Bool

def Valid (d : Index n) (xs : List (Fin n)) :=
  d.first = xs.head? ∧ d.several = many xs ∧ Image xs d.flags

def empty (n : ℕ) : Index n := ⟨none,false,Array.replicate n false⟩

theorem empty_valid (n : ℕ) : Valid (empty n) [] :=
  ⟨rfl,rfl,MomentSep.Marks.blank n⟩

def add (d : Index n) (x : Fin n) : Index n :=
  let v := d.flags.setIfInBounds x.val true
  match d.first with
  | none => ⟨some x,false,v⟩
  | some y => ⟨some y,true,v⟩

theorem add_valid {d : Index n} (h : Valid d xs) (x : Fin n) :
    Valid (add d x) (xs ++ [x]) := by
  have he := mark h.2.2 x
  have hi : Image (xs ++ [x]) (d.flags.setIfInBounds x.val true) := by
    refine ⟨he.1,fun y => ?_⟩
    rw [he.2]
    simp [or_comm]
  have hf := h.1
  cases xs with
  | nil => simp only [add,hf,List.head?_nil]; exact ⟨rfl,rfl,hi⟩
  | cons y ys =>
    simp only [add,hf,List.head?_cons]
    refine ⟨rfl,?_,hi⟩
    cases ys <;> rfl

def members (d : Index n) := Finset.univ.filter fun y : Fin n => peek d.flags y = true

theorem members_eq {d : Index n} (h : Valid d xs) : members d = xs.toFinset := by
  ext y
  simp [members,h.2.2.2]

end DyadicRank.MomentStream
