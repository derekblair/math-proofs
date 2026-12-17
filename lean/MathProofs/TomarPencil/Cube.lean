import MathProofs.TomarPencil.Outline

/-! A bit for each of the 9^6 choices of three cells and three slots.
Intersect the nine requirements to hit each zero, then remove the
choices reusing a post. Any actual admissible row survives this sieve. -/
namespace TomarPencil
open Tiles Bands

def fullCube := 2^(9^6) - 1

def intersectAll {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => fullCube
  | x :: xs => f x &&& intersectAll f xs

theorem intersectAll_bit {α : Type} {f : α → ℕ} {j : ℕ} (h : j < 9^6) (l : List α)
    (hit : ∀ i ∈ l, (f i).testBit j = true) : (intersectAll f l).testBit j = true := by
  induction l with
  | nil => rw [intersectAll,fullCube,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact h
  | cons x xs ih =>
    rw [intersectAll,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hit _ (List.mem_cons_self ..), ih (fun _ v => hit _ (List.mem_cons_of_mem _ v))⟩

structure Six where
  x : Cell
  y : Cell
  z : Cell
  u : Cell
  v : Cell
  w : Cell

namespace Six
variable (s : Six)

def code := index s.x.val s.y.val s.z.val s.u.val s.v.val s.w.val

def cell (p : Fin 3) := if p = 0 then s.x else if p = 1 then s.y else s.z
def slot (p : Fin 3) := if p = 0 then s.u else if p = 1 then s.v else s.w

theorem lt : s.code < 9^6 :=
  (digits s.x.isLt s.y.isLt s.z.isLt s.u.isLt s.v.isLt s.w.isLt).1

theorem cell_bit (p : Fin 3) (m : ℕ) :
    (band p.val m).testBit s.code = true ↔ m.testBit (s.cell p).val = true := by
  rw [bit_band s.lt (by omega)]
  obtain ⟨_,a,b,c,_⟩ := digits s.x.isLt s.y.isLt s.z.isLt s.u.isLt s.v.isLt s.w.isLt
  fin_cases p <;> unfold code <;> first | exact Iff.of_eq (congrArg (fun k => m.testBit k = true) a) |
    exact Iff.of_eq (congrArg (fun k => m.testBit k = true) b) | exact Iff.of_eq (congrArg (fun k => m.testBit k = true) c)

theorem slot_bit (p : Fin 3) (m : ℕ) :
    (band (3+p.val) m).testBit s.code = true ↔ m.testBit (s.slot p).val = true := by
  rw [bit_band s.lt (by omega)]
  obtain ⟨_,_,_,_,d,e,f⟩ := digits s.x.isLt s.y.isLt s.z.isLt s.u.isLt s.v.isLt s.w.isLt
  fin_cases p <;> unfold code <;> first | exact Iff.of_eq (congrArg (fun k => m.testBit k = true) d) |
    exact Iff.of_eq (congrArg (fun k => m.testBit k = true) e) | exact Iff.of_eq (congrArg (fun k => m.testBit k = true) f)

end Six

namespace Chart
variable (G : Chart) (i : Fin 4) (s : Six)

def touches (p : Fin 3) (z : Cell) :=
  band p.val ((G.atPacket p).positions z) |||
    band (3+p.val) ((G.atPacket p).labels (facing i p) z)

def covered (z : Cell) := G.touches i 0 z ||| G.touches i 1 z ||| G.touches i 2 z

def unused (p r : Fin 3) :=
  fullCube ^^^ (band p.val (postBits (facing i p) r) &&& band (3+p.val) (postBits false r))

def cube :=
  intersectAll (G.covered i) (List.finRange 9) &&&
    intersectAll (fun p => intersectAll (unused i p) (List.finRange 3)) (List.finRange 3)

def Hits (z : Cell) : Prop :=
  ∃ p, (G.atPacket p).has (s.cell p) z = true ∨ (G.atPacket p).letter (facing i p) (s.slot p) = z

def Avoids : Prop := ∀ p, axisIndex (facing i p) (s.cell p) ≠ row (s.slot p)

theorem cube_bit (h : ∀ z, G.Hits i s z) (n : Avoids i s) : (G.cube i).testBit s.code = true := by
  unfold cube
  rw [Nat.testBit_and,Bool.and_eq_true]
  constructor
  · apply intersectAll_bit s.lt
    intro z _
    obtain ⟨p,t⟩ := h z
    have b : (G.touches i p z).testBit s.code = true := by
      rw [touches,Nat.testBit_or,Bool.or_eq_true,s.cell_bit,s.slot_bit,Panel.bit_labels]
      exact t
    rw [covered,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true]
    fin_cases p
    · exact Or.inl (Or.inl b)
    · exact Or.inl (Or.inr b)
    exact Or.inr b
  apply intersectAll_bit s.lt
  intro p _
  apply intersectAll_bit s.lt
  intro r _
  have e : (band p.val (postBits (facing i p) r) &&&
      band (3+p.val) (postBits false r)).testBit s.code = false := by
    apply Bool.eq_false_iff.mpr
    intro t
    rw [Nat.testBit_and,Bool.and_eq_true,s.cell_bit,s.slot_bit,post_bit,post_bit] at t
    exact n p (t.1.trans t.2.symm)
  rw [unused,Nat.testBit_xor,e,fullCube,Nat.testBit_two_pow_sub_one,decide_eq_true s.lt]
  rfl

end Chart
end TomarPencil
