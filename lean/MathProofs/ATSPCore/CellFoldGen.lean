import MathProofs.ATSPCore.CellDecode
import MathProofs.ATSPCore.CellEmit

/-! Dense code for a right fold with a binary runtime arity. The last
occupied slot is the seed. Earlier slots read the next register and one
input. Two adjacent threshold bits distinguish all three slot states. -/
namespace ATSPCore.Build
open Cells Circuit Meter
variable {I C : Type} (port : ℕ → I) (f : Bool → Bool → Bool) (z : Bool)

def foldStep (j : ℕ) : Instruction I := ⟨.input (port j), .localBit 0, f⟩
def foldSeed (z : Bool) : Instruction I := ⟨.low, .low, fun _ _ => z⟩

def foldOps (n : ℕ) :=
  (List.range n).map (foldStep port f) ++ [foldSeed (I := I) z]

lemma fold_order (n : ℕ) : ordered (foldOps port f z n) := by
  unfold foldOps
  induction List.range n with
  | nil => exact ⟨trivial, trivial, trivial⟩
  | cons j l ih =>
    exact ⟨ih, trivial, by simp [foldStep, Pin.valid]⟩

def foldNet (n : ℕ) : Net I Unit where
  ops := foldOps port f z n
  read _ := .localBit 0
  ok := fold_order port f z n
  valid _ := by simp [Pin.valid, foldOps]

theorem fold_value (n : ℕ) (x : I → Bool) :
    (foldNet port f z n).run x () =
      (List.range n).foldr (fun j a => f (x (port j)) a) z := by
  unfold Net.run foldNet foldOps
  dsimp only
  induction List.range n with
  | nil => rfl
  | cons j l ih =>
    change f (x (port j)) _ = f (x (port j)) _
    rw [← ih]
    rfl

lemma fold_slot (n j : ℕ) :
    (foldNet port f z n).ops[j]? =
      if j < n then some (foldStep port f j) else
      if j = n then some (foldSeed z) else none := by
  change (foldOps port f z n)[j]? = _
  unfold foldOps
  split
  · rw [List.getElem?_append_left (by simp; omega)]
    simp [*]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range]
    split
    · subst j; simp
    · exact List.getElem?_eq_none (by simp; omega)

variable [DecidableEq I] {k : ℕ}

def gateBit (op : Instruction I) : Opcode I k → Bool
  | none => true
  | some (.inl (a,b)) => op.table a b
  | some (.inr (false,x)) => addrOf op.a x
  | some (.inr (true,x)) => addrOf op.b x

lemma gateBit_eq (op : Instruction I) (x : Opcode I k) :
    gateBit op x = Meter.line k op x := by
  match x with
  | none | some (.inl _) => rfl
  | some (.inr (false,_)) | some (.inr (true,_)) => exact (address_eq ..).symm

def slotIndex : Code I Unit k → ℕ
  | .inl (j,_) => j.val
  | .inr _ => 0

def foldBit : Code I Unit k → Bool → Bool → Bool
  | .inl (j,x), active, prev =>
    if active then gateBit (foldStep port f j.val) x
    else if j.val = 0 ∨ prev then gateBit (foldSeed z) x else false
  | .inr (_,x), _, _ => addrOf (.localBit 0) x

lemma foldBit_eq (n : ℕ) (x : Code I Unit k) :
    foldBit port f z x (decide (slotIndex x < n)) (decide (slotIndex x - 1 < n)) =
      image k (foldNet port f z n) x := by
  rcases x with ⟨j,x⟩ | ⟨o,x⟩
  · simp only [image, fold_slot, foldBit, slotIndex, gateBit_eq]
    split_ifs <;> first | rfl | simp_all
    rcases ‹_ ∨ _› with h | h
    · omega
    · have := of_decide_eq_true h
      omega
  · exact (image_output (foldNet port f z n) k o x).symm

end ATSPCore.Build
