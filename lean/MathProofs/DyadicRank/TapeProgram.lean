import MathProofs.DyadicRank.PairAlphabet

/-! One record format for instructions and saved frames. Only the writer
sees signed literals. The forward reader gets a canonical residue for a
constant and reads the register file only for binary gates. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Radix.PrimeTape
variable {b q : ℕ}

/-- The prime itself may need the extra bit. Drop it after decrementing. -/
def prepareMinus (b q : ℕ) : Word b × ℕ :=
  let z := retreat (narrow (b+1) q)
  (narrow b (z.1.getD (narrow (b+1) 0)).val,z.2+1)

theorem prepareMinus_spec [Fact q.Prime] (hq : q ≤ 2^b) :
    (prepareMinus b q).1.val = q-1 ∧ (prepareMinus b q).2 = b+2 := by
  have hp := (Fact.out : q.Prime).two_le
  have hu : q < 2^(b+1) := by rw [pow_succ]; omega
  have hi : (narrow (b+1) q).val = q-1+1 := (narrow_ok _ _ hu).trans (by omega)
  rw [prepareMinus,retreat_succ _ _ hi]
  refine ⟨?_,rfl⟩
  change (narrow b (narrow (b+1) (q-1)).val).val = q-1
  rw [narrow_ok (b+1) (q-1) (by omega),narrow_ok b (q-1) (by omega)]

def literalWord (neg : Word b) (z : ℤ) : Word b :=
  if z = 0 then narrow b 0 else if z = 1 then narrow b 1 else neg

theorem literalWord_spec [Fact q.Prime] (hq : q ≤ 2^b) {neg : Word b}
    (hn : neg.val = q-1) (z : ℤ) (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    (literalWord neg z).val = (z : ZMod q).val := by
  have hp := (Fact.out : q.Prime).two_le
  rcases hz with rfl | rfl | rfl
  · rw [literalWord,ite_eq_left rfl,Int.cast_zero,ZMod.val_zero]
    exact narrow_ok _ _ (by omega)
  · rw [literalWord,ite_eq_right (by decide : (1 : ℤ) ≠ 0),ite_eq_left rfl,Int.cast_one,
      ZMod.val_one'' (Fact.out : q.Prime).ne_one]
    exact narrow_ok _ _ (by omega)
  · rw [literalWord,ite_eq_right (by decide : (-1 : ℤ) ≠ 0),ite_eq_right (by decide : (-1 : ℤ) ≠ 1),
      Int.cast_neg,Int.cast_one,Bits.neg_one_word]
    exact hn

variable {I : Type} [Fintype I]

def instruction (neg : Word b) (j : I) : Gate I → Record I b
  | .const z => ⟨⟨0,by decide⟩,address j,address j,address j,literalWord neg z,narrow b 0⟩
  | .add i k => encodeFrame (.add j i k)
  | .mul i k => encodeFrame (.mul j i k (narrow b 0) (narrow b 0))

def halt (I : Type) [Fintype I] (b : ℕ) : Record I b :=
  ⟨⟨3,by decide⟩,narrow _ 0,narrow _ 0,narrow _ 0,narrow b 0,narrow b 0⟩

/-- Use exactly the address decoder of the reverse pass. Tag 3 ends the
scan. A product replaces its two unused fields with the old operands. -/
def issue (q : ℕ) (r : Array (Word b)) (v : Record I b) :
    Option (I × (ℕ × ℕ) × Frame I (Word b)) :=
  match decodeFrame v with
  | none => none
  | some (.clear j) => some (j,(v.fst.val,0),.clear j)
  | some (.add j i k) => some (j,execute q r j (.add i k))
  | some (.mul j i k _ _) => some (j,execute q r j (.mul i k))

theorem issue_halt (q : ℕ) (r : Array (Word b)) (I : Type) [Fintype I] :
    issue q r (halt I b) = none := by
  have he : decodeFrame (halt I b) = none := by
    unfold decodeFrame
    split <;> rfl
  rw [issue,he]

theorem issue_instruction [Fact q.Prime] (hq : q ≤ 2^b) {neg : Word b}
    (hn : neg.val = q-1) (r : Array (Word b)) (j : I) (g : Gate I) (hg : Simple g) :
    issue q r (instruction neg j g) = some (j,execute q r j g) := by
  cases g with
  | const z =>
    simp only [instruction,issue,decodeFrame,resolve_address,execute,literalWord_spec hq hn z hg]
  | add i k => simp only [instruction,issue,decode_encode]
  | mul i k => simp only [instruction,issue,decode_encode]

end DyadicRank.Tape.Ram
