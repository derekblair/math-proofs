import MathProofs.DyadicRank.TapeRegisters

/-! A stack entry consists entirely of bounded fields. The destination
is repeated in the unused source slots of a clear instruction. Decoding
an address outside the finite register layout fails. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena

def addrBits (I : Type) [Fintype I] := Nat.clog 2 (Fintype.card I)

structure Record (I : Type) [Fintype I] (b : ℕ) where
  tag : Word 2
  dest : Word (addrBits I)
  left : Word (addrBits I)
  right : Word (addrBits I)
  fst : Word b
  snd : Word b

abbrev Store (I : Type) [Fintype I] (b : ℕ) := Array (Record I b)

variable {I : Type} [Fintype I] {b : ℕ}

def address (j : I) := narrow (addrBits I) (Fintype.equivFin I j).val

def resolve (I : Type) [Fintype I] (z : Word (addrBits I)) : Option I :=
  if h : z.val < Fintype.card I then some ((Fintype.equivFin I).symm ⟨z.val,h⟩) else none

theorem address_val (j : I) : (address j).val = (Fintype.equivFin I j).val :=
  narrow_ok _ _ ((Fintype.equivFin I j).isLt.trans_le (Nat.le_pow_clog (by decide) _))

theorem resolve_address (j : I) : resolve I (address j) = some j := by
  simp only [resolve,address_val,dite_eq_left (Fintype.equivFin I j).isLt,
    Fin.eta,Equiv.symm_apply_apply]

def encodeFrame : Frame I (Word b) → Record I b
  | .clear j => ⟨⟨0,by decide⟩,address j,address j,address j,narrow b 0,narrow b 0⟩
  | .add j i k => ⟨⟨1,by decide⟩,address j,address i,address k,narrow b 0,narrow b 0⟩
  | .mul j i k x y => ⟨⟨2,by decide⟩,address j,address i,address k,x,y⟩

def decodeFrame (v : Record I b) : Option (Frame I (Word b)) :=
  match resolve I v.dest, resolve I v.left, resolve I v.right with
  | some j, some i, some k =>
    match v.tag.val with
    | 0 => some (.clear j)
    | 1 => some (.add j i k)
    | 2 => some (.mul j i k v.fst v.snd)
    | _ => none
  | _, _, _ => none

theorem decode_encode (e : Frame I (Word b)) :
    decodeFrame (encodeFrame e) = some e := by
  cases e <;> simp only [encodeFrame,decodeFrame,resolve_address]

def fetchFrame (m : Store I b) (i : ℕ) :=
  match m[i]? with
  | some v => decodeFrame v
  | none => none

theorem fetchFrame_eq {m : Store I b} {i : ℕ} {e : Frame I (Word b)}
    (h : m[i]? = some (encodeFrame e)) : fetchFrame m i = some e := by
  simp only [fetchFrame,h,decode_encode]

end DyadicRank.Tape.Ram
