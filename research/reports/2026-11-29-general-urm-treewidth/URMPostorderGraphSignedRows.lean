import URMPostorderGraphExactRows

/-!
Compile the bounded signed recurrence by ordinal position. The initial
directory is translated to key zero. Allow longer key and payload
fields, and a proposal range with trailing vacancies.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Bitmap
open Profiles
open Script.Keyed (Best Branch)
open Trial (Word)
variable {p w t s j R h : Nat} {es : List (Row p w)}

def center (t : Nat) := Compact.encode (initial t)

def pad (R : Nat) (x : BitVec s) := word x ++ List.replicate (R-s) false

def trim (s : Nat) (x : Word) := top s (x.take s).reverse

theorem unpad (x : BitVec s) (R : Nat) : trim s (pad R x) = x := by
  rw [trim,pad,List.take_left' (length_word x)]
  simpa using top_word x []

def label (j : Nat) (k : BitVec (Compact.size t)) := (k ^^^ center t).setWidth j

def unlabel (t : Nat) (k : BitVec j) := k.setWidth (Compact.size t) ^^^ center t

theorem undo (room : Compact.size t ≤ j) (k : BitVec (Compact.size t)) :
    unlabel t (label (t := t) j k) = k := by
  rw [unlabel,label,BitVec.setWidth_setWidth_of_le _ room,BitVec.setWidth_eq,
    BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

def codec (room : Compact.size t ≤ j) (s R : Nat) : Typed.Codec (BitVec (Compact.size t)) (BitVec s) j where
  key := label (t := t) j
  bits := pad R
  inj x y eq := (undo room x).symm.trans ((congrArg (unlabel t) eq).trans (undo room y))

def format (room : Compact.size t ≤ j) (data : s ≤ R) : Ordinal.Format (codec room s R) R where
  key x := some (unlabel t x)
  payload x := some (trim s x)
  key_read x := congrArg some (undo room x)
  payload_read x := congrArg some (unpad x _)
  size x := by
    change (pad R x).length = R
    rw [pad,List.length_append,length_word,List.length_replicate]
    omega

theorem fits (t s : Nat) (pos : 1 ≤ h) : Ordinal.Fits (packed t s) h := by
  have two : 2 ≤ 2^h := Nat.one_lt_two_pow (by omega)
  constructor
  · rw [packed,List.length_map]
    exact Nat.le_trans (binary t).start two
  · intro u x
    simp only [packed,List.length_map]
    exact Nat.le_trans ((binary t).unary _ _) two
  · intro x y
    simp only [packed,List.length_map]
    exact Nat.le_trans ((binary t).join _ _) two

def compete (s R : Nat) : Best := fun x y =>
  pad R (BitVec.ofInt s (max (trim s x).toInt (trim s y).toInt))

def offer (room : Compact.size t ≤ j) (data : s ≤ R) : Branch t j :=
  Ordinal.branch (format room data) (packed t s)

theorem limited (room : Compact.size t ≤ j) (data : s ≤ R) :
    Ledger.Limited (compete s R) (offer room data) R :=
  Ordinal.limited (format room data) (packed t s)

theorem laws (room : Compact.size t ≤ j) (data : s ≤ R) (pos : 1 ≤ h) :
    Typed.Laws (packed t s) (codec room s R) (compete s R) (offer room data) h :=
  Ordinal.laws (format room data) (packed t s) (fits t s pos)

def reply (s R : Nat) (x : Option Int) :=
  Readout.reply R (x.map fun z => pad R (BitVec.ofInt s z))

theorem length (h : Simple.Promise es) :
    (Simple.records (tree es)).length = es.length := (Simple.root h).2.2.1.length_eq

theorem probe (ok : Simple.Promise es) :
    let t := Graph.width es
    let s := width es.length w
    Typed.probe (center t) (Typed.solve (packed t s) (tree es)) =
      (Reference.solve es).map (BitVec.ofInt s) := by
  intro t s
  have a := tables (tree es) (Nat.le_of_eq (length ok))
  rw [← equivalent ok]
  change Typed.probe (center t) (Typed.solve (packed _ (width es.length w)) (tree es)) = _
  erw [a.2]
  exact lookup _ (Compact.initialValid _) _ _ (fun x hx => (a.1 x hx).1)

theorem answer (ok : Simple.Promise es) (room : Compact.size (Graph.width es) ≤ j)
    (data : width es.length w ≤ R) (pos : 1 ≤ h) :
    Readout.answer (compete (width es.length w) R) (offer room data) h 0 R (tree es) =
      reply (width es.length w) R (Reference.solve es) := by
  have zero : (codec room (width es.length w) R).key (center (Graph.width es)) = 0 := by
    simp [codec,label]
  erw [← zero,Typed.answer (laws room data pos),probe ok]
  rw [Option.map_map]
  rfl

end URMBitRun.Graph.Bitmap

#print axioms URMBitRun.Graph.Bitmap.unpad
#print axioms URMBitRun.Graph.Bitmap.undo
#print axioms URMBitRun.Graph.Bitmap.fits
#print axioms URMBitRun.Graph.Bitmap.limited
#print axioms URMBitRun.Graph.Bitmap.laws
#print axioms URMBitRun.Graph.Bitmap.length
#print axioms URMBitRun.Graph.Bitmap.probe
#print axioms URMBitRun.Graph.Bitmap.answer
