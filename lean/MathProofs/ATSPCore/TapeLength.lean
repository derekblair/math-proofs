import MathProofs.ATSPCore.TapeLayout

/-! Compare the self-delimiting string to a format with a presence flag
per slot and an ordinary signed payload for each present field. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

def bits : Field → ℕ
  | none => 0
  | some z => z.low.length+1

def rawSize (d : J → Field) (l : List J) :=
  l.length + (l.map (fun i => bits (d i))).sum

lemma stream_length (l : List Bool) : (stream l).length = 2*l.length+1 := by
  induction l <;> simp only [stream,List.length_cons,List.length_nil, *]
  omega

lemma field_size (d : Field) : (write d).length = 1+2*bits d := by
  cases d <;> simp only [write,bits,List.length_cons,List.length_nil,stream_length]
  omega

theorem serial_length (d : J → Field) (l : List J) :
    (serialize d l).length + l.length = 2*rawSize d l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : serialize d (i::l) = write (d i) ++ serialize d l := by simp [serialize]
    rw [h,List.length_append,field_size]
    simp only [rawSize,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem input_length [Fintype V] [Fintype I] (v : Emit.Order V) (a : Emit.Order I) (d : Table V I) :
    let r := rawSize d (keys v a).items
    let n := (writeTable v a d).length
    r ≤ n ∧ n ≤ 2*r := by
  have eq := serial_length d (keys v a).items
  have le := (size_lower d (keys v a).items).1
  dsimp only [writeTable]
  omega

end ATSPCore.Tape
