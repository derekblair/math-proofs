import MathProofs.DyadicRank.BufferStack

/-! Capacity tests on the stack cursor, including the overflow bit before
subtraction. Interpret a supplied plan directly. Count a dispatch per move
and a test per observed carry, in addition to the actual adder columns. -/
namespace DyadicRank.BufferStack

def reserve (L cap x n : ℕ) : Option (ℕ × ℕ) :=
  let u := Bits.adc L x n 0
  if u.1 < 2^L then
    let v := Bits.adc L cap (2^L-1-u.1) 1
    if 2^L ≤ v.1 then some (u.1,u.2+v.2+3) else none
  else none

def release (L x n : ℕ) : Option (ℕ × ℕ) :=
  let u := Bits.adc L x (2^L-1-n) 1
  if 2^L ≤ u.1 then some (u.1-2^L,u.2+2) else none

variable {L cap x n : ℕ}

theorem reserve_spec (hc : cap < 2^L) (hx : x < 2^L) (hn : n < 2^L) :
    reserve L cap x n = if x+n ≤ cap then some (x+n,2*L+3) else none := by
  simp only [reserve,Bits.adc_spec L x n 0 hx hn (by decide),Nat.add_zero]
  by_cases h : x+n < 2^L
  · have he : 2^L ≤ cap+(2^L-1-(x+n))+1 ↔ x+n ≤ cap := by omega
    simp only [ite_eq_left h,Bits.adc_spec L cap (2^L-1-(x+n)) 1 hc (by omega) (by decide),
      he,two_mul]
  · rw [ite_eq_right h,ite_eq_right (show ¬ x+n ≤ cap by omega)]

theorem release_spec (hx : x < 2^L) (hn : n < 2^L) :
    release L x n = if n ≤ x then some (x-n,L+2) else none := by
  have he : 2^L ≤ x+(2^L-1-n)+1 ↔ n ≤ x := by omega
  have hv : x+(2^L-1-n)+1-2^L = x-n := by omega
  simp only [release,Bits.adc_spec L x (2^L-1-n) 1 hx (by omega) (by decide),he,hv]

def inspect (L cap : ℕ) : Plan → ℕ → Option (ℕ × ℕ)
  | .empty, x => some (x,0)
  | .seq p q, x =>
    match inspect L cap p x with
    | none => none
    | some u =>
      match inspect L cap q u.1 with
      | none => none
      | some v => some (v.1,u.2+v.2)
  | .frame n p, x =>
    match reserve L cap x n with
    | none => none
    | some u =>
      match inspect L cap p u.1 with
      | none => none
      | some v =>
        match release L v.1 n with
        | none => none
        | some w => some (w.1,u.2+v.2+w.2)

def bill (L : ℕ) : Plan → ℕ
  | .empty => 0
  | .seq p q => bill L p + bill L q
  | .frame _ p => 2*L+3 + bill L p + (L+2)

theorem inspect_spec (hc : cap < 2^L) (p : Plan) (hx : x + peak p ≤ cap) :
    inspect L cap p x = some (x,bill L p) := by
  induction p generalizing x with
  | empty => rfl
  | seq p q ih jh =>
    rw [peak] at hx
    simp only [inspect,ih (x := x) (by omega),jh (x := x) (by omega),bill]
  | frame n p ih =>
    rw [peak] at hx
    have hu : reserve L cap x n = some (x+n,2*L+3) := by
      rw [reserve_spec (x := x) (n := n) hc (by omega) (by omega),ite_eq_left (show x+n ≤ cap by omega)]
    have hw : release L (x+n) n = some (x,L+2) := by
      rw [release_spec (L := L) (x := x+n) (n := n) (by omega) (by omega),
        ite_eq_left (show n ≤ x+n by omega),Nat.add_sub_cancel]
    simp only [inspect,hu,ih (x := x+n) (by omega),hw,bill]

theorem bill_le (L : ℕ) (p : Plan) : bill L p ≤ steps p*(2*L+3) := by
  induction p with
  | empty => exact Nat.zero_le _
  | seq p q ih jh =>
    rw [bill,steps_seq,add_mul]
    exact Nat.add_le_add ih jh
  | frame n p ih =>
    rw [bill,steps_frame,add_mul]
    omega

end DyadicRank.BufferStack
