import MathProofs.DyadicRank.Bits

/-! A word cursor for a stack of temporary buffers. The list of
instructions specifies the order of pointer operations. It need
not be retained as part of the data payload. -/
namespace DyadicRank.BufferStack

inductive Plan where
  | empty
  | frame (size : ℕ) (body : Plan)
  | seq (first second : Plan)

def copies (p : Plan) : ℕ → Plan
  | 0 => .empty
  | k+1 => .seq p (copies p k)

def peak : Plan → ℕ
  | .empty => 0
  | .frame n p => n + peak p
  | .seq p q => max (peak p) (peak q)

inductive Move where
  | push (size : ℕ)
  | pop (size : ℕ)

def code : Plan → List Move
  | .empty => []
  | .frame n p => .push n :: (code p ++ [.pop n])
  | .seq p q => code p ++ code q

def steps (p : Plan) := (code p).length

theorem steps_frame (n : ℕ) (p : Plan) : steps (.frame n p) = 2 + steps p := by
  simp only [steps,code,List.length_cons,List.length_append,List.length_nil]
  omega

theorem steps_seq (p q : Plan) : steps (.seq p q) = steps p + steps q := by
  simp only [steps,code,List.length_append]

theorem steps_copies (p : Plan) (k : ℕ) : steps (copies p k) = k * steps p := by
  induction k with
  | zero => simp [copies,steps,code]
  | succ k ih => rw [copies,steps_seq,ih,Nat.succ_mul,add_comm]

theorem peak_copies (p : Plan) (k : ℕ) : peak (copies p k) ≤ peak p := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact max_le le_rfl ih

/-- A push tests the capacity. A pop tests the carry before dropping
the high bit. The accumulator records full-adder columns. -/
def run (L cap : ℕ) : List Move → ℕ → ℕ → Option (ℕ × ℕ)
  | [], x, c => some (x,c)
  | .push n :: l, x, c =>
    let u := Bits.adc L x n 0
    if u.1 ≤ cap then run L cap l u.1 (c+u.2) else none
  | .pop n :: l, x, c =>
    let u := Bits.adc L x (2^L-1-n) 1
    if 2^L ≤ u.1 then run L cap l (u.1-2^L) (c+u.2) else none

theorem run_code {L cap : ℕ} (hc : cap < 2^L) (p : Plan) (l : List Move) (x c : ℕ)
    (hx : x + peak p ≤ cap) :
    run L cap (code p ++ l) x c = run L cap l x (c + steps p * L) := by
  induction p generalizing l x c with
  | empty => simp [steps,code]
  | seq p q ih jh =>
    rw [peak] at hx
    rw [code,List.append_assoc,ih _ x c (by omega),jh _ x _ (by omega),
      steps_seq,add_mul,add_assoc]
  | frame n p ih =>
    rw [peak] at hx
    have ha : x+n ≤ cap := by omega
    have hb : x+n+(2^L-1-n)+1 = 2^L+x := by omega
    rw [code,List.cons_append,List.append_assoc,run]
    simp only [Bits.adc_spec L x n 0 (by omega) (by omega) (by decide),Nat.add_zero,if_pos ha]
    rw [ih _ (x+n) (c+L) (by omega),List.cons_append,List.nil_append,run]
    simp only [Bits.adc_spec L (x+n) (2^L-1-n) 1 (by omega) (by omega) (by decide),
      hb,if_pos (Nat.le_add_right (2^L) x),Nat.add_sub_cancel_left,steps_frame]
    rw [show c+L+steps p*L+L = c+(2+steps p)*L by ring]

theorem run_eq {L cap : ℕ} (hc : cap < 2^L) (p : Plan) (x : ℕ)
    (hx : x + peak p ≤ cap) :
    run L cap (code p) x 0 = some (x,steps p * L) := by
  simpa only [List.append_nil,run,Nat.zero_add] using run_code hc p [] x 0 hx

/-- Equal-sized buffers at the same level have disjoint addresses.
The nested cursor starts at the upper endpoint of the whole bank. -/
def address (x width : ℕ) (i j : ℕ) := x + i*width + j

theorem address_lt {i j n d : ℕ} (x : ℕ) (hi : i < n) (hj : j < d) :
    address x d i j < x + n*d := by
  have h : (i+1)*d ≤ n*d := Nat.mul_le_mul_right d hi
  rw [Nat.add_mul,one_mul] at h
  unfold address
  omega

theorem address_lt_next {i j k : ℕ} (x d : ℕ) (hi : i < k) (hj : j < d) :
    address x d i j < address x d k 0 := by
  rw [address x d k,Nat.add_zero]
  exact address_lt x hi hj

end DyadicRank.BufferStack
