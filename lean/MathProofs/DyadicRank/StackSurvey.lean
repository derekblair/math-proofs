import MathProofs.DyadicRank.StackProgram

/-! Measure the scratch requirement while checking the plan. A sequence
retains its right child while visiting its left child. Its second call
is in tail position. A frame retains its size for the release. -/
namespace DyadicRank.BufferStack

/-- The carry tests whether the previous maximum is at least the new top.
Allow one test and one word selection in addition to the adder. -/
def observe (L high top : ℕ) : ℕ × ℕ :=
  let v := Bits.adc L high (2^L-1-top) 1
  (if 2^L ≤ v.1 then high else top,v.2+1+(L+1))

theorem observe_spec {L high top : ℕ} (hh : high < 2^L) (ht : top < 2^L) :
    observe L high top = (max high top,2*(L+1)) := by
  have he : 2^L ≤ high+(2^L-1-top)+1 ↔ top ≤ high := by omega
  simp only [observe,Bits.adc_spec L high (2^L-1-top) 1 hh (by omega) (by decide),he,two_mul]
  split
  next h => rw [max_eq_left h]
  next h => rw [max_eq_right (Nat.lt_of_not_ge h).le]

def pending : Plan → ℕ
  | .empty => 0
  | .seq p q => max (pending p+1) (pending q)
  | .frame _ p => pending p+1

theorem pending_copies (p : Plan) (k : ℕ) : pending (copies p k) ≤ pending p+1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact max_le le_rfl ih

/-- The three registers are the current top, high-water mark and bill.
The slot counter bounds pending continuations.
Reserve one tag and size on entry and again on return from a frame. -/
def walk (L cap : ℕ) : Plan → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | .empty, _, x, high, c => some (x,high,c+1)
  | .seq _ _, 0, _, _, _ => none
  | .seq p q, t+1, x, high, c =>
    match walk L cap p t x high (c+1) with
    | none => none
    | some u => walk L cap q (t+1) u.1 u.2.1 u.2.2
  | .frame _ _, 0, _, _, _ => none
  | .frame n p, t+1, x, high, c =>
    match reserve L cap x n with
    | none => none
    | some u =>
      let v := observe L high u.1
      match walk L cap p t u.1 v.1 (c+1+u.2+(L+1)+v.2) with
      | none => none
      | some a =>
        match release L a.1 n with
        | none => none
        | some b => some (b.1,a.2.1,a.2.2+b.2+(L+1))

def walkCost (L : ℕ) (p : Plan) :=
  visits p + steps p*(2*(L+1)) + bill L p

theorem walk_spec {L cap : ℕ} (hc : cap < 2^L) (p : Plan) (t x high c : ℕ)
    (ht : pending p ≤ t) (hx : x+peak p ≤ cap) (hh : x ≤ high) (hu : high ≤ cap) :
    walk L cap p t x high c = some (x,max high (x+peak p),c+walkCost L p) := by
  induction p generalizing t x high c with
  | empty => simp [walk,peak,max_eq_left hh,walkCost,steps,code,visits,bill]
  | seq p q ih jh =>
    rw [pending] at ht
    rw [peak] at hx
    cases t with
    | zero => omega
    | succ t =>
      have a := ih t x high (c+1) (by omega) (by omega) hh hu
      have b := jh (t+1) x (max high (x+peak p)) (c+1+walkCost L p)
        (by omega) (by omega) (by omega) (by omega)
      have eh : max (max high (x+peak p)) (x+peak q) = max high (x+max (peak p) (peak q)) :=
        by omega
      have ec : c+1+walkCost L p+walkCost L q = c+walkCost L (.seq p q) := by
        simp only [walkCost,visits,steps_seq,bill,add_mul]
        omega
      simp only [walk,a,b,peak,eh,ec]
  | frame n p ih =>
    rw [pending] at ht
    rw [peak] at hx
    cases t with
    | zero => omega
    | succ t =>
      have a : reserve L cap x n = some (x+n,2*L+3) := by
        rw [reserve_spec (x := x) (n := n) hc (by omega) (by omega),
          ite_eq_left (show x+n ≤ cap by omega)]
      have b := observe_spec (hu.trans_lt hc) (show x+n < 2^L by omega)
      have z := ih t (x+n) (max high (x+n)) (c+1+(2*L+3)+(L+1)+2*(L+1))
        (by omega) (by omega) (by omega) (by omega)
      have e : release L (x+n) n = some (x,L+2) := by
        rw [release_spec (L := L) (x := x+n) (n := n) (by omega) (by omega),
          ite_eq_left (show n ≤ x+n by omega),Nat.add_sub_cancel]
      have eh : max (max high (x+n)) (x+n+peak p) = max high (x+(n+peak p)) := by omega
      have ec : c+1+(2*L+3)+(L+1)+2*(L+1)+walkCost L p+(L+2)+(L+1) =
          c+walkCost L (.frame n p) := by
        simp only [walkCost,visits,steps_frame,bill,add_mul]
        omega
      simp only [walk,a,b,z,e,peak,eh,ec]

/-- Return the measured capacity and price without emitting a list. -/
def survey (L cap t : ℕ) (p : Plan) : Option (ℕ × ℕ) :=
  match walk L cap p t 0 0 0 with
  | none => none
  | some a => some (a.2.1,a.2.2+1)

theorem survey_spec {L cap t : ℕ} (hc : cap < 2^L) (p : Plan) (ht : pending p ≤ t)
    (hp : peak p ≤ cap) :
    survey L cap t p = some (peak p,controlCost L p) := by
  have h := walk_spec hc p t 0 0 0 ht ((zero_add _).trans_le hp) le_rfl (Nat.zero_le _)
  simp only [survey,h,zero_add,max_eq_right (Nat.zero_le _),walkCost,controlCost]

/-- On a negative test the peak need not fit. Require each individual
size to fit so a bad input cannot masquerade as its low bits. -/
theorem walk_reject {L cap : ℕ} (hc : cap < 2^L) (p : Plan) (t x high c : ℕ)
    (hf : ∀ m ∈ code p, payload m < 2^L) (hh : x ≤ high) (hu : high ≤ cap)
    (bad : t < pending p ∨ cap < x+peak p) :
    walk L cap p t x high c = none := by
  induction p generalizing t x high c with
  | empty =>
    rw [pending,peak] at bad
    omega
  | seq p q ih jh =>
    rw [pending,peak] at bad
    cases t with
    | zero => rfl
    | succ t =>
      have fp : ∀ m ∈ code p, payload m < 2^L := fun m h =>
        hf m (by rw [code,List.mem_append]; exact Or.inl h)
      have fq : ∀ m ∈ code q, payload m < 2^L := fun m h =>
        hf m (by rw [code,List.mem_append]; exact Or.inr h)
      by_cases b : t < pending p ∨ cap < x+peak p
      · have a := ih t x high (c+1) fp hh hu b
        simp only [walk,a]
      · have a := walk_spec hc p t x high (c+1) (by omega) (by omega) hh hu
        have z := jh (t+1) x (max high (x+peak p)) (c+1+walkCost L p) fq
          (by omega) (by omega) (by omega)
        simp only [walk,a,z]
  | frame n p ih =>
    rw [pending,peak] at bad
    cases t with
    | zero => rfl
    | succ t =>
      have hn : n < 2^L := hf (.push n) (by rw [code]; exact List.mem_cons_self)
      have fp : ∀ m ∈ code p, payload m < 2^L := fun m h =>
        hf m (by rw [code,List.mem_cons,List.mem_append]; exact Or.inr (Or.inl h))
      have a := reserve_spec (x := x) hc ((hh.trans hu).trans_lt hc) hn
      by_cases h : x+n ≤ cap
      · rw [ite_eq_left h] at a
        have b := observe_spec (hu.trans_lt hc) (h.trans_lt hc)
        have z := ih t (x+n) (max high (x+n)) (c+1+(2*L+3)+(L+1)+2*(L+1)) fp
          (by omega) (by omega) (by omega)
        simp only [walk,a,b,z]
      · rw [ite_eq_right h] at a
        simp only [walk,a]

theorem survey_reject_iff {L cap t : ℕ} (hc : cap < 2^L) (p : Plan)
    (hf : ∀ m ∈ code p, payload m < 2^L) :
    survey L cap t p = none ↔ t < pending p ∨ cap < peak p := by
  constructor
  · intro h
    by_contra ok
    rw [survey_spec (t := t) hc p (by omega) (by omega)] at h
    contradiction
  · intro h
    have e := walk_reject hc p t 0 0 0 hf le_rfl (Nat.zero_le _) (by omega)
    simp only [survey,e]

end DyadicRank.BufferStack
