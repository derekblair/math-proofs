import Std

def oddAt (m : Nat) : List Nat → Bool
  | [] => false
  | w :: t => if w = m then !(oddAt m t) else oddAt m t

def shaftLoad (m : Nat) (z : BitVec 2) : List Nat → BitVec 2
  | [] => 0
  | w :: t => if w = m then z ^^^ shaftLoad m z t else shaftLoad m z t

theorem shaft_load_parity (m : Nat) (z : BitVec 2) (xs : List Nat) :
    shaftLoad m z xs = if oddAt m xs then z else 0 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    by_cases e : a = m
    · simp only [shaftLoad,oddAt,if_pos e,ih]
      cases b : oddAt m t <;> simp
    · simpa [shaftLoad,oddAt,e] using ih

theorem even_word_no_added_load (m : Nat) (z : BitVec 2) (xs : List Nat)
    (h : oddAt m xs = false) : shaftLoad m z xs = 0 := by
  rw [shaft_load_parity,h];rfl

def edge (a b : BitVec 2) (i : Nat) := if i % 2 = 0 then a else b

theorem alternating_contribution (a b : BitVec 2) (i : Nat) :
    edge a b i ^^^ edge a b (i+1) = a ^^^ b := by
  unfold edge
  by_cases h : i%2=0
  · have hh : (i+1)%2 ≠ 0 := by omega
    simp [h,hh]
  · have hh : (i+1)%2 = 0 := by omega
    simp [h,hh,BitVec.xor_comm]

theorem restore_boundary_on_even (a b : BitVec 2) (i : Nat)
    (h : i%2=0) : edge a b 0 = a ∧ edge a b i = a := by
  simp [edge,h]

theorem protected_incidences (paths n : Nat)
    (hp : paths≤20)
    (hn : n≤ paths*10) : n≤200 := by omega

theorem six_kernel_counts (c retained shafts guards gaps inner total : Nat)
    (hc : c≤15) (hr : retained+2≤2*c) (hs : shafts+1≤retained)
    (hp : guards≤200) (hg : gaps≤shafts+guards)
    (hi : inner≤retained+guards+63*gaps) (ht : total=2*inner+2) :
    total≤29060 := by omega

#print axioms shaft_load_parity
#print axioms even_word_no_added_load
#print axioms alternating_contribution
#print axioms restore_boundary_on_even
#print axioms six_kernel_counts
