import Std
namespace PerfectMixCounter

def bit (z : Int) : Int := if 0 ≤ z then 1 else 0

theorem flags (i s x : Int) (hi : 0 ≤ i) (hs : 0 ≤ s) (hle : s ≤ i)
    (hx : x = 0 ∨ x = 1) :
    bit (s-(i+1)*x-i) + bit ((i+1)*x-s-2) =
      if s=i then 1-x else x := by
  rcases hx with hx0|hx1
  · subst x
    by_cases h : s=i <;> simp [bit,h] <;> omega
  · subst x
    by_cases h : s=i <;> simp [bit,h] <;> omega

def value : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*value bs

def bump : List Bool → List Bool
  | [] => []
  | false::bs => true::bs
  | true::bs => false::bump bs

theorem bumpLength (bs : List Bool) : (bump bs).length=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [bump, ih]

theorem valueBound (bs : List Bool) : value bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [value,List.length_cons,Nat.pow_succ, Bool.false_eq_true,
      ↓reduceIte] <;> omega

theorem bumpEither (bs : List Bool) :
    value (bump bs)=value bs+1 ∨
      (value bs+1=2^bs.length ∧ value (bump bs)=0) := by
  induction bs with
  | nil => right; decide
  | cons b bs ih =>
    cases b
    · left
      simp [bump,value]
      omega
    · rcases ih with h|h
      · left
        simp [bump,value,h]
        omega
      · right
        simp [bump,value,h.2,List.length_cons,Nat.pow_succ]
        omega

theorem bumpMod (bs : List Bool) :
    value (bump bs) = (value bs+1) % (2^bs.length) := by
  rcases bumpEither bs with h|h
  · rw [h]
    have e:=valueBound (bump bs)
    rw [bumpLength,h] at e
    exact (Nat.mod_eq_of_lt e).symm
  · rw [h.1,h.2,Nat.mod_self]

#print axioms flags
#print axioms bumpLength
#print axioms valueBound
#print axioms bumpEither
#print axioms bumpMod
end PerfectMixCounter
