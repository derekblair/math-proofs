import Std
namespace SharpFreshSupport
structure Fr where
  num : Nat
  den : Nat
deriving DecidableEq

def one : Fr := ⟨1,1⟩
def mul (a b : Fr) : Fr := ⟨a.num*b.num,a.den*b.den⟩
def le (a b : Fr) : Prop := a.num*b.den ≤ b.num*a.den

theorem mul_assoc (a b c : Fr) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c; simp [mul, Nat.mul_assoc]
theorem one_mul (a : Fr) : mul one a = a := by cases a; simp [mul, one]
theorem le_refl (a : Fr) : le a a := Nat.le_refl _
theorem mul_mono (a b c d : Fr) (h : le a b) (h' : le c d) :
    le (mul a c) (mul b d) := by
  unfold le mul at *
  calc
    a.num * c.num * (b.den * d.den) = (a.num*b.den)*(c.num*d.den) := by ac_rfl
    _ ≤ (b.num*a.den)*(d.num*c.den) := Nat.mul_le_mul h h'
    _ = b.num * d.num * (a.den * c.den) := by ac_rfl

def ratio (k : Nat) : Fr := ⟨2*k+3,2*k+4⟩
theorem ratio_mono (k l : Nat) (h : k ≤ l) : le (ratio k) (ratio l) := by
  unfold le ratio
  calc
    (2*k+3)*(2*l+4) = (2*k+3)*(2*l+3)+(2*k+3) := by
      rw [show 2*l+4=2*l+3+1 by omega, Nat.mul_add, Nat.mul_one]
    _ ≤ (2*k+3)*(2*l+3)+(2*l+3) := Nat.add_le_add_left (by omega) _
    _ = (2*l+3)*(2*k+4) := by
      symm
      calc
        (2*l+3)*(2*k+4) = (2*l+3)*(2*k+3)+(2*l+3) := by
          rw [show 2*k+4=2*k+3+1 by omega, Nat.mul_add, Nat.mul_one]
        _ = _ := by rw [Nat.mul_comm (2*l+3) (2*k+3)]

theorem first_two (k : Nat) (hk : 2 ≤ k) : le (ratio 0) (mul (ratio k) (ratio (k+1))) := by
  change 3*((2*k+4)*(2*(k+1)+4)) ≤ ((2*k+3)*(2*(k+1)+3))*4
  have h1 : 7*(2*k+4) ≤ 8*(2*k+3) := by omega
  have h2 : 9*(2*(k+1)+4) ≤ 10*(2*(k+1)+3) := by omega
  have hp : 63*((2*k+4)*(2*(k+1)+4)) ≤ 80*((2*k+3)*(2*(k+1)+3)) := by
    calc
      _ = (7*9)*((2*k+4)*(2*(k+1)+4)) := by rfl
      _ = (7*(2*k+4))*(9*(2*(k+1)+4)) := by ac_rfl
      _ ≤ (8*(2*k+3))*(10*(2*(k+1)+3)) := Nat.mul_le_mul h1 h2
      _ = (8*10)*((2*k+3)*(2*(k+1)+3)) := by ac_rfl
      _ = _ := by rfl
  rw [Nat.mul_comm _ 4]
  omega

def chain (k : Nat) : Nat → Fr
  | 0 => one
  | n+1 => mul (ratio k) (chain (k+1) n)
theorem chain_mono (k l n : Nat) (h : k≤l) : le (chain k n) (chain l n) := by
  induction n generalizing k l with
  | zero => exact le_refl _
  | succ n ih =>
    exact mul_mono _ _ _ _ (ratio_mono k l h) (ih (k+1) (l+1) (by omega))
theorem chain_add (k l m : Nat) :
    chain k (l+m) = mul (chain k l) (chain (k+l) m) := by
  induction l generalizing k with
  | zero => simp [chain, one_mul]
  | succ l ih =>
    rw [Nat.succ_add]
    change mul (ratio k) (chain (k+1) (l+m)) =
      mul (mul (ratio k) (chain (k+1) l)) (chain (k+(l+1)) m)
    rw [ih (k+1), mul_assoc]
    rw [show k+1+l=k+(l+1) by omega]

def a (k : Nat) : Fr := chain 0 k
theorem even_merge (k l : Nat) : le (mul (a k) (a l)) (a (k+l)) := by
  unfold a
  rw [chain_add]
  simp only [Nat.zero_add]
  exact mul_mono _ _ _ _ (le_refl _) (chain_mono 0 k l (by omega))

theorem odd_merge (k l : Nat) (hk : 2≤k) (hl : 1≤l) :
    le (mul (a k) (a l)) (a (k+l+1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  have he : k+(1+j)+1 = k+(j+2) := by omega
  rw [he]
  unfold a
  rw [chain_add 0 k (j+2)]
  have hfirst : chain 0 (1+j) = mul (ratio 0) (chain 1 j) := by
    rw [show 1+j=j+1 by omega, chain]
  rw [hfirst]
  have hx : chain k (j+2) = mul (mul (ratio k) (ratio (k+1))) (chain (k+2) j) := by
    rw [show j+2=(j+1)+1 by omega, chain, chain, mul_assoc]
  simp only [Nat.zero_add]
  rw [hx]
  exact mul_mono _ _ _ _ (le_refl _) (mul_mono _ _ _ _ (first_two k hk) (chain_mono 1 (k+2) j (by omega)))

theorem exceptional_pair : ¬ le (mul (a 1) (a 1)) (a 3) := by unfold le; decide
theorem merge_three : le (mul (mul (a 1) (a 1)) (a 1)) (a 4) := by unfold le; decide

#print axioms ratio_mono
#print axioms first_two
#print axioms even_merge
#print axioms odd_merge
#print axioms exceptional_pair
#print axioms merge_three
end SharpFreshSupport
