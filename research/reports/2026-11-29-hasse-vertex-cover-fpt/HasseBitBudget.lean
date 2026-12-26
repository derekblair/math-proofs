import HasseStored

/-! Parameter separation for normalized coefficient storage. -/
namespace HasseCounting

def entryFactor (R M : ℕ) := 1+gridFactor R M*(M+1)^R
def bitFactor (R M : ℕ) := (1+R*entryFactor R M)*(M+R+1+R)+1

theorem bit_budget (R M n : ℕ) :
    bitBudget R M n ≤ bitFactor R M*(n+1)^2 := by
  have e : entrySize R M n ≤ entryFactor R M*(n+1) := by
    unfold entrySize entryFactor
    rw [Nat.add_mul,Nat.one_mul]
    refine Nat.add_le_add (by omega) ?_
    rw [Nat.mul_right_comm (gridFactor R M)]
    exact Nat.mul_le_mul_right _ (grid_bound le_rfl le_rfl _)
  have f : 1+R*entrySize R M n ≤ (1+R*entryFactor R M)*(n+1) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ e)
  have g : M+R+1+R*n ≤ (M+R+1+R)*(n+1) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.mul_le_mul_left _ (by omega))
  unfold bitBudget bitFactor
  rw [Nat.add_mul _ 1 ((n+1)^2),Nat.one_mul]
  refine Nat.add_le_add ((Nat.mul_le_mul f g).trans ?_) (by exact Nat.succ_le_of_lt (by positivity))
  exact le_of_eq (by ring)

theorem bit_factor_primitive :
    Nat.Primrec fun k => bitFactor (types (2*k)) (4*k+2) := by
  have c := Nat.Primrec.const
  have x := Nat.Primrec.id
  have h := times (c 2) x
  have a := plus h (c 1)
  have r := plus h (times a a)
  have m := plus (times (c 4) x) (c 2)
  have d := times (times (power (c 2) r) (power (c 2) m)) (times (plus m (c 1)) m)
  have g := plus (c 1) (times r d)
  have e := plus (c 1) (times g (power (plus m (c 1)) r))
  exact plus (times (plus (c 1) (times r e)) (plus (plus (plus m r) (c 1)) r)) (c 1)

end HasseCounting
