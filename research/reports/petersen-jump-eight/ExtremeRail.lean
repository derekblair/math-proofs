import Mathlib.Data.Nat.ModEq
import Lean.Elab.Tactic.Omega

namespace PetersenExtremeFlux

/-- The active rails are indexed in reverse physical order, so advancing two
columns in the forced extreme-flux state rotates their labels up by one. -/
def after (r : Nat) : Nat → Nat → Nat
  | 0, j => j
  | q+1, j => (after r q j + 1) % r

theorem after_eq {r j : Nat} (hj:j<r) (q : Nat) :
    after r q j=(j+q)%r := by
  induction q with
  | zero => simpa [after] using (Nat.mod_eq_of_lt hj).symm
  | succ q ih =>
    rw [after,ih]
    exact Nat.mod_add_mod _ _ _

theorem returns_all_rails {r : Nat} (hr:0<r) (q : Nat) :
    (∀ j<r, after r q j=j) ↔ r ∣ q := by
  constructor
  · intro fixed
    have h := fixed 0 hr
    rw [after_eq hr,Nat.zero_add] at h
    exact (Nat.dvd_iff_mod_eq_zero).mpr h
  · intro h j hj
    rw [after_eq hj,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.add_zero,Nat.mod_mod]
    exact Nat.mod_eq_of_lt hj

#print axioms returns_all_rails
end PetersenExtremeFlux
