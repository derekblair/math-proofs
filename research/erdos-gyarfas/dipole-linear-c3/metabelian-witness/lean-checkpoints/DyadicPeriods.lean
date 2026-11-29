prelude
import MarkedDyadicLaps
import Init.Data.Nat.Lemmas
import Init.WF

namespace DyadicLaps

theorem dyadic_factor (k d e : Nat) (h : d * e = 2^k) :
    ∃ j : Nat, d = 2^j := by
  induction k generalizing d e with
  | zero => exact ⟨0, Nat.eq_one_of_mul_eq_one_right h⟩
  | succ k ih =>
    have par : ((d%2) * (e%2))%2 = 0 := by
      rw [← Nat.mul_mod, h, Nat.pow_succ, Nat.mul_mod_left]
    have cancel {x y : Nat} (ha : 2*x = 2*y) : x = y :=
      Nat.mul_left_cancel (by decide) ha
    by_cases hd : d%2=0
    · have hd' : d=2*(d/2) := by omega
      have hb : (d/2)*e = 2^k := cancel (by
        calc
          2*((d/2)*e) = d*e := by rw [← Nat.mul_assoc, ← hd']
          _ = 2*2^k := by rw [h, Nat.pow_succ, Nat.mul_comm])
      rcases ih (d/2) e hb with ⟨j, hj⟩
      exact ⟨j+1, by rw [hd', hj, Nat.pow_succ, Nat.mul_comm]⟩
    · have hd1 : d%2=1 := by omega
      rw [hd1, Nat.one_mul, Nat.mod_mod] at par
      have he : e=2*(e/2) := by omega
      have hb : d*(e/2) = 2^k := cancel (by
        calc
          2*(d*(e/2)) = d*e := by rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc, ← he]
          _ = 2*2^k := by rw [h, Nat.pow_succ, Nat.mul_comm])
      exact ih d (e/2) hb

theorem least_positive_return {V : Type u} (R : V → V) (x : V) (n : Nat)
    (positive : 0 < n) (hit : iter R n x = x) :
    ∃ p, 0 < p ∧ iter R p x = x ∧ ∀ t, 0 < t → t < p → iter R t x ≠ x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ t, 0 < t ∧ t < n ∧ iter R t x = x
    · rcases small with ⟨t, tp, tn, th⟩
      exact ih t tn tp th
    · exact ⟨n, positive, hit, fun t tp tn th => small ⟨t,tp,tn,th⟩⟩

theorem return_multiple {V : Type u} (R : V → V) (x : V) {p : Nat}
    (hp : iter R p x = x) (q : Nat) : iter R (p*q) x = x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iter_add, ih, hp]

theorem first_return_divides {V : Type u} (R : V → V) (x : V) {p n : Nat}
    (positive : 0 < p) (hp : iter R p x = x)
    (minimal : ∀ t, 0 < t → t < p → iter R t x ≠ x)
    (hn : iter R n x = x) : p ∣ n := by
  have decomp : p*(n/p) + n%p = n := by
    rw [Nat.add_comm, Nat.mod_add_div]
  have hrest : iter R (n%p) x = x := by
    calc
      iter R (n%p) x = iter R (n%p) (iter R (p*(n/p)) x) := by
        rw [return_multiple R x hp]
      _ = iter R (p*(n/p)+n%p) x := (iter_add R _ _ x).symm
      _ = x := by rw [decomp, hn]
  have z : n%p = 0 := by
    by_cases z : n%p = 0
    · exact z
    · exact False.elim (minimal (n%p) (by omega) (Nat.mod_lt _ positive) hrest)
  exact ⟨n/p, by simpa [z] using decomp.symm⟩

/-- A possibly nonminimal dyadic return supplies a true first dyadic return. -/
theorem exact_dyadic_return {V : Type u} (R : V → V) (x : V) (k : Nat)
    (hit : iter R (2^k) x = x) :
    ∃ j, iter R (2^j) x = x ∧ ∀ t, 0 < t → t < 2^j → iter R t x ≠ x := by
  have positive : 0 < 2^k := Nat.pow_pos (by decide)
  rcases least_positive_return R x (2^k) positive hit with ⟨p, pp, ph, hm⟩
  rcases first_return_divides R x pp ph hm hit with ⟨q, hq⟩
  rcases dyadic_factor k p q hq.symm with ⟨j, hj⟩
  exact ⟨j, hj ▸ ph, hj ▸ hm⟩

/-- A dyadic return that need not be the first already suffices to lift a
marked cycle, including a labelled quotient digon. -/
theorem liftFromDyadicReturn {V : Type u} {Q : Type v} {C : Type w}
    (E : C → V → V → Prop) (cs : Nat → C) (proj : V → Q)
    (q : Nat → Q) (P : Nat → V → V) (R : V → V) (x : V) (k bound : Nat)
    (hk : 0 < k)
    (sym : ∀ c y z, E c y z → E c z y)
    (proper : ∀ c d y z, E c y z → E d y z → c = d)
    (digon : k = 1 → cs 0 ≠ cs 1)
    (zero : ∀ y, P 0 y = y) (ret : ∀ y, P (2^k) y = R y)
    (inj : ∀ {x y}, R x = R y → x = y)
    (prefixInj : ∀ s, s < 2^k → ∀ {y z}, P s y = P s z → y = z)
    (hit : iter R (2^bound) x = x)
    (qinj : ∀ s t, s < 2^k → t < 2^k → q s = q t → s = t)
    (project : ∀ s t, s < 2^k → proj (P s (iter R t x)) = q s)
    (edge : ∀ s t, s < 2^k →
      E (cs s) (P s (iter R t x)) (P (s+1) (iter R t x))) :
    ∃ l, Cycle E cs (2^(k+l)) (2^k) := by
  rcases exact_dyadic_return R x bound hit with ⟨l, hl, prim⟩
  exact ⟨l, liftDyadic E cs proj q P R x k l hk sym proper digon zero ret inj prefixInj
    hl prim qinj (fun s t hs _ => project s t hs) (fun s t hs _ => edge s t hs)⟩

#print axioms liftFromDyadicReturn
#print axioms dyadic_factor
#print axioms first_return_divides
#print axioms exact_dyadic_return

end DyadicLaps
