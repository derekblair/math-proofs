prelude
import Init.Omega
import Init.Data.Int.Pow
import Init.Data.Fin.Lemmas
import Init.RCases

namespace FiberDyadicLaps
universe u v w t
variable {V : Type u} {Q : Type v} {C : Type w} {F : Type t}

def iter (R : V → V) : Nat → V → V
  | 0, x => x
  | n+1, x => R (iter R n x)

theorem iter_add (R : V → V) (n m : Nat) (x : V) :
    iter R (n+m) x = iter R m (iter R n x) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg R ih

theorem iter_inj (R : V → V) (h : ∀ {x y}, R x = R y → x = y)
    (n : Nat) {x y : V} (he : iter R n x = iter R n y) : x = y := by
  induction n with
  | zero => exact he
  | succ n ih => exact ih (h he)

theorem period_injective (R : V → V) (x : V) (r : Nat)
    (inj : ∀ {x y}, R x = R y → x = y)
    (prim : ∀ t, 0 < t → t < r → iter R t x ≠ x)
    {i j : Nat} (hi : i < r) (hj : j < r)
    (eq : iter R i x = iter R j x) : i = j := by
  have aux : ∀ a b, a < b → b < r → iter R a x = iter R b x → False := by
    intro a b hab hbr he
    have hsum : b = (b-a)+a := by omega
    rw [hsum, iter_add] at he
    exact prim (b-a) (by omega) (by omega) (iter_inj R inj a he).symm
  by_cases h : i < j
  · exact False.elim (aux i j h hj eq)
  by_cases h' : j < i
  · exact False.elim (aux j i h' hi eq.symm)
  omega

/-- A labelled, actual indexed simple cycle. `next` includes the seam. -/
def Cycle (E : C → V → V → Prop) (cs : Nat → C) (n m : Nat) : Prop :=
  ∃ hn : 3 ≤ n, ∃ p : Fin n → V,
    (∀ i j, p i = p j → i = j) ∧
    ∀ i : Fin n, E (cs (i.val % m)) (p i)
      (p ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩)

theorem lift (E : C → V → V → Prop) (cs : Nat → C) (proj : V → Q)
    (q : Nat → Q) (emb : F → V) (P : Nat → F → V) (R : F → F) (x : F) (m r : Nat)
    (hm : 2 ≤ m) (hn : 3 ≤ m*r)
    (zero : ∀ y, P 0 y = emb y) (ret : ∀ y, P m y = emb (R y))
    (inj : ∀ {x y}, R x = R y → x = y)
    (prefixInj : ∀ s, s < m → ∀ {y z}, P s y = P s z → y = z)
    (closed : iter R r x = x)
    (prim : ∀ t, 0 < t → t < r → iter R t x ≠ x)
    (qinj : ∀ s t, s < m → t < m → q s = q t → s = t)
    (project : ∀ s t, s < m → t < r → proj (P s (iter R t x)) = q s)
    (edge : ∀ s t, s < m → t < r →
      E (cs s) (P s (iter R t x)) (P (s+1) (iter R t x))) :
    Cycle E cs (m*r) m := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < m*r := by omega
  let p : Fin (m*r) → V := fun i => P (i.val % m) (iter R (i.val / m) x)
  have lap : ∀ i : Fin (m*r), i.val/m < r := by
    intro i
    apply (Nat.div_lt_iff_lt_mul hm0).2
    simpa only [Nat.mul_comm] using i.isLt
  refine ⟨hn, p, ?_, ?_⟩
  · intro i j he
    have hi := Nat.mod_lt i.val hm0
    have hj := Nat.mod_lt j.val hm0
    have hs : i.val%m = j.val%m := qinj _ _ hi hj
      ((project _ _ hi (lap i)).symm.trans ((congrArg proj he).trans (project _ _ hj (lap j))))
    have ht : i.val/m = j.val/m := by
      apply period_injective R x r inj prim (lap i) (lap j)
      have hf : P (i.val % m) (iter R (i.val / m) x) =
          P (i.val % m) (iter R (j.val / m) x) := by
        change P (i.val % m) (iter R (i.val / m) x) =
          P (j.val % m) (iter R (j.val / m) x) at he
        simpa only [hs] using he
      exact prefixInj _ hi hf
    apply Fin.ext
    rw [← Nat.mod_add_div i.val m, ← Nat.mod_add_div j.val m, hs, ht]
  · intro i
    have hi := Nat.mod_lt i.val hm0
    have decomp := Nat.mod_add_div i.val m
    have divmod : ∀ t s, s < m → (m*t+s)%m = s ∧ (m*t+s)/m = t := by
      intro t s hs
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt hs, Nat.add_zero]
      exact ⟨rfl,rfl⟩
    have hstep := edge (i.val%m) (i.val/m) hi (lap i)
    change E (cs (i.val%m)) (P (i.val%m) (iter R (i.val/m) x))
      (P (((i.val+1)%(m*r))%m) (iter R (((i.val+1)%(m*r))/m) x))
    by_cases hslot : i.val%m+1 < m
    · have hz : i.val+1 = m*(i.val/m)+(i.val%m+1) := by omega
      have hlt : i.val+1 < m*r := by
        have hle : m*(i.val/m+1) ≤ m*r := Nat.mul_le_mul_left _ (by have := lap i; omega)
        rw [Nat.mul_succ] at hle
        omega
      rw [Nat.mod_eq_of_lt hlt, hz, (divmod _ _ hslot).1, (divmod _ _ hslot).2]
      exact hstep
    · have hs : i.val%m+1 = m := by omega
      have hz : i.val+1 = m*(i.val/m+1) := by rw [Nat.mul_succ]; omega
      rw [hs, ret] at hstep
      by_cases hlast : i.val/m+1 < r
      · have hlt : i.val+1 < m*r := by
          rw [hz]
          exact Nat.mul_lt_mul_of_pos_left hlast hm0
        have hd := divmod (i.val/m+1) 0 hm0
        rw [← Nat.add_zero (m*(i.val/m+1))] at hz
        rw [Nat.mod_eq_of_lt hlt, hz, hd.1, hd.2, zero, iter]
        exact hstep
      · have he : i.val/m+1 = r := by have := lap i; omega
        rw [hz, he, Nat.mod_self, Nat.zero_mod, Nat.zero_div, zero, iter]
        have hret : R (iter R (i.val/m) x) = x := by
          calc
            R (iter R (i.val/m) x) = iter R (i.val/m+1) x := rfl
            _ = iter R r x := congrArg (fun n => iter R n x) he
            _ = x := closed
        rw [hret] at hstep
        exact hstep

/-- The labelled digon cannot return after one lap in a proper marked graph. -/
theorem digon_not_fixed (E : C → V → V → Prop)
    (sym : ∀ c y z, E c y z → E c z y)
    (proper : ∀ c d y z, E c y z → E d y z → c = d)
    {c d : C} (hcd : c ≠ d) {x y z : V}
    (left : E c x y) (right : E d y z) : z ≠ x := by
  intro he
  subst z
  exact hcd (proper c d x y left (sym d y x right))

theorem liftDyadic (E : C → V → V → Prop) (cs : Nat → C) (proj : V → Q)
    (q : Nat → Q) (emb : F → V) (P : Nat → F → V) (R : F → F) (x : F) (k l : Nat)
    (hk : 0 < k)
    (sym : ∀ c y z, E c y z → E c z y)
    (proper : ∀ c d y z, E c y z → E d y z → c = d)
    (digon : k = 1 → cs 0 ≠ cs 1)
    (zero : ∀ y, P 0 y = emb y) (ret : ∀ y, P (2^k) y = emb (R y))
    (inj : ∀ {x y}, R x = R y → x = y)
    (prefixInj : ∀ s, s < 2^k → ∀ {y z}, P s y = P s z → y = z)
    (closed : iter R (2^l) x = x)
    (prim : ∀ t, 0 < t → t < 2^l → iter R t x ≠ x)
    (qinj : ∀ s t, s < 2^k → t < 2^k → q s = q t → s = t)
    (project : ∀ s t, s < 2^k → t < 2^l → proj (P s (iter R t x)) = q s)
    (edge : ∀ s t, s < 2^k → t < 2^l →
      E (cs s) (P s (iter R t x)) (P (s+1) (iter R t x))) :
    Cycle E cs (2^(k+l)) (2^k) := by
  have hr : 0 < 2^l := Nat.pow_pos (by decide)
  have hm : 2 ≤ 2^k := by
    cases k with
    | zero => omega
    | succ t =>
      rw [Nat.pow_succ]
      have hp : 0 < 2^t := Nat.pow_pos (by decide)
      omega
  have hkl : 2 ≤ k+l := by
    by_cases hh : 2 ≤ k+l
    · exact hh
    have hk1 : k = 1 := by omega
    have hl0 : l = 0 := by omega
    have hc : R x = x := by simpa [hl0, iter] using closed
    have e0 := edge 0 0 (by rw [hk1]; decide) hr
    have e1 := edge 1 0 (by rw [hk1]; decide) hr
    have e0' : E (cs 0) (emb x) (P 1 x) := by simpa only [iter, zero] using e0
    have e1' : E (cs 1) (P 1 x) (emb (R x)) := by
      simpa only [iter] using (show E (cs 1) (P 1 (iter R 0 x))
        (emb (R (iter R 0 x))) from by
          rw [← ret, hk1]
          exact e1)
    exact False.elim ((digon_not_fixed E sym proper (digon hk1) e0' e1') (congrArg emb hc))
  have hn : 3 ≤ 2^(k+l) := by
    have hs : k+l=(k+l-2)+2 := by omega
    rw [hs, Nat.pow_add]
    have hp : 0 < 2^(k+l-2) := Nat.pow_pos (by decide)
    change 3 ≤ 2^(k+l-2)*4
    omega
  rw [Nat.pow_add] at hn ⊢
  exact lift E cs proj q emb P R x _ _ hm hn zero ret inj prefixInj closed prim qinj project edge

#print axioms period_injective
#print axioms lift
#print axioms digon_not_fixed
#print axioms liftDyadic
end FiberDyadicLaps


