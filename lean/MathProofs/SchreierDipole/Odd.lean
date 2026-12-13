import MathProofs.SchreierDipole.Projection
import Mathlib.GroupTheory.PGroup

/-! The 2-primary part of the derived group can be removed in one step.
Normality is in the original group, not just in its derived group. -/
namespace SchreierDipole

variable (G : Type*) [Group G] [IsMulCommutative (commutator G)]
open scoped IsMulCommutative

def primary : Subgroup G where
  carrier := {a | a ∈ commutator G ∧ ∃ n : ℕ, a ^ (2^n : ℕ) = 1}
  one_mem' := ⟨Subgroup.one_mem _, 0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha, i, hi⟩ ⟨hb, j, hj⟩
    have comm : Commute a b := congrArg Subtype.val
      (mul_comm (⟨a,ha⟩ : commutator G) ⟨b,hb⟩)
    refine ⟨(commutator G).mul_mem ha hb, i+j, ?_⟩
    rw [comm.mul_pow, pow_add, pow_mul, hi, Nat.mul_comm (2^i) (2^j), pow_mul, hj,
      one_pow, one_pow, one_mul]
  inv_mem' := by
    rintro a ⟨ha, n, hn⟩
    exact ⟨(commutator G).inv_mem ha, n, by rw [inv_pow, hn, inv_one]⟩

instance primary_normal : (primary G).Normal where
  conj_mem := by
    rintro a ⟨ha, n, hn⟩ b
    refine ⟨(inferInstance : (commutator G).Normal).conj_mem _ ha b, n, ?_⟩
    rw [conj_pow, hn, mul_one, mul_inv_cancel]

theorem primary_two : IsPGroup 2 (primary G) := by
  rintro ⟨a,ha,n,hn⟩
  exact ⟨n, Subtype.ext (by simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hn)⟩

theorem derived_odd [Finite G] : ¬2 ∣ Nat.card (commutator (G ⧸ primary G)) := by
  intro he
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 he
  have hs := pow_orderOf_eq_one a
  rw [ha] at hs
  have h := (le_of_eq (map_commutator_of_surjective
    (QuotientGroup.mk'_surjective (primary G))).symm) a.property
  obtain ⟨b, hb, eq⟩ := h
  have hsq : b^2 ∈ primary G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (primary G) (b^2) = _
    rw [map_pow, eq, ← Subgroup.coe_pow, hs, Subgroup.coe_one]
  obtain ⟨_, n, hn⟩ := hsq
  have hb' : b ∈ primary G := ⟨hb, n + 1, by rw [pow_succ', pow_mul, hn]⟩
  have e : a = 1 := Subtype.ext (eq.symm.trans ((QuotientGroup.eq_one_iff b).mpr hb'))
  rw [e, orderOf_one] at ha
  contradiction

end SchreierDipole
