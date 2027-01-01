import MathProofs.DyadicRank.GrowthCopy

/-! Exact accounting for capacities 0, 1, 3, 7, ... . The old and
new blocks coexist during relocation. Retire the old block before
the next append. None of the four statistics controls execution. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Arena (Word narrow narrow_ok)
variable {D c d : ℕ}

structure Meter where
  requests : ℕ
  copies : ℕ
  fills : ℕ
  peak : ℕ

def record (a : Meter) (old new moved : ℕ) : Meter :=
  ⟨a.requests+1,moved,a.fills+new,max a.peak (old+new)⟩

structure Exact (a : Meter) (c : ℕ) : Prop where
  power : c+1 = 2^a.requests
  moved : a.copies+a.requests = c
  initialized : a.fills+a.requests = 2*c
  overlap : a.peak = c+c/2

variable {a : Meter}

theorem exact_zero : Exact ⟨0,0,0,0⟩ 0 := ⟨rfl,rfl,rfl,rfl⟩

theorem Exact.next (h : Exact a c) :
    Exact (record a c (c+c+1) (a.copies+c)) (c+c+1) := by
  obtain ⟨hp,hm,hf,hk⟩ := h
  constructor
  · change c+c+1+1 = 2^(a.requests+1)
    rw [pow_succ,← hp]
    omega
  · change a.copies+c+(a.requests+1) = c+c+1
    omega
  · change a.fills+(c+c+1)+(a.requests+1) = 2*(c+c+1)
    omega
  · change max a.peak (c+(c+c+1)) = _
    rw [max_eq_right (show a.peak ≤ c+(c+c+1) by omega)]
    omega

theorem Exact.requests (h : Exact a c) (hl : d ≤ c) (hu : c ≤ 2*d) :
    a.requests = Nat.clog 2 (d+1) := by
  apply le_antisymm
  · by_contra! he
    have hp : 2^(Nat.clog 2 (d+1)+1) ≤ 2^a.requests :=
      Nat.pow_le_pow_right (by decide) he
    rw [pow_succ,← h.power] at hp
    have := Nat.le_pow_clog (by decide : 1 < 2) (d+1)
    omega
  · exact Nat.clog_le_of_le_pow ((Nat.succ_le_succ hl).trans_eq h.power)

/-- A full block may grow at the original address width. The
hypothesis concerns the next live length, not the new capacity. -/
def enlarge (c : Word D) := narrow D (Bits.adc D c.val c.val 1).1

theorem enlarge_spec (v : Word D) (h : Exact a v.val) (hi : v.val+1 < 2^D) :
    (enlarge v).val = v.val+v.val+1 := by
  have hl : a.requests < D := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [h.power] at hi
    omega
  have hp : 2^(a.requests+1) ≤ 2^D := Nat.pow_le_pow_right (by decide) hl
  rw [pow_succ,← h.power] at hp
  rw [enlarge,Bits.adc_spec D _ _ 1 v.isLt v.isLt (by decide)]
  exact narrow_ok _ _ (by omega)

end DyadicRank.Sieve.Pinned.Discovery.Growth
