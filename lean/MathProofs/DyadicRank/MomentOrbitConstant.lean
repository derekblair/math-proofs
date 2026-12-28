import MathProofs.DyadicRank.MomentOrbitTransitive

/-! Equal profile entries within each role imply equality across
roles, because every row sums to the same signed total. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Finset Sieve Sieve.Pinned
variable {n p M : ℕ} {N : Input n} {w : Rows n p}

def EqualSites (N : Input n) (w : Rows n p) : Prop :=
  ∀ j x y, Pinned.entry N w j x = Pinned.entry N w j y

theorem transitive_sites (h : ∀ x y, ∃ e : Equiv.Perm (Fin n), Preserves N w e ∧ e x = y) :
    EqualSites N w := by
  intro j x y
  obtain ⟨e,he,rfl⟩ := h x y
  exact he.entry_eq j x

theorem cycle_sites {e : Equiv.Perm (Fin n)} (he : Preserves N w e) (hc : OneCycle e) :
    EqualSites N w := by
  intro j x y
  obtain ⟨k,rfl⟩ := hc x y
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (he.entry_eq j _)

theorem equal_entries (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (ht : EqualSites N w)
    (i j : Role p) (x y : Fin n) : Pinned.entry N w i x = Pinned.entry N w j y := by
  have ha (s : Role p) (a : Fin n) : Pinned.total N w = (n : ℤ) * Pinned.entry N w s a := by
    calc
      _ = ∑ u : Fin n, Pinned.entry N w s u := (sum_entry o N hn w hm hw s).symm
      _ = ∑ _u : Fin n, Pinned.entry N w s a := sum_congr rfl fun u _ => ht s u a
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (n : ℤ) ≠ 0 := by have := x.isLt; omega
  exact mul_left_cancel₀ h ((ha i x).symm.trans (ha j y))

end DyadicRank.Cache.Slots.Deferred.Direct
