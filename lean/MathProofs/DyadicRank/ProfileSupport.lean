import MathProofs.DyadicRank.ShiftProfiles

/-! Read one signed input before deciding whether a pin needs a
solve. The support is used to state the bound only. No list of
nonzero coordinates has to be supplied. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve Finset
open Sieve.Pinned (Rows Role pin)
variable {n p r M : ℕ}

def probeWeight (M : ℕ) (x : ℤ) :=
  let l := Nat.clog 2 (M+1)
  Radix.PrimeTape.Shift.sense l (narrow l x.natAbs)

theorem probeWeight_eq {x : ℤ} (hx : |x| ≤ (M : ℤ)) :
    probeWeight M x = (decide (x ≠ 0),Nat.clog 2 (M+1)) := by
  let l := Nat.clog 2 (M+1)
  rw [Int.abs_eq_natAbs] at hx
  have hb : x.natAbs < 2^l :=
    (Nat.lt_succ_of_le (Int.ofNat_le.mp hx)).trans_le (Nat.le_pow_clog (by decide : 1 < 2) (M+1))
  have hl : (Radix.PrimeTape.Shift.lowCell l (narrow l x.natAbs)).val = x.natAbs := by
    rw [Radix.PrimeTape.Shift.lowCell,narrow_ok l _ hb,narrow_ok l _ hb]
  change Radix.PrimeTape.Shift.sense l (narrow l x.natAbs) = _
  rw [Radix.PrimeTape.Shift.sense_spec,hl]
  exact Prod.ext (decide_eq_decide.mpr Int.natAbs_pos) rfl

def supportedAt (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (s : Role p) (a : Fin n) (old : BankWord n M p) :=
  if (probeWeight M (w s a)).1 then profileAt σ A α o N hr hp M w s a old else 0

theorem supportedAt_eq (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (s : Role p) (a : Fin n) (old : BankWord n M p) :
    supportedAt σ A α o N hr hp M w s a old = Pinned.entry N w s a := by
  simp only [supportedAt,probeWeight_eq (hw s a),decide_eq_true_eq,
    profileAt_eq σ A α o N hr hp hn M w hm hw]
  by_cases hz : w s a = 0
  · simp [hz,Pinned.entry_zero N w s a hz]
  · exact ite_eq_left hz

def supportSize (w : Rows n p) :=
  (univ.filter (fun j : Role p × Fin n => w j.1 j.2 ≠ 0)).card

def supportCharge (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M : ℕ) (w : Rows n p) :=
  ∑ j : Role p × Fin n,
    let z := probeWeight M (w j.1 j.2)
    transfer α (Nat.clog 2 (M+1)+1) + z.2 + 1 +
      if z.1 then shiftCharge σ A α o N M p (rowQuery o M α (pin w j.1 j.2)) else 0

theorem supportCharge_le (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) :
    let l := Nat.clog 2 (M+1)
    supportCharge σ A α o N M w ≤
      (2+p)*n*(transfer α (l+1)+l+1) + supportSize w * rowLimit σ A α o N r M p := by
  intro l
  have he (j : Role p × Fin n) := probeWeight_eq (hw j.1 j.2)
  simp only [supportCharge,he,decide_eq_true_eq]
  rw [sum_add_distrib]
  refine Nat.add_le_add ?_ ?_
  · apply le_of_eq
    simp only [sum_const,card_univ,Nat.nsmul_eq_mul,Role,Fintype.card_prod,
      Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,l]
  · rw [← sum_filter]
    let live := univ.filter (fun j : Role p × Fin n => w j.1 j.2 ≠ 0)
    calc
      _ ≤ ∑ _j ∈ live, rowLimit σ A α o N r M p :=
        sum_le_sum fun j _ =>
          (rowQuery_spec σ A α o N hr hp hn M _ hm (Pinned.small_pin hw j.1 j.2)).2
      _ = _ := by simp only [sum_const,Nat.nsmul_eq_mul,live,supportSize]

end DyadicRank.Cache.Slots.Deferred.Direct
