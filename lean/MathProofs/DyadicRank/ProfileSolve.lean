import MathProofs.DyadicRank.ProfileKeys

/-! Charge the guarded query plan and use one joint run on its
selected pins. The probe flags, pivot positions and row comparison
table are shared. Their placement and lookup are separate costs. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve Finset
open Sieve.Pinned (Rows Role)
variable {n p r M : ℕ}

def compactSize (M : ℕ) (w : Rows n p) :=
  if (profileGuard M w).1 then (profileKeys M w).card else 0

theorem compactSize_le {w : Rows n p} (hw : ∀ j, small M (w j)) :
    compactSize M w ≤ supportSize w := by
  unfold compactSize
  split
  · exact (card_le_card (keys_subset hw)).trans_eq (activePins_card hw)
  · exact Nat.zero_le _

def frontLimit (α M : ℕ) (w : Rows n p) :=
  let g := probeLimit n p α M + guardFee n p
  if (profileGuard M w).1 then g + testLimit n p M + keyFee n p else g

def compactProfile (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (old : BankWord n M p) : (Coordinate n p → ℤ) × ℕ :=
  let g := profileGuard M w
  let base := probeBill α M w + g.2
  if g.1 then
    let y := runPins σ A α o N hr hp M w (profileKeys M w) old
    (expandKeys M w y.1,base + testColumns M w + (keyPass M w).2 + y.2)
  else (fun _ => 0,base)

theorem compact_reject (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (hw : ∀ j, small M (w j)) (old : BankWord n M p)
    (hg : (profileGuard M w).1 ≠ true) :
    compactProfile σ A α o N hr hp M w old =
      (fun _ => 0,probeLimit n p α M + guardFee n p) := by
  simp only [compactProfile,ite_eq_right hg,probeBill_eq α hw,profileGuard_fee]

set_option maxHeartbeats 1000000 in
theorem compactProfile_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n))
    (N : Input n) (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (old : BankWord n M p) :
    let y := compactProfile σ A α o N hr hp M w old
    let s := compactSize M w
    y.1 = (fun j => Pinned.entry N w j.1 j.2) ∧
      y.2 + (s-1)*sharedFee σ A α o N r M p ≤
        frontLimit α M w + s*rowLimit σ A α o N r M p := by
  by_cases hg : (profileGuard M w).1 = true
  · obtain ⟨he,hc⟩ := runPins_spec σ A α o N hr hp hn M w hm hw (profileKeys M w) old
    have ht := jointBudget_live σ A α o N r M p
      (MomentGrid.injectBound n (depth o) (WordSieve.bits n M p) M α r p)
      (profileKeys M w).card (keys_positive hw hg).ne'
    simp only [compactProfile,compactSize,frontLimit,ite_eq_left hg,probeBill_eq α hw,
      profileGuard_fee,(keyPass_spec M w).2.2,he]
    refine ⟨expandKeys_eq N hw hg,?_⟩
    rw [Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (testColumns_le hw) _) _)
      ((Nat.add_le_add_right hc _).trans ht)
  · simp only [compact_reject σ A α o N hr hp M w hw old hg,compactSize,frontLimit,
      ite_eq_right hg,Nat.zero_sub,Nat.zero_mul,Nat.add_zero]
    exact ⟨funext (fun j => (guard_zero N hw hg j).symm),le_rfl⟩

theorem compactProfile_sum (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n))
    (N : Input n) (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (old : BankWord n M p) (j : Role p) :
    ∑ a, (compactProfile σ A α o N hr hp M w old).1 (j,a) = Pinned.total N w := by
  rw [(compactProfile_spec σ A α o N hr hp hn M w hm hw old).1]
  exact Pinned.sum_entry o N hn w hm hw j

end DyadicRank.Cache.Slots.Deferred.Direct
