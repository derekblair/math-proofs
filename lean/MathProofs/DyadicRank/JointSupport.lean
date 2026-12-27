import MathProofs.DyadicRank.JointProfiles

/-! Scan input magnitudes once. An empty support needs no host or
CRT work. The comparison with repeated solves reserves one extra
branch for the empty-set test. Enumeration and packing are separate. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve Finset
open Sieve.Pinned (Rows Role)
variable {n p r M : ℕ}

def probeBill (α M : ℕ) (w : Rows n p) :=
  (∑ j : Coordinate n p, (transfer α (Nat.clog 2 (M+1)+1) +
    (probeWeight M (w j.1 j.2)).2 + 1)) + 1

def probeLimit (n p α M : ℕ) :=
  let l := Nat.clog 2 (M+1)
  (2+p)*n*(transfer α (l+1)+l+1) + 1

theorem probeBill_eq (α : ℕ) {w : Rows n p} (hw : ∀ j, small M (w j)) :
    probeBill α M w = probeLimit n p α M := by
  have he (j : Coordinate n p) := probeWeight_eq (hw j.1 j.2)
  simp only [probeBill,probeLimit,he,sum_const,card_univ,Nat.nsmul_eq_mul,Coordinate,
    Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]

def jointProfile (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (old : BankWord n M p) : (Coordinate n p → ℤ) × ℕ :=
  let live := activePins M w
  let probes := probeBill α M w
  if live.card = 0 then (fun _ => 0,probes)
  else
    let y := runPins σ A α o N hr hp M w live old
    (restorePins live y.1,probes+y.2)

theorem emptyProfile (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (hw : ∀ j, small M (w j))
    (hz : supportSize w = 0) (old : BankWord n M p) :
    jointProfile σ A α o N hr hp M w old = (fun _ => 0,probeLimit n p α M) := by
  simp only [jointProfile,activePins_card hw,hz,ite_eq_left (rfl : (0 : ℕ) = 0),probeBill_eq α hw]

theorem jointBudget_live (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p c s : ℕ) (hs : s ≠ 0) :
    jointBudget σ A α o N r M p c s + (s-1)*sharedFee σ A α o N r M p ≤
      s*shiftBudget σ A α o N r M p c := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  exact jointBudget_le σ A α o N r M p c j

set_option maxHeartbeats 1000000 in
theorem jointProfile_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : BankWord n M p) :
    let y := jointProfile σ A α o N hr hp M w old
    let s := supportSize w
    y.1 = (fun j => Pinned.entry N w j.1 j.2) ∧
      y.2 + (s-1)*sharedFee σ A α o N r M p ≤
        probeLimit n p α M + s*rowLimit σ A α o N r M p := by
  by_cases hs : supportSize w = 0
  · have hempty := Finset.card_eq_zero.mp ((activePins_card hw).trans hs)
    simp only [emptyProfile σ A α o N hr hp M w hw hs old,hs,Nat.zero_sub,
      Nat.zero_mul,Nat.add_zero]
    refine ⟨?_,le_rfl⟩
    funext j
    have hz : w j.1 j.2 = 0 := by
      by_contra h
      have hmem := (activePins_iff hw j).mpr h
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    exact (Pinned.entry_zero N w j.1 j.2 hz).symm
  · obtain ⟨he,hc⟩ := runPins_spec σ A α o N hr hp hn M w hm hw (activePins M w) old
    rw [activePins_card hw] at hc
    have ht := jointBudget_live σ A α o N r M p
      (MomentGrid.injectBound n (depth o) (WordSieve.bits n M p) M α r p) (supportSize w) hs
    simp only [jointProfile,activePins_card hw,ite_eq_right hs,probeBill_eq α hw,he]
    refine ⟨restorePins_eq N w hw,?_⟩
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left ((Nat.add_le_add_right hc _).trans ht) _

theorem jointProfile_sum (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : BankWord n M p) (s : Role p) :
    ∑ a, (jointProfile σ A α o N hr hp M w old).1 (s,a) = Pinned.total N w := by
  rw [(jointProfile_spec σ A α o N hr hp hn M w hm hw old).1]
  exact Pinned.sum_entry o N hn w hm hw s

end DyadicRank.Cache.Slots.Deferred.Direct
