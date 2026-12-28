import MathProofs.DyadicRank.MomentPackedSelect

/-! Pay for the label survey and the remaining logical tests.
Replace the old component setup and snapshot passes by the array
schedule. The solver gets the very tape that returned the last bid. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open MomentDensity (request boundary budget units span_le)
open MomentDuo (Spec)
open MomentTrial (base survey)
open MomentWire (Cells answerBits probe probe_eq)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ}

def rest (N : Input n) (M p : ℕ) :=
  let h := bits n
  survey N M p + base N*((h+1)*(MomentPeel.visits h p+4*MomentTicket.width h+MomentDensity.linkRate h))

theorem rest_le (N : Input n) (M p : ℕ) : rest N M p ≤ MomentDensity.setup N M p := by
  unfold MomentDensity.setup MomentDensity.checks rest
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _))) _

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    MomentChoice.Reply n M p :=
  let a := probe (answerBits n M p) s
  if a.1 then
    let b := select o N M w s
    let y := MomentPeel.route o N M w b.1.1 b.2.1
    (y.1,a.2+rest N M p+b.2.2+y.2)
  else (none,a.2)

theorem short (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (h : s.length < answerBits n M p) :
    run o N M w s = (none,3*s.length+1) := by
  obtain ⟨ht,hc⟩ := probe_eq (answerBits n M p) s
  simp only [run,ht,decide_eq_true_eq,ite_eq_right (not_le.mpr h),hc,min_eq_right h.le]

set_option maxHeartbeats 1500000 in
theorem exact_run (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (s : Cells) :
    Spec N M w s (request o N M w) (boundary o N M w)
      (MomentDensity.fixed N M p+fee N p+budget o N M w) (run o N M w s) := by
  have hpos : 0 < p := by omega
  by_cases h : answerBits n M p ≤ s.length
  · obtain ⟨he,hk,hv⟩ := select_spec o N hn w hm hw hp s h
    obtain ⟨ha,hb,hc⟩ := MomentDensity.route_spec o N hn M w hm hw hpos (select o N M w s).2.1
    obtain ⟨ht,hd⟩ := probe_eq (answerBits n M p) s
    simp only [run,ht,decide_eq_true h,ite_eq_left rfl,hd,min_eq_left h,he]
    refine ⟨ha.trans (by rw [hk.size]),fun hr => MomentRediscover.carry hk le_rfl
      (hb (hr.trans_eq hk.size.symm)),?_⟩
    rw [Nat.add_assoc _ (MomentPeel.route _ _ _ _ _ _).2]
    refine Nat.add_le_add ?_ hc
    have hs := rest_le N M p
    have hl := bill_le N M p
    unfold MomentDensity.fixed
    omega
  · have hf : ¬ request o N M w ≤ s.length :=
      fun he => h ((le_max_right _ _).trans ((span_le o N M w).trans he))
    have hc : request o N M w ≤ budget o N M w :=
      (Nat.le_add_left _ _).trans (MomentDensity.route_spec o N hn M w hm hw hpos s).2.2
    rw [short o N M w s (lt_of_not_ge h)]
    exact ⟨iff_of_false (fun g => g rfl) hf,fun hr => (hf hr).elim,
      Nat.add_le_add (by unfold MomentDensity.fixed; omega) hc⟩

def rate (h u p : ℕ) :=
  MomentDensity.firstRate h u p + extra h p + (MomentFive.jointRate h u p + MomentDuo.mergeRate h u p)

def Priced (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) (z : ℕ) :=
  Spec N M w s (request o N M w) (boundary o N M w)
    (z*rate (bits n) (bits M) p) (run o N M w s)

theorem priced {o : Order (Fin n)} {N : Input n} {w : Rows n p}
    (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (hz : units o N M w ≤ z) (s : Cells) : Priced o N M w s z := by
  obtain ⟨ha,hb,hc⟩ := exact_run o N hn M w hm hw hp s
  have h : base N ≤ z := (Nat.le_add_right _ _).trans hz
  refine ⟨ha,hb,hc.trans ?_⟩
  rw [rate,Nat.mul_add z,Nat.mul_add z,Nat.mul_add z (MomentFive.jointRate _ _ _)]
  exact Nat.add_le_add (Nat.add_le_add
    ((MomentDensity.fixed_le N M p).trans (Nat.mul_le_mul_right _ h))
    ((fee_le N p).trans (Nat.mul_le_mul_right _ h)))
    (Nat.add_le_add (Nat.mul_le_mul_right _ hz) (MomentDuo.price_le M p ((Nat.le_add_right _ _).trans h)))

theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (s : Cells) :
    Priced o N M w s (units o N M w) :=
  priced hn hm hw hp le_rfl s

end DyadicRank.MomentPacked
