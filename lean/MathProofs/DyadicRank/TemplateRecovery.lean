import MathProofs.DyadicRank.TemplateSurvey
import MathProofs.DyadicRank.TemplateSweep
import MathProofs.DyadicRank.TemplatePorts
import MathProofs.DyadicRank.WalkRecovery

/-! Discover and reverse the jobs once. The survey and all prime
passes reuse those jobs and the same arity-only program. The price
adds logical template writes, job reversal and streamed reads
including the cursor charge for each pass through an image array. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Template
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

def templatePasses (n M p : ℕ) := 1 + Radix.requests (WordSieve.bound n M p)

def templateProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  let code := program p
  let u := Discovery.discover N p
  let js := u.1.map turn
  let t := provisionJobs b code js
  let y := recoverFeed σ M (sweepFeed b M (sweepJobs b code js) w) t.1 old
  let extra := records code + 2*jobSpace js + templatePasses n M p * passFee code js
  (y.1,u.2 + extra + (t.2+y.2))

def templateLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  let extra := records (program p) + 2*Discovery.payloadSize N p +
    templatePasses n M p * ((eligible N p).card + 2*steps N p +
      steps N p * readRate (cursorWidth n))
  Discovery.limit N p + extra + programLimit σ N M p

set_option maxHeartbeats 800000 in
theorem templateProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := templateProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ templateLimit σ N M p := by
  let b := primeWidth (WordSieve.bound n M p)
  let js := (Discovery.discover N p).1.map turn
  have h := Discovery.discover_spec N p
  obtain ⟨ht,hc⟩ := provisionJobs_spec h b
  obtain ⟨hy,hf⟩ := recoverFeed_spec σ o N hn M w hm hw old
    (ok := fun r : PairStore n p b => r.size = programDepth N p)
    (u := (provisionJobs b (program p) js).1) ht (fun q hq => feed_good h w hw q hq)
  have ha := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h.space_eq.le)
    (records (program p))) (Nat.mul_le_mul_left (templatePasses n M p) h.passFee_le)
  exact ⟨hy,Nat.add_le_add (Nat.add_le_add (Discovery.discover_le N p) ha)
    (Nat.add_le_add hc.le hf)⟩

theorem templateProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (templateProfile σ N M w old).1 (s,a) = total N w := by
  rw [(templateProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

def templateBudget (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  let r := 2*walks N*coefficient p
  let extra := 3*coefficient p + 2*(2*walks N) +
    templatePasses n M p * (2*r + r*readRate (cursorWidth n))
  Discovery.limit N p + extra + programBudget σ N M p

theorem templateLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    templateLimit σ N M p ≤ templateBudget σ N M p := by
  have hr : records (program p) ≤ 3*coefficient p :=
    (Nat.le_add_right _ 2).trans (records_le p)
  have hv : Discovery.payloadSize N p ≤ 2*walks N := by
    rw [Discovery.payloadSize,ite_eq_right hp.ne']
    exact volume_degree N hp
  have hs : (eligible N p).card + 2*steps N p ≤ 2*(2*walks N*coefficient p) := by
    have h := steps_degree N hp
    omega
  have hr' : steps N p ≤ 2*walks N*coefficient p :=
    (Nat.le_add_right _ _).trans (steps_degree N hp)
  have hu := Nat.add_le_add hs (Nat.mul_le_mul_right (readRate (cursorWidth n)) hr')
  have ha := Nat.add_le_add (Nat.add_le_add hr (Nat.mul_le_mul_left 2 hv))
    (Nat.mul_le_mul_left (templatePasses n M p) hu)
  exact Nat.add_le_add (Nat.add_le_add_left ha _) (programLimit_degree σ N M hp)

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeTemplate (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (templateProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeTemplate_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeTemplate σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 ≤ templateLimit σ N M p + sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw (templateProfile σ N M w old) 0 _
    (templateProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
