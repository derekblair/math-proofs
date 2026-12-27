import MathProofs.DyadicRank.WalkSweep
import MathProofs.DyadicRank.ProgramRecovery

/-! Discover once, materialize one forest, measure once and reuse it
for all primes. The extra logical tree traffic counts a write, a survey
read and one emission read per prime at every node and list cell. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
variable {n p : ℕ}

def treePasses (n M p : ℕ) := 2 + Radix.requests (WordSieve.bound n M p)

def walkProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  let u := Discovery.discover N p
  let fs := Discovery.trees p u.1
  let t := Discovery.allocate b fs
  let y := recoverFeed σ M (sweepFeed b M (Discovery.sweep b fs) w) t.1 old
  (y.1,u.2 + treePasses n M p * Discovery.treeSpace fs + (t.2+y.2))

def walkLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  Discovery.limit N p + treePasses n M p * (steps N p + (eligible N p).card) +
    programLimit σ N M p

set_option maxHeartbeats 800000 in
theorem walkProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := walkProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ walkLimit σ N M p := by
  let b := primeWidth (WordSieve.bound n M p)
  let fs := Discovery.trees p (Discovery.discover N p).1
  have h := Discovery.discover_spec N p
  obtain ⟨ht,hc⟩ := h.allocate_spec b
  obtain ⟨hy,hf⟩ := recoverFeed_spec σ o N hn M w hm hw old
    (ok := fun r : PairStore n p b => r.size = programDepth N p)
    (u := (Discovery.allocate b fs).1) ht (fun q hq => h.feed w hw q hq)
  exact ⟨hy,Nat.add_le_add (Nat.add_le_add (Discovery.discover_le N p)
    (Nat.mul_le_mul_left (treePasses n M p) h.space)) (Nat.add_le_add hc.le hf)⟩

theorem walkProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (walkProfile σ N M w old).1 (s,a) = total N w := by
  rw [(walkProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

private theorem feed_common_le (σ : PrimeTable.Screening) (n M p C : ℕ) {H G : ℕ}
    (h : H ≤ G) : feedLimit σ n M p H C ≤ feedLimit σ n M p G C := by
  dsimp only [feedLimit,Radix.Joint.limit]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _) _) _

/-- The positive-arity schedule can be bounded without knowing which
pairs survive or the size of any of the resulting expressions. -/
def programBudget (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  let a := regWidth n p
  let L := stackWidth n p
  let r := 2*walks N*coefficient p
  let setup := r*setupRate b a L + L + 2
  let common := initFee n p b + (b+2+(r*Tape.Ram.deliveredRate b a L+1))
  setup + feedLimit σ n M p common (segmentPoint n p b M)

theorem programLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    programLimit σ N M p ≤ programBudget σ N M p := by
  let b := primeWidth (WordSieve.bound n M p)
  have hf := Nat.add_le_add_left (Nat.add_le_add_left (programBody_degree b N hp) (b+2))
    (initFee n p b)
  exact Nat.add_le_add (setupFee_degree b N hp) (feed_common_le σ n M p (segmentPoint n p b M) hf)

def walkBudget (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  Discovery.limit N p + treePasses n M p*(2*walks N*coefficient p) + programBudget σ N M p

theorem walkLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    walkLimit σ N M p ≤ walkBudget σ N M p :=
  Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left (treePasses n M p) (steps_degree N hp)) _)
    (programLimit_degree σ N M hp)

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeWalks (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (walkProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeWalks_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeWalks σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 ≤ walkLimit σ N M p + sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw (walkProfile σ N M w old) 0 _
    (walkProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
