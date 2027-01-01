import MathProofs.DyadicRank.PackedBounds
import MathProofs.DyadicRank.WalkRecovery

/-! One discovery and packing pass for the whole signed solve.
The prime loop keeps only the table and the fixed template as
instruction sources. The initial frame capacity can be zero. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Template (program records)
open Discovery.Packed
variable {n p : ℕ}

/-- Once the reader and frame capacity are supplied, recovery is
independent of the allocated sizes of the two packed arrays. -/
def runSized (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (code : List (Discovery.Template.Block p))
    (run : PairSweep n p (primeWidth (WordSieve.bound n M p)))
    (peak : Arena.Word (stackWidth n p)) (fee cost : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  let r := Tape.Ram.newStore (PairFile n p) b peak
  let y := recoverFeed σ M (sweepFeed b M run w) r.1 old
  (y.1,cost+records code+(fee+r.2)+y.2)

/-- Everything after discovery depends only on the completed builder.
The two sources can supply different one-time charges. -/
def runTable (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (code : List (Discovery.Template.Block p))
    (z : Builder n (stackWidth n p)) (cost : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  runSized σ M w old code (pass b code z.table) z.peak z.fee cost

def packedProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let code := program p
  let u := Discovery.discover N p
  runTable σ M w old code (packJobs code u.1) u.2

def tableLimit (σ : PrimeTable.Screening) (N : Input n) (M p cost : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  cost + records (program p) +
    stockCost n p b (eligible N p).card (imageCount N p) (programDepth N p) +
    feedLimit σ n M p (initFee n p b + runCost b N p) (segmentPoint n p b M)

def packedLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  tableLimit σ N M p (Discovery.limit N p)

/- Any ordered covering table works. A change to the packing charge is
accounted for once, independently of the number of requested primes. -/
set_option maxHeartbeats 800000 in
theorem runTable_from (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    {js : List (Discovery.Job n)} (h : Discovery.Covers N p js)
    (z : Builder n (stackWidth n p)) (ha : Holds z.table js) (hp : z.peak.val = programDepth N p)
    {saving cost bound : ℕ}
    (hc : z.fee + saving = packCost n (stackWidth n p) (eligible N p).card (imageCount N p))
    (hcst : cost ≤ bound) :
    let y := runTable σ M w old (program p) z cost
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 + saving ≤ tableLimit σ N M p bound := by
  let b := primeWidth (WordSieve.bound n M p)
  let r := provisionTable p b z
  obtain ⟨hs,hr⟩ := Tape.Ram.newStore_spec (PairFile n p) b z.peak
  rw [hp,addrBits_eq] at hr
  have ht : r.fee + saving =
      stockCost n p b (eligible N p).card (imageCount N p) (programDepth N p) := by
    change z.fee + (Tape.Ram.newStore (PairFile n p) b z.peak).2 + saving = _
    unfold stockCost initialCost
    rw [Nat.add_right_comm,hc,hr]
  obtain ⟨hy,hf⟩ := recoverFeed_spec σ o N hn M w hm hw old
    (ok := fun m : PairStore n p b => m.size = programDepth N p) (u := r.mem) (hs.trans hp)
    (fun q hq => pass_good h ha w hw q hq)
  refine ⟨hy,?_⟩
  dsimp only [runTable,runSized]
  rw [Nat.add_right_comm _ _ saving,Nat.add_assoc _ _ saving]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    hcst (records (program p))) ht.le) hf

set_option maxHeartbeats 800000 in
theorem runTable_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    ∀ {cost bound : ℕ}, cost ≤ bound →
    let y := runTable σ M w old (program p) (packJobs (program p) (Discovery.discover N p).1) cost
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ tableLimit σ N M p bound := by
  intro cost bound hcst
  have h := Discovery.discover_spec N p
  obtain ⟨ha,_,_,hp,hc⟩ := packJobs_spec h
  exact runTable_from σ o N hn M w hm hw old h (packJobs (program p) (Discovery.discover N p).1)
    ha hp (saving := 0) hc hcst

theorem packedProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := packedProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ packedLimit σ N M p :=
  runTable_spec σ o N hn M w hm hw old (Discovery.discover_le N p)

theorem packedProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (packedProfile σ N M w old).1 (s,a) = total N w := by
  rw [(packedProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

def tableBudget (σ : PrimeTable.Screening) (N : Input n) (M p cost : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  let u := walks N
  let e := u / p
  cost + records (program p) +
    stockCost n p b e u (depthAt n (program p) e u) +
    feedLimit σ n M p (initFee n p b + runAt n p b e u) (segmentPoint n p b M)

theorem tableLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M cost : ℕ) (hp : 0 < p) :
    tableLimit σ N M p cost ≤ tableBudget σ N M p cost := by
  let b := primeWidth (WordSieve.bound n M p)
  obtain ⟨he,hu⟩ := counts_degree N hp
  have hd : programDepth N p ≤ depthAt n (program p) (walks N / p) (walks N) := by
    refine (depthAt_le N p).trans ?_
    exact min_le_min le_rfl (Nat.add_le_add (lengthAt_mono (program p) he hu) he)
  have hr := runAt_mono n p b he hu
  rw [runAt_eq] at hr
  have hf := feed_common_le σ n M p (segmentPoint n p b M)
    (Nat.add_le_add_left hr (initFee n p b))
  exact Nat.add_le_add (Nat.add_le_add_left (stockCost_mono n p b he hu hd) _) hf

def packedBudget (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  tableBudget σ N M p (Discovery.limit N p)

theorem packedLimit_degree (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (hp : 0 < p) :
    packedLimit σ N M p ≤ packedBudget σ N M p :=
  tableLimit_degree σ N M (Discovery.limit N p) hp

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writePacked (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (packedProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writePacked_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writePacked σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 ≤ packedLimit σ N M p + sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw (packedProfile σ N M w old) 0 _
    (packedProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
