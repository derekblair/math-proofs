import MathProofs.DyadicRank.ProgramLayout
import MathProofs.DyadicRank.PairOutput

/-! One size pass and one array initialization for the whole signed
answer. The recursive prime loop retains the measured size invariant. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Tape.Ram
variable {n p : ℕ}

def setupRate (b a L : ℕ) := L + (2*(L+1)+1) + initRate b a L

theorem setupFee_le (b : ℕ) (N : Fin n → List (Fin n)) (p w : ℕ)
    (hw : steps N p + (eligible N p).card ≤ w) :
    let L := stackWidth n p
    setupFee b N p ≤ w * setupRate b (regWidth n p) L + L + 2 := by
  let L := stackWidth n p
  let a := regWidth n p
  have he : (eligible N p).card ≤ w := (Nat.le_add_left _ _).trans hw
  have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right L hw)
    (Nat.mul_le_mul_right (2*(L+1)+1) he))
    (Nat.mul_le_mul_right (initRate b a L) ((programDepth_steps N p).trans hw))
  dsimp only [setupFee,measureFee,setupRate]
  rw [Nat.mul_add w (L+(2*(L+1)+1)) (initRate b a L),Nat.mul_add w L (2*(L+1)+1)]
  dsimp only [L,a] at h ⊢
  omega

theorem setupFee_degree (b : ℕ) (N : Fin n → List (Fin n)) (hp : 0 < p) :
    let L := stackWidth n p
    setupFee b N p ≤ 2*walks N * coefficient p * setupRate b (regWidth n p) L + L + 2 :=
  setupFee_le b N p _ (steps_degree N hp)

def programProfile (σ : PrimeTable.Screening) (N : Fin n → List (Fin n))
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  let t := prepareStore b N p
  let y := recoverFeed σ M (programFeed b M N w) t.1 old
  (y.1,t.2+y.2)

def programLimit (σ : PrimeTable.Screening) (N : Fin n → List (Fin n)) (M p : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  setupFee b N p + feedLimit σ n M p (programOpening b N p) (segmentPoint n p b M)

set_option maxHeartbeats 800000 in
theorem programProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := programProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ programLimit σ N M p := by
  let b := primeWidth (WordSieve.bound n M p)
  have hd := (programDepth_le N p).trans_lt (addresses n p).2
  have he := (programDepth_iff N p (programDepth N p)).mp le_rfl
  obtain ⟨ht,hc⟩ := prepareStore_spec b N p
  obtain ⟨hy,hf⟩ := recoverFeed_spec σ o N hn M w hm hw old
    (ok := fun r : PairStore n p b => r.size = programDepth N p) (u := (prepareStore b N p).1)
    ht (fun q hq => programFeed_good N w hw q hq hd he)
  exact ⟨hy,Nat.add_le_add hc.le hf⟩

theorem programProfile_sum (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p))
    (s : Role p) :
    ∑ a, (programProfile σ N M w old).1 (s,a) = total N w := by
  rw [(programProfile_spec σ o N hn M w hm hw old).1]
  exact sum_entry o N hn w hm hw s

end DyadicRank.Sieve.Pinned

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def writeProgram (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  sendProfile M (programProfile σ N M w old)

set_option maxHeartbeats 800000 in
theorem writeProgram_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let z := writeProgram σ N M w old
    readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧
      z.1.size = (2+p)*n ∧
      z.2 ≤ programLimit σ N M p + sendFee (outputBits n M p+1) ((2+p)*n) := by
  exact sendProfile_spec o N hn w hm hw (programProfile σ N M w old) 0 _
    (programProfile_spec σ o N hn M w hm hw old)

end DyadicRank.Cache.Slots.Deferred.Direct
