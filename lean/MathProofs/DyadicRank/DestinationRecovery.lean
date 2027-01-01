import MathProofs.DyadicRank.DestinationLoad
import MathProofs.DyadicRank.DestinationRead
import MathProofs.DyadicRank.ScratchOutput

/-! The padded and compact sources agree as functions of every
program, prime and incoming store. Pay for growth once per solve. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Forward (width)
variable {n p : ℕ}

namespace Discovery.Destination

def finish (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (z : Writer n) (cost : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  finishSized σ M w old (read z b) z.peak (packing z) cost

theorem finish_eq (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    finish σ M w old (output N p) (Forward.price N p) = forwardProfile σ N M w old := by
  have h := output_spec N p
  obtain ⟨ha,hp,_,hc⟩ := Forward.loaded N p
  have he := read_eq (p := p) h ha (primeWidth (WordSieve.bound n M p))
  have hv : (output N p).peak = (Forward.load N p).1.peak := Fin.ext (h.peak.trans hp.symm)
  simp only [finish,forwardProfile,finishForward,he,hv,packing_eq,hc]

end Discovery.Destination

def destinationProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let a := Discovery.Destination.load N p
  let y := Discovery.Destination.finish σ M w old a.1 a.2.1
  (y.1,y.2+a.2.2+Discovery.Destination.fee a.1)

theorem destinationProfile_eq (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    destinationProfile σ N M w old = ((scratchProfile σ N M w old).1,
      (scratchProfile σ N M w old).2+Discovery.Destination.surcharge N p) := by
  simp only [destinationProfile,Discovery.Destination.load_eq,Discovery.Destination.finish_eq,
    Discovery.Destination.surcharge,scratchProfile_eq,growthProfile_eq,Nat.add_assoc]

theorem destinationProfile_empty (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (he : (eligible N p).card = 0) :
    destinationProfile σ N M w old = (fun _ => 0,Discovery.Forward.price N p + (width n+1) + 1 +
      Discovery.Growth.surcharge N p + Discovery.Scratch.surcharge N p) := by
  simp only [destinationProfile_eq,scratchProfile_empty σ N M w old he,
    Discovery.Destination.empty_fee he,add_zero]

def destinationLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  scratchLimit σ N M p + Discovery.Destination.limit N p

theorem destinationProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := destinationProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + forwardSaving N p ≤ destinationLimit σ N M p := by
  obtain ⟨he,hc⟩ := scratchProfile_spec σ o N hn M w hm hw old
  simp only [destinationProfile_eq]
  refine ⟨he,?_⟩
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hc (Discovery.Destination.surcharge_le N p)

end DyadicRank.Sieve.Pinned
