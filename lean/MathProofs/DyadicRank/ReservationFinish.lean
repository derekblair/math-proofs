import MathProofs.DyadicRank.ReservationRead
import MathProofs.DyadicRank.ScratchOutput

/-! Transfer the saving on the image loop through both branches
of the signed solver, including an empty directory. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Route (Input)
open Forward (width)
variable {n p : ℕ} {a : Banks n} {N : Input n}

def pay {α : Type} (d : ℕ) (y : α × ℕ) := (y.1,y.2+d)

theorem finish_add (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p))
    (run : List (Template.Block p) → PairSweep n p (primeWidth (WordSieve.bound n M p)))
    (peak : Arena.Word (width n)) (fee cost d : ℕ) :
    pay d (finishSized σ M w old run peak fee cost) =
      finishSized σ M w old run peak (fee+d) cost := by
  cases ht : (Radix.PrimeTape.retreat peak).1 with
  | none =>
    simp only [finishSized,ht,pay,Nat.add_assoc]
  | some v =>
    simp only [finishSized,ht,runSized,pay]
    exact Prod.ext rfl (by dsimp only; ac_rfl)

def finish (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (z : Writer n) (cost : ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  finishSized σ M w old (read z b) z.peak (packing z) cost

theorem finish_eq (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (ha : Enough a N p) :
    pay (credit N p) (finish σ M w old (output a N p) (Forward.price N p)) =
      forwardProfile σ N M w old := by
  have h := output_spec ha
  obtain ⟨hv,hp,_,hc⟩ := Forward.loaded N p
  have he := read_eq (p := p) h hv (primeWidth (WordSieve.bound n M p))
  have hz : (output a N p).peak = (Forward.load N p).1.peak := Fin.ext (h.peak.trans hp.symm)
  simp only [finish,finish_add,forwardProfile,finishForward,he,hz,packing_eq ha,hc]

end DyadicRank.Sieve.Pinned.Discovery.Reservation
