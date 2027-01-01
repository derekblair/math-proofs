import MathProofs.DyadicRank.StoredTransitCompose
import MathProofs.DyadicRank.StoredChoiceDrive
import MathProofs.DyadicRank.StoredChoiceScan

/-! The same closed source as the finite choice controller, with
an exact charge for the repeated reads of the local image. -/
noncomputable section
namespace DyadicRank.StoredTransit
open StoredJet (Program Site)
open StoredChain (Inputs)
open Tape (Formula)
open Tape.Formula (combine)
open StoredSink (State finish Driver prepare)
open StoredOffset (root root_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Batch (bits)
variable {n p j d : ℕ} {f : ℕ → ℕ} {P : Program (n+n) p}

def acc (F : Fin j → Program n p) (v : ∀ i, Pass (F i) f d) (xs : List (Fin j)) :
    Pass (StoredPad.acc F xs) f (xs.length*d) := by
  induction xs with
  | nil =>
    rw [StoredPad.acc,List.length_nil,Nat.zero_mul]
    exact empty n p f
  | cons i xs ih =>
    rw [StoredPad.acc,List.length_cons,Nat.succ_mul]
    exact plus ih (v i)

def build (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Program n p)
    (v : ∀ zs, Pass (F zs) f 1) : Pass (StoredPad.build j w F) f j.factorial := by
  induction j generalizing F with
  | zero =>
    rw [StoredPad.build,Nat.factorial_zero]
    exact v []
  | succ j ih =>
    let a := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (fun zs => v (w 0 :: zs))
    let b := acc (fun i => StoredPad.build j (combine w i) F)
      (fun i => ih (combine w i) F v) (List.finRange j)
    have he : (j+1).factorial = j.factorial+(List.finRange j).length*j.factorial := by
      rw [Nat.factorial_succ,List.length_finRange,Nat.succ_mul,Nat.add_comm]
    rw [StoredPad.build,he]
    exact plus a (minus b)

def reduce (a : Fin n) (z : Cache P) : Pass (StoredPad.reduce a P) (fee z) p.factorial :=
  build p (Sieve.Pinned.middleInputs n p)
    (fun zs => StoredPad.call (StoredCut.grow p 2) P (StoredPad.inputs a zs))
    (fun zs => call z (StoredCut.grow p 2) (StoredPad.inputs a zs))

def close (a : Fin n) (z : Cache P) (L : ℕ) (x : Bank) :=
  let k := (StoredPad.reduce a P).k
  let A := bits (StoredSource.capacity n p L)
  let s : State (L+1) := ⟨x,Arena.narrow (bits (L+1)) 0,0⟩
  let y := (reduce a z).run A (root k) s
  (finish A (StoredNumber.width n p k) y.1,y.2)

theorem close_eq (a : Fin n) (z : Cache P) (L : ℕ) (x : Bank) :
    close a z L x =
      (prepare L (StoredPad.reduce a P) x,
        p.factorial*fee z (StoredNumber.width n p (StoredPad.reduce a P).k)) := by
  dsimp only [close]
  rw [Pass.sound,root_eq,Driver.move_id]
  rfl

theorem same (a : Fin n) (z : Cache P) (L : ℕ) (x : Bank) :
    (close a z L x).1 =
      StoredChoice.write (StoredPad.reduce a P).k L (StoredChoice.stream a P) x := by
  rewrite [close_eq,(StoredChoice.stream_spec a P).2.write_eq]
  rfl

end DyadicRank.StoredTransit
