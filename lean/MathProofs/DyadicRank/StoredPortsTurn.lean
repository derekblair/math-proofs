import MathProofs.DyadicRank.StoredPortsView
import MathProofs.DyadicRank.StoredDispatchTurn

/-! Filter the outgoing lists with the forward source mask and the
incoming lists with the reverse source mask. The incoming projection
also supplies the new terms for the descent. -/
noncomputable section
namespace DyadicRank.StoredPorts
open StoredJet (Site)
open StoredBuild (Lists Carry Col applyRow)
open StoredDispatch (Source Work Side)
open Sieve.Pinned (middleInputs)
open Route (Panel)
variable {n p : ℕ} {I : Type}

def send (B : Lists n) (P : View n) (w : Col n I) : Carry n I :=
  fun z => w.map fun a =>
    (fun x => applyRow ((B.rows x).filter P.present) z a.1,a.2)

def receive (B : Lists n) (Q : View n) (w : Col n I) : Carry n I :=
  fun z => w.map fun a =>
    (a.1,fun y => applyRow ((B.cols y).filter Q.present) z a.2)

theorem send_eq (B : Lists n) (P : Panel n) (w : Col n I) :
    send B (view P) w = StoredStream.send B P w := by
  funext z
  simp only [send,select_eq,StoredStream.send]

theorem receive_eq (B : Lists n) (P : Panel n) (w : Col n I) :
    receive B (view P) w = StoredStream.receive B P w := by
  funext z
  simp only [receive,select_eq,StoredStream.receive]

def turn (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n)
    (P Q : View n) (xs ys : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) (x : Work) :
    Side n p × Work × ℕ :=
  let a := columns (Site n p) b q r f P xs ys x
  let l := send B P a.1
  let t := receive B Q a.1
  let g := fun z => C z ++ l z ++ t z
  let u := StoredIssue.rectangle D b q xs ys (fun i => g (middleInputs n p i)) k a.1
  (⟨u.1,fun z => C z ++ t z,u.2.1,StoredCut.span k a.1.length⟩,a.2.1,a.2.2+u.2.2)

theorem turn_eq (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n)
    (P Q : Panel n) (xs ys : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) (x : Work) :
    turn D b q r f B (view P) (view Q) xs ys k C x =
      StoredDispatch.turn D b q r f B P Q xs ys k C x := by
  simp only [turn,columns_eq,send_eq,receive_eq,StoredDispatch.turn,StoredStream.across]
  rfl

end DyadicRank.StoredPorts
