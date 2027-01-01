import MathProofs.DyadicRank.MomentDomainCharge
import MathProofs.DyadicRank.MomentTicketCollect

/-! Execute from the coalesced records. After grouping, the consumer
needs only this index and the plan. It never receives the input lists. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Batch (bits)
open Cache.Slots (transfer)
open Cache.Slots.Deferred.Direct (sendProfile)
open MomentTicket (Ticket tickets)
open MomentTwin (Plan Pair Bank start maskRate)
open Tape.Formula Tape.Ram Sieve.Pinned
variable {n p b : ℕ}

def vertices (A : Finset (Ticket n)) (t : Pair n) :=
  (A.filter fun z => z.1 = t).image Prod.snd

def segment (P : Plan n) (A : Finset (Ticket n)) (p : ℕ) (t : Pair n) :=
  inject (vertices A t) (p+2) (MomentTwin.rows (P.first p t) (P.last p t) (P.mid p t))

def execute (P : Plan n) (A : Finset (Ticket n)) (p q : ℕ)
    (x : Role p × Fin n → ℕ) (m : Bank n p b) :=
  series q (regWidth n (p+2)) (stackWidth n (p+2)) (segment P A p)
    (A.image Prod.fst).toList (beginRun x m)

def fromIndex (P : Plan n) (A : Finset (Ticket n)) (b M : ℕ) (w : Rows n p) :
    Radix.Joint.Feed (Role p × Fin n) (Bank n p b) :=
  fun q m =>
    let z := convertWeight b q.val M w
    let y := execute P A p q.val (fun j => (z j).1) m
    let point := fun j =>
      let a := scale q.val y.1 j
      (a.1,(z j).2+a.2+2*transfer (regWidth n (p+2)) b)
    ⟨point,initFee n (p+2) b+y.2,y.1.mem⟩

def output (P : Plan n) (A : Finset (Ticket n)) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let b := primeWidth (WordSieve.bound n M p)
  let m := start n p b
  let y := recoverFeed PrimeTable.framedTree M (fromIndex P A b M w) m.1 old
  let v := ∑ t ∈ A.image Prod.fst, ((vertices A t).card+1)
  sendProfile M (y.1,v*maskRate (bits n) + m.2 + y.2)

theorem output_eq (P : Plan n) (N : Route.Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    output P (tickets P N) M w old = write P N M w old := rfl

end DyadicRank.MomentDomain
