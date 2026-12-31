import MathProofs.DyadicRank.StoredCapacityRadicals
import MathProofs.DyadicRank.StoredAcquireRun

/-! The allocator takes the dimensions and the occurrence count
from framing. Neither the graph nor the chosen prime, program,
rank profile or collision tree is inspected. The column counter
here covers the two radical computations only. -/
noncomputable section
namespace DyadicRank.StoredCapacity
open Batch (bits lt_two_pow)
open StoredAcquire (front pitch sites Fits)
open StoredFast (oddBits)
open WordSieve (bound)
open MomentLocal (quota)
open StoredNet (coefficient)

def bus (n p M D : ℕ) := bits (2+p+n+(bits M+1)+pitch n+D+front n p M)

theorem bus_spec (n p M D : ℕ) : Fits (bus n p M D) n p M D := by
  have h := lt_two_pow (2+p+n+(bits M+1)+pitch n+D+front n p M)
  unfold bus
  constructor <;> omega

def codeLimit (n e p r b R G : ℕ) :=
  let d := Route.height (n+n)
  let f := StoredCut.rows d p b + StoredCut.stretch d p * (4*p+10+2*G)
  (e*r+(n+1)*R) * StoredPad.coefficient p (20*f+2)

theorem code_eq (n e p r b : ℕ) :
    codeLimit n e p r b (MomentGrid.rankScale r p) (StoredFast.gridRate b) =
      quota n e r p * coefficient n p b := rfl

structure Plan where
  limit : ℕ
  spans : List ℕ
  slab : ℕ
  packet : ℕ
  output : ℕ
  columns : ℕ

def plan (n e p r M : ℕ) : Plan :=
  let B := bound n M p
  let b := oddBits 2 B
  let t := scales r p b
  let L := codeLimit n e p r b t.1 t.2.1
  let ws := StoredArena.lengths n e p b r L B
  let U := StoredLinked.footprint (StoredLinked.width n e) n e
  ⟨L,ws,max U ws.sum,StoredThread.space n e,sites n p*(bits B+1),t.2.2⟩

def expected (n e p r M : ℕ) : Plan :=
  let b := oddBits 2 (bound n M p)
  ⟨quota n e r p * coefficient n p b,StoredReserve.requests n e p r M,
    StoredEdge.space n e p r M,StoredThread.space n e,
    (2+p)*n*(bits (bound n M p)+1),searchFee r p b⟩

theorem plan_eq (n e p M : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    plan n e p r M = expected n e p r M := by
  dsimp only [plan]
  rw [scales_spec hr] <;> rfl

theorem spans_fit (n e p r M : ℕ) :
    let t := plan n e p r M
    t.spans.length = 8 ∧ t.spans.sum ≤ t.slab ∧ t.slab < 2^bits t.slab := by
  exact ⟨rfl,le_max_right _ _,lt_two_pow _⟩

end DyadicRank.StoredCapacity
