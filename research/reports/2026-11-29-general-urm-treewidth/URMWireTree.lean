import URMWireSpool
import URMSlotBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
open KeyBits Linker.Producer CodeGen
open Stream.Returns (Head)
open Sequential.Serial (forkFee)
open Sequential.Serial.Memory

variable {b : ℕ}

/-- Charge one source fork per child row. For an edge, pairFee
already includes the second fork that separates take from skip. -/
def dropReload (x : Fin b) (u : State b) :=
  forkFee (x.val+1) + forgetFee b u.1 u.2.1 x.val

def edgeReload (x y : Fin b) (u : State b) :=
  forkFee (x.val+1+(y.val+1)) + pairFee b u.1 u.2.1 x.val y.val

theorem dropReload_le (x : Fin b) (u : State b) :
    dropReload x u ≤ 89*rowWidth b u.1 u.2.1+30 := by
  have len : 2*b ≤ rowWidth b u.1 u.2.1 := by simp only [size]; omega
  have hx := x.isLt
  have prior := forget_le u.1 u.2.1 x
  unfold dropReload forkFee
  omega

theorem edgeReload_le (x y : Fin b) (u : State b) :
    edgeReload x y u ≤ 252*rowWidth b u.1 u.2.1+108 := by
  have len : 2*b ≤ rowWidth b u.1 u.2.1 := by simp only [size]; omega
  have hx := x.isLt
  have hy := y.isLt
  have prior := pair_le u.1 u.2.1 x y
  unfold edgeReload forkFee
  omega

def guardFees (m : ℕ) : Tree b → ℕ
  | .drop x t => ((keys m t).map (dropReload x)).sum
  | .edge x y _ _ _ t => ((keys m t).map (edgeReload x y)).sum
  | _ => 0

theorem perRow (u : State b) :
    252*rowWidth b u.1 u.2.1+108 ≤ 2*Frame.payment u := by
  simp only [Frame.payment,Frame.rate,Frame.fee,Canon.payload,Frame.charge,Frame.toll]
  omega

theorem perTable (f : State b → ℕ)
    (h : ∀ u, f u ≤ 252*rowWidth b u.1 u.2.1+108) (xs : List (State b)) :
    (xs.map f).sum ≤ TableTape.Child.twice Frame.payment xs := by
  unfold TableTape.Child.twice
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add ((h u).trans (perRow u)) ih

theorem perNode (a : Head) (ha : a.live.length = b) (m : ℕ) (t : Tree b) :
    Roster.scheduled a m t + guardFees m t ≤ TableTape.Child.scans m Frame.childCost t +
      (Emit.Feed.localWork m t + Roster.localWork m t) := by
  have prior := Roster.node_route a ha m t
  cases t with
  | empty | add | join => simpa only [guardFees,add_zero] using prior
  | drop x t =>
    simp only [Roster.scheduled,guardFees,TableTape.Child.scans,Frame.childCost_eq,zero_add]
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply perTable
    intro u
    have h := dropReload_le x u
    omega
  | edge x y _ _ _ t =>
    simp only [Roster.scheduled,guardFees,TableTape.Child.scans,Frame.childCost_eq,zero_add]
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact perTable (edgeReload x y) (edgeReload_le x y) _

/-- A joint sub-bound. The earlier filter sweep uses no child
frame allowance at edge and forget nodes. This does not include
actually executing additional frame passes at these nodes. -/
theorem funded (a : Head) (ha : a.live.length = b) (m : ℕ) (t : Tree b) :
    10*b + total (Roster.scheduled a m) t + total (guardFees m) t ≤ Frame.work m t +
      (total (Emit.Feed.localWork m) t + total (Roster.localWork m) t) := by
  have route := TableTape.Child.total_le (fun c => Roster.scheduled a m c + guardFees m c)
    (fun c => TableTape.Child.scans m Frame.childCost c +
      (Emit.Feed.localWork m c + Roster.localWork m c)) (perNode a ha m) t
  rw [Frame.total_add (Roster.scheduled a m) (guardFees m),
    Frame.total_add (TableTape.Child.scans m Frame.childCost)
      (fun c => Emit.Feed.localWork m c + Roster.localWork m c),
    Frame.total_add (Emit.Feed.localWork m) (Roster.localWork m)] at route
  rw [add_assoc (10*b),Frame.work,
    add_assoc (total (Frame.stackCost m) t + total (Frame.listCost m) t)]
  exact Nat.add_le_add (Roster.Slots.raw_le m t) route

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.dropReload_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.edgeReload_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.perRow
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.perTable
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.perNode
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.funded
