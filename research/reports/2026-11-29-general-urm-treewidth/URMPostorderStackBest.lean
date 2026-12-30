import URMPostorderBest
import URMPostorderStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet

open URMTreewidth

/-- Feed the minimum-width tree to the join-capable file driver. -/
def searchStack (bits : List Bool) : Option (Reading × List Bool) := do
  let (g,tail) ← Packet.read bits
  Pins.Pending.driver (sourceBits g.optimal ++ tail)

variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}

theorem searchStack_eq (h : g.Exact G a) (tail : List Bool) :
    searchStack (g.bits ++ tail) = search (g.bits ++ tail) := by
  simp only [searchStack,search,read_bits,Option.bind_eq_bind,Option.bind_some,
    Pins.Pending.driver_eq h.optimal]

/-- The count of searched candidates is separate from the charge of
the solver on the chosen file. No decomposition accompanies the input. -/
theorem searchStack_histogram (h : g.Exact G a)
    (req : (↑a.required : Set (Sym2 (BitVec g.p))) ⊆ G.edgeSet) :
    let m := g.rows.length
    let i := 7*g.bits.length^2
    (Shape.candidates g.edges).length = Nat.factorial m * (2^m * catalan (m-1)) ∧
    g.optimal.td.RootValid G g.optimal.t ∧ g.optimal.td.nodeCount ≤ 1 + 5*m + (m-1)*(g.optimal.t+3) ∧
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, searchStack (g.bits ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (g.optimal.t+1) g.optimal.td.nodeCount g.w
        (r.reply ++ tail) = some (z,tail)) ∧ Histogram G a z ∧
      r.total + Pins.Pending.charge g.optimal ≤ coldBound g.optimal.t i + 27*i^4 ∧
      ∀ t (td : NiceTD (BitVec g.p)), td.RootValid G t →
        g.optimal.t ≤ t ∧ r.total + Pins.Pending.charge g.optimal ≤ coldBound t i + 27*i^4 := by
  intro m i
  have charge : Pins.Pending.charge g.optimal ≤ 27*i^4 :=
    (Pins.Pending.charge_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.size_optimal _))
  obtain ⟨r,z,run,read,hist,total,minimum⟩ := search_histogram h req
  refine ⟨?_,h.optimal.valid,h.linear,r,z,
    fun tail => (searchStack_eq h tail).trans (run tail),read,hist,Nat.add_le_add total charge,
    fun t td ok => ⟨(minimum t td ok).1,Nat.add_le_add (minimum t td ok).2 charge⟩⟩
  rw [Shape.candidates_length,edges,List.length_map,pairs,List.length_map]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.searchStack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.searchStack_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.searchStack_histogram
