import URMPostorderFoldBudget
import URMPostorderShuttleDriver

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

open URMTreewidth

def prepare (g : Packet) : Source :=
  let q := select g.edges
  ⟨g.p,q.width,g.w,q.tree,g.rows⟩

theorem prepare_eq (g : Packet) : prepare g = g.optimal := by
  rw [prepare,select_eq]
  rfl

def driver (bits : List Bool) : Option (Reading × List Bool) := do
  let (g,tail) ← Packet.read bits
  let r ← Shuttle.evaluate (prepare g)
  some (r,tail)

theorem driver_eq (bits : List Bool) : driver bits = Shuttle.driver bits := by
  simp only [driver,Shuttle.driver,prepare_eq]

variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}

/-- The selector contributes the total payload of the comparisons,
including the final winner. The bound omits the enumeration stack,
width evaluation and decoding work. -/
theorem driver_histogram (h : g.Exact G a)
    (req : (↑a.required : Set (Sym2 (BitVec g.p))) ⊆ G.edgeSet) :
    let s := prepare g
    let m := g.rows.length
    let k := Nat.factorial m * (2^m * catalan (m-1))
    scan g.edges (fun a _ => a+1) (0 : ℕ) = k ∧
    s.td.RootValid G s.t ∧ s.td.nodeCount ≤ 1 + 5*m + (m-1)*(s.t+3) ∧
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, driver (g.bits ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (s.t+1) s.td.nodeCount g.w (r.reply ++ tail) = some (z,tail)) ∧
      Histogram G a z ∧
      ∀ t (td : NiceTD (BitVec g.p)), td.RootValid G t →
        let i := (t+13)*g.bits.length
        s.t ≤ t ∧ (sourceBits s).length ≤ i ∧
          Shuttle.total s r + traffic g ≤
            22*coldBound t i + 50*i^4 + 3 + k*(3*g.bits.length) := by
  unfold prepare
  rw [select_eq]
  intro s m k
  obtain ⟨_,ok,nodes,r,z,run,reply,hist,bound⟩ := Shuttle.driver_histogram h req
  refine ⟨?_,ok,nodes,r,z,fun tail => (driver_eq _).trans (run tail),reply,hist,?_⟩
  · rw [visits,Packet.edges,List.length_map,Packet.pairs,List.length_map]
  · intro t td valid i
    obtain ⟨w,len,le⟩ := bound t td valid
    exact ⟨w,len,Nat.add_le_add le (traffic_bound g)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.prepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.driver
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.driver_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.driver_histogram
