import URMPostorderBags
import URMPostorderFoldDriver

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

open URMTreewidth Pins
variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}

/-- The tree obtained from the graph packet realizes ordinary
treewidth. This includes the case of no records. -/
theorem width_exact (h : g.Exact G a) : (prepare g).t = Bags.treewidth G := by
  rw [prepare_eq]
  exact Bags.best_width h.simple h.cover

/-- In addition to the boundary transfers, count a visit to each
node of each re-parsed tree and allow a full pin scan on each
of the (at most two) slot sweeps at each node. -/
def readCharge (s : Source) :=
  Pending.rereads s.td s.t s.td.nodeCount + 2*s.td.nodeCount*(s.t+1)

theorem read_bound (s : Source) {i : ℕ} (len : (sourceBits s).length ≤ i) :
    readCharge s ≤ 3*i^2 := by
  have low := (source_lower s).trans len
  have d : s.td.nodeCount ≤ i := by omega
  have td := (Pending.rereads_le s.td s.t).trans
    (Nat.mul_le_mul d (show s.td.nodeCount+1 ≤ i by omega))
  have pins := Nat.mul_le_mul (Nat.mul_le_mul_left 2 d) (show s.t+1 ≤ i by omega)
  rw [mul_assoc 2 i i] at pins
  rw [readCharge,sq]
  omega

/-- Charge three graph-file lengths for input and transfers, and
three more for the incumbent, challenger and replacement. -/
def charged (g : Packet) (r : Reading) :=
  Shuttle.total (prepare g) r + traffic g + readCharge (prepare g) + 6*g.bits.length

/-- A graph-only solver with no decomposition or assumed width.
The factorial term is explicit. The bound sums mixed charges, not
all of the bit operations needed to execute the driver. -/
theorem treewidth_histogram (h : g.Exact G a)
    (req : (↑a.required : Set (Sym2 (BitVec g.p))) ⊆ G.edgeSet) :
    let s := prepare g
    let t := Bags.treewidth G
    let m := g.rows.length
    let k := Nat.factorial m * (2^m * catalan (m-1))
    let i := (t+13)*g.bits.length
    s.t = t ∧ s.td.RootValid G t ∧
    s.td.nodeCount ≤ 1 + 5*m + (m-1)*(t+3) ∧ (sourceBits s).length ≤ i ∧
    scan g.edges (fun a _ => a+1) (0 : ℕ) = k ∧
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, driver (g.bits ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (t+1) s.td.nodeCount g.w (r.reply ++ tail) = some (z,tail)) ∧
      Histogram G a z ∧ charged g r ≤
        22*coldBound t i + 50*i^4 + 3 + k*(3*g.bits.length) + 3*i^2 + 6*g.bits.length := by
  rw [← width_exact h]
  obtain ⟨count,ok,nodes,r,z,run,reply,hist,rest⟩ := driver_histogram h req
  obtain ⟨_,size,limit⟩ := rest _ _ ok
  exact ⟨rfl,ok,nodes,size,count,r,z,run,reply,hist,
    Nat.add_le_add_right (Nat.add_le_add limit (read_bound _ size)) _⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.width_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.read_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.charged
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.treewidth_histogram
