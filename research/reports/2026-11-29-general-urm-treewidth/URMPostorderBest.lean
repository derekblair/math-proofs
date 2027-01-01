import URMPostorderShapeCount
import URMPostorderShapeSize
import URMPostorderHistogram

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

open URMTreewidth

namespace Shape

variable {p : ℕ} {G : SimpleGraph (BitVec p)} {es : List (Sym2 (BitVec p))}

/-- Width selection takes just an undirected edge list. The path
is a witness of non-emptiness of the search space. -/
theorem best_catalogue (hn : es.Nodup) (he : (↑es.toFinset : Set _) = G.edgeSet) :
    (best es).Trim ∧ (best es).edges.Nodup ∧
    (↑(best es).edges.toFinset : Set _) = G.edgeSet := by
  have eq : (es.map endpointsOf).map (fun r => s(r.1,r.2)) = es := by
    simp [Function.comp_def,endpointsOf_eq]
  have ok : (edgePath (es.map endpointsOf)).RootValid G (pathWidth (es.map endpointsOf)) :=
    path_valid (by rw [eq]; exact hn) (by rw [eq]; exact he)
  obtain ⟨trim,perm,_⟩ := best_spec hn he ok
  exact ⟨trim,perm.nodup_iff.mpr hn,by rw [List.toFinset_eq_of_perm _ _ perm,he]⟩

theorem best_le_iff (hn : es.Nodup) (he : (↑es.toFinset : Set _) = G.edgeSet) (t : ℕ) :
    (best es).width ≤ t ↔ ∃ td : NiceTD (BitVec p), td.RootValid G t := by
  obtain ⟨_,n,e⟩ := best_catalogue hn he
  exact ⟨fun h => ⟨(best es).tree,valid_at n e h⟩,
    fun ⟨_,ok⟩ => (best_spec hn he ok).2.2⟩

theorem order_independent (hn : es.Nodup) (he : (↑es.toFinset : Set _) = G.edgeSet)
    {xs : List (Sym2 (BitVec p))} (perm : xs.Perm es) :
    (best xs).width = (best es).width := by
  have n := perm.nodup_iff.mpr hn
  have e : (↑xs.toFinset : Set _) = G.edgeSet := by rw [List.toFinset_eq_of_perm _ _ perm,he]
  exact le_antisymm ((best_le_iff n e _).mpr ((best_le_iff hn he _).mp le_rfl))
    ((best_le_iff hn he _).mpr ((best_le_iff n e _).mp le_rfl))

end Shape

theorem coldBound_mono {t u i j : ℕ} (w : t ≤ u) (h : i ≤ j) :
    coldBound t i ≤ coldBound u j := by
  have log : Nat.log 2 (t+1+1) ≤ Nat.log 2 (u+1+1) :=
    Nat.log_mono_right (by omega)
  have states_le : stateBits (t+1) ≤ stateBits (u+1) := by
    unfold stateBits
    exact Nat.mul_le_mul (by omega) (by omega)
  have branches_le : branchBits (t+1) ≤ branchBits (u+1) := by
    unfold branchBits
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _
  have attempts_le : attemptBits (t+1) ≤ attemptBits (u+1) := by
    unfold attemptBits
    omega
  unfold coldBound
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left h _))

namespace Packet

/-- Keep the graph rows, including their original orientations and masks.
Only the tree and its width are replaced by the result of the search. -/
def optimal (g : Packet) : Source :=
  let q := Shape.best g.edges
  ⟨g.p,q.width,g.w,q.tree,g.rows⟩

variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}

theorem Exact.selection (h : g.Exact G a) :
    (Shape.best g.edges).Trim ∧ (Shape.best g.edges).edges.Perm g.edges ∧
    g.optimal.t ≤ pathWidth g.pairs :=
  Shape.best_spec h.simple h.cover h.valid.valid

theorem Exact.minimum (h : g.Exact G a) {td : NiceTD (BitVec g.p)} {t : ℕ}
    (ok : td.RootValid G t) : g.optimal.t ≤ t :=
  (Shape.best_spec h.simple h.cover ok).2.2

theorem Exact.optimal (h : g.Exact G a) : Admissible g.optimal G a := by
  obtain ⟨_,n,e⟩ := Shape.best_catalogue h.simple h.cover
  have valid : g.optimal.td.RootValid G g.optimal.t := Shape.valid n e
  have eq : g.optimal.td.introEdges = g.source.td.introEdges :=
    Finset.coe_injective (valid.2.2.trans h.valid.valid.2.2.symm)
  obtain ⟨B,w,bound⟩ := h.width
  refine admissible_of_bound valid ?_ B ?_ ?_
  · intro e he
    exact h.valid.data e (eq ▸ he)
  · intro e he
    exact bound e (by rw [← valid.2.2]; exact he)
  · change Nat.log 2 g.optimal.td.introEdges.card + 1 + B ≤ g.w
    rw [eq]
    change Nat.log 2 (edgePath g.pairs).introEdges.card + 1 + B ≤ g.w
    rw [path_edges]
    change Nat.log 2 g.edges.toFinset.card + 1 + B ≤ g.w
    rw [List.toFinset_card_of_nodup h.simple,edges,List.length_map,pairs,List.length_map]
    exact w

theorem Exact.rows_optimal (h : g.Exact G a) :
    (Shape.best g.edges).rows.length = g.rows.length := by
  have len : g.edges.length = g.rows.length := by rw [edges,List.length_map,pairs,List.length_map]
  have size := h.selection.2.1.length_eq.trans len
  rw [Shape.edges,List.length_map] at size
  exact size

theorem Exact.linear (h : g.Exact G a) :
    g.optimal.td.nodeCount ≤ 1 + 5*g.rows.length + (g.rows.length-1)*(g.optimal.t+3) := by
  obtain ⟨trim,n,e⟩ := Shape.best_catalogue h.simple h.cover
  have bound := Shape.linear_nodes trim n e
    (show (Shape.best g.edges).width ≤ g.optimal.t by exact le_rfl)
  rw [h.rows_optimal] at bound
  exact bound

/-- Charge the two possible endpoint fields at each tree node
against the corresponding pair in the original graph records. -/
theorem Exact.linear_size (h : g.Exact G a) :
    (sourceBits g.optimal).length ≤ (g.optimal.t+13)*g.bits.length := by
  let i := g.bits.length
  have sz : i = _ := g.size
  have tw := h.selection.2.2.trans (path_width_le g.pairs)
  rw [pairs,List.length_map] at tw
  have d : g.optimal.td.nodeCount ≤ (g.optimal.t+8)*g.rows.length+1 := by
    have extra := Nat.mul_le_mul_right (g.optimal.t+3) (Nat.sub_le g.rows.length 1)
    have eq : (g.optimal.t+8)*g.rows.length =
        5*g.rows.length + g.rows.length*(g.optimal.t+3) := by ring
    have nodes := h.linear
    omega
  have pair : g.rows.length*(4+2*g.p) ≤ i := by
    have le := Nat.mul_le_mul_left g.rows.length
      (show 4+2*g.p ≤ 1+recordBits g.p g.w by unfold recordBits; omega)
    rw [mul_add g.rows.length 1,mul_one] at le
    omega
  have prod := Nat.mul_le_mul_right (4+2*g.p) d
  rw [add_mul,one_mul,mul_assoc (g.optimal.t+8)] at prod
  have keep := prod.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (g.optimal.t+8) pair)
    (4+2*g.p))
  rw [show g.optimal.td.nodeCount*(4+2*g.p) = g.optimal.td.nodeCount +
    g.optimal.td.nodeCount*(3+2*g.p) by ring] at keep
  refine (source_le _).trans ?_
  change g.p+g.optimal.t+g.w+g.optimal.td.nodeCount+g.rows.length+5 +
    g.optimal.td.nodeCount*(3+2*g.p) + g.rows.length*recordBits g.p g.w ≤ (g.optimal.t+13)*i
  rw [show (g.optimal.t+13)*i = (g.optimal.t+8)*i + 5*i by ring]
  omega

theorem Exact.size_optimal (h : g.Exact G a) :
    (sourceBits g.optimal).length ≤ 7*g.bits.length^2 := by
  have tw := h.selection.2.2.trans (path_width_le g.pairs)
  rw [pairs,List.length_map] at tw
  have sz := g.size
  have le : g.optimal.t+13 ≤ 7*g.bits.length := by omega
  refine h.linear_size.trans ?_
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul_right _ le

/-- The graph prefix alone selects the dimensions. Feed the resulting
source to the same reader and solver used on supplied decompositions. -/
def search (bits : List Bool) : Option (Reading × List Bool) := do
  let (g,tail) ← Packet.read bits
  cold (sourceBits g.optimal ++ tail)

/-- The width parameter can be that of any valid decomposition. No
decomposition is passed to the program. The charge is for the solver
on the generated file and excludes exhaustive search. -/
theorem search_histogram (h : g.Exact G a)
    (req : (↑a.required : Set (Sym2 (BitVec g.p))) ⊆ G.edgeSet) :
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, search (g.bits ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (g.optimal.t+1) g.optimal.td.nodeCount g.w
        (r.reply ++ tail) = some (z,tail)) ∧ Histogram G a z ∧
      r.total ≤ coldBound g.optimal.t (7*g.bits.length^2) ∧
      ∀ t (td : NiceTD (BitVec g.p)), td.RootValid G t →
        g.optimal.t ≤ t ∧ r.total ≤ coldBound t (7*g.bits.length^2) := by
  obtain ⟨r,z,run,read,hist,small⟩ := cold_histogram h.optimal req
  refine ⟨r,z,?_,read,hist,small.trans (coldBound_mono le_rfl h.size_optimal),
    fun _ _ ok => ⟨h.minimum ok,small.trans (coldBound_mono (h.minimum ok) h.size_optimal)⟩⟩
  intro tail
  simp only [search,read_bits,Option.bind_eq_bind,Option.bind_some,run]

end Packet
end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.best_catalogue
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.best_le_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.order_independent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.coldBound_mono
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.Exact.selection
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.Exact.minimum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.Exact.optimal
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.Exact.rows_optimal
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.Exact.linear
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.Exact.linear_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.Exact.size_optimal
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.search
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.search_histogram
