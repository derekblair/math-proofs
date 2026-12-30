import URMPostorderOptimum
import URMLevelSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

open URMTreewidth Finset
open scoped Classical

/-- A present optimum has strictly positive mass at some degree.
Intermediate signed cancellations do not imply a zero final answer. -/
theorem histogram_of_valid {V : Type} [inst : DecidableEq V] [Fintype V]
    (ord : LinearOrder V) {G : SimpleGraph V} {td : NiceTD V} {t : ℕ}
    {a : Input V} (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    Histogram G a ((solve (Polynomial.X : Poly) (instructions a t td)).map exactValue) := by
  refine ⟨optimum_of_valid ord h req,?_⟩
  let := ord
  cases Subsingleton.elim inst ord.toDecidableEq
  intro w c hp
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨⟨M,hm⟩,_,counts⟩ := (solve_histogram h req).2 v hv
  have score : v.1 = w := congrArg Prod.fst eq
  have terms : (fun i => v.2.coeff i) = c := congrArg Prod.snd eq
  subst w c
  constructor
  · intro i
    have seteq : {N | Feasible G a v.1 N ∧ N.card = i} =
        (↑((uniqueAt G a v.1).filter fun N => N.card = i) : Set _) := by
      ext N
      simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,feasible_iff]
    rw [seteq,Set.ncard_coe_finset]
    exact counts i
  · refine ⟨M.card,?_⟩
    change 0 < v.2.coeff M.card
    rw [counts]
    have pos : 0 < ((uniqueAt G a v.1).filter fun N => N.card = M.card).card :=
      Finset.card_pos.mpr ⟨M,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
    omega

theorem cold_histogram {s : Source} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}
    (h : Admissible s G a) (req : (↑a.required : Set (Sym2 (BitVec s.p))) ⊆ G.edgeSet) :
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, cold (sourceBits s ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (s.t+1) s.td.nodeCount s.w (r.reply ++ tail) = some (z,tail)) ∧
      Histogram G a z ∧ r.total ≤ coldBound s.t (sourceBits s).length := by
  obtain ⟨r,z,run,read,eq,_,_,_,_,_,total⟩ := uniform_solver h
  exact ⟨r,z,run,read,eq.symm ▸ histogram_of_valid
    (LinearOrder.lift' BitVec.toNat BitVec.toNat_injective) h.valid req,total⟩

theorem graph_histogram {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}
    (h : g.Exact G a) (req : (↑a.required : Set (Sym2 (BitVec g.p))) ⊆ G.edgeSet) :
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, graph (g.bits ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (pathWidth g.pairs+1) (edgePath g.pairs).nodeCount g.w
        (r.reply ++ tail) = some (z,tail)) ∧
      Histogram G a z ∧ r.total + g.extra ≤ g.budget := by
  obtain ⟨r,z,run,read,eq,_,total⟩ := graph_solver h
  exact ⟨r,z,run,read,eq.symm ▸ histogram_of_valid
    (LinearOrder.lift' BitVec.toNat BitVec.toNat_injective) h.valid.valid req,total⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.histogram_of_valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cold_histogram
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.graph_histogram
