import URMPostorderBranch

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape
open URMTreewidth Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {d : NiceTD V} {q : Shape V}

def joins : NiceTD V → ℕ
  | .leaf => 0
  | .introV _ c | .forgetV _ c | .introE _ _ c => joins c
  | .join l r => joins l + joins r + 1

/-- Each join contributes a join node, an extra leaf, and one
additional introduction of each of its bag vertices. -/
def overhead : NiceTD V → ℕ
  | .leaf => 0
  | .introV _ c | .forgetV _ c | .introE _ _ c => overhead c
  | .join l r => overhead l + overhead r + (2 + l.bag.card)

theorem common {l r : NiceTD V} (h : (l.join r).SubtreeValid G t) :
    l.allVerts ∩ r.allVerts = l.bag := by
  refine Subset.antisymm h.2.1 (subset_inter l.bag_subset_allVerts ?_)
  rw [h.1]
  exact r.bag_subset_allVerts

/-- Exact accounting, including decompositions with empty branches
and vertices incident with no edge. Each bag at a join is counted
once in the overhead. -/
theorem node_identity (h : d.SubtreeValid G t) :
    d.nodeCount + d.bag.card = 1 + d.introEdges.card + 2*d.allVerts.card + overhead d := by
  induction d with
  | leaf => simp [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts,overhead]
  | introV v c ih =>
    have fresh : v ∉ c.bag := fun m => h.1 (c.bag_subset_allVerts m)
    specialize ih h.2.2
    rw [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts,overhead,
      card_insert_of_notMem fresh,card_insert_of_notMem h.1]
    omega
  | forgetV v c ih =>
    specialize ih h.2
    have pos := card_pos.mpr (show c.bag.Nonempty from ⟨v,h.1⟩)
    rw [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts,overhead,
      card_erase_of_mem h.1]
    omega
  | introE u v c ih =>
    specialize ih h.2.2.2.2
    rw [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts,overhead,
      card_insert_of_notMem h.2.2.2.1]
    omega
  | join l r hl hr =>
    specialize hl h.2.2.2.1
    specialize hr h.2.2.2.2
    rw [← h.1] at hr
    have count := card_union_add_card_inter l.allVerts r.allVerts
    rw [common h] at count
    rw [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts,overhead,
      card_union_of_disjoint h.2.2.1]
    omega

theorem overhead_le (h : d.SubtreeValid G t) : overhead d ≤ joins d * (t+3) := by
  induction d with
  | leaf => exact Nat.zero_le _
  | introV _ _ ih => exact ih h.2.2
  | forgetV _ _ ih => exact ih h.2
  | introE _ _ _ ih => exact ih h.2.2.2.2
  | join l r hl hr =>
    rw [overhead,joins,add_mul,add_mul,one_mul]
    have small := NiceTD.bag_card_le h.2.2.2.1
    exact Nat.add_le_add (Nat.add_le_add (hl h.2.2.2.1) (hr h.2.2.2.2)) (by omega)

theorem joins_extend (d : NiceTD V) (xs : List V) :
    joins (extend d xs) = joins d := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [extend,Frontier.enter]; split <;> exact ih

theorem joins_trimBag (d : NiceTD V) (xs : List V) :
    joins (trimBag d xs) = joins d := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [trimBag]; split <;> exact ih

theorem joins_build (s : Finset V) (h : q.Trim) :
    joins (build s q) = q.rows.length - 1 := by
  induction q generalizing s with
  | nil => rfl
  | edge u v =>
    simp only [build,Frontier.build,Frontier.leave,Frontier.enter]
    split_ifs <;> rfl
  | fork l r hl hr =>
    have a := nonempty_rows h.2.2.1 h.1
    have b := nonempty_rows h.2.2.2 h.2.1
    simp only [build,merge,joins_trimBag,joins,joins_extend,
      hl _ h.2.2.1,hr _ h.2.2.2,rows,List.length_append]
    omega

/-- In particular the reconstructed decomposition has size linear
in the number of edges at fixed width, without a term for the size
of the ambient vertex universe. The empty case has a single leaf. -/
theorem linear_nodes (h : q.Trim) (hn : q.edges.Nodup)
    (he : (↑q.edges.toFinset : Set (Sym2 V)) = G.edgeSet) (hw : q.width ≤ t) :
    q.tree.nodeCount ≤ 1 + 5*q.rows.length + (q.rows.length - 1)*(t+3) := by
  have cover : ∀ e ∈ q.edges, e ∈ G.edgeSet := by
    intro e m
    rw [← he]
    exact List.mem_toFinset.mpr m
  have room : capacity ∅ q ≤ t+1 := by unfold width at hw; omega
  obtain ⟨ok,_,all⟩ := correct ∅ q hn cover room
  have count := node_identity ok
  rw [all,build_edges,List.toFinset_card_of_nodup hn,edges,List.length_map] at count
  have extra := overhead_le ok
  rw [joins_build _ h] at extra
  have small := verts_le q
  unfold tree
  omega

/-- Normalization applies to any root-valid decomposition, with no
node count or minimality promise on the input. -/
theorem normalize (h : d.RootValid G t) :
    (erase d).tree.RootValid G t ∧
    (erase d).tree.nodeCount ≤ 1 + 5*d.introEdges.card + (d.introEdges.card - 1)*(t+3) := by
  have hn := erase_simple h.1
  have he : (↑(erase d).edges.toFinset : Set (Sym2 V)) = G.edgeSet := by
    rw [erase_edges,h.2.2]
  have small := linear_nodes (erase_trim d) hn he (minimal h)
  have len : d.introEdges.card = (erase d).rows.length := by
    rw [← erase_edges d,List.toFinset_card_of_nodup hn,edges,List.length_map]
  rw [len]
  exact ⟨valid_at hn he (minimal h),small⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.common
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.node_identity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.overhead_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.joins_extend
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.joins_trimBag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.joins_build
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.linear_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.normalize
