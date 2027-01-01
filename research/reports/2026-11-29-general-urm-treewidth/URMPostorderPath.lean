import URMPostorderFrontier

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}

namespace Frontier

/-- Read edge nodes from the root down. Only join-free inputs are
used for the converse width bound. -/
def order : NiceTD V → List (V × V)
  | .leaf => []
  | .introV _ c | .forgetV _ c => order c
  | .introE u v c => (u,v) :: order c
  | .join l r => order l ++ order r

theorem order_build (xs : List (V × V)) (s : Finset V) : order (build s xs) = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    simp only [build,enter,leave]
    split_ifs <;> simp only [order,ih]

theorem order_edges (h : noJoin td) :
    ((order td).map fun r => s(r.1,r.2)).toFinset = td.introEdges := by
  induction td with
  | leaf => rfl
  | introV v c ih | forgetV v c ih => exact ih h
  | introE u v c ih => rw [order,List.map_cons,List.toFinset_cons,ih h,NiceTD.introEdges]
  | join => exact False.elim h

theorem order_simple (h : noJoin td) (ok : td.SubtreeValid G t) :
    ((order td).map fun r => s(r.1,r.2)).Nodup := by
  induction td with
  | leaf => exact List.nodup_nil
  | introV v c ih => exact ih h ok.2.2
  | forgetV v c ih => exact ih h ok.2
  | introE u v c ih =>
    rw [order,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h ok.2.2.2.2⟩
    rw [← List.mem_toFinset,order_edges (td := c) h]
    exact ok.2.2.2.1
  | join => exact False.elim h

theorem order_subset (h : noJoin td) (ok : td.SubtreeValid G t) :
    vertices (order td) ⊆ td.allVerts := by
  induction td with
  | leaf => exact Subset.rfl
  | introV v c ih => exact fun _ hx => mem_insert_of_mem (ih h ok.2.2 hx)
  | forgetV v c ih => exact ih h ok.2
  | introE u v c ih =>
    rw [order,vertices,NiceTD.allVerts]
    exact insert_subset (c.bag_subset_allVerts ok.2.1)
      (insert_subset (c.bag_subset_allVerts ok.2.2.1) (ih h ok.2.2.2.2))
  | join => exact False.elim h

/-- Replacing a join-free decomposition by the frontier path of its
own edge order never increases the width. -/
theorem order_capacity (h : noJoin td) (ok : td.SubtreeValid G t) (s : Finset V)
    (cut : s ∩ td.allVerts ⊆ td.bag) : capacity s (order td) ≤ t+1 := by
  induction td generalizing s with
  | leaf => exact Nat.zero_le _
  | introV v c ih =>
    apply ih h ok.2.2 s
    intro x hx
    obtain ⟨xs,xc⟩ := mem_inter.mp hx
    have hit : x ∈ insert v c.bag := cut (mem_inter.mpr ⟨xs,mem_insert_of_mem xc⟩)
    exact (mem_insert.mp hit).resolve_left (fun eq => ok.1 (eq ▸ xc))
  | forgetV v c ih =>
    apply ih h ok.2 s
    exact fun _ hx => (mem_erase.mp (cut hx)).2
  | introE u v c ih =>
    have sub := ok.2.2.2.2
    rw [order,capacity]
    apply max_le
    · apply le_trans _ (NiceTD.bag_card_le sub)
      apply card_le_card
      apply insert_subset ok.2.1
      apply insert_subset ok.2.2.1
      intro x hx
      obtain ⟨xs,xc⟩ := mem_inter.mp hx
      exact cut (mem_inter.mpr ⟨xs,order_subset (td := c) h sub xc⟩)
    · apply ih h sub
      intro x hx
      obtain ⟨xs,xc⟩ := mem_inter.mp hx
      simp only [mem_insert] at xs
      rcases xs with rfl|rfl|xs
      · exact ok.2.1
      · exact ok.2.2.1
      · exact cut (mem_inter.mpr ⟨xs,xc⟩)
  | join => exact False.elim h

theorem node_identity (h : noJoin td) (ok : td.SubtreeValid G t) :
    td.nodeCount + td.bag.card = 1 + td.introEdges.card + 2 * td.allVerts.card := by
  induction td with
  | leaf => simp [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts]
  | introV v c ih =>
    have fresh : v ∉ c.bag := fun hv => ok.1 (c.bag_subset_allVerts hv)
    specialize ih h ok.2.2
    rw [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts,
      card_insert_of_notMem fresh,card_insert_of_notMem ok.1]
    omega
  | forgetV v c ih =>
    specialize ih h ok.2
    have pos := card_pos.mpr (show c.bag.Nonempty from ⟨v,ok.1⟩)
    rw [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts,card_erase_of_mem ok.1]
    omega
  | introE u v c ih =>
    specialize ih h ok.2.2.2.2
    rw [NiceTD.nodeCount,NiceTD.bag,NiceTD.introEdges,NiceTD.allVerts,
      card_insert_of_notMem ok.2.2.2.1]
    omega
  | join => exact False.elim h

theorem level_zero (h : noJoin td) (a : Input V) (f : V → Fin (t+1)) :
    level (schedule a td f) = 0 := by
  induction td generalizing f with
  | leaf => rfl
  | introV v c ih | forgetV v c ih | introE u v c ih =>
    rw [schedule,level]
    exact ih h _
  | join => exact False.elim h

end Frontier

theorem path_rank (xs : List (V × V)) (a : Input V) (t : ℕ) :
    URMChoice.Postorder.rank (compile (Polynomial.X : Poly) (instructions a t (edgePath xs))) = 0 :=
  (level_eq _).trans (Frontier.level_zero (path_linear xs) a _)

theorem path_nodes_exact {xs : List (V × V)}
    (hn : (xs.map fun r => s(r.1,r.2)).Nodup)
    (he : (↑(xs.map fun r => s(r.1,r.2)).toFinset : Set (Sym2 V)) = G.edgeSet) :
    (edgePath xs).nodeCount = 1 + xs.length + 2 * (Frontier.vertices xs).card := by
  have valid := path_valid hn he
  have id := Frontier.node_identity (path_linear xs) valid.1
  have cover : ∀ e ∈ xs.map (fun r => s(r.1,r.2)), e ∈ G.edgeSet := by
    intro i hi
    rw [← he]
    exact List.mem_toFinset.mpr hi
  have av : (edgePath xs).allVerts = Frontier.vertices xs :=
    (Frontier.correct ∅ xs hn cover (Nat.le_succ _)).2.2
  rw [valid.2.1,card_empty,add_zero,path_edges,List.toFinset_card_of_nodup hn,
    List.length_map,av] at id
  exact id

theorem path_minimal (h : Frontier.noJoin td) (ok : td.RootValid G t) :
    pathWidth (Frontier.order td) ≤ t := by
  have le := Frontier.order_capacity h ok.1 ∅ (by simp)
  unfold pathWidth
  omega

/-- The existential equivalence concerns path width. It does not
bound the work of finding a good order. -/
theorem path_iff :
    (∃ td : NiceTD V, td.RootValid G t ∧ Frontier.noJoin td) ↔
      ∃ xs : List (V × V), (xs.map fun r => s(r.1,r.2)).Nodup ∧
        (↑(xs.map fun r => s(r.1,r.2)).toFinset : Set (Sym2 V)) = G.edgeSet ∧
        pathWidth xs ≤ t := by
  constructor
  · rintro ⟨td,ok,h⟩
    exact ⟨Frontier.order td,Frontier.order_simple h ok.1,
      by rw [Frontier.order_edges h,ok.2.2],path_minimal h ok⟩
  · rintro ⟨xs,hn,he,small⟩
    have cover : ∀ e ∈ xs.map (fun r => s(r.1,r.2)), e ∈ G.edgeSet := by
      intro i hi
      rw [← he]
      exact List.mem_toFinset.mpr hi
    have room : Frontier.capacity ∅ xs ≤ t+1 := by unfold pathWidth at small; omega
    have h := path_valid hn he
    exact ⟨edgePath xs,⟨(Frontier.correct ∅ xs hn cover room).1,h.2⟩,path_linear xs⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.order_build
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.order_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.order_simple
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.order_subset
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.order_capacity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.node_identity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.level_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_rank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_nodes_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_minimal
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_iff
