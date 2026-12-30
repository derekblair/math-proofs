import URMPostorderBridge

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape
open URMTreewidth Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {q : Shape V}

/-- The child starts with its own share of the junction. Raise both
children to the same bag, join, then discard all vertices which are
internal to this fork. -/
def merge (s : Finset V) (l r : Shape V) (a b : NiceTD V) :=
  let j := junction s l.verts r.verts
  let xs := (fork l r).pick j
  trimBag (.join (extend a xs) (extend b xs)) ((fork l r).pick (j \ s))

def build : Finset V → Shape V → NiceTD V
  | _, .nil => .leaf
  | s, .edge u v => Frontier.build s [(u,v)]
  | s, .fork l r =>
    merge s l r (build (s ∪ r.verts) l) (build (s ∪ l.verts) r)

def tree (q : Shape V) := build ∅ q

theorem build_edges (s : Finset V) (q : Shape V) :
    (build s q).introEdges = q.edges.toFinset := by
  induction q generalizing s with
  | nil => rfl
  | edge u v => exact Frontier.edges [(u,v)] s
  | fork l r hl hr =>
    simp only [build,merge,trimBag_edges,NiceTD.introEdges,extend_edges,hl,hr,
      fork_edges,List.toFinset_append]

/-- The root bag remembers exactly those vertices needed outside.
The subtree still uses only its own endpoints, so introduction at
the next junction is fresh whenever the endpoint is missing. -/
def Fits (G : SimpleGraph V) (t : ℕ) (s : Finset V) (q : Shape V) (d : NiceTD V) : Prop :=
  d.SubtreeValid G t ∧ d.bag = s ∩ q.verts ∧ d.allVerts = q.verts

theorem merge_ok {s : Finset V} {l r : Shape V} {a b : NiceTD V}
    (ha : Fits G t (s ∪ r.verts) l a) (hb : Fits G t (s ∪ l.verts) r b)
    (dis : Disjoint a.introEdges b.introEdges)
    (room : (junction s l.verts r.verts).card ≤ t+1) :
    Fits G t s (fork l r) (merge s l r a b) := by
  let j := junction s l.verts r.verts
  let xs := (fork l r).pick j
  let c := (extend a xs).join (extend b xs)
  have sub : j ⊆ (fork l r).verts :=
    union_subset inter_subset_right (inter_subset_left.trans subset_union_left)
  have left : a.bag = j ∩ a.allVerts := by
    rw [ha.2.1,ha.2.2]
    ext x
    simp only [j,junction,mem_union,mem_inter]
    tauto
  have right : b.bag = j ∩ b.allVerts := by
    rw [hb.2.1,hb.2.2]
    ext x
    simp only [j,junction,mem_union,mem_inter]
    tauto
  obtain ⟨oa,ba,va⟩ := bridge ha.1 sub left room
  obtain ⟨ob,bb,vb⟩ := bridge hb.1 sub right room
  have ok : c.SubtreeValid G t := by
    refine ⟨ba.trans bb.symm,?_,?_,oa,ob⟩
    · change (extend a xs).allVerts ∩ (extend b xs).allVerts ⊆ (extend a xs).bag
      unfold xs
      rw [va,vb,ha.2.2,hb.2.2,ba]
      intro x hx
      rcases mem_inter.mp hx with ⟨hx,hy⟩
      rcases mem_union.mp hx with h|h
      · exact h
      rcases mem_union.mp hy with k|k
      · exact k
      exact mem_union_right _ (mem_inter.mpr ⟨h,k⟩)
    · change Disjoint (extend a xs).introEdges (extend b xs).introEdges
      rw [extend_edges,extend_edges]
      exact dis
  have bag : c.bag = j := ba
  have all : c.allVerts = (fork l r).verts := by
    simp only [c,xs,NiceTD.allVerts,va,vb,ha.2.2,hb.2.2,verts]
    ext x
    simp only [j,junction,mem_union,mem_inter]
    tauto
  have sub' : j \ s ⊆ (fork l r).verts := sdiff_subset.trans sub
  obtain ⟨valid,cut,used⟩ := trimBag_ok ok ((fork l r).pick (j \ s))
  refine ⟨valid,cut.trans ?_,used.trans all⟩
  rw [bag,pick_set sub',verts]
  ext x
  simp only [j,junction,mem_sdiff,mem_union,mem_inter]
  tauto

theorem correct (s : Finset V) (q : Shape V)
    (hn : q.edges.Nodup) (he : ∀ e ∈ q.edges, e ∈ G.edgeSet)
    (room : capacity s q ≤ t+1) : Fits G t s q (build s q) := by
  induction q generalizing s with
  | nil => exact ⟨trivial,by simp [build,NiceTD.bag,verts],rfl⟩
  | edge u v =>
    have small : Frontier.capacity s [(u,v)] ≤ t+1 := by
      simpa [Frontier.capacity,Frontier.live,Frontier.vertices,capacity] using room
    simpa [Fits,build,verts,Frontier.vertices] using
      (Frontier.correct s [(u,v)] hn he small)
  | fork l r hl hr =>
    rw [fork_edges,List.nodup_append'] at hn
    rw [fork_edges] at he
    rw [capacity,max_le_iff,max_le_iff] at room
    rw [build]
    refine merge_ok
      (hl _ hn.1 (fun e m => he e (List.mem_append.mpr (.inl m))) room.2.1)
      (hr _ hn.2.1 (fun e m => he e (List.mem_append.mpr (.inr m))) room.2.2) ?_ room.1
    rw [build_edges,build_edges]
    exact disjoint_left.mpr fun _ x y =>
      hn.2.2 (List.mem_toFinset.mp x) (List.mem_toFinset.mp y)

theorem valid_at (hn : q.edges.Nodup) (he : (↑q.edges.toFinset : Set (Sym2 V)) = G.edgeSet)
    (h : q.width ≤ t) : q.tree.RootValid G t := by
  have cover : ∀ e ∈ q.edges, e ∈ G.edgeSet := by
    intro e m
    rw [← he]
    exact List.mem_toFinset.mpr m
  have room : capacity ∅ q ≤ t+1 := by unfold width at h; omega
  obtain ⟨ok,bag,_⟩ := correct ∅ q hn cover room
  exact ⟨ok,by simpa only [tree,empty_inter] using bag,by rw [tree,build_edges,he]⟩

theorem valid (hn : q.edges.Nodup) (he : (↑q.edges.toFinset : Set (Sym2 V)) = G.edgeSet) :
    q.tree.RootValid G q.width := valid_at hn he le_rfl

/-- Taking the minimum over *trimmed* edge shapes loses no width,
even if the original decomposition had edgeless subtrees. -/
theorem shape_iff :
    (∃ d : NiceTD V, d.RootValid G t) ↔
      ∃ q : Shape V, q.Trim ∧ q.edges.Nodup ∧
        (↑q.edges.toFinset : Set (Sym2 V)) = G.edgeSet ∧ q.width ≤ t := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨erase d,erase_trim d,erase_simple h.1,by rw [erase_edges,h.2.2],minimal h⟩
  · rintro ⟨q,_,hn,he,hw⟩
    exact ⟨q.tree,valid_at hn he hw⟩

theorem merge_nodes (s : Finset V) (l r : Shape V) (a b : NiceTD V) :
    (merge s l r a b).nodeCount ≤
      a.nodeCount + b.nodeCount + 1 + 6*(l.rows.length + r.rows.length) := by
  let j := junction s l.verts r.verts
  let xs := (fork l r).pick j
  have len : xs.length ≤ 2*(l.rows.length+r.rows.length) := by
    simpa only [rows,List.length_append] using pick_length (fork l r) j
  have len' := pick_length (fork l r) (j \ s)
  rw [rows,List.length_append] at len'
  have lft := extend_nodes a xs
  have rgt := extend_nodes b xs
  apply (trimBag_nodes ((extend a xs).join (extend b xs)) ((fork l r).pick (j \ s))).trans
  rw [NiceTD.nodeCount]
  omega

theorem nonempty_rows (h : q.Trim) (ne : q ≠ .nil) : 1 ≤ q.rows.length := by
  induction q with
  | nil => contradiction
  | edge => exact le_rfl
  | fork l r hl _ =>
    rw [rows,List.length_append]
    exact (hl h.2.2.1 h.1).trans (Nat.le_add_right _ _)

theorem build_nodes (s : Finset V) (q : Shape V) (h : q.Trim) :
    (build s q).nodeCount ≤ 20*q.rows.length^2 + 1 := by
  induction q generalizing s with
  | nil => simp [build,NiceTD.nodeCount,rows]
  | edge u v => exact (Frontier.nodes [(u,v)] s).trans (by simp [rows])
  | fork l r hl hr =>
    rw [build,rows,List.length_append]
    refine (merge_nodes _ _ _ _ _).trans ?_
    specialize hl (s ∪ r.verts) h.2.2.1
    specialize hr (s ∪ l.verts) h.2.2.2
    have a := nonempty_rows h.2.2.1 h.1
    have b := nonempty_rows h.2.2.2 h.2.1
    have ab := le_mul_of_one_le_right (Nat.zero_le l.rows.length) b
    have ba := le_mul_of_one_le_left (Nat.zero_le r.rows.length) a
    nlinarith

theorem nodes (q : Shape V) (h : q.Trim) : q.tree.nodeCount ≤ 20*q.rows.length^2 + 1 :=
  build_nodes ∅ q h

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.build_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.merge_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.correct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.valid_at
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.shape_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.merge_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.nonempty_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.build_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.nodes
