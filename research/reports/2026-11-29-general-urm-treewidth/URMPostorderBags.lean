import URMPostorderBest

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

open URMTreewidth Finset

/-- A nonempty finite rooted tree with a bag at each node. Start a
node with `single`, then attach any number of child trees to it.
Attaching a child preserves the old root and adds just one tree edge,
between the two roots. There are no edge labels or special node types. -/
inductive Bags (V : Type) where
  | single (s : Finset V)
  | attach (l r : Bags V)

namespace Bags
variable {V : Type} [DecidableEq V] {t : ℕ} {G : SimpleGraph V}
  {d : Bags V} {td : NiceTD V}

def root : Bags V → Finset V
  | .single s => s
  | .attach l _ => l.root

def verts : Bags V → Finset V
  | .single s => s
  | .attach l r => l.verts ∪ r.verts

/-- Running intersection across each tree edge. For a vertex with
occurrences on both sides of the cut, both ends of that edge must
contain it. This is precisely the induction for connected occurrences. -/
def Good (t : ℕ) : Bags V → Prop
  | .single s => s.card ≤ t+1
  | .attach l r => Good t l ∧ Good t r ∧ l.verts ∩ r.verts ⊆ l.root ∩ r.root

def covers : Bags V → Sym2 V → Prop
  | .single s, e => ∃ u ∈ s, ∃ v ∈ s, s(u,v) = e
  | .attach l r, e => l.covers e ∨ r.covers e

def Decomposes (d : Bags V) (G : SimpleGraph V) (t : ℕ) : Prop :=
  Good t d ∧ (∀ v, v ∈ d.verts) ∧ ∀ e ∈ G.edgeSet, d.covers e

theorem root_sub (d : Bags V) : d.root ⊆ d.verts := by
  induction d with
  | single => exact Subset.rfl
  | attach _ _ hl _ => exact hl.trans subset_union_left

theorem root_le (h : Good t d) : d.root.card ≤ t+1 := by
  induction d with
  | single => exact h
  | attach _ _ hl _ => exact hl h.1

theorem single_assign (s : Finset V) (xs : List (Sym2 V))
    (h : ∀ e ∈ xs, (single s).covers e) :
    ∃ q : Shape V, q.Trim ∧ q.edges = xs ∧ q.verts ⊆ s := by
  induction xs with
  | nil => exact ⟨.nil,trivial,rfl,empty_subset _⟩
  | cons e xs ih =>
    obtain ⟨u,hu,v,hv,eq⟩ := h e List.mem_cons_self
    obtain ⟨q,tq,eq',sub⟩ := ih fun i m => h i (List.mem_cons_of_mem _ m)
    refine ⟨Shape.branch (.edge u v) q,Shape.branch_trim trivial tq,?_,?_⟩
    · rw [Shape.branch_edges,eq']
      change s(u,v) :: xs = e :: xs
      rw [eq]
    · rw [Shape.branch_verts,Shape.verts]
      exact union_subset (insert_subset hu (singleton_subset_iff.mpr hv)) sub

/-- Assign each edge to a bag that covers it. When both sides of an
attachment cover the same edge, the left side gets it. The exterior
set need only meet this subtree through its root. -/
theorem assign (h : Good t d) (xs : List (Sym2 V)) (cov : ∀ e ∈ xs, d.covers e) :
    ∃ q : Shape V, q.Trim ∧ q.edges.Perm xs ∧ q.verts ⊆ d.verts ∧
      ∀ s, s ∩ d.verts ⊆ d.root → Shape.capacity s q ≤ t+1 := by
  classical
  induction d generalizing xs with
  | single b =>
    obtain ⟨q,tq,eq,sub⟩ := single_assign b xs cov
    exact ⟨q,tq,by rw [eq],sub,
      fun s _ => (Shape.capacity_le s q).trans ((card_le_card sub).trans h)⟩
  | attach l r hl hr =>
    let p := fun e => decide (l.covers e)
    have cl : ∀ e ∈ xs.filter p, l.covers e := by
      intro e m
      exact of_decide_eq_true (List.mem_filter.mp m).2
    have cr : ∀ e ∈ xs.filter (fun x => !p x), r.covers e := by
      intro e m
      obtain ⟨mem,no⟩ := List.mem_filter.mp m
      have miss : ¬l.covers e := by simpa [p] using no
      exact Or.resolve_left (cov e mem) miss
    obtain ⟨a,ta,pa,sa,ca⟩ := hl h.1 _ cl
    obtain ⟨b,tb,pb,sb,cb⟩ := hr h.2.1 _ cr
    refine ⟨Shape.branch a b,Shape.branch_trim ta tb,?_,?_,?_⟩
    · rw [Shape.branch_edges]
      exact (pa.append pb).trans (List.filter_append_perm p xs)
    · rw [Shape.branch_verts]
      exact union_subset_union sa sb
    intro s cut
    have cross := h.2.2
    have left : s ∩ l.verts ⊆ l.root := fun _ m =>
      cut (mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_left _ (mem_inter.mp m).2⟩)
    have right : s ∩ r.verts ⊆ r.root := by
      intro x m
      obtain ⟨xs,xr⟩ := mem_inter.mp m
      have xl : x ∈ l.root := cut (mem_inter.mpr ⟨xs,mem_union_right _ xr⟩)
      exact (mem_inter.mp (cross (mem_inter.mpr ⟨l.root_sub xl,xr⟩))).2
    apply Shape.branch_fit
    · apply le_trans _ (root_le h.1)
      exact card_le_card (union_subset
        ((inter_subset_inter Subset.rfl (union_subset_union sa sb)).trans cut)
        (((inter_subset_inter sa sb).trans cross).trans inter_subset_left))
    · apply ca
      intro x m
      obtain ⟨xs,xl⟩ := mem_inter.mp m
      rcases mem_union.mp xs with k|k
      · exact left (mem_inter.mpr ⟨k,xl⟩)
      exact (mem_inter.mp (cross (mem_inter.mpr ⟨xl,sb k⟩))).1
    · apply cb
      intro x m
      obtain ⟨xs,xr⟩ := mem_inter.mp m
      rcases mem_union.mp xs with k|k
      · exact right (mem_inter.mpr ⟨k,xr⟩)
      exact (mem_inter.mp (cross (mem_inter.mpr ⟨sa k,xr⟩))).2

theorem to_nice (h : d.Decomposes G t) {xs : List (Sym2 V)}
    (hn : xs.Nodup) (he : (↑xs.toFinset : Set _) = G.edgeSet) :
    ∃ u : NiceTD V, u.RootValid G t ∧
      u.nodeCount ≤ 1 + 5*xs.length + (xs.length-1)*(t+3) := by
  have cov : ∀ e ∈ xs, d.covers e := by
    intro e m
    exact h.2.2 e (by rw [← he]; exact List.mem_toFinset.mpr m)
  obtain ⟨q,trim,perm,_,bound⟩ := assign h.1 xs cov
  have n := perm.nodup_iff.mpr hn
  have e : (↑q.edges.toFinset : Set _) = G.edgeSet := by rw [List.toFinset_eq_of_perm _ _ perm,he]
  have w : q.width ≤ t := by
    have le := bound ∅ (by simp)
    unfold Shape.width
    omega
  have size := Shape.linear_nodes trim n e w
  have len := perm.length_eq
  rw [Shape.edges,List.length_map] at len
  rw [len] at size
  exact ⟨q.tree,Shape.valid_at n e w,size⟩

/-- Read the bags of a nice tree. A join identifies the two equal
root bags by a tree edge. Introducing an edge requires no new bag. -/
def ordinary : NiceTD V → Bags V
  | .leaf => .single ∅
  | .introV v c => .attach (.single (insert v c.bag)) (ordinary c)
  | .forgetV v c => .attach (.single (c.bag.erase v)) (ordinary c)
  | .introE _ _ c => ordinary c
  | .join l r => .attach (ordinary l) (ordinary r)

theorem ordinary_root (td : NiceTD V) : (ordinary td).root = td.bag := by
  induction td <;> simp only [ordinary,root,NiceTD.bag, *]

theorem ordinary_verts (td : NiceTD V) : (ordinary td).verts = td.allVerts := by
  induction td with
  | leaf => rfl
  | introV v c ih =>
    rw [ordinary,verts,verts,ih,insert_union,union_eq_right.mpr c.bag_subset_allVerts,
      NiceTD.allVerts]
  | forgetV v c ih =>
    rw [ordinary,verts,verts,ih,union_eq_right.mpr ((erase_subset _ _).trans c.bag_subset_allVerts),
      NiceTD.allVerts]
  | introE _ _ _ ih => exact ih
  | join l r hl hr => rw [ordinary,verts,hl,hr,NiceTD.allVerts]

theorem ordinary_good (h : td.SubtreeValid G t) : Good t (ordinary td) := by
  induction td with
  | leaf => exact Nat.zero_le _
  | introV v c ih =>
    refine ⟨h.2.1,ih h.2.2,?_⟩
    rw [verts,root,ordinary_verts,ordinary_root]
    refine subset_inter inter_subset_left ?_
    intro x m
    obtain ⟨xs,xc⟩ := mem_inter.mp m
    exact (mem_insert.mp xs).resolve_left (fun eq => h.1 (eq ▸ xc))
  | forgetV v c ih =>
    refine ⟨NiceTD.bag_card_le h,ih h.2,?_⟩
    rw [verts,root,ordinary_verts,ordinary_root]
    exact subset_inter inter_subset_left (inter_subset_left.trans (erase_subset _ _))
  | introE _ _ _ ih => exact ih h.2.2.2.2
  | join l r hl hr =>
    refine ⟨hl h.2.2.2.1,hr h.2.2.2.2,?_⟩
    rw [ordinary_verts,ordinary_verts,ordinary_root,ordinary_root,← h.1,inter_self]
    exact h.2.1

omit [DecidableEq V] in
theorem root_covers (d : Bags V) {u v : V} (hu : u ∈ d.root) (hv : v ∈ d.root) :
    d.covers s(u,v) := by
  induction d with
  | single => exact ⟨u,hu,v,hv,rfl⟩
  | attach _ _ hl _ => exact Or.inl (hl hu hv)

theorem ordinary_covers (h : td.SubtreeValid G t) {e : Sym2 V} (m : e ∈ td.introEdges) :
    (ordinary td).covers e := by
  induction td with
  | leaf => exact (notMem_empty e m).elim
  | introV _ _ ih => exact Or.inr (ih h.2.2 m)
  | forgetV _ _ ih => exact Or.inr (ih h.2 m)
  | introE u v c ih =>
    rcases mem_insert.mp m with rfl|old
    · exact root_covers (ordinary c) (by rw [ordinary_root]; exact h.2.1)
        (by rw [ordinary_root]; exact h.2.2.1)
    exact ih h.2.2.2.2 old
  | join l r hl hr =>
    exact (mem_union.mp m).elim (fun a => Or.inl (hl h.2.2.2.1 a))
      (fun b => Or.inr (hr h.2.2.2.2 b))

/-- Append a singleton bag exactly when this vertex is still absent. -/
def pad (d : Bags V) : List V → Bags V
  | [] => d
  | v :: vs =>
    let u := pad d vs
    if v ∈ u.verts then u else u.attach (.single {v})

theorem pad_ok (h : Good t d) (xs : List V) :
    Good t (pad d xs) ∧ (pad d xs).verts = d.verts ∪ xs.toFinset ∧
    ∀ e, d.covers e → (pad d xs).covers e := by
  induction xs with
  | nil => simp [pad,h]
  | cons v xs ih =>
    obtain ⟨ok,eq,cov⟩ := ih
    simp only [pad,List.toFinset_cons]
    split
    next hit =>
      refine ⟨ok,?_,cov⟩
      rw [union_insert,← eq,insert_eq_of_mem hit]
    next miss =>
      refine ⟨⟨ok,?_,?_⟩,?_,fun e m => Or.inl (cov e m)⟩
      · change ({v} : Finset V).card ≤ t+1
        rw [card_singleton]
        omega
      · intro x m
        obtain ⟨old,new⟩ := mem_inter.mp m
        exact (miss ((mem_singleton.mp new) ▸ old)).elim
      · rw [verts,verts,eq,union_insert,union_singleton]

theorem from_nice [Fintype V] (h : td.RootValid G t) :
    ∃ d : Bags V, d.Decomposes G t := by
  obtain ⟨ok,eq,cov⟩ := pad_ok (ordinary_good h.1) (univ : Finset V).toList
  refine ⟨_,ok,?_,?_⟩
  · intro v
    rw [eq,toList_toFinset]
    exact mem_union_right _ (mem_univ _)
  · intro e m
    apply cov
    apply ordinary_covers h.1
    change e ∈ (↑td.introEdges : Set _)
    rw [h.2.2]
    exact m

theorem nice_iff [Fintype V] :
    (∃ td : NiceTD V, td.RootValid G t) ↔ ∃ d : Bags V, d.Decomposes G t := by
  classical
  constructor
  · rintro ⟨_,h⟩
    exact from_nice h
  · rintro ⟨d,h⟩
    obtain ⟨u,ok,_⟩ := to_nice h (nodup_toList G.edgeFinset)
      (by rw [toList_toFinset,G.coe_edgeFinset])
    exact ⟨u,ok⟩

/-- Thus the exhaustive graph-only minimum measures ordinary treewidth.
No nice decomposition or choice of root is passed to the search. -/
theorem best_iff {p : ℕ} {H : SimpleGraph (BitVec p)} {es : List (Sym2 (BitVec p))}
    (hn : es.Nodup) (he : (↑es.toFinset : Set _) = H.edgeSet) (t : ℕ) :
    (Shape.best es).width ≤ t ↔ ∃ d : Bags (BitVec p), d.Decomposes H t :=
  (Shape.best_le_iff hn he t).trans nice_iff

/-- The usual minimum bag width, in natural numbers. In particular
an edgeless graph has width zero even if its vertex type is empty. -/
noncomputable def treewidth [Fintype V] (G : SimpleGraph V) :=
  sInf {t : ℕ | ∃ d : Bags V, d.Decomposes G t}

theorem best_width {p : ℕ} {H : SimpleGraph (BitVec p)} {es : List (Sym2 (BitVec p))}
    (hn : es.Nodup) (he : (↑es.toFinset : Set _) = H.edgeSet) :
    (Shape.best es).width = treewidth H := by
  unfold treewidth
  symm
  exact IsLeast.csInf_eq ⟨(best_iff hn he _).mp le_rfl,
    fun _ h => (best_iff hn he _).mpr h⟩

end Bags
end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.root_sub
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.root_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.single_assign
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.assign
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.to_nice
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.ordinary_root
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.ordinary_verts
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.ordinary_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.root_covers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.ordinary_covers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.pad_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.from_nice
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.nice_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.best_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Bags.best_width
