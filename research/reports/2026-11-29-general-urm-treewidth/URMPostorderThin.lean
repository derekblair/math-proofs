import URMPostorderSupport

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth Finset

section Decomposition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {td : NiceTD V} {t : ℕ}

/-- In a width-one decomposition a set with two distinct neighbors
per vertex cannot lose any of its vertices at a forget node. Both
neighbors would have to share the child bag with the departing vertex. -/
theorem thin_boundary (P : V → Prop)
    (two : ∀ x, P x → ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ P y ∧ P z)
    (thin : t ≤ 1) (h : td.SubtreeValid G t) {E : Set (Sym2 V)}
    (ctx : td.CtxValid G E)
    (cover : ∀ x y, G.Adj x y → s(x,y) ∈ td.introEdges ∨ s(x,y) ∈ E) :
    ∀ u, P u → u ∈ td.allVerts → u ∈ td.bag := by
  induction td generalizing E with
  | leaf => exact fun _ _ hu => hu
  | introV x c ih =>
    intro u pu hu
    rcases mem_insert.mp hu with rfl|old
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (ih h.2.2 (NiceTD.ctxValid_introV h ctx) cover u pu old)
  | forgetV x c ih =>
    have child := ih h.2 (NiceTD.ctxValid_forgetV ctx) cover
    intro u pu hu
    refine mem_erase.mpr ⟨?_,child u pu hu⟩
    intro eq
    subst x
    obtain ⟨y,z,xy,xz,ne,py,pz⟩ := two _ pu
    have inside (v : V) (av : G.Adj u v) (pv : P v) : v ∈ c.bag := by
      have edge : s(u,v) ∈ c.introEdges :=
        (cover u v av).resolve_right (NiceTD.forgetV_no_outside_edge h ctx v)
      exact child v pv (NiceTD.endpoints_mem_allVerts h.2 edge).2
    have sub : ({u,y,z} : Finset V) ⊆ c.bag :=
      insert_subset_iff.mpr ⟨h.1,insert_subset_iff.mpr
        ⟨inside y xy py,singleton_subset_iff.mpr (inside z xz pz)⟩⟩
    have size : ({u,y,z} : Finset V).card = 3 := by
      have fresh : u ∉ ({y,z} : Finset V) := by simp [G.ne_of_adj xy,G.ne_of_adj xz]
      have diff : y ∉ ({z} : Finset V) := by simp [ne]
      rw [card_insert_of_notMem fresh,card_insert_of_notMem diff,card_singleton]
    have bound := (card_le_card sub).trans (NiceTD.bag_card_le h.2)
    omega
  | introE x y c ih =>
    refine ih h.2.2.2.2 (NiceTD.ctxValid_introE h ctx) ?_
    intro u v uv
    rcases cover u v uv with here|out
    · rcases mem_insert.mp here with eq|old
      · exact .inr (Set.mem_insert_iff.mpr (.inl eq))
      · exact .inl old
    · exact .inr (Set.mem_insert_iff.mpr (.inr out))
  | join l r left right =>
    intro u pu hu
    rcases mem_union.mp hu with hl|hr
    · refine left h.2.2.2.1 (NiceTD.ctxValid_join_left h ctx) ?_ u pu hl
      intro x y xy
      rcases cover x y xy with here|out
      · rcases mem_union.mp here with a|b
        · exact .inl a
        · exact .inr (.inr b)
      · exact .inr (.inl out)
    · change u ∈ l.bag
      rw [h.1]
      refine right h.2.2.2.2 (NiceTD.ctxValid_join_right h ctx) ?_ u pu hr
      intro x y xy
      rcases cover x y xy with here|out
      · rcases mem_union.mp here with a|b
        · exact .inr (.inr a)
        · exact .inl b
      · exact .inr (.inl out)

theorem thin_empty (thin : t ≤ 1) (h : td.RootValid G t) (P : V → Prop)
    (two : ∀ x, P x → ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ P y ∧ P z) :
    ∀ x, ¬ P x := by
  have edge (x y : V) (xy : G.Adj x y) : s(x,y) ∈ td.introEdges := by
    change s(x,y) ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact G.mem_edgeSet.mpr xy
  intro x px
  obtain ⟨y,_,xy,_⟩ := two x px
  have mem := thin_boundary P two thin h.1 (NiceTD.ctxValid_root h)
    (fun u v uv => .inl (edge u v uv)) x px
    (NiceTD.endpoints_mem_allVerts h.1 (edge x y xy)).1
  rw [h.2.1] at mem
  exact notMem_empty x mem

/-- Two perfect matchings of the same induced endpoint graph agree.
If they differed, every endpoint of a first-only edge would have two
distinct neighbors among those endpoints, one from each matching. -/
theorem thin_unique [Fintype V] (thin : t ≤ 1) (h : td.RootValid G t)
    {M : Finset (Sym2 V)} (hm : IsMatching G M) : IsUniquelyRestricted G M := by
  refine ⟨hm,?_⟩
  intro N hn
  let P := fun x : V => ∃ y, s(x,y) ∈ M ∧ s(x,y) ∉ N
  have two : ∀ x, P x → ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ P y ∧ P z := by
    rintro x ⟨y,hxy,miss⟩
    have hx : x ∈ satVerts N := by
      rw [hn.2]
      exact mem_satVerts.mpr ⟨_,hxy,by simp⟩
    obtain ⟨z,hxz,_⟩ := hn.1.exists_partner hx
    have ne : y ≠ z := by rintro rfl; exact miss hxz
    refine ⟨y,z,hm.adj hxy,hn.1.adj hxz,ne,⟨x,?_⟩,?_⟩
    · rw [Sym2.eq_swap]
      exact ⟨hxy,miss⟩
    · have hz : z ∈ satVerts M := by
        rw [← hn.2]
        exact mem_satVerts.mpr ⟨_,hxz,by simp⟩
      obtain ⟨u,hzu,_⟩ := hm.exists_partner hz
      refine ⟨u,hzu,?_⟩
      intro hit
      have ux := hn.1.partner_unique hit (show s(z,x) ∈ N by rw [Sym2.eq_swap]; exact hxz)
      subst u
      exact ne (hm.partner_unique hxy (by rw [Sym2.eq_swap]; exact hzu))
  have sub : M ⊆ N := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      by_contra miss
      exact thin_empty thin h P two x ⟨y,he,miss⟩
  have size := hn.1.card_satVerts
  rw [hn.2,hm.card_satVerts] at size
  exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm

end Decomposition

variable {s : Source} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}
    {z : Answer} {w : ℤ} {c : ℕ → ℤ}

/-- Soundness at width at most one. Even a vanishing polynomial has
an attaining uniquely restricted matching when the flag is set. Each
nonzero degree also has a witness of that exact size. -/
theorem Histories.thin_sound (hist : Histories s G a z) (h : Admissible s G a)
    (thin : s.t ≤ 1) (req : (↑a.required : Set (Sym2 (BitVec s.p))) ⊆ G.edgeSet)
    (present : z = some (w,c)) :
    (∃ M, IsUniquelyRestricted G M ∧ a.required ⊆ M ∧ M ⊆ a.allowed ∧
      signedWeight a.weight M = w) ∧
    ∀ i, c i ≠ 0 → ∃ M, IsUniquelyRestricted G M ∧ a.required ⊆ M ∧ M ⊆ a.allowed ∧
      signedWeight a.weight M = w ∧ M.card = i := by
  obtain ⟨M,hm,rest⟩ := (hist.2 w c present).2.2.2 req
  refine ⟨⟨M,thin_unique thin h.valid hm,rest⟩,?_⟩
  intro i nz
  obtain ⟨N,hn,more⟩ := hist.support h req present nz
  exact ⟨N,thin_unique thin h.valid hn,more⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.thin_boundary
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.thin_empty
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.thin_unique
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Histories.thin_sound
