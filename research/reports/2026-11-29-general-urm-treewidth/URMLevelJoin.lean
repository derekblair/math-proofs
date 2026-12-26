import URMLevelFrame

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x y : Point (t+1)} {p q : Ranks V} {u v : V}

/-- An actual accepted numbered branch with any of its full paths.
Glue on labelled vertices only after both sets of pins are aligned. -/
theorem build_join (h : (NiceTD.join l r).SubtreeValid G t) (fit : InjectiveOnBag l.bag f)
    (a : Ready M l f x.1.state.2.2) (d : Ready M r f y.1.state.2.2)
    (fr : Frame M l f x p) (gr : Frame M r f y q)
    (c : ↥(RowJoin.orders x.1.state.2.2 y.1.state.2.2))
    (g : Profile → Point (t+1)) (hg : joinEmit x.1 y.1 c = some g)
    (w : Weft) (hw : w ∈ weave x.2 y.2) (test : seen w = RowJoin.visibleMerge _ _ c) :
    ∃ s, ((Frame M (.join l r) f (g (bits w)) s ∧ Same (Graph.ground M l) p s) ∧
      Same (Graph.ground M r) q s) ∧
      splitAt (Graph.ground M l) (Graph.ground M r) s = w.map direction := by
  obtain ⟨φ,rep,m⟩ := fr
  obtain ⟨ψ,other,n⟩ := gr
  unfold joinEmit at hg
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hg
  let X := x.1.state.2.2
  let Y := y.1.state.2.2
  let L := RowJoin.leftValues X Y c
  let R := RowJoin.rightValues X Y c
  obtain ⟨α,β,θ,left,right,shape,marks⟩ :=
    place rep.origin other.origin m n hw (L := L) (R := R) test
  have fit' : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
  rw [shift_reads] at left right
  obtain ⟨_,ok,_,hl,hr⟩ := mem_filter.mp c.property
  have pl := match_pins X X.1 rfl Sum.inl c.val hl (φ.trans α) θ left
  have pr := match_pins Y X.1 (funext fun i => (ok i).2.1.symm) Sum.inr c.val hr (ψ.trans β) θ right
  have u := rep.shift fit α
  have v := other.shift fit' β
  have agree (i) (hi : i ∈ Graph.ground M l) (hj : i ∈ Graph.ground M r) :
      α (p i) = β (q i) := by
    have bag := h.2.1 (mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩)
    have sat := (mem_inter.mp hi).2
    have bit := (a.active i bag).mpr sat
    have equal : scale (φ.trans α) (vertexRank X (f i)) =
        scale (ψ.trans β) (vertexRank Y (f i)) :=
      (pl (.inl ⟨f i,bit⟩)).trans (pr (.inl ⟨f i,bit⟩)).symm
    exact (u.ranks _ (mem_inter.mpr ⟨bag,sat⟩)).symm.trans
      (equal.trans (v.ranks _ (mem_inter.mpr ⟨h.1 ▸ bag,sat⟩)))
  obtain ⟨s,sl,sr⟩ := patch _ _ p q α β agree
  have lrep := u.replace (σ := s) h.2.2.2.1 (fun i hi => (sl i hi).symm)
  have rrep := v.replace (σ := s) h.2.2.2.2 (fun i hi => (sr i hi).symm)
  obtain ⟨η,parent,vals⟩ := (join_step h a d lrep rrep c θ pl pr).2 z hz
  have sub : (L ∪ R).image (scale θ) ⊆
      (Graph.ground M l).image s ∪ (Graph.ground M r).image s := by
    rw [image_union,left,right]
    exact union_subset_union lrep.origin rrep.origin
  rw [moved_image α sl,moved_image β sr] at shape marks
  refine ⟨s,⟨⟨⟨η,parent,?_⟩,same_move α sl⟩,same_move β sr⟩,shape⟩
  change mask ((Graph.ground M (.join l r)).image s) (readRanks (canonical z.2.2.1) η) =
    project (bits w) (retained (L ∪ R) (RowJoin.remaining X Y c))
  rw [vals,ground_join,image_union,← marks,erase_mask θ sub (RowJoin.projection X Y c hz).subset]

theorem join_book (h : (NiceTD.join l r).SubtreeValid G t) (fit : InjectiveOnBag l.bag f)
    (a : Ready M l f x.1.state.2.2) (d : Ready M r f y.1.state.2.2)
    (lc : Covers l.bag f (M ∩ l.introEdges) x.1.state.2.2.2.1)
    (rc : Covers r.bag f (M ∩ r.introEdges) y.1.state.2.2.2.1)
    (fr : Frame M l f x p) (gr : Frame M r f y q) :
    Book (Graph.ground M (.join l r))
      (fun s => (IsRankCert G M s ∧ Same (Graph.ground M l) p s) ∧ Same (Graph.ground M r) q s)
      (fun z s => (Frame M (.join l r) f z s ∧ Same (Graph.ground M l) p s) ∧
        Same (Graph.ground M r) q s) (cross x y) := by
  let X := x.1.state.2.2
  let Y := y.1.state.2.2
  have nd : (joinCodes X Y).Nodup := by
    unfold joinCodes enumerate
    apply Finset.sort_nodup
  rw [ground_join]
  refine Book.choices (A := Graph.ground M l) (B := Graph.ground M r)
    subset_union_left subset_union_right x.2 y.2 (joinCodes X Y) nd
    (RowJoin.visibleMerge X Y) (join_inj X Y) (joinEmit x.1 y.1) ?_ ?_
    (build_join h fit a d fr gr)
  · exact fun _ _ _ i j => same_union (i.1.2.symm.trans j.1.2) (i.2.symm.trans j.2)
  · rintro s ⟨⟨cert,ls⟩,rs⟩
    have fit' : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
    obtain ⟨φ,rep,m⟩ := fr.relabel h.2.2.2.1 fit ls
    obtain ⟨ψ,other,n⟩ := gr.relabel h.2.2.2.2 fit' rs
    have ok := a.compatible d h fit lc rc cert.1
    have eq (i) (hi : X.1 i = true) :
        scale φ (vertexRank X i) = scale ψ (vertexRank Y i) := by
      obtain ⟨v,rfl⟩ := a.cover _ hi
      have mem : v.val ∈ Graph.boundary M r := by
        rw [Graph.boundary,← h.1]
        exact v.property
      exact (rep.ranks _ v.property).trans (other.ranks _ mem).symm
    obtain ⟨c,θ,pl,pr⟩ := join_code X Y φ ψ ok eq
    have live := (join_step h a d rep other c θ pl pr).1.mpr (cert_safe cert h)
    obtain ⟨z,hz⟩ := present_option live
    refine ⟨c,by simp only [joinCodes,enumerate,mem_sort,mem_attach],?_,?_⟩
    · unfold joinEmit
      dsimp only
      rw [hz] <;> rfl
    · have left := code_values X _ rfl Sum.inl c.val φ θ pl
      have right := code_values Y X.1 (funext fun i => (ok i).2.1.symm) Sum.inr c.val ψ θ pr
      exact read_route rep.origin other.origin m n θ left right

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.build_join
#print axioms URMForestLift.Reduction.Cut.Census.join_book
