import MathProofs.Erdos151.RamseyExit

/-! A forbidden independent set at order twenty. Delete a high
vertex and an opposite pair in the middle square. The two remaining
matching edges on the other side cannot both be blocked by a marked
and an unmarked vertex in the first cluster. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {x y i j v w a b : V}

theorem Floor20.last_three (h : Floor20 G S) (g : Gap G S x y) (u : w ∈ tops G S)
    (v' : v ∈ tops G S) (a' : a ∈ tops G S) (b' : b ∈ tops G S)
    (vw : v ≠ w) (aw : a ≠ w) (bw : b ≠ w) :
    Thin G (leftOver G S x y v ∪ (leftOver G S x y a ∪ leftOver G S x y b)) 3 := by
  have mw := (mem_filter.mp u).1
  have mx : x ∈ dual G S w := mem_dual.mpr ⟨(h.middle_info g.left).1,
    fun e => (mem_middle.mp g.left).2.1 (e.symm ▸ u),(h.middle_info g.left).2.2 w u⟩
  have my : y ∈ dual G (dual G S w) x := mem_dual.mpr ⟨mem_dual.mpr
    ⟨(h.middle_info g.right).1,fun e => (mem_middle.mp g.right).2.1 (e.symm ▸ u),
      (h.middle_info g.right).2.2 w u⟩,g.ne.symm,g.no⟩
  have sub {r} (t : r ∈ tops G S) (d : r ≠ w) :
      leftOver G S x y r ⊆ dual G (dual G (dual G S w) x) y := by
    intro z m
    obtain ⟨p,q⟩ := mem_filter.mp m
    have dis := disjoint_left.mp (cluster_middle t) p
    have zx : z ≠ x := fun e => dis (e.symm ▸ g.left)
    have zy : z ≠ y := fun e => dis (e.symm ▸ g.right)
    exact mem_dual.mpr ⟨mem_dual.mpr ⟨mem_dual.mpr ⟨cluster_sub _ _ _ p,h.off u t d.symm p⟩,
      zx,fun e => q (.inl e)⟩,zy,fun e => q (.inr e)⟩
  exact (((h.thin.away mw).away mx).away my).restrict
    (union_subset (sub v' vw) (union_subset (sub a' aw) (sub b' bw)))

theorem Floor20.impossible (h : Floor20 G S) : False := by
  obtain ⟨i,mi,many⟩ := h.free_slot
  obtain ⟨s,dark⟩ := mem_sdiff.mp mi
  obtain ⟨v,u,m⟩ := mem_biUnion.mp s
  obtain ⟨w,p⟩ := h.mate u
  obtain ⟨a,r,b,t,ab,no,av,aw,bv,bw,_⟩ := h.others u p.right p.ne p.no
  have q : Opp G S a b := ⟨r,t,ab,no⟩
  obtain ⟨x,y,g,j,n,bright,away⟩ := h.select_two u
  have diff : i ≠ j := by
    rintro rfl
    exact dark (mem_filter.mpr ⟨s,bright⟩)
  have inI : ({i,j} : Finset V) ⊆ leftOver G S x y v :=
    insert_subset (mem_filter.mpr ⟨m,fun hit => dark (mem_filter.mpr ⟨s,Hit.marked g hit⟩)⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨n,away⟩))
  have sub (z) : leftOver G S x y z ⊆ cluster G S z := filter_subset _ _
  have ci := inI.trans (sub v)
  have last := h.last_three g p.right u r t p.ne aw bw
  obtain ⟨z,l,k,f,e,⟨z',iz,ez⟩,⟨k',ik,ek⟩⟩ := last.force_pair
    (subset_union_left.trans subset_union_right) (subset_union_right.trans subset_union_right)
    (inI.trans subset_union_left) ((h.ind r).subset (sub a)) ((h.ind t).subset (sub b))
    ((h.ind u).subset ci) (((h.dis r t ab).mono_left (sub a)).mono_right (sub b))
    (((h.dis r u av).mono_left (sub a)).mono_right ci)
    (((h.dis t u bv).mono_left (sub b)).mono_right ci)
    (h.left_matching q g) (h.left_matching q.flip g)
    (by rw [h.left_two r g,card_pair_eq_two_iff.mpr diff]; decide)
  have za := sub a l
  have kb := sub b f
  have nz : ¬ G.Adj z' k := h.thin.tf (cluster_sub _ _ _ za)
    (cluster_sub _ _ _ (ci iz)) (cluster_sub _ _ _ kb) ez.symm e
  simp only [mem_insert,mem_singleton] at iz ik
  rcases iz with rfl|rfl <;> rcases ik with rfl|rfl
  · exact nz ek
  · exact h.to_unmarked p n bright t bw kb ek
      (h.mark_across q za kb e (h.to_mark p m dark many r av aw za ez))
  · exact h.to_unmarked p n bright r aw za ez
      (h.mark_across q.flip kb za e.symm (h.to_mark p m dark many t bv bw kb ek))
  · exact nz ek

theorem Thin.fortythree_edges (h : Thin G S 6) (n : S.card = 20) : 86 ≤ mass G S := by
  have b := (edge_bounds 6 (by decide) h).2
  rw [n] at b
  change 84 ≤ mass G S at b
  obtain ⟨_,eq⟩ := mass_even G S
  by_contra! low
  exact Floor20.impossible ⟨h,n,by omega⟩

theorem Thin.seventy_edges (h : Thin G S 7) (n : S.card = 26) : 140 ≤ mass G S := by
  have b := (edge_bounds 7 (by decide) h).2
  rw [n] at b
  change 138 ≤ mass G S at b
  obtain ⟨_,eq⟩ := mass_even G S
  by_contra! low
  obtain ⟨T,s,d,k⟩ := h.descent26 n (by omega)
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨size,count,_⟩ := k z m
  have := (h.away (s m)).fortythree_edges size
  omega

theorem Thin.no118 (h : Thin G S 8) (n : S.card = 34) : 238 ≤ mass G S := by
  have b := (edge_bounds 8 (by decide) h).2
  rw [n] at b
  change 236 ≤ mass G S at b
  obtain ⟨_,eq⟩ := mass_even G S
  by_contra! low
  obtain ⟨T,s,d,k⟩ := h.descent34 n (by omega)
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨size,count,_⟩ := k z m
  have := (h.away (s m)).seventy_edges size
  omega

end Erdos151
