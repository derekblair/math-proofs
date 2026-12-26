
import StripCentreScalar
open Finset GraphClassRows
namespace WindowStructure
open Classical
variable {n : ℕ}
noncomputable def inducedAdj (A : Fin n→Fin n→Bool) (W : Finset (Fin n)) (x y : Fin n) : Bool :=
  if x∈W ∧ y∈W then A x y else false

theorem inducedAdj_true {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {x y : Fin n} :
    inducedAdj A W x y=true ↔ x∈W ∧ y∈W ∧ A x y=true := by
  unfold inducedAdj
  split <;> simp_all

theorem inducedAdj_symm {A : Fin n→Fin n→Bool} {W : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) : ∀ x y,inducedAdj A W x y=inducedAdj A W y x := by
  intro x y
  unfold inducedAdj
  by_cases hx : x∈W <;> by_cases hy : y∈W <;> simp [hx,hy,hs x y]

theorem inducedAdj_loop {A : Fin n→Fin n→Bool} {W : Finset (Fin n)}
    (hl : ∀ x,A x x=false) : ∀ x,inducedAdj A W x x=false := by
  intro x; simp [inducedAdj,hl]

theorem inducedReach_mem {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {z q v : Fin n}
    (hq : q∈W) (h : AvoidReach (inducedAdj A W) z q v) : v∈W := by
  unfold AvoidReach at h
  induction h with
  | refl => exact hq
  | @tail x y hxy hstep ih => exact (inducedAdj_true.mp hstep.2.2).2.1

theorem inducedComp_subset {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {z q : Fin n}
    (hq : q∈W) : comp (inducedAdj A W) z q⊆W.erase z := by
  intro v hv
  obtain ⟨hvz,hqv⟩:=comp_mem.mp hv
  exact mem_erase.mpr ⟨hvz,inducedReach_mem hq hqv⟩

theorem centre_component_partition {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) :
    let J:=inducedAdj A W
    let Q:=roots J z W
    let C:=comp J z
    Q.biUnion C=W.erase z ∧ (↑Q : Set (Fin n)).PairwiseDisjoint C := by
  classical
  dsimp only
  let J:=inducedAdj A W
  let Q:=roots J z W
  let C:=comp J z
  have hj:=inducedAdj_symm (W:=W) hs
  have hsub : ∀ q∈Q,C q⊆W.erase z := by
    intro q hq
    exact inducedComp_subset (mem_erase.mp (mem_filter.mp hq).1).2
  have hpart:=root_partition (A:=J) (b:=z) (S:=W) (T:=W.erase z) hj (erase_subset _ _) (by simp)
  dsimp only at hpart
  have heq : Q.biUnion C=Q.biUnion (fun q=>W.erase z∩C q) := by
    apply biUnion_congr rfl
    intro q hq
    exact (inter_eq_right.mpr (hsub q hq)).symm
  refine ⟨heq.trans hpart.1.symm,?_⟩
  intro x hx y hy hne
  change Disjoint (C x) (C y)
  rw [←inter_eq_right.mpr (hsub x hx),←inter_eq_right.mpr (hsub y hy)]
  exact hpart.2 hx hy hne

theorem inducedInsideEdges {A : Fin n→Fin n→Bool} {W S : Finset (Fin n)} (hS : S⊆W) :
    insideEdges (inducedAdj A W) S=insideEdges A S := by
  ext e
  simp only [insideEdges,mem_filter,edgeSet,mem_univ,true_and]
  constructor
  · intro ⟨⟨he,ha⟩,h1,h2⟩
    exact ⟨⟨he,(inducedAdj_true.mp ha).2.2⟩,h1,h2⟩
  · intro ⟨⟨he,ha⟩,h1,h2⟩
    exact ⟨⟨he,inducedAdj_true.mpr ⟨hS h1,hS h2,ha⟩⟩,h1,h2⟩

theorem centre_component_size {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {z q : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hq : q∈roots (inducedAdj A W) z W) :
    (comp (inducedAdj A W) z q).card≤(insideEdges A (comp (inducedAdj A W) z q)).card+1 := by
  classical
  let J:=inducedAdj A W
  let C:=comp J z q
  have hq' := mem_erase.mp (mem_filter.mp hq).1
  have hqC : q∈C := comp_mem.mpr ⟨hq'.1,Relation.ReflTransGen.refl⟩
  have hpos := card_pos.mpr ⟨q,hqC⟩
  have hE : C.card-1≤(insideEdges J C).card := by
    rw [←reindex_edges (G:=J)]
    exact connected_edges_lower (by omega) (reindex_connected (inducedAdj_symm hs) (inducedAdj_loop hl))
  rw [inducedInsideEdges (subset_trans (inducedComp_subset hq'.2) (erase_subset _ _))] at hE
  change C.card-1≤(insideEdges A C).card at hE
  change C.card≤(insideEdges A C).card+1
  omega
#print axioms centre_component_partition
#print axioms inducedInsideEdges
#print axioms centre_component_size

theorem centre_component_edges {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {z : Fin n}
    (hs : ∀ x y,A x y=A y x) :
    let J:=inducedAdj A W
    let Q:=roots J z W
    let C:=comp J z
    ∑ q∈Q,(insideEdges A (C q)).card=(insideEdges A (W.erase z)).card := by
  classical
  dsimp only
  let J:=inducedAdj A W
  let Q:=roots J z W
  let C:=comp J z
  let E:=fun q=>insideEdges A (C q)
  have hp:=centre_component_partition (W:=W) (z:=z) hs
  change Q.biUnion C=W.erase z ∧ (↑Q:Set (Fin n)).PairwiseDisjoint C at hp
  have hsub : ∀ q∈Q,C q⊆W.erase z := by
    intro q hq
    exact inducedComp_subset (mem_erase.mp (mem_filter.mp hq).1).2
  have hd : (↑Q:Set (Fin n)).PairwiseDisjoint E := by
    intro x hx y hy hxy
    change Disjoint (E x) (E y)
    rw [Finset.disjoint_left]
    intro e he he'
    exact Finset.disjoint_left.mp (hp.2 hx hy hxy) (mem_filter.mp he).2.1 (mem_filter.mp he').2.1
  have hEq : Q.biUnion E=insideEdges A (W.erase z) := by
    ext e
    constructor
    · intro he
      obtain ⟨q,hq,hqE⟩:=mem_biUnion.mp he
      obtain ⟨he0,h1,h2⟩:=mem_filter.mp hqE
      exact mem_filter.mpr ⟨he0,hsub q hq h1,hsub q hq h2⟩
    · intro he
      obtain ⟨he0,h1,h2⟩:=mem_filter.mp he
      rw [←hp.1] at h1
      obtain ⟨q,hq,h1q⟩:=mem_biUnion.mp h1
      have h1w:= (mem_erase.mp (hsub q hq h1q)).2
      have h2w:= (mem_erase.mp h2).2
      have heA: A e.1 e.2=true := (mem_filter.mp he0).2.2
      have heJ: J e.1 e.2=true := inducedAdj_true.mpr ⟨h1w,h2w,heA⟩
      have h2q : e.2∈C q := comp_mem.mpr ⟨(mem_erase.mp h2).1,component_neighbor (comp_mem.mp h1q).2 (comp_mem.mp h1q).1 (mem_erase.mp h2).1 heJ⟩
      exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨he0,h1q,h2q⟩⟩
  change ∑ q∈Q,(E q).card=_
  rw [←hEq,card_biUnion hd]

theorem centre_far_near_component {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {z q v y : Fin n}
    (hs : ∀ x y,A x y=A y x) (hq : q∈W)
    (hv : v∈comp (inducedAdj A W) z q) (hfar : v∉closedNbrW A W z)
    (hy : y∈W.erase z) (hn : stripNear A W v y) :
    y∈comp (inducedAdj A W) z q := by
  classical
  have hvw := mem_erase.mp (inducedComp_subset hq hv)
  have hyw := mem_erase.mp hy
  have hvz : A v z=false := by
    by_cases h : A v z=true
    · exact (hfar (mem_filter.mpr ⟨hvw.2,Or.inr (by rw [hs z v]; exact h)⟩)).elim
    · cases hh:A v z <;> simp_all
  have hvq := comp_mem.mp hv
  refine comp_mem.mpr ⟨hyw.1,?_⟩
  rcases hn with h|h|⟨x,hx,hvx,hxy⟩
  · subst y; exact hvq.2
  · exact component_neighbor hvq.2 hvq.1 hyw.1 (inducedAdj_true.mpr ⟨hvw.2,hyw.2,h⟩)
  · have hxz : x≠z := by intro h; subst x; simp [hvz] at hvx
    exact component_neighbor (component_neighbor hvq.2 hvq.1 hxz (inducedAdj_true.mpr ⟨hvw.2,hx,hvx⟩)) hxz hyw.1 (inducedAdj_true.mpr ⟨hx,hyw.2,hxy⟩)
#print axioms centre_component_edges
#print axioms centre_far_near_component


theorem disjoint_far_edge_count {A : Fin n→Fin n→Bool} {C U V : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hu : U⊆C) (hv : V⊆C) (hd : Disjoint U V)
    (hN : ∀ x∈U,∃ y∈V,A x y=true) : U.card≤(insideEdges A C).card := by
  classical
  let f : Fin n→Fin n := fun x=>if hx:x∈U then (hN x hx).choose else x
  have hf : ∀ x∈U,f x∈V ∧ A x (f x)=true := by
    intro x hx
    dsimp [f]
    rw [dite_eq_left hx]
    exact (hN x hx).choose_spec
  let g:=fun x=>edgeLabel x (f x)
  apply card_le_card_of_injOn g
  · intro x hx
    have hxN:=hf x hx
    refine mem_filter.mpr ⟨(edgeLabel_mem hs hl x (f x)).mpr hxN.2,?_⟩
    rcases le_total x (f x) with h|h
    · simpa [g,edgeLabel,min_eq_left h,max_eq_right h] using And.intro (hu hx) (hv hxN.1)
    · simpa [g,edgeLabel,min_eq_right h,max_eq_left h] using And.intro (hv hxN.1) (hu hx)
  · intro x hx y hy he
    have hxf:=hf x hx
    have hyf:=hf y hy
    have hxv : x∉V := fun h=>Finset.disjoint_left.mp hd hx h
    have hyv : y∉V := fun h=>Finset.disjoint_left.mp hd hy h
    change edgeLabel x (f x)=edgeLabel y (f y) at he
    rcases le_total x (f x) with h1|h1 <;> rcases le_total y (f y) with h2|h2
    · simpa [edgeLabel,min_eq_left h1,max_eq_right h1,min_eq_left h2,max_eq_right h2] using congrArg Prod.fst he
    · have he' : x=f y := by simpa [edgeLabel,min_eq_left h1,max_eq_right h1,min_eq_right h2,max_eq_left h2] using congrArg Prod.fst he
      exact (hxv (he' ▸ hyf.1)).elim
    · have he' : f x=y := by simpa [edgeLabel,min_eq_right h1,max_eq_left h1,min_eq_left h2,max_eq_right h2] using congrArg Prod.fst he
      exact (hyv (he' ▸ hxf.1)).elim
    · simpa [edgeLabel,min_eq_right h1,max_eq_left h1,min_eq_right h2,max_eq_left h2] using congrArg Prod.snd he

theorem centre_far_two_count {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {z q : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hz : z∈W) (hq : q∈W) :
    let C:=comp (inducedAdj A W) z q
    let N:=closedNbrW A W z
    let U:=((C\N)∩X).filter fun v=>stripNear A W z v
    U.card≤(insideEdges A C).card := by
  classical
  dsimp only
  let C:=comp (inducedAdj A W) z q
  let N:=closedNbrW A W z
  let U:=((C\N)∩X).filter fun v=>stripNear A W z v
  let V:=C∩N
  have hsub : U⊆C := by intro v hv; exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hv).1).1).1
  have hdis : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hv).1).1).2 (mem_inter.mp hv').2
  apply disjoint_far_edge_count hs hl hsub (inter_subset_left (s₁:=C) (s₂:=N)) hdis
  intro v hv
  obtain ⟨hv0,hnear⟩:=mem_filter.mp hv
  have hvC := (mem_sdiff.mp (mem_inter.mp hv0).1).1
  have hvN := (mem_sdiff.mp (mem_inter.mp hv0).1).2
  have hvW := (mem_erase.mp (inducedComp_subset hq hvC)).2
  rcases hnear with h|h|⟨y,hy,hzy,hyv⟩
  · subst v
    exact (hvN (mem_filter.mpr ⟨hz,Or.inl rfl⟩)).elim
  · exact (hvN (mem_filter.mpr ⟨hvW,Or.inr h⟩)).elim
  · have hyz : y≠z := by intro h; subst y; simp [hl] at hzy
    have hvy : A v y=true := by rw [hs]; exact hyv
    have hyC := centre_far_near_component hs hq hvC hvN (mem_erase.mpr ⟨hyz,hy⟩) (Or.inr (Or.inl hvy))
    exact ⟨y,mem_inter.mpr ⟨hyC,mem_filter.mpr ⟨hy,Or.inr hzy⟩⟩,hvy⟩
#print axioms disjoint_far_edge_count
#print axioms centre_far_two_count


theorem centre_far_target_count {A : Fin n→Fin n→Bool} {W O : Finset (Fin n)} {z q v : Fin n}
    (hs : ∀ x y,A x y=A y x) (hO : O⊆W) (hq : q∈W)
    (hv : v∈comp (inducedAdj A W) z q) (hfar : v∉closedNbrW A W z) :
    (nearOpposite A W O v).card≤ (O∩comp (inducedAdj A W) z q).card+
      (if z∈O ∧ stripNear A W z v then 1 else 0) := by
  classical
  let C:=comp (inducedAdj A W) z q
  let E:Finset (Fin n):=if z∈O ∧ stripNear A W z v then {z} else ∅
  have hsub : nearOpposite A W O v⊆(O∩C)∪E := by
    intro y hy
    obtain ⟨hyO,hyN⟩:=mem_filter.mp hy
    by_cases hyz : y=z
    · subst y
      exact mem_union.mpr (Or.inr (by simp [E,hyO,stripNear_symm hs hyN]))
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hyO,centre_far_near_component hs hq hv hfar (mem_erase.mpr ⟨hyz,hO hyO⟩) hyN⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (O∩C) E
  have h3 : E.card=(if z∈O ∧ stripNear A W z v then 1 else 0) := by
    by_cases h : z∈O ∧ stripNear A W z v <;> simp [E,h]
  change (nearOpposite A W O v).card≤(O∩C).card+_
  omega

theorem centre_neighbour_target_count {A : Fin n→Fin n→Bool} {W O : Finset (Fin n)} {z q v : Fin n}
    (hs : ∀ x y,A x y=A y x) (hO : O⊆W) (hq : q∈W)
    (hv : v∈comp (inducedAdj A W) z q) :
    (nearOpposite A W O v).card≤ (O∩closedNbrW A W z).card+
      (O∩(comp (inducedAdj A W) z q\closedNbrW A W z)).card := by
  classical
  let C:=comp (inducedAdj A W) z q
  let N:=closedNbrW A W z
  have hsub : nearOpposite A W O v⊆(O∩N)∪(O∩(C\N)) := by
    intro y hy
    obtain ⟨hyO,hyN⟩:=mem_filter.mp hy
    by_cases h : y∈N
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hyO,h⟩))
    · have hyz : y≠z := by
        intro he; subst y; exact h (mem_filter.mpr ⟨hO hyO,Or.inl rfl⟩)
      let J:=inducedAdj A W
      have hyself : y∈comp J z y := comp_mem.mpr ⟨hyz,Relation.ReflTransGen.refl⟩
      have hvC' := centre_far_near_component hs (hO hyO) hyself h (inducedComp_subset hq hv) (stripNear_symm hs hyN)
      have hqv := (comp_mem.mp hv).2
      have hyv := (comp_mem.mp hvC').2
      have hj := inducedAdj_symm (W:=W) hs
      have hqy := hqv.trans (reach_symm hj hyv)
      have hyC : y∈C := comp_mem.mpr ⟨hyz,hqy⟩
      exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hyO,mem_sdiff.mpr ⟨hyC,h⟩⟩))
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem centre_far_two_zero {A : Fin n→Fin n→Bool} {W X : Finset (Fin n)} {z q : Fin n}
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hz : z∈W) (hq : q∈W) :
    let C:=comp (inducedAdj A W) z q
    let N:=closedNbrW A W z
    (C∩N).card=0 → (((C\N)∩X).filter fun v=>stripNear A W z v).card=0 := by
  classical
  dsimp only
  intro h0
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hv0,hnear⟩:=mem_filter.mp hv
  have hvC := (mem_sdiff.mp (mem_inter.mp hv0).1).1
  have hvN := (mem_sdiff.mp (mem_inter.mp hv0).1).2
  have hvW := (mem_erase.mp (inducedComp_subset hq hvC)).2
  rcases hnear with h|h|⟨y,hy,hzy,hyv⟩
  · subst v
    exact hvN (mem_filter.mpr ⟨hz,Or.inl rfl⟩)
  · exact hvN (mem_filter.mpr ⟨hvW,Or.inr h⟩)
  · have hyz : y≠z := by intro h; subst y; simp [hl] at hzy
    have hvy : A v y=true := by rw [hs]; exact hyv
    have hyC := centre_far_near_component hs hq hvC hvN (mem_erase.mpr ⟨hyz,hy⟩) (Or.inr (Or.inl hvy))
    have hyN : y∈closedNbrW A W z := mem_filter.mpr ⟨hy,Or.inr hzy⟩
    have hpos:=card_pos.mpr ⟨y,mem_inter.mpr ⟨hyC,hyN⟩⟩
    omega
#print axioms centre_far_target_count
#print axioms centre_neighbour_target_count
#print axioms centre_far_two_zero

end WindowStructure
