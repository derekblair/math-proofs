import WindowStripBase
open Finset GraphClassRows
namespace WindowStructure
variable {n : ℕ}

noncomputable def activeVertices (A : Fin n→Fin n→Bool) (b : Fin n) (X R : Finset (Fin n)) : Finset (Fin n) :=
  (activeRoots A b X R).biUnion fun q=>comp A b q

theorem activeVertices_no_hub {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} :
    b∉activeVertices A b X R := by
  classical
  intro hb
  obtain ⟨q,_,hq⟩:=mem_biUnion.mp hb
  exact (comp_mem.mp hq).1 rfl

theorem activeVertices_closed {A : Fin n→Fin n→Bool} {b x y : Fin n} {X R : Finset (Fin n)}
    (hx : x∈activeVertices A b X R) (hyb : y≠b) (hxy : A x y=true) :
    y∈activeVertices A b X R := by
  classical
  obtain ⟨q,hq,hxq⟩:=mem_biUnion.mp hx
  have h:=comp_mem.mp hxq
  exact mem_biUnion.mpr ⟨q,hq,comp_mem.mpr ⟨hyb,component_neighbor h.2 h.1 hyb hxy⟩⟩

theorem activeSingles_inter {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} :
    activeSingles A b X R=(X∪R)∩activeVertices A b X R := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨q,hq,hxq⟩:=mem_biUnion.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hxq).1,mem_biUnion.mpr ⟨q,hq,(mem_inter.mp hxq).2⟩⟩
  · intro hx
    obtain ⟨q,hq,hxq⟩:=mem_biUnion.mp (mem_inter.mp hx).2
    exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨(mem_inter.mp hx).1,hxq⟩⟩

theorem activeVertices_has_colours {A : Fin n→Fin n→Bool} {b x : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hx : x∈activeVertices A b X R) :
    ∃ y∈X∩activeVertices A b X R,∃ z∈R∩activeVertices A b X R,
      AvoidReach A b x y ∧ AvoidReach A b x z := by
  classical
  obtain ⟨q,hq,hxq⟩:=mem_biUnion.mp hx
  have hmix:=(mem_filter.mp hq).2
  obtain ⟨y,hy⟩:=card_pos.mp hmix.1
  obtain ⟨z,hz⟩:=card_pos.mp hmix.2
  refine ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_biUnion.mpr ⟨q,hq,(mem_inter.mp hy).2⟩⟩,
    z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_biUnion.mpr ⟨q,hq,(mem_inter.mp hz).2⟩⟩,?_,?_⟩
  · exact (reach_symm hs (comp_mem.mp hxq).2).trans (comp_mem.mp (mem_inter.mp hy).2).2
  · exact (reach_symm hs (comp_mem.mp hxq).2).trans (comp_mem.mp (mem_inter.mp hz).2).2

theorem activeVertices_edges {A : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} :
    (insideEdges A (activeVertices A b X R)).card≤(insideEdges A (univ.erase b)).card := by
  classical
  apply card_le_card
  intro e he
  have hh:=(mem_filter.mp he).2
  have h1 : e.1≠b := fun h=>activeVertices_no_hub (h ▸ hh.1)
  have h2 : e.2≠b := fun h=>activeVertices_no_hub (h ▸ hh.2)
  exact mem_filter.mpr ⟨(mem_filter.mp he).1,by simp [h1,h2]⟩

noncomputable def stripNear (A : Fin n→Fin n→Bool) (W : Finset (Fin n)) (x y : Fin n) : Prop :=
    x=y ∨ A x y=true ∨ ∃ z∈W,A x z=true ∧ A z y=true

theorem stripNear_symm {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {x y : Fin n}
    (hs : ∀ x y,A x y=A y x) (h : stripNear A W x y) : stripNear A W y x := by
  rcases h with h|h|⟨z,hz,hxz,hzy⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl (by rw [hs y x]; exact h))
  · exact Or.inr (Or.inr ⟨z,hz,by rw [hs y z]; exact hzy,by rw [hs z x]; exact hxz⟩)

theorem strip_cross_partner_near {A B : Fin n→Fin n→Bool} {b x y : Fin n} {X R : Finset (Fin n)}
    (hx : x∈activeVertices A b X R) (hy : y∈nonnbr A b)
    (hcover : B x y=false → near A x y) (hB : B x y=false) :
    stripNear A (activeVertices A b X R) x y := by
  rcases cross_near_without_hub hy hcover hB with h|h|⟨z,hzb,hxz,hzy⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨z,activeVertices_closed hx hzb hxz,hxz,hzy⟩)
#print axioms activeVertices_closed
#print axioms activeSingles_inter
#print axioms activeVertices_has_colours
#print axioms activeVertices_edges
#print axioms strip_cross_partner_near


theorem stripNear_closed {A : Fin n→Fin n→Bool} {b x y : Fin n} {X R : Finset (Fin n)}
    (hx : x∈activeVertices A b X R) (hyb : y≠b)
    (hn : stripNear A (activeVertices A b X R) x y) :
    y∈activeVertices A b X R := by
  rcases hn with h|h|⟨z,hz,_,hzy⟩
  · subst y; exact hx
  · exact activeVertices_closed hx hyb h
  · exact activeVertices_closed hz hyb hzy

theorem cross_partner_same_comp {A B : Fin n→Fin n→Bool} {b x y : Fin n}
    (hxb : x≠b) (hy : y∈nonnbr A b)
    (hcover : B x y=false → near A x y) (hB : B x y=false) :
    y∈comp A b x := by
  have hyb := (mem_erase.mp (mem_sdiff.mp hy).1).1
  refine comp_mem.mpr ⟨hyb,?_⟩
  rcases cross_near_without_hub hy hcover hB with h|h|⟨z,hzb,hxz,hzy⟩
  · subst y; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hxb,hyb,h⟩
  · exact (Relation.ReflTransGen.single ⟨hxb,hzb,hxz⟩).trans (Relation.ReflTransGen.single ⟨hzb,hyb,hzy⟩)

theorem inactive_X_cross_empty {A B : Fin n→Fin n→Bool} {b x : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hxb : x≠b) (hx : x∈X) (hR : R=nonnbr A b)
    (hn : x∉activeSingles A b X R) (hcover : ∀ y,B x y=false → near A x y) :
    R\nbr B x=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hyR:=(mem_sdiff.mp hy).1
  have hB : B x y=false := by simpa [nbr] using (mem_sdiff.mp hy).2
  have hyC := cross_partner_same_comp hxb (hR ▸ hyR) (hcover y) hB
  have hcap : 1≤min 1 (R∩comp A b x).card := le_min le_rfl (card_pos.mpr ⟨y,mem_inter.mpr ⟨hyR,hyC⟩⟩)
  have h0 := inactive_X_zero hs hxb hx hn 1 hcap
  omega

theorem inactive_R_cross_empty {A B : Fin n→Fin n→Bool} {b y : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hbX : b∉X) (hyb : y≠b) (hy : y∈R) (hR : R=nonnbr A b)
    (hn : y∉activeSingles A b X R) (hcover : ∀ x∈X,B x y=false → near A x y) :
    X\nbr B y=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxX:=(mem_sdiff.mp hx).1
  have hB : B x y=false := by rw [hsB x y]; simpa [nbr] using (mem_sdiff.mp hx).2
  have hxb : x≠b := fun h=>hbX (h ▸ hxX)
  have hyC := cross_partner_same_comp hxb (hR ▸ hy) (hcover x hxX) hB
  have hxC : x∈comp A b y := comp_mem.mpr ⟨hxb,reach_symm hs (comp_mem.mp hyC).2⟩
  have hcap : 1≤min 1 (X∩comp A b y).card := le_min le_rfl (card_pos.mpr ⟨x,mem_inter.mpr ⟨hxX,hxC⟩⟩)
  have h0 := inactive_R_zero hs hyb hy hn 1 hcap
  omega

theorem inactive_own_empty {B : Fin n→Fin n→Bool} {x : Fin n} {X R P : Finset (Fin n)}
    (hbalance : (nbr B x∩P).card+(nbr B x∩X).card=(R\nbr B x).card)
    (hcross : R\nbr B x=∅) :
    nbr B x∩X=∅ := by
  classical
  rw [hcross,card_empty] at hbalance
  exact card_eq_zero.mp (by omega)
#print axioms stripNear_closed
#print axioms cross_partner_same_comp
#print axioms inactive_X_cross_empty
#print axioms inactive_R_cross_empty
#print axioms inactive_own_empty

theorem filter_partner_retained {A B : Fin n→Fin n→Bool} {b x : Fin n} {X R : Finset (Fin n)}
    (hx : x∈activeVertices A b X R) (hR : R=nonnbr A b)
    (hcover : ∀ y,B x y=false → near A x y) :
    R\nbr B x=(R∩activeVertices A b X R)\nbr B x := by
  classical
  ext y
  simp only [mem_sdiff,mem_inter]
  constructor
  · intro ⟨hy,hB⟩
    have hB' : B x y=false := by simpa [nbr] using hB
    have hyR : y∈nonnbr A b := hR ▸ hy
    have hyb:=(mem_erase.mp (mem_sdiff.mp hyR).1).1
    have hN := strip_cross_partner_near hx hyR (hcover y) hB'
    exact ⟨⟨hy,stripNear_closed hx hyb hN⟩,hB⟩
  · intro ⟨⟨hy,_⟩,hB⟩
    exact ⟨hy,hB⟩

theorem filter_rev_partner_retained {A B : Fin n→Fin n→Bool} {b y : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hbX : b∉X) (hy : y∈activeVertices A b X R) (hyR : y∈nonnbr A b)
    (hcover : ∀ x∈X,B x y=false → near A x y) :
    X\nbr B y=(X∩activeVertices A b X R)\nbr B y := by
  classical
  ext x
  simp only [mem_sdiff,mem_inter]
  constructor
  · intro ⟨hx,hB⟩
    have hB' : B x y=false := by rw [hsB x y]; simpa [nbr] using hB
    have hxb : x≠b := fun h=>hbX (h ▸ hx)
    have hyb := (mem_erase.mp (mem_sdiff.mp hyR).1).1
    have hN : stripNear A (activeVertices A b X R) y x := by
      rcases cross_near_without_hub hyR (hcover x hx) hB' with h|h|⟨z,hzb,hxz,hzy⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl (by rw [hs y x]; exact h))
      · have hyz : A y z=true := by rw [hs y z]; exact hzy
        exact Or.inr (Or.inr ⟨z,activeVertices_closed hy hzb hyz,hyz,by rw [hs z x]; exact hxz⟩)
    exact ⟨⟨hx,stripNear_closed hy hxb hN⟩,hB⟩
  · intro ⟨⟨hx,_⟩,hB⟩
    exact ⟨hx,hB⟩

theorem filter_own_retained {B : Fin n→Fin n→Bool} {x : Fin n} {X W : Finset (Fin n)}
    (hsB : ∀ x y,B x y=B y x) (hx : x∈X)
    (hzero : ∀ y∈X,y∉W → nbr B y∩X=∅) :
    nbr B x∩X=nbr B x∩(X∩W) := by
  classical
  ext y
  simp only [mem_inter]
  constructor
  · intro ⟨hyB,hyX⟩
    refine ⟨hyB,hyX,?_⟩
    by_contra hn
    have hyx : B y x=true := by rw [hsB y x]; exact (mem_filter.mp hyB).2
    have hxmem : x∈nbr B y∩X := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hyx⟩,hx⟩
    rw [hzero y hyX hn] at hxmem
    exact notMem_empty _ hxmem
  · intro ⟨hyB,hyX,_⟩
    exact ⟨hyB,hyX⟩
#print axioms filter_partner_retained
#print axioms filter_rev_partner_retained
#print axioms filter_own_retained


noncomputable def nearPartners (A B : Fin n→Fin n→Bool) (W C : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact C.filter fun x=>stripNear A W v x ∧ B v x=false

theorem nearPartners_eq_sdiff {A B : Fin n→Fin n→Bool} {W C : Finset (Fin n)} {v : Fin n}
    (h : ∀ y∈C,B v y=false → stripNear A W v y) :
    nearPartners A B W C v=C\nbr B v := by
  classical
  ext y
  simp only [nearPartners,mem_filter,mem_sdiff]
  constructor
  · intro ⟨hy,_,hB⟩
    exact ⟨hy,by simp [nbr,hB]⟩
  · intro ⟨hy,hB⟩
    have hb : B v y=false := by simpa [nbr] using hB
    exact ⟨hy,h y hy hb,hb⟩

theorem nearPartners_subset_sdiff {A B : Fin n→Fin n→Bool} {W C : Finset (Fin n)} {v : Fin n} :
    nearPartners A B W C v⊆C\nbr B v := by
  classical
  intro y hy
  obtain ⟨hy,_,hB⟩:=mem_filter.mp hy
  exact mem_sdiff.mpr ⟨hy,by simp [nbr,hB]⟩

theorem nearPartners_union {A B : Fin n→Fin n→Bool} {W C D : Finset (Fin n)} {v : Fin n} :
    nearPartners A B W (C∪D) v=nearPartners A B W C v∪nearPartners A B W D v := by
  classical
  ext y
  simp only [nearPartners,mem_filter,mem_union]
  tauto

theorem recolour_cap_X_retained {A B : Fin n→Fin n→Bool} {W X R P P' : Finset (Fin n)} {v : Fin n} {p : ℕ}
    (hRP : Disjoint R P') (hPC : P.card≤p) (hP : P'⊆P)
    (hbalance : (nbr B v∩P).card+(nbr B v∩X).card=(nearPartners A B W R v).card) :
    let t:=(nearPartners A B W (R∪P') v).card-(nbr B v∩X).card
    (nbr B v∩P).card≤t ∧ t≤p := by
  classical
  dsimp only
  rw [nearPartners_union,card_union_of_disjoint]
  · have hsub' : nearPartners A B W P' v⊆P\nbr B v := by
      intro y hy
      have hz:=mem_sdiff.mp (nearPartners_subset_sdiff hy)
      exact mem_sdiff.mpr ⟨hP hz.1,hz.2⟩
    have hh := card_le_card hsub'
    rw [Finset.card_sdiff] at hh
    have hsub : (nbr B v∩P).card≤P.card := card_le_card inter_subset_right
    rw [←hbalance]
    constructor <;> omega
  · rw [Finset.disjoint_left]
    intro y hy hy'
    exact Finset.disjoint_left.mp hRP (mem_filter.mp hy).1 (mem_filter.mp hy').1

theorem recolour_cap_P {A B : Fin n→Fin n→Bool} {W X S : Finset (Fin n)} {v : Fin n} {p : ℕ}
    (hX : X⊆S) (hcap : (S\nbr B v).card≤p) :
    (nearPartners A B W X v).card≤p := by
  classical
  apply le_trans (card_le_card (show nearPartners A B W X v⊆S\nbr B v from ?_)) hcap
  intro y hy
  have hz:=mem_sdiff.mp (nearPartners_subset_sdiff hy)
  exact mem_sdiff.mpr ⟨hX hz.1,hz.2⟩
#print axioms nearPartners_eq_sdiff
#print axioms nearPartners_union
#print axioms recolour_cap_X_retained
#print axioms recolour_cap_P


noncomputable def nearOpposite (A : Fin n→Fin n→Bool) (W C : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact C.filter fun x=>stripNear A W v x

theorem nearOpposite_partition {A B : Fin n→Fin n→Bool} {W C : Finset (Fin n)} {v : Fin n} :
    (nearOpposite A W C v).card=(nearPartners A B W C v).card+(nearOpposite A W C v∩nbr B v).card := by
  classical
  have he : nearOpposite A W C v=nearPartners A B W C v∪(nearOpposite A W C v∩nbr B v) := by
    ext x
    simp only [nearOpposite,nearPartners,mem_union,mem_inter,mem_filter,nbr,mem_univ,true_and]
    cases B v x <;> simp
  have hd : Disjoint (nearPartners A B W C v) (nearOpposite A W C v∩nbr B v) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hB := (mem_filter.mp hx).2.2
    have hh := (mem_filter.mp (mem_inter.mp hx').2).2
    rw [hB] at hh; contradiction
  conv_lhs => rw [he,card_union_of_disjoint hd]

theorem recolour_weight_exact {A B : Fin n→Fin n→Bool} {W C O : Finset (Fin n)} {v : Fin n}
    (hCO : Disjoint C O) :
    let w:=(nearOpposite A W C v).card
    let allow:=(nearOpposite A W C v∩nbr B v)∪(nbr B v∩O)
    (w:ℤ)-(allow.card:ℤ)=((nearPartners A B W C v).card:ℤ)-((nbr B v∩O).card:ℤ) := by
  classical
  dsimp only
  have h := nearOpposite_partition (A:=A) (B:=B) (W:=W) (C:=C) (v:=v)
  have hd : Disjoint (nearOpposite A W C v∩nbr B v) (nbr B v∩O) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.disjoint_left.mp hCO (mem_filter.mp (mem_inter.mp hx).1).1 (mem_inter.mp hx').2
  rw [card_union_of_disjoint hd]
  omega

def stripAllowed (A B : Fin n→Fin n→Bool) (W X R : Finset (Fin n)) (v w : Fin n) : Prop :=
    B v w=true ∧ ((v∈X ∧ w∈X) ∨ (v∈R ∧ w∈R) ∨
      (((v∈X ∧ w∉X) ∨ (w∈X ∧ v∉X)) ∧ stripNear A W v w))

theorem stripAllowed_symmetric {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x) (v w : Fin n) :
    stripAllowed A B W X R v w ↔ stripAllowed A B W X R w v := by
  have hN : stripNear A W v w ↔ stripNear A W w v :=
    ⟨stripNear_symm hs,stripNear_symm hs⟩
  unfold stripAllowed
  rw [hsB v w,hN]
  tauto

theorem stripAllowed_nonedge {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {v w : Fin n}
    (hdis : ∀ x y,A x y=true → B x y=false) (hlB : ∀ x,B x x=false)
    (h : stripAllowed A B W X R v w) : A v w=false ∧ v≠w := by
  have hB:=h.1
  refine ⟨?_,?_⟩
  · cases he : A v w
    · rfl
    · rw [hdis v w he] at hB; contradiction
  · intro he; subst w; rw [hlB] at hB; contradiction
#print axioms nearOpposite_partition
#print axioms recolour_weight_exact
#print axioms stripAllowed_symmetric
#print axioms stripAllowed_nonedge


noncomputable def stripAllowedSet (A B : Fin n→Fin n→Bool) (W X R : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact W.filter (stripAllowed A B W X R v)

theorem stripAllowed_X_set {A B : Fin n→Fin n→Bool} {X R P : Finset (Fin n)} {v : Fin n}
    (hXR : Disjoint X R) (hXP : Disjoint X P) (hv : v∈X) :
    let W:=X∪(R∪P)
    stripAllowedSet A B W X R v=
      (nearOpposite A W (R∪P) v∩nbr B v)∪(nbr B v∩X) := by
  classical
  dsimp only
  ext y
  simp only [stripAllowedSet,mem_filter, stripAllowed,nearOpposite,mem_union,mem_inter,nbr,mem_univ,true_and]
  have hvR : v∉R := Finset.disjoint_left.mp hXR hv
  have hyR : y∈R → y∉X := fun hr hx=>Finset.disjoint_left.mp hXR hx hr
  have hyP : y∈P → y∉X := fun hp hx=>Finset.disjoint_left.mp hXP hx hp
  tauto

theorem stripAllowed_R_set {A B : Fin n→Fin n→Bool} {X R P : Finset (Fin n)} {v : Fin n}
    (hXR : Disjoint X R) (_hXP : Disjoint X P) (_hRP : Disjoint R P) (hv : v∈R) :
    let W:=X∪(R∪P)
    stripAllowedSet A B W X R v=
      (nearOpposite A W X v∩nbr B v)∪(nbr B v∩R) := by
  classical
  dsimp only
  ext y
  simp only [stripAllowedSet,mem_filter, stripAllowed,nearOpposite,mem_union,mem_inter,nbr,mem_univ,true_and]
  have hvX : v∉X := fun h=>Finset.disjoint_left.mp hXR h hv
  have hyR : y∈R → y∉X := fun hr hx=>Finset.disjoint_left.mp hXR hx hr
  tauto

theorem stripAllowed_P_set {A B : Fin n→Fin n→Bool} {X R P : Finset (Fin n)} {v : Fin n}
    (hXP : Disjoint X P) (hRP : Disjoint R P) (hv : v∈P) :
    let W:=X∪(R∪P)
    stripAllowedSet A B W X R v=nearOpposite A W X v∩nbr B v := by
  classical
  dsimp only
  ext y
  simp only [stripAllowedSet,mem_filter, stripAllowed,nearOpposite,mem_union,mem_inter,nbr,mem_univ,true_and]
  have hvX : v∉X := fun h=>Finset.disjoint_left.mp hXP h hv
  have hvR : v∉R := fun h=>Finset.disjoint_left.mp hRP h hv
  tauto
#print axioms stripAllowed_X_set
#print axioms stripAllowed_R_set
#print axioms stripAllowed_P_set


noncomputable def stripVertexWeight (A B : Fin n→Fin n→Bool) (W X R : Finset (Fin n)) (v : Fin n) : ℤ := by
  classical
  exact ((nearOpposite A W (if v∈X then W\X else X) v).card:ℤ)-(stripAllowedSet A B W X R v).card

theorem stripVertexWeight_X {A B : Fin n→Fin n→Bool} {X R P : Finset (Fin n)} {v : Fin n}
    (hXR : Disjoint X R) (hXP : Disjoint X P) (hv : v∈X) :
    stripVertexWeight A B (X∪(R∪P)) X R v=
      ((nearPartners A B (X∪(R∪P)) (R∪P) v).card:ℤ)-(nbr B v∩X).card := by
  classical
  unfold stripVertexWeight
  rw [ite_eq_left hv,stripAllowed_X_set hXR hXP hv]
  have he : (X∪(R∪P))\X=R∪P := by
    ext y
    simp only [mem_sdiff,mem_union]
    have h1 : y∈R → y∉X := fun h hx=>Finset.disjoint_left.mp hXR hx h
    have h2 : y∈P → y∉X := fun h hx=>Finset.disjoint_left.mp hXP hx h
    tauto
  rw [he]
  exact recolour_weight_exact (disjoint_union_left.mpr ⟨hXR.symm,hXP.symm⟩)

theorem stripVertexWeight_R {A B : Fin n→Fin n→Bool} {X R P : Finset (Fin n)} {v : Fin n}
    (hXR : Disjoint X R) (hXP : Disjoint X P) (hRP : Disjoint R P) (hv : v∈R) :
    stripVertexWeight A B (X∪(R∪P)) X R v=
      ((nearPartners A B (X∪(R∪P)) X v).card:ℤ)-(nbr B v∩R).card := by
  classical
  unfold stripVertexWeight
  have hvX : v∉X := fun h=>Finset.disjoint_left.mp hXR h hv
  rw [ite_eq_right hvX,stripAllowed_R_set hXR hXP hRP hv]
  exact recolour_weight_exact hXR

theorem stripVertexWeight_P {A B : Fin n→Fin n→Bool} {X R P : Finset (Fin n)} {v : Fin n}
    (hXP : Disjoint X P) (hRP : Disjoint R P) (hv : v∈P) :
    stripVertexWeight A B (X∪(R∪P)) X R v=
      ((nearPartners A B (X∪(R∪P)) X v).card:ℤ) := by
  classical
  unfold stripVertexWeight
  have hvX : v∉X := fun h=>Finset.disjoint_left.mp hXP h hv
  rw [ite_eq_right hvX,stripAllowed_P_set hXP hRP hv]
  have h:=nearOpposite_partition (A:=A) (B:=B) (W:=X∪(R∪P)) (C:=X) (v:=v)
  omega

theorem active_partition {A : Fin n→Fin n→Bool} {b : Fin n} {X R P : Finset (Fin n)}
    (hpart : univ.erase b=(R∪X)∪P) :
    let W:=activeVertices A b X R
    W=(X∩W)∪((R∩W)∪(P∩W)) := by
  classical
  dsimp only
  ext y
  simp only [mem_union,mem_inter]
  constructor
  · intro hy
    have hyb : y≠b := fun h=>activeVertices_no_hub (h ▸ hy)
    have hh : y∈(R∪X)∪P := by rw [←hpart]; simp [hyb]
    simp only [mem_union] at hh
    tauto
  · tauto

theorem active_set_disjoint {W X R : Finset (Fin n)} (h : Disjoint X R) :
    Disjoint (X∩W) (R∩W) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact Finset.disjoint_left.mp h (mem_inter.mp hv).1 (mem_inter.mp hv').1

#print axioms stripVertexWeight_X
#print axioms stripVertexWeight_R
#print axioms stripVertexWeight_P
#print axioms active_partition


theorem active_recolour_local {A B : Fin n→Fin n→Bool} {b : Fin n} {X R P : Finset (Fin n)} {p : ℕ}
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hXR : Disjoint X R) (hXP : Disjoint X P) (hRP : Disjoint R P)
    (hpart : univ.erase b=(R∪X)∪P) (hR : R=nonnbr A b) (hPC : P.card≤p)
    (hcover : ∀ x∈X,∀ y,B x y=false → near A x y)
    (hbalX : ∀ x∈X,(nbr B x∩P).card+(nbr B x∩X).card=(R\nbr B x).card)
    (hbalR : ∀ y∈R,(nbr B y∩P).card+(nbr B y∩R).card=(X\nbr B y).card)
    (hcapP : ∀ v∈P,(activeSingles A b X R\nbr B v).card≤p) :
    let W:=activeVertices A b X R
    let X':=X∩W
    let R':=R∩W
    let P':=P∩W
    let t:=stripVertexWeight A B W X' R'
    (∀ v∈X',( (nbr B v∩P).card:ℤ)≤t v ∧ t v≤p) ∧
    (∀ v∈R',t v=(nbr B v∩P).card ∧ t v≤p) ∧
    (∀ v∈P',0≤t v ∧ t v≤p) := by
  classical
  dsimp only
  let W:=activeVertices A b X R
  let X':=X∩W
  let R':=R∩W
  let P':=P∩W
  have hW : W=X'∪(R'∪P') := active_partition (A:=A) hpart
  have hdXR : Disjoint X' R' := active_set_disjoint hXR
  have hdXP : Disjoint X' P' := active_set_disjoint hXP
  have hdRP : Disjoint R' P' := active_set_disjoint hRP
  have hbX : b∉X := by
    intro hx
    have hb : b∈(R∪X)∪P := mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hx)))
    rw [←hpart] at hb
    exact (mem_erase.mp hb).1 rfl
  have hbR : b∉R := by rw [hR]; simp [nonnbr]
  have hzeroX : ∀ y∈X,y∉W → nbr B y∩X=∅ := by
    intro y hy hn
    have hSn : y∉activeSingles A b X R := by rw [activeSingles_inter]; exact fun h=>hn (mem_inter.mp h).2
    have hyb : y≠b := fun h=>hbX (h ▸ hy)
    have he:=inactive_X_cross_empty hs hyb hy hR hSn (hcover y hy)
    exact inactive_own_empty (hbalX y hy) he
  have hzeroR : ∀ y∈R,y∉W → nbr B y∩R=∅ := by
    intro y hy hn
    have hSn : y∉activeSingles A b X R := by rw [activeSingles_inter]; exact fun h=>hn (mem_inter.mp h).2
    have hyb : y≠b := fun h=>hbR (h ▸ hy)
    have he:=inactive_R_cross_empty hs hsB hbX hyb hy hR hSn (fun x hx=>hcover x hx y)
    exact inactive_own_empty (hbalR y hy) he
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have ⟨hvX,hvW⟩:=mem_inter.mp hv
    have hnear : nearPartners A B W R' v=R\nbr B v := by
      rw [nearPartners_eq_sdiff]
      · exact (filter_partner_retained hvW hR (hcover v hvX)).symm
      · intro y hy hB
        exact strip_cross_partner_near hvW (hR ▸ (mem_inter.mp hy).1) (hcover v hvX y) hB
    have hOwn : nbr B v∩X=nbr B v∩X' := filter_own_retained hsB hvX hzeroX
    have hbal := hbalX v hvX
    rw [hOwn,←hnear] at hbal
    have hcap:=recolour_cap_X_retained hdRP hPC (inter_subset_left : P'⊆P) hbal
    have hw := stripVertexWeight_X (A:=A) (B:=B) hdXR hdXP hv
    rw [←hW] at hw
    rw [hw]
    have hle : (nbr B v∩X').card≤(nearPartners A B W (R'∪P') v).card := by
      have hsub : nearPartners A B W R' v⊆nearPartners A B W (R'∪P') v := by
        rw [nearPartners_union]; exact subset_union_left
      have hc:=card_le_card hsub
      omega
    omega
  · intro v hv
    have ⟨hvR,hvW⟩:=mem_inter.mp hv
    have hnear : nearPartners A B W X' v=X\nbr B v := by
      rw [nearPartners_eq_sdiff]
      · exact (filter_rev_partner_retained hs hsB hbX hvW (hR ▸ hvR) (fun x hx=>hcover x hx v)).symm
      · intro x hx hB
        have ⟨hxX,hxW⟩:=mem_inter.mp hx
        have hxB : B x v=false := by rw [hsB x v]; exact hB
        exact stripNear_symm hs (strip_cross_partner_near hxW (hR ▸ hvR) (hcover x hxX v) hxB)
    have hOwn : nbr B v∩R=nbr B v∩R' := filter_own_retained hsB hvR hzeroR
    have hbal := hbalR v hvR
    rw [hOwn,←hnear] at hbal
    have hw:=stripVertexWeight_R (A:=A) (B:=B) hdXR hdXP hdRP hv
    rw [←hW] at hw
    rw [hw]
    have hcap : (nbr B v∩P).card≤p := le_trans (card_le_card inter_subset_right) hPC
    omega
  · intro v hv
    have hw:=stripVertexWeight_P (A:=A) (B:=B) hdXP hdRP hv
    rw [←hW] at hw
    rw [hw]
    have hsub : X'⊆activeSingles A b X R := by
      rw [activeSingles_inter]
      intro x hx
      exact mem_inter.mpr ⟨mem_union.mpr (Or.inl (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hc:=recolour_cap_P (A:=A) (W:=W) hsub (hcapP v (mem_inter.mp hv).1)
    omega
#print axioms active_recolour_local


theorem active_recolour_sum {A B : Fin n→Fin n→Bool} {b : Fin n} {X R P : Finset (Fin n)} {p j : ℕ}
    (hpart : univ.erase b=(R∪X)∪P)
    (hInactX : ∀ x∈X,x∉activeSingles A b X R → (nbr B x∩P).card=0)
    (hInactR : ∀ y∈R,y∉activeSingles A b X R → (nbr B y∩P).card=0)
    (hd : p*j≤∑ v∈R∪X,(nbr B v∩P).card)
    (hlocal :
      let W:=activeVertices A b X R
      let X':=X∩W
      let R':=R∩W
      let P':=P∩W
      let t:=stripVertexWeight A B W X' R'
      (∀ v∈X',((nbr B v∩P).card:ℤ)≤t v ∧ t v≤p) ∧
      (∀ v∈R',t v=(nbr B v∩P).card ∧ t v≤p) ∧
      (∀ v∈P',0≤t v ∧ t v≤p)) :
    let W:=activeVertices A b X R
    let t:=stripVertexWeight A B W (X∩W) (R∩W)
    (∀ v∈W,0≤t v ∧ t v≤p) ∧ ((p*j:ℕ):ℤ)≤∑ v∈W,t v := by
  classical
  dsimp only at *
  let W:=activeVertices A b X R
  let S:=activeSingles A b X R
  let t:=stripVertexWeight A B W (X∩W) (R∩W)
  have hW : W=(X∩W)∪((R∩W)∪(P∩W)) := active_partition (A:=A) hpart
  have hS : S=(X∪R)∩W := activeSingles_inter
  have hsub : S⊆W := by rw [hS]; exact inter_subset_right
  have hWcap : ∀ v∈W,0≤t v ∧ t v≤p := by
    intro v hv
    rw [hW] at hv
    rcases mem_union.mp hv with hvX|hvRP
    · have hh:=hlocal.1 v hvX
      exact ⟨le_trans (Int.natCast_nonneg _) hh.1,hh.2⟩
    · rcases mem_union.mp hvRP with hvR|hvP
      · have hh:=hlocal.2.1 v hvR
        change t v=(nbr B v∩P).card ∧ t v≤p at hh
        exact ⟨by rw [hh.1]; exact Int.natCast_nonneg _,hh.2⟩
      · exact hlocal.2.2 v hvP
  have hSq : S⊆R∪X := by rw [union_comm]; exact activeSingles_subset
  have hEq : ∑ v∈S,(nbr B v∩P).card=∑ v∈R∪X,(nbr B v∩P).card := by
    apply sum_subset hSq
    intro v hv hn
    rcases mem_union.mp hv with hvR|hvX
    · exact hInactR v hvR hn
    · exact hInactX v hvX hn
  have hdom : ∀ v∈S,((nbr B v∩P).card:ℤ)≤t v := by
    intro v hv
    have hv' : v∈(X∪R)∩W := by rw [←hS]; exact hv
    have hvW:=(mem_inter.mp hv').2
    rcases mem_union.mp (mem_inter.mp hv').1 with hvX|hvR
    · exact (hlocal.1 v (mem_inter.mpr ⟨hvX,hvW⟩)).1
    · exact le_of_eq (hlocal.2.1 v (mem_inter.mpr ⟨hvR,hvW⟩)).1.symm
  have hSbound : ((p*j:ℕ):ℤ)≤∑ v∈S,((nbr B v∩P).card:ℤ) := by
    rw [←Nat.cast_sum,hEq]
    exact_mod_cast hd
  have hT : (∑ v∈S,t v)≤∑ v∈W,t v := sum_le_sum_of_subset_of_nonneg hsub (fun v hv _=>(hWcap v hv).1)
  exact ⟨hWcap,le_trans hSbound (le_trans (sum_le_sum hdom) hT)⟩
#print axioms active_recolour_sum

theorem hub_recolour_strip {k d p m r T : ℕ} {A B : Fin k→Fin k→Bool} {D : Finset (Fin k)} {b : Fin k}
    (hk : k=d+p+r) (hb : b∈D) (hD : D.card=d) (hd : 1≤d) (hp : 1≤p) (hm : 1≤m)
    (hs : ∀ x y,A x y=A y x) (hsB : ∀ x y,B x y=B y x)
    (hl : ∀ x,A x x=false) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false)
    (hDegD : ∀ x∈D,GraphClassRows.d B x=r)
    (hDegL : ∀ x∉D,GraphClassRows.d B x=d)
    (hcover : ∀ x y,x∈D → B x y=false → near A x y)
    (he : (edgeSet A).card+2=k+m) (hfull : GraphClassRows.d A b=d+p-1)
    (hAdj : ∀ x∈D.erase b,A b x=true)
    (hp3 : 3≤p) (hj : 3*p≤d+1-p) (hj' : d+1-p≤4*p-3)
    (hT : T≤p/6+1) (hcheap : m+r≤d+1-p+T-1) :
    let X:=D.erase b
    let R:=nonnbr A b


    let W:=activeVertices A b X R
    let t:=stripVertexWeight A B W (X∩W) (R∩W)
    (∀ v∈W,0≤t v ∧ t v≤p) ∧ ((p*(d+1-p):ℕ):ℤ)≤∑ v∈W,t v := by
  classical
  dsimp only
  let X:=D.erase b
  let R:=nonnbr A b
  let P:=nbr A b\X
  obtain ⟨hXC,hRC,hPC,hBR,hRX,hRP,hXP,hpart⟩:=hub_split hk hb hD hl hlB hdis (hDegD b hb) hfull hAdj
  change P.card=p at hPC
  change Disjoint R X at hRX
  change Disjoint R P at hRP
  change Disjoint X P at hXP
  change univ.erase b=(R∪X)∪P at hpart
  obtain ⟨hbalX,hbalR,hdemand,_,_⟩:=hub_strip_frame hk hb hD hd hp hsB hl hlB hdis hDegD hDegL hcover hfull hAdj
  obtain ⟨_,hInactX,hInactR,hcapP⟩:=hub_active_strip_constraints hk hb hD hd hp hm hs hsB hl hlB hdis hDegD hDegL hcover he hfull hAdj hp3 hj hj' hT hcheap
  have hlocal:=active_recolour_local hs hsB hRX.symm hXP hRP hpart (rfl : R=nonnbr A b) hPC.le
    (fun x hx y=>hcover x y (mem_erase.mp hx).2) (fun x hx=>(hbalX x hx).1) (fun y hy=>(hbalR y hy).1) (fun v hv=>(hcapP v hv).2)
  exact active_recolour_sum hpart hInactX hInactR hdemand hlocal
#print axioms hub_recolour_strip

theorem actual_second_hub_recolour {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (b : Fin (comp G u x0).card) (hb : F u (pick (comp G u x0) b)=true)
    (hfull : GraphClassRows.d (reindex G (comp G u x0)) b=d+p-1)
    (hAdj : ∀ j,F u (pick (comp G u x0) j)=true → j≠b → reindex G (comp G u x0) b j=true)
    (hstrip : 0<HubEndpointCheck.strip p (d+1-p))
    (hcheap : (insideEdges G (comp G u x0)).card+2-(comp G u x0).card + (d-1-(outside G u x0).card)≤HubEndpointCheck.sFor d p) :
    let K:=comp G u x0
    let A:=reindex G K
    let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
    let X:=D.erase b
    let R:=nonnbr A b

    let B:=reindex F K

    let W:=activeVertices A b X R
    let t:=stripVertexWeight A B W (X∩W) (R∩W)
    (∀ v∈W,0≤t v ∧ t v≤p) ∧ ((p*(d+1-p):ℕ):ℤ)≤∑ v∈W,t v := by
  classical
  dsimp only
  let K:=comp G u x0
  let r:=d-1-(outside G u x0).card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let B:=reindex F K
  let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
  have hN : 2*d<n := by omega
  obtain ⟨_,hdC,hKC,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change K.card=d+p+r at hKC
  have hDK : nbr F u⊆K := D_in_comp hsG hsF hlF hdis hf hcover hN hx0
  have hD : D.card=d := by
    change (univ.filter (fun i : Fin K.card=>F u (pick K i)=true)).card=d
    rw [card_filter]
    exact (reindex_D_count K u hDK).trans hdC
  have hconn := reindex_connected (u:=u) (x0:=x0) hsG hlG
  have heA : (edgeSet A).card=(insideEdges G K).card := reindex_edges K
  have hlow : K.card-1≤(edgeSet A).card := connected_edges_lower (by omega) hconn
  have he : (edgeSet A).card+2=K.card+m := by dsimp [m]; omega
  have hm : 1≤m := by omega
  have hBD : ∀ x∈D,GraphClassRows.d B x=r := fun i hi=>local_F_degree hsG hsF hlF hdis hf hcover hN hx0 i (mem_filter.mp hi).2
  have hBL : ∀ x∉D,GraphClassRows.d B x=d := by
    intro i hi
    have hyD : F u (pick K i)=false := by
      cases h : F u (pick K i)
      · rfl
      · exact (hi (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
    have hsub := L_F_in_comp hsG hsF hlF hdis hf hcover hN hx0 (pick_mem K i) hyD
    change GraphClassRows.d (reindex F K) i=d
    rw [reindex_degree,inter_eq_left.mpr hsub,nbr_card,hf]
  have hnear : ∀ x y,x∈D → B x y=false → near A x y := fun i j hi hj=>local_D_near hsF hdis hcover i j (mem_filter.mp hi).2 hj
  have hbD : b∈D := mem_filter.mpr ⟨mem_univ _,hb⟩
  have hAdj' : ∀ x∈D.erase b,A b x=true := fun x hx=>hAdj x (mem_filter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1

  let j:=d+1-p
  let T:=HubEndpointCheck.strip p j
  obtain ⟨hp3,hj3,hj4,hdiv⟩:=HubEndpointCheck.strip_pos_spec hstrip
  have hT := HubEndpointCheck.strip_bound_nat p j
  have hcr : HubEndpointCheck.cr (2*p*j)≤j := by
    apply (HubEndpointCheck.cr_le_iff _ _).2
    exact Nat.mul_le_mul_right j (by omega)
  have hform : HubEndpointCheck.sFor d p=j+T-1 := by
    change max (HubEndpointCheck.cr (2*p*j)) (j+1-j/(2*p))+T-1=j+T-1
    rw [hdiv,Nat.add_sub_cancel,max_eq_right hcr]
  change m+r≤HubEndpointCheck.sFor d p at hcheap
  rw [hform] at hcheap
  exact hub_recolour_strip hKC hbD hD (by omega) (by omega) hm
    (fun _ _=>hsG _ _) (fun _ _=>hsF _ _) (fun _=>hlG _) (fun _=>hlF _)
    (fun _ _=>hdis _ _) hBD hBL hnear he hfull hAdj' hp3 hj3 hj4 hT hcheap
#print axioms actual_second_hub_recolour


def ReachWithin (A : Fin n→Fin n→Bool) (W : Finset (Fin n)) (x y : Fin n) : Prop :=
    Relation.ReflTransGen (fun a b=>a∈W ∧ b∈W ∧ A a b=true) x y

theorem avoidReach_to_active {A : Fin n→Fin n→Bool} {b x y : Fin n} {X R : Finset (Fin n)}
    (hx : x∈activeVertices A b X R) (h : AvoidReach A b x y) :
    y∈activeVertices A b X R ∧ ReachWithin A (activeVertices A b X R) x y := by
  induction h with
  | refl => exact ⟨hx,Relation.ReflTransGen.refl⟩
  | @tail a c ha he ih =>
    have hc := activeVertices_closed ih.1 he.2.1 he.2.2
    exact ⟨hc,ih.2.trans (Relation.ReflTransGen.single ⟨ih.1,hc,he.2.2⟩)⟩

theorem active_within_has_colours {A : Fin n→Fin n→Bool} {b x : Fin n} {X R : Finset (Fin n)}
    (hs : ∀ x y,A x y=A y x) (hXR : Disjoint X R)
    (hx : x∈activeVertices A b X R) :
    let W:=activeVertices A b X R
    let X':=X∩W
    (∃ y∈X',ReachWithin A W x y) ∧ ∃ z∈W\X',ReachWithin A W x z := by
  classical
  dsimp only
  obtain ⟨y,hy,z,hz,hxy,hxz⟩:=activeVertices_has_colours hs hx
  refine ⟨⟨y,hy,(avoidReach_to_active hx hxy).2⟩,z,?_,(avoidReach_to_active hx hxz).2⟩
  exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun h=>Finset.disjoint_left.mp hXR (mem_inter.mp h).1 (mem_inter.mp hz).1⟩

theorem active_edges_budget {k d p m r : ℕ} {A : Fin k→Fin k→Bool} {b : Fin k} {X R : Finset (Fin k)}
    (hk : k=d+p+r) (hp : 1≤p) (hm : 1≤m)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (he : (edgeSet A).card+2=k+m) (hfull : GraphClassRows.d A b=d+p-1) :
    (insideEdges A (activeVertices A b X R)).card≤m+r-1 := by
  classical
  let E:=insideEdges A (univ.erase b)
  have hdis : Disjoint E (incidentEdges A b) := by
    rw [Finset.disjoint_left]
    intro e he hi
    have hh := (mem_filter.mp he).2
    rcases (mem_filter.mp hi).2 with h|h
    · exact (mem_erase.mp hh.1).1 h
    · exact (mem_erase.mp hh.2).1 h
  have hsub : E∪incidentEdges A b⊆edgeSet A := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have hu:=card_le_card hsub
  rw [card_union_of_disjoint hdis,incident_card hs hl] at hu
  have h0 : (insideEdges A (activeVertices A b X R)).card≤E.card := activeVertices_edges
  omega

theorem stripAllowed_cross_twohop {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {v w : Fin n}
    (hXR : Disjoint X R) (hdis : ∀ x y,A x y=true → B x y=false)
    (hlB : ∀ x,B x x=false) (hv : v∈X) (hw : w∉X)
    (h : stripAllowed A B W X R v w) :
    ∃ z∈W,A v z=true ∧ A z w=true := by
  have hvR : v∉R := Finset.disjoint_left.mp hXR hv
  have hn:=stripAllowed_nonedge hdis hlB h
  rcases h.2 with h'|h'|h'
  · exact (hw h'.2).elim
  · exact (hvR h'.1).elim
  · rcases h'.2 with h'|h'|h'
    · exact (hn.2 h').elim
    · rw [hn.1] at h'; contradiction
    · exact h'
#print axioms avoidReach_to_active
#print axioms active_within_has_colours
#print axioms active_edges_budget
#print axioms stripAllowed_cross_twohop

theorem actual_second_hub_part9_frame {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (b : Fin (comp G u x0).card) (hb : F u (pick (comp G u x0) b)=true)
    (hfull : GraphClassRows.d (reindex G (comp G u x0)) b=d+p-1)
    (hAdj : ∀ j,F u (pick (comp G u x0) j)=true → j≠b → reindex G (comp G u x0) b j=true)
    (hstrip : 0<HubEndpointCheck.strip p (d+1-p))
    (hcheap : (insideEdges G (comp G u x0)).card+2-(comp G u x0).card + (d-1-(outside G u x0).card)≤HubEndpointCheck.sFor d p) :
    let K:=comp G u x0
    let A:=reindex G K
    let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
    let X:=D.erase b
    let R:=nonnbr A b

    let B:=reindex F K


    let W:=activeVertices A b X R
    let X':=X∩W
    let R':=R∩W
    let t:=stripVertexWeight A B W X' R'
    (insideEdges A W).card+2≤d+1-p+HubEndpointCheck.strip p (d+1-p) ∧
    (∀ v∈W,0≤t v ∧ t v≤p) ∧ ((p*(d+1-p):ℕ):ℤ)≤∑ v∈W,t v ∧
    (∀ x∈W,(∃ y∈X',ReachWithin A W x y) ∧ ∃ z∈W\X',ReachWithin A W x z) ∧
    (∀ v w,stripAllowed A B W X' R' v w ↔ stripAllowed A B W X' R' w v) ∧
    (∀ v w,stripAllowed A B W X' R' v w → A v w=false ∧ v≠w) ∧
    (∀ v∈X',∀ w∉X',stripAllowed A B W X' R' v w → ∃ z∈W,A v z=true ∧ A z w=true) := by
  classical
  dsimp only
  let K:=comp G u x0
  let r:=d-1-(outside G u x0).card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let B:=reindex F K
  let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
  have hN : 2*d<n := by omega
  obtain ⟨_,hdC,hKC,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change K.card=d+p+r at hKC
  have hDK : nbr F u⊆K := D_in_comp hsG hsF hlF hdis hf hcover hN hx0
  have hD : D.card=d := by
    change (univ.filter (fun i : Fin K.card=>F u (pick K i)=true)).card=d
    rw [card_filter]
    exact (reindex_D_count K u hDK).trans hdC
  have hconn := reindex_connected (u:=u) (x0:=x0) hsG hlG
  have heA : (edgeSet A).card=(insideEdges G K).card := reindex_edges K
  have hlow : K.card-1≤(edgeSet A).card := connected_edges_lower (by omega) hconn
  have he : (edgeSet A).card+2=K.card+m := by dsimp [m]; omega
  have hm : 1≤m := by omega
  have hBD : ∀ x∈D,GraphClassRows.d B x=r := fun i hi=>local_F_degree hsG hsF hlF hdis hf hcover hN hx0 i (mem_filter.mp hi).2
  have hBL : ∀ x∉D,GraphClassRows.d B x=d := by
    intro i hi
    have hyD : F u (pick K i)=false := by
      cases h : F u (pick K i)
      · rfl
      · exact (hi (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
    have hsub := L_F_in_comp hsG hsF hlF hdis hf hcover hN hx0 (pick_mem K i) hyD
    change GraphClassRows.d (reindex F K) i=d
    rw [reindex_degree,inter_eq_left.mpr hsub,nbr_card,hf]
  have hnear : ∀ x y,x∈D → B x y=false → near A x y := fun i j hi hj=>local_D_near hsF hdis hcover i j (mem_filter.mp hi).2 hj
  have hbD : b∈D := mem_filter.mpr ⟨mem_univ _,hb⟩
  have hAdj' : ∀ x∈D.erase b,A b x=true := fun x hx=>hAdj x (mem_filter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1

  let j:=d+1-p
  let T:=HubEndpointCheck.strip p j
  obtain ⟨hp3,hj3,hj4,hdiv⟩:=HubEndpointCheck.strip_pos_spec hstrip
  have hT := HubEndpointCheck.strip_bound_nat p j
  have hcr : HubEndpointCheck.cr (2*p*j)≤j := by
    apply (HubEndpointCheck.cr_le_iff _ _).2
    exact Nat.mul_le_mul_right j (by omega)
  have hform : HubEndpointCheck.sFor d p=j+T-1 := by
    change max (HubEndpointCheck.cr (2*p*j)) (j+1-j/(2*p))+T-1=j+T-1
    rw [hdiv,Nat.add_sub_cancel,max_eq_right hcr]
  change m+r≤HubEndpointCheck.sFor d p at hcheap
  rw [hform] at hcheap

  let X:=D.erase b
  let R:=nonnbr A b
  let W:=activeVertices A b X R
  obtain ⟨_,_,_,_,hRX,_,_,_⟩:=hub_split hKC hbD hD (fun _=>hlG _) (fun _=>hlF _) (fun _ _=>hdis _ _) (hBD b hbD) hfull hAdj'
  change Disjoint R X at hRX
  have hsA : ∀ x y,A x y=A y x := fun _ _=>hsG _ _
  have hsB : ∀ x y,B x y=B y x := fun _ _=>hsF _ _
  have hlA : ∀ x,A x x=false := fun _=>hlG _
  have hlB : ∀ x,B x x=false := fun _=>hlF _
  have hdisAB : ∀ x y,A x y=true → B x y=false := fun _ _=>hdis _ _
  obtain ⟨htcap,hsupply⟩:=hub_recolour_strip hKC hbD hD (by omega) (by omega) hm hsA hsB hlA hlB hdisAB hBD hBL hnear he hfull hAdj' hp3 hj3 hj4 hT hcheap
  have hbE : (insideEdges A W).card≤m+r-1 := active_edges_budget hKC (by omega) hm hsA hlA he hfull
  have hEdge : (insideEdges A W).card+2≤j+T := by omega
  refine ⟨hEdge,htcap,hsupply,?_,?_,?_,?_⟩
  · intro x hx
    exact active_within_has_colours hsA hRX.symm hx
  · exact stripAllowed_symmetric hsA hsB
  · intro v w
    exact stripAllowed_nonedge hdisAB hlB
  · intro v hv w hw
    exact stripAllowed_cross_twohop (active_set_disjoint hRX.symm) hdisAB hlB hv hw
#print axioms actual_second_hub_part9_frame

end WindowStructure
