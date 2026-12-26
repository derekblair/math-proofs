import ShapeAOriginalComplete
open Finset Classical GraphClassRows WindowStructure
namespace ShapeANoHub
variable {n:ℕ}
noncomputable def eraseInternal (A:Fin n→Fin n→Bool) (C:Finset (Fin n)) (x y:Fin n) : Bool :=
  if x∈C∧y∈C then false else A x y
theorem eraseInternal_symm {A:Fin n→Fin n→Bool} {C:Finset (Fin n)}
    (hs:∀ x y,A x y=A y x) : ∀ x y,eraseInternal A C x y=eraseInternal A C y x := by
  intro x y
  simp [eraseInternal,and_comm,hs]
theorem eraseInternal_loop {A:Fin n→Fin n→Bool} {C:Finset (Fin n)}
    (hl:∀ x,A x x=false) : ∀ x,eraseInternal A C x x=false := by
  intro x
  simp [eraseInternal,hl]
theorem eraseInternal_edge_subset {A:Fin n→Fin n→Bool} {C:Finset (Fin n)} :
    ∀ x y,eraseInternal A C x y=true→A x y=true := by
  intro x y h
  by_cases hc:x∈C∧y∈C <;> simp [eraseInternal,hc] at h
  exact h
theorem monochrome_erase_preserves_near (A:Fin n→Fin n→Bool) (C:Finset (Fin n)) (s:Fin n)
    (hs:∀ x y,A x y=A y x)
    (hsc:s∉C) (hstar:∀ x∈C,A x s=true)
    (hclosed:∀ x∈C,∀ y,A x y=true→y∈C∨y=s)
    {x y:Fin n} (h:near A x y) : near (eraseInternal A C) x y := by
  have hstar':∀ x∈C,eraseInternal A C x s=true:=by
    intro x hx; simp [eraseInternal,hsc,hstar x hx]
  have hstar'' :∀ x∈C,eraseInternal A C s x=true:=by
    intro x hx; rw [eraseInternal_symm hs]; exact hstar' x hx
  have he:∀ a b,A a b=true→¬(a∈C∧b∈C)→eraseInternal A C a b=true:=by
    intro a b h hab; simp [eraseInternal,hab,h]
  have hpath:∀ a b,a∈C→b∈C∨b=s→near (eraseInternal A C) a b:=by
    intro a b ha hb
    rcases hb with hb|rfl
    · exact Or.inr (Or.inr ⟨s,hstar' a ha,hstar'' b hb⟩)
    · exact Or.inr (Or.inl (hstar' a ha))
  rcases h with h|h|⟨z,hxz,hzy⟩
  · exact Or.inl h
  · by_cases hc:x∈C∧y∈C
    · exact hpath x y hc.1 (Or.inl hc.2)
    · exact Or.inr (Or.inl (he x y h hc))
  · by_cases h1:x∈C∧z∈C
    · exact hpath x y h1.1 (hclosed z h1.2 y hzy)
    · by_cases h2:z∈C∧y∈C
      · have hh:=hclosed z h2.1 x (by rw [hs]; exact hxz)
        exact near_symm (eraseInternal_symm hs) (hpath y x h2.2 hh)
      · exact Or.inr (Or.inr ⟨z,he x z hxz h1,he z y hzy h2⟩)
#print axioms monochrome_erase_preserves_near
theorem monochrome_erase_strict (A:Fin n→Fin n→Bool) (C:Finset (Fin n))
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    {a b:Fin n} (ha:a∈C) (hb:b∈C) (hab:A a b=true) :
    (edgeSet (eraseInternal A C)).card<(edgeSet A).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro v hv
    have hv':=(mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,hv'.1,eraseInternal_edge_subset _ _ hv'.2⟩
  · intro he
    have h1:edgeLabel a b∈edgeSet A:=(edgeLabel_mem hs hl a b).mpr hab
    rw [←he] at h1
    have hh:eraseInternal A C a b=true:=(edgeLabel_mem (eraseInternal_symm hs) (eraseInternal_loop hl) a b).mp h1
    simp [eraseInternal,ha,hb] at hh
#print axioms monochrome_erase_strict

theorem monochrome_erase_Q (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (C:Finset (Fin n)) (s:Fin n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hcover:∀ x y,Q x y→near A x y)
    (hsc:s∉C) (hstar:∀ x∈C,A x s=true)
    (hclosed:∀ x∈C,∀ y,A x y=true→y∈C∨y=s)
    (hminimal:∀ A':Fin n→Fin n→Bool,
      (∀ x y,A' x y=A' y x)→(∀ x,A' x x=false)→
      (∀ x y,A' x y=true→Q x y)→(∀ x y,Q x y→near A' x y)→
      (edgeSet A).card≤(edgeSet A').card) :
    ∀ a∈C,∀ b∈C,A a b=false := by
  intro a ha b hb
  by_contra! h
  have hab:A a b=true:=by cases h':A a b <;> simp_all
  have hstrict:=monochrome_erase_strict A C hs hl ha hb hab
  have hmin:=hminimal (eraseInternal A C) (eraseInternal_symm hs) (eraseInternal_loop hl)
    (fun x y h=>hAQ x y (eraseInternal_edge_subset x y h))
    (fun x y h=>monochrome_erase_preserves_near A C s hs hsc hstar hclosed (hcover x y h))
  omega
#print axioms monochrome_erase_Q
theorem mixed_components_colour_cap {I:Type*} [DecidableEq I] (A:Fin n→Fin n→Bool)
    (O:Finset (Fin n)) (b:Fin n) (col:Fin n→I) (i:I)
    (hb:b∉O) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hmix:∀ q∈roots (inducedAdj A O) b O,∃ v∈comp (inducedAdj A O) b q,col v≠i) :
    (O.filter (fun v=>col v=i)).card≤(insideEdges A O).card := by
  let J:=inducedAdj A O
  let R:=roots J b O
  let C:=comp J b
  let E:=fun q=>C q |>.filter (fun v=>col v=i)
  have hpart:=centre_component_partition (W:=O) (z:=b) hs
  change R.biUnion C=O.erase b ∧ (↑R:Set (Fin n)).PairwiseDisjoint C at hpart
  rw [erase_eq_of_notMem hb] at hpart
  have hdis:(↑R:Set (Fin n)).PairwiseDisjoint E:=by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact Finset.disjoint_left.mp (hpart.2 hx hy hne) (mem_filter.mp hv).1 (mem_filter.mp hv').1
  have heq:R.biUnion E=O.filter (fun v=>col v=i):=by
    ext v
    constructor
    · intro hv
      obtain ⟨q,hq,hv⟩:=mem_biUnion.mp hv
      exact mem_filter.mpr ⟨by rw [←hpart.1]; exact mem_biUnion.mpr ⟨q,hq,(mem_filter.mp hv).1⟩,(mem_filter.mp hv).2⟩
    · intro hv
      have hh: v∈R.biUnion C:=by rw [hpart.1]; exact (mem_filter.mp hv).1
      obtain ⟨q,hq,hv'⟩:=mem_biUnion.mp hh
      exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hv',(mem_filter.mp hv).2⟩⟩
  have hlocal:∀ q∈R,(E q).card≤(insideEdges A (C q)).card:=by
    intro q hq
    obtain ⟨v,hv,hvne⟩:=hmix q hq
    have hsub:E q⊆(C q).erase v:=by
      intro x hx
      have hxv:x≠v:=fun he=>hvne (he ▸ (mem_filter.mp hx).2)
      exact mem_erase.mpr ⟨hxv,(mem_filter.mp hx).1⟩
    have hc:=card_le_card hsub
    rw [card_erase_of_mem hv] at hc
    change (E q).card≤(C q).card-1 at hc
    have hsize:=centre_component_size hs hl hq
    change (C q).card≤(insideEdges A (C q)).card+1 at hsize
    omega
  rw [←heq,card_biUnion hdis]
  have hsum:=centre_component_edges (W:=O) (z:=b) hs
  change ∑ q∈R,(insideEdges A (C q)).card=(insideEdges A (O.erase b)).card at hsum
  rw [erase_eq_of_notMem hb] at hsum
  exact (sum_le_sum hlocal).trans_eq hsum
#print axioms mixed_components_colour_cap
theorem minimal_outside_colour_cap {I:Type*} [DecidableEq I]
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W O:Finset (Fin n)) (b:Fin n) (col:Fin n→Option I) (sup:I→Fin n)
    (hOW:O⊆W) (hb:b∉O)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hcover:∀ x y,Q x y→near A x y)
    (hsup:∀ i,sup i∉W)
    (hstar:∀ x∈O,∀ i,col x=some i→A x (sup i)=true)
    (hext:∀ x∈O,∀ y∉W,A x y=true→∀ i,col x=some i→y=sup i)
    (hclosed:∀ x∈O,∀ y∈W,A x y=true→y∈O)
    (hdeg:∀ x∈O,∃ y∈W,A x y=true)
    (hminimal:∀ A':Fin n→Fin n→Bool,
      (∀ x y,A' x y=A' y x)→(∀ x,A' x x=false)→
      (∀ x y,A' x y=true→Q x y)→(∀ x y,Q x y→near A' x y)→
      (edgeSet A).card≤(edgeSet A').card) :
    ∀ i,(O.filter (fun v=>col v=some i)).card≤(insideEdges A O).card := by
  intro i
  apply mixed_components_colour_cap A O b col (some i) hb hs hl
  intro q hq
  by_contra! hmono
  let C:=comp (inducedAdj A O) b q
  have hqO:q∈O:=(mem_erase.mp (mem_filter.mp hq).1).2
  have hCO:C⊆O:=subset_trans (inducedComp_subset hqO) (erase_subset _ _)
  have hqC:q∈C:=comp_mem.mpr ⟨fun h=>hb (h ▸ hqO),Relation.ReflTransGen.refl⟩
  have hCstar:∀ x∈C,A x (sup i)=true:=fun x hx=>hstar x (hCO hx) i (hmono x hx)
  have hCclosed : ∀ x∈C,∀ y,A x y=true→y∈C∨y=sup i := by
    intro x hx y hA
    by_cases hy:y∈W
    · have hyO:=hclosed x (hCO hx) y hy hA
      exact Or.inl (generic_near_component hb hqO hx hyO (Or.inr (Or.inl hA)))
    · exact Or.inr (hext x (hCO hx) y hy hA i (hmono x hx))
  have hAfalse:=monochrome_erase_Q A Q C (sup i) hs hl hAQ hcover (fun h=>hsup i (hOW (hCO h))) hCstar hCclosed hminimal
  obtain ⟨y,hy,hAy⟩:=hdeg q hqO
  have hyO:=hclosed q hqO y hy hAy
  have hyC:=generic_near_component hb hqO hqC hyO (Or.inr (Or.inl hAy))
  rw [hAfalse q hqC y hyC] at hAy
  contradiction
#print axioms minimal_outside_colour_cap
end ShapeANoHub
