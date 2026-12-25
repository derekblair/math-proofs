import StarSeed
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {m n:ℕ}
def sumRel (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop) : Fin m ⊕ Fin n→Fin m ⊕ Fin n→Prop
  | .inl x,.inl y=>R x y
  | .inr x,.inr y=>S x y
  | _,_=>False
def sumAdj (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool) : Fin m ⊕ Fin n→Fin m ⊕ Fin n→Bool
  | .inl x,.inl y=>A x y
  | .inr x,.inr y=>B x y
  | _,_=>false
def unionRel (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop) (x y:Fin (m+n)) :=
  sumRel R S (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)
def unionAdj (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool) (x y:Fin (m+n)) :=
  sumAdj A B (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)
theorem unionRel_degree_left (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop) (x:Fin m) :
    (univ.filter (unionRel R S (finSumFinEquiv (Sum.inl x)))).card=(univ.filter (R x)).card := by
  symm
  apply Finset.card_bij (fun y _=>finSumFinEquiv (Sum.inl y))
  · intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold unionRel
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (mem_filter.mp hy).2
  · intro a _ b _ h
    exact Sum.inl.inj (finSumFinEquiv.injective h)
  · intro y hy
    obtain ⟨z,rfl⟩:=finSumFinEquiv.surjective y
    have h := (mem_filter.mp hy).2
    unfold unionRel at h
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
    cases z with
    | inl t => exact ⟨t,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    | inr t => exact False.elim h
theorem unionRel_degree_right (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop) (x:Fin n) :
    (univ.filter (unionRel R S (finSumFinEquiv (Sum.inr x)))).card=(univ.filter (S x)).card := by
  symm
  apply Finset.card_bij (fun y _=>finSumFinEquiv (Sum.inr y))
  · intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold unionRel
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (mem_filter.mp hy).2
  · intro a _ b _ h
    exact Sum.inr.inj (finSumFinEquiv.injective h)
  · intro y hy
    obtain ⟨z,rfl⟩:=finSumFinEquiv.surjective y
    have h := (mem_filter.mp hy).2
    unfold unionRel at h
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
    cases z with
    | inl t => exact False.elim h
    | inr t => exact ⟨t,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
theorem unionAdj_symm (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool)
    (ha:∀ x y,A x y=A y x) (hb:∀ x y,B x y=B y x) : ∀ x y,unionAdj A B x y=unionAdj A B y x := by
  intro x y
  unfold unionAdj
  cases finSumFinEquiv.symm x <;> cases finSumFinEquiv.symm y <;> simp [sumAdj,ha,hb]
theorem unionAdj_loop (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool)
    (ha:∀ x,A x x=false) (hb:∀ x,B x x=false) : ∀ x,unionAdj A B x x=false := by
  intro x
  unfold unionAdj
  cases finSumFinEquiv.symm x <;> simp [sumAdj,ha,hb]
theorem unionRel_symm (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop)
    (ha:∀ x y,R x y↔R y x) (hb:∀ x y,S x y↔S y x) : ∀ x y,unionRel R S x y↔unionRel R S y x := by
  intro x y
  unfold unionRel
  cases finSumFinEquiv.symm x <;> cases finSumFinEquiv.symm y <;> simp [sumRel,ha,hb]
theorem unionRel_loop (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop)
    (ha:∀ x,¬R x x) (hb:∀ x,¬S x x) : ∀ x,¬unionRel R S x x := by
  intro x
  unfold unionRel
  cases finSumFinEquiv.symm x <;> simp [sumRel,ha,hb]
theorem unionRel_degree (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop) {k:ℕ}
    (ha:∀ x,(univ.filter (R x)).card=k) (hb:∀ x,(univ.filter (S x)).card=k) :
    ∀ x,(univ.filter (unionRel R S x)).card=k := by
  intro x
  obtain ⟨z,rfl⟩:=finSumFinEquiv.surjective x
  cases z with
  | inl a => exact (unionRel_degree_left R S a).trans (ha a)
  | inr b => exact (unionRel_degree_right R S b).trans (hb b)
theorem unionAdj_subset (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool)
    (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop)
    (ha:∀ x y,A x y=true→R x y) (hb:∀ x y,B x y=true→S x y) :
    ∀ x y,unionAdj A B x y=true→unionRel R S x y := by
  intro x y
  unfold unionAdj unionRel
  cases finSumFinEquiv.symm x <;> cases finSumFinEquiv.symm y <;> simp [sumAdj,sumRel]
  · exact ha _ _
  · exact hb _ _
theorem unionAdj_cover (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool)
    (R:Fin m→Fin m→Prop) (S:Fin n→Fin n→Prop)
    (ha:∀ x y,R x y→stripNear A univ x y) (hb:∀ x y,S x y→stripNear B univ x y) :
    ∀ x y,unionRel R S x y→stripNear (unionAdj A B) univ x y := by
  intro x y
  obtain ⟨u,rfl⟩:=finSumFinEquiv.surjective x
  obtain ⟨v,rfl⟩:=finSumFinEquiv.surjective y
  cases u with
  | inl a =>
    cases v with
    | inr b => simp [unionRel,sumRel]
    | inl b =>
      intro h
      have h':R a b:=by simpa [unionRel,sumRel] using h
      rcases ha a b h' with he|he|⟨z,_,h1,h2⟩
      · exact Or.inl (by rw [he])
      · exact Or.inr (Or.inl (by simpa [unionAdj,sumAdj] using he))
      · exact Or.inr (Or.inr ⟨finSumFinEquiv (Sum.inl z),mem_univ _,by simpa [unionAdj,sumAdj] using h1,by simpa [unionAdj,sumAdj] using h2⟩)
  | inr a =>
    cases v with
    | inl b => simp [unionRel,sumRel]
    | inr b =>
      intro h
      have h':S a b:=by simpa [unionRel,sumRel] using h
      rcases hb a b h' with he|he|⟨z,_,h1,h2⟩
      · exact Or.inl (by rw [he])
      · exact Or.inr (Or.inl (by simpa [unionAdj,sumAdj] using he))
      · exact Or.inr (Or.inr ⟨finSumFinEquiv (Sum.inr z),mem_univ _,by simpa [unionAdj,sumAdj] using h1,by simpa [unionAdj,sumAdj] using h2⟩)
theorem unionAdj_degree_left (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool) (x:Fin m) :
    GraphClassRows.d (unionAdj A B) (finSumFinEquiv (Sum.inl x))=GraphClassRows.d A x := by
  rw [←nbr_card,←nbr_card]
  symm
  apply Finset.card_bij (fun y _=>finSumFinEquiv (Sum.inl y))
  · intro y hy
    have h:A x y=true:=by simpa [nbr] using hy
    change finSumFinEquiv (Sum.inl y)∈nbr (unionAdj A B) (finSumFinEquiv (Sum.inl x))
    simp [nbr,unionAdj,sumAdj,h]
  · intro a _ b _ h
    exact Sum.inl.inj (finSumFinEquiv.injective h)
  · intro y hy
    obtain ⟨z,rfl⟩:=finSumFinEquiv.surjective y
    have h:sumAdj A B (Sum.inl x) z=true:=by simpa [nbr,unionAdj] using hy
    cases z with
    | inl t => exact ⟨t,by simpa [nbr,sumAdj] using h,rfl⟩
    | inr t => simp [sumAdj] at h
theorem unionAdj_degree_right (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool) (x:Fin n) :
    GraphClassRows.d (unionAdj A B) (finSumFinEquiv (Sum.inr x))=GraphClassRows.d B x := by
  rw [←nbr_card,←nbr_card]
  symm
  apply Finset.card_bij (fun y _=>finSumFinEquiv (Sum.inr y))
  · intro y hy
    have h:B x y=true:=by simpa [nbr] using hy
    change finSumFinEquiv (Sum.inr y)∈nbr (unionAdj A B) (finSumFinEquiv (Sum.inr x))
    simp [nbr,unionAdj,sumAdj,h]
  · intro a _ b _ h
    exact Sum.inr.inj (finSumFinEquiv.injective h)
  · intro y hy
    obtain ⟨z,rfl⟩:=finSumFinEquiv.surjective y
    have h:sumAdj A B (Sum.inr x) z=true:=by simpa [nbr,unionAdj] using hy
    cases z with
    | inl t => simp [sumAdj] at h
    | inr t => exact ⟨t,by simpa [nbr,sumAdj] using h,rfl⟩
theorem unionAdj_edges (A:Fin m→Fin m→Bool) (B:Fin n→Fin n→Bool)
    (ha:∀ x y,A x y=A y x) (hal:∀ x,A x x=false)
    (hb:∀ x y,B x y=B y x) (hbl:∀ x,B x x=false) :
    (edgeSet (unionAdj A B)).card=(edgeSet A).card+(edgeSet B).card := by
  have hsum:=Fintype.sum_equiv finSumFinEquiv
    (fun x=>GraphClassRows.d (unionAdj A B) (finSumFinEquiv x)) (GraphClassRows.d (unionAdj A B)) (fun _=>rfl)
  rw [Fintype.sum_sum_type] at hsum
  simp_rw [unionAdj_degree_left,unionAdj_degree_right] at hsum
  rw [degreeSumEdges A ha hal,degreeSumEdges B hb hbl,
      degreeSumEdges _ (unionAdj_symm A B ha hb) (unionAdj_loop A B hal hbl)] at hsum
  omega
def GoodSeed (k n e:ℕ) : Prop :=
  ∃ (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop),
    (∀ x y,A x y=A y x) ∧ (∀ x,A x x=false) ∧
    (∀ x y,Q x y↔Q y x) ∧ (∀ x,¬Q x x) ∧
    (∀ x,(univ.filter (Q x)).card=k) ∧
    (∀ x y,A x y=true→Q x y) ∧ (∀ x y,Q x y→stripNear A univ x y) ∧
    (edgeSet A).card=e
theorem goodSeed_union {k a b:ℕ} (ha:GoodSeed k m a) (hb:GoodSeed k n b) :
    GoodSeed k (m+n) (a+b) := by
  obtain ⟨A,R,has,hal,hrs,hrl,hrd,haR,hac,hae⟩:=ha
  obtain ⟨B,S,hbs,hbl,hss,hsl,hsd,hbS,hbc,hbe⟩:=hb
  exact ⟨unionAdj A B,unionRel R S,unionAdj_symm A B has hbs,unionAdj_loop A B hal hbl,
    unionRel_symm R S hrs hss,unionRel_loop R S hrl hsl,unionRel_degree R S hrd hsd,
    unionAdj_subset A B R S haR hbS,unionAdj_cover A B R S hac hbc,
    (unionAdj_edges A B has hal hbs hbl).trans (by rw [hae,hbe])⟩
theorem goodSeed_star (k:ℕ) : GoodSeed k (k+1) k := by
  obtain ⟨hs,hl,hrs,hrl,_,hAQ,hc,he⟩:=star_seed_exact k
  refine ⟨starSeed k,fun x y=>x≠y,hs,hl,hrs,hrl,?_,hAQ,hc,he⟩
  intro x
  have h:(@Finset.filter (Fin (k+1)) (fun y=>x≠y) (fun y=>Classical.propDecidable (x≠y)) univ)=univ.erase x:=by ext y; simp [ne_comm]
  rw [h,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
  omega
theorem goodSeed_empty (k:ℕ) : GoodSeed k 0 0 := by
  refine ⟨fun x=>Fin.elim0 x,fun x=>Fin.elim0 x,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro x; exact Fin.elim0 x) | decide
theorem goodSeed_many_stars (k q:ℕ) : GoodSeed k (q*(k+1)) (q*k) := by
  induction q with
  | zero => simpa using goodSeed_empty k
  | succ q ih =>
    simpa only [Nat.succ_mul] using goodSeed_union ih (goodSeed_star k)
theorem goodSeed_extend {k m e:ℕ} (q:ℕ) (h:GoodSeed k m e) :
    GoodSeed k (q*(k+1)+m) (q*k+e) :=
  goodSeed_union (goodSeed_many_stars k q) h
#print axioms goodSeed_extend
#print axioms unionAdj_edges
#print axioms unionAdj_cover
#print axioms unionRel_degree
end
end ShapeReduction
