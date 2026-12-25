import CycleSeed
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
def upper6 : Finset (Fin 6×Fin 6) := univ.filter (fun p=>p.1<p.2)
def reg6Q (Q:Finset (Fin 6×Fin 6)) : Prop :=
  ∀ x:Fin 6,(univ.filter (fun y=>edgeLabel x y∈Q)).card=3
instance (Q:Finset (Fin 6×Fin 6)) : Decidable (reg6Q Q) := by unfold reg6Q; infer_instance
def near6 (A:Finset (Fin 6×Fin 6)) (x y:Fin 6) : Prop :=
  x=y ∨ edgeLabel x y∈A ∨ ∃ z:Fin 6,edgeLabel x z∈A ∧ edgeLabel z y∈A
instance (A:Finset (Fin 6×Fin 6)) (x y:Fin 6) : Decidable (near6 A x y) := by unfold near6; infer_instance
def covers6 (A Q:Finset (Fin 6×Fin 6)) : Prop :=
  ∀ x y:Fin 6,edgeLabel x y∈Q→near6 A x y
instance (A Q:Finset (Fin 6×Fin 6)) : Decidable (covers6 A Q) := by unfold covers6; infer_instance
def allReg6 : Finset (Finset (Fin 6×Fin 6)) := (upper6.powersetCard 9).filter reg6Q
open Classical in
theorem six_no_graph_of_enum
    (henum:∀ Q∈allReg6,∀ A∈Q.powersetCard 6,¬covers6 A Q)
    (A:Fin 6→Fin 6→Bool) (Q:Fin 6→Fin 6→Prop)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=3)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (he:(edgeSet A).card=6) : False := by
  classical
  let T:Fin 6→Fin 6→Bool:=fun x y=>decide (Q x y)
  have hts:∀ x y,T x y=T y x:=by intro x y; simp [T,hQsym]
  have htl:∀ x,T x x=false:=by intro x; simp [T,hQloop]
  have hQlabel : ∀ x y,edgeLabel x y∈edgeSet T↔Q x y:=by
    intro x y
    rw [edgeLabel_mem hts htl]
    simp [T]
  have hQin : edgeSet T⊆upper6:=by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  have hreg:reg6Q (edgeSet T):=by
    intro x
    have hh: univ.filter (fun y=>edgeLabel x y∈edgeSet T)=univ.filter (Q x):=by
      ext y
      simp [hQlabel]
    change (univ.filter (fun y=>edgeLabel x y∈edgeSet T)).card=3
    rw [hh,hQdeg]
  have hdeg:∀ x,GraphClassRows.d T x=3:=by
    intro x
    rw [←nbr_card]
    have h:nbr T x=univ.filter (Q x):=by ext y; simp [nbr,T]
    rw [h,hQdeg]
  have hsum:=degreeSumEdges T hts htl
  simp_rw [hdeg] at hsum
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hsum
  have hc:(edgeSet T).card=9:=by omega
  have hQmem:edgeSet T∈allReg6:=by
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hQin,hc⟩,hreg⟩
  have hsub:edgeSet A⊆edgeSet T:=by
    intro p h
    have hh: p.1<p.2 ∧ A p.1 p.2=true:=(mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,hh.1,by simp [T,hAQ _ _ hh.2]⟩
  have hAc:edgeSet A∈(edgeSet T).powersetCard 6:=mem_powersetCard.mpr ⟨hsub,he⟩
  apply henum _ hQmem _ hAc
  intro x y hxy
  rcases hcover x y ((hQlabel _ _).mp hxy) with h|h|⟨z,_,hxz,hzy⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ((edgeLabel_mem hs hl _ _).mpr h))
  · exact Or.inr (Or.inr ⟨z,(edgeLabel_mem hs hl _ _).mpr hxz,(edgeLabel_mem hs hl _ _).mpr hzy⟩)
def prismQ (x y:Fin 6) : Prop :=
  (x.val/3=y.val/3 ∧ x≠y) ∨ x.val+3=y.val ∨ y.val+3=x.val
instance (x y:Fin 6) : Decidable (prismQ x y):=by unfold prismQ; infer_instance
def prismA (x y:Fin 6) : Bool :=
  decide (prismQ x y ∧ ¬((x=1∧y=2)∨(x=2∧y=1)∨(x=4∧y=5)∨(x=5∧y=4)))
theorem prism_sym : ∀ x y,prismA x y=prismA y x := by decide
theorem prism_loop : ∀ x,prismA x x=false := by decide
theorem prism_qsym : ∀ x y,prismQ x y↔prismQ y x := by decide
theorem prism_qloop : ∀ x,¬prismQ x x := by decide
theorem prism_qdegree : ∀ x,(univ.filter (prismQ x)).card=3 := by decide
theorem prism_subset : ∀ x y,prismA x y=true→prismQ x y:=by decide
theorem prism_coverage : ∀ x y,prismQ x y→x=y∨prismA x y=true∨∃ z:Fin 6,prismA x z=true∧prismA z y=true:=by decide
theorem prism_edges : (edgeSet prismA).card=7 := by decide
open Classical in
theorem prism_seed : GoodSeed 3 6 7 := by
  refine ⟨prismA,prismQ,prism_sym,prism_loop,prism_qsym,prism_qloop,?_,prism_subset,?_,prism_edges⟩
  · intro x
    have h:(@Finset.filter (Fin 6) (prismQ x) (fun y=>Classical.propDecidable (prismQ x y)) univ)=
       (@Finset.filter (Fin 6) (prismQ x) (fun y=>instDecidablePrismQ x y) univ):=by ext y; simp
    rw [h]
    exact prism_qdegree x
  · intro x y h
    rcases prism_coverage x y h with h|h|⟨z,h1,h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨z,mem_univ _,h1,h2⟩)
#print axioms prism_seed
#print axioms six_no_graph_of_enum
end ShapeReduction
