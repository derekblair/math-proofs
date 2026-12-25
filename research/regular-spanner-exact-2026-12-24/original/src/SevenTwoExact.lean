import GlobalTwoFinal
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
def sevenTwoForbidden : Finset (Fin 10×Fin 10) := {(0,1),(1,2),(2,3),(0,3),(4,5),(5,6),(6,7),(7,8),(8,9),(4,9)}
def sevenTwoEdges : Finset (Fin 10×Fin 10) := {(0,6),(0,9),(1,3),(1,4),(1,7),(2,6),(2,9),(3,5),(3,8),(4,6),(5,9),(6,8),(7,9)}
def sevenTwoA (x y:Fin 10) : Bool := decide (edgeLabel x y∈sevenTwoEdges)
def sevenTwoQ (x y:Fin 10) : Prop := x≠y ∧ edgeLabel x y∉sevenTwoForbidden
instance instDecidableSevenTwoQ (x y:Fin 10) : Decidable (sevenTwoQ x y) := by unfold sevenTwoQ; infer_instance
theorem sevenTwoSym : ∀ x y,sevenTwoA x y=sevenTwoA y x:=by decide
theorem sevenTwoLoop : ∀ x,sevenTwoA x x=false:=by decide
theorem sevenTwoQSym : ∀ x y,sevenTwoQ x y↔sevenTwoQ y x:=by decide
theorem sevenTwoQLoop : ∀ x,¬sevenTwoQ x x:=by decide
theorem sevenTwoQDegree : ∀ x,(univ.filter (sevenTwoQ x)).card=7:=by decide
theorem sevenTwoSubset : ∀ x y,sevenTwoA x y=true→sevenTwoQ x y:=by decide
theorem sevenTwoCover : ∀ x y,sevenTwoQ x y→x=y∨sevenTwoA x y=true∨∃ z:Fin 10,sevenTwoA x z=true∧sevenTwoA z y=true := by decide
theorem sevenTwoEdgeCount : (edgeSet sevenTwoA).card=13:=by decide
open Classical in
theorem sevenTwoSeed : GoodSeed 7 10 13 := by
  refine ⟨sevenTwoA,sevenTwoQ,sevenTwoSym,sevenTwoLoop,sevenTwoQSym,sevenTwoQLoop,?_,sevenTwoSubset,?_,sevenTwoEdgeCount⟩
  · intro x
    have h:(@Finset.filter (Fin 10) (sevenTwoQ x) (fun y=>Classical.propDecidable (sevenTwoQ x y)) univ)=
       (@Finset.filter (Fin 10) (sevenTwoQ x) (fun y=>instDecidableSevenTwoQ x y) univ):=by ext y; simp
    rw [h]
    exact sevenTwoQDegree x
  · intro x y h
    rcases sevenTwoCover x y h with h|h|⟨z,h1,h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨z,mem_univ _,h1,h2⟩)
theorem sevenTwoExact {q:ℕ} (hq:1≤q) :
    GoodSeed 7 (q*8+2) (q*7+6) ∧ ∀ e,GoodSeed 7 (q*8+2) e→q*7+6≤e := by
  constructor
  · have h:=goodSeed_extend (q-1) sevenTwoSeed
    rwa [show (q-1)*(7+1)+10=q*8+2 by omega,show (q-1)*7+13=q*7+6 by omega] at h
  · intro e he
    obtain ⟨A,Q,hs,hl,hqs,hql,hqd,haq,hcov,hee⟩:=he
    have h:=original_global_two_residue_lower A Q (k:=7) (q:=q) (by decide) rfl hs hl haq hqs hqd hql hcov
    rw [hee] at h
    omega
#print axioms sevenTwoExact
end ShapeReduction
