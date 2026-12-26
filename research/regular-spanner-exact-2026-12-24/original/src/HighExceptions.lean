import SixFourGlobal
import UnionSeed
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
def fiveFourForbidden : Finset (Fin 10×Fin 10) := {(0,2),(0,5),(0,8),(0,9),(1,3),(1,4),(1,7),(1,9),(2,3),(2,7),(2,8),(3,6),(3,9),(4,5),(4,6),(4,8),(5,6),(5,7),(6,9),(7,8)}
def fiveFourEdges : Finset (Fin 10×Fin 10) := {(0,6),(0,7),(1,6),(1,8),(2,6),(2,9),(3,7),(3,8),(4,7),(4,9),(5,8),(5,9)}
def fiveFourA (x y:Fin 10) : Bool := decide (edgeLabel x y∈fiveFourEdges)
def fiveFourQ (x y:Fin 10) : Prop := x≠y ∧ edgeLabel x y∉fiveFourForbidden
instance instDecidableFiveFourQ (x y:Fin 10) : Decidable (fiveFourQ x y) := by unfold fiveFourQ; infer_instance
theorem fiveFourSym : ∀ x y,fiveFourA x y=fiveFourA y x:=by decide
theorem fiveFourLoop : ∀ x,fiveFourA x x=false:=by decide
theorem fiveFourQSym : ∀ x y,fiveFourQ x y↔fiveFourQ y x:=by decide
theorem fiveFourQLoop : ∀ x,¬fiveFourQ x x:=by decide
theorem fiveFourQDegree : ∀ x,(univ.filter (fiveFourQ x)).card=5:=by decide
theorem fiveFourSubset : ∀ x y,fiveFourA x y=true→fiveFourQ x y:=by decide
theorem fiveFourCover : ∀ x y,fiveFourQ x y→x=y∨fiveFourA x y=true∨∃ z:Fin 10,fiveFourA x z=true∧fiveFourA z y=true := by decide
theorem fiveFourEdgeCount : (edgeSet fiveFourA).card=12:=by decide
open Classical in
theorem fiveFourSeed : GoodSeed 5 10 12 := by
  refine ⟨fiveFourA,fiveFourQ,fiveFourSym,fiveFourLoop,fiveFourQSym,fiveFourQLoop,?_,fiveFourSubset,?_,fiveFourEdgeCount⟩
  · intro x
    have h:(@Finset.filter (Fin 10) (fiveFourQ x) (fun y=>Classical.propDecidable (fiveFourQ x y)) univ)=
       (@Finset.filter (Fin 10) (fiveFourQ x) (fun y=>instDecidableFiveFourQ x y) univ):=by ext y; simp
    rw [h]
    exact fiveFourQDegree x
  · intro x y h
    rcases fiveFourCover x y h with h|h|⟨z,h1,h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨z,mem_univ _,h1,h2⟩)

def sixFourForbidden : Finset (Fin 11×Fin 11) := {(0,4),(0,5),(0,7),(0,10),(1,4),(1,5),(1,6),(1,10),(2,3),(2,6),(2,7),(2,9),(3,6),(3,7),(3,8),(4,8),(4,9),(5,8),(5,9),(6,7),(8,10),(9,10)}
def sixFourEdges : Finset (Fin 11×Fin 11) := {(0,6),(0,8),(0,9),(1,7),(1,8),(1,9),(2,8),(2,10),(3,9),(3,10),(4,10),(5,10),(6,10),(7,10)}
def sixFourA (x y:Fin 11) : Bool := decide (edgeLabel x y∈sixFourEdges)
def sixFourQ (x y:Fin 11) : Prop := x≠y ∧ edgeLabel x y∉sixFourForbidden
instance instDecidableSixFourQ (x y:Fin 11) : Decidable (sixFourQ x y) := by unfold sixFourQ; infer_instance
theorem sixFourSym : ∀ x y,sixFourA x y=sixFourA y x:=by decide
theorem sixFourLoop : ∀ x,sixFourA x x=false:=by decide
theorem sixFourQSym : ∀ x y,sixFourQ x y↔sixFourQ y x:=by decide
theorem sixFourQLoop : ∀ x,¬sixFourQ x x:=by decide
theorem sixFourQDegree : ∀ x,(univ.filter (sixFourQ x)).card=6:=by decide
theorem sixFourSubset : ∀ x y,sixFourA x y=true→sixFourQ x y:=by decide
theorem sixFourCover : ∀ x y,sixFourQ x y→x=y∨sixFourA x y=true∨∃ z:Fin 11,sixFourA x z=true∧sixFourA z y=true := by decide
theorem sixFourEdgeCount : (edgeSet sixFourA).card=14:=by decide
open Classical in
theorem sixFourSeed : GoodSeed 6 11 14 := by
  refine ⟨sixFourA,sixFourQ,sixFourSym,sixFourLoop,sixFourQSym,sixFourQLoop,?_,sixFourSubset,?_,sixFourEdgeCount⟩
  · intro x
    have h:(@Finset.filter (Fin 11) (sixFourQ x) (fun y=>Classical.propDecidable (sixFourQ x y)) univ)=
       (@Finset.filter (Fin 11) (sixFourQ x) (fun y=>instDecidableSixFourQ x y) univ):=by ext y; simp
    rw [h]
    exact sixFourQDegree x
  · intro x y h
    rcases sixFourCover x y h with h|h|⟨z,h1,h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨z,mem_univ _,h1,h2⟩)

theorem fiveFourExact {q:ℕ} (hq:1≤q) :
    GoodSeed 5 (q*6+4) (q*5+7) ∧ ∀ e,GoodSeed 5 (q*6+4) e→q*5+7≤e := by
  constructor
  · have h:=goodSeed_extend (q-1) fiveFourSeed
    rwa [show (q-1)*(5+1)+10=q*6+4 by omega,show (q-1)*5+12=q*5+7 by omega] at h
  · intro e he
    obtain ⟨A,Q,hs,hl,hqs,hql,hqd,haq,hcov,hee⟩:=he
    have h:=original_global_rigidity_cost_lower A Q (k:=5) (by decide) (by omega) hs hl haq hqs hqd hql hcov
    rw [hee] at h
    omega
theorem sixFourExact {q:ℕ} (hq:1≤q) :
    GoodSeed 6 (q*7+4) (q*6+8) ∧ ∀ e,GoodSeed 6 (q*7+4) e→q*6+8≤e := by
  constructor
  · have h:=goodSeed_extend (q-1) sixFourSeed
    rwa [show (q-1)*(6+1)+11=q*7+4 by omega,show (q-1)*6+14=q*6+8 by omega] at h
  · intro e he
    obtain ⟨A,Q,hs,hl,hqs,hql,hqd,haq,hcov,hee⟩:=he
    have h:=original_global_six_four_lower A Q (q:=q) rfl hs hl haq hqs hqd hql hcov
    rw [hee] at h
    omega
#print axioms fiveFourExact
#print axioms sixFourExact
end ShapeReduction
