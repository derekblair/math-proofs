import FiniteAnchorCandidate
import AnchorNine
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem original_twoFactor_eight_lower (A:Fin 8→Fin 8→Bool) (Q:Fin 8→Fin 8→Prop)
 (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
 (hAQ:∀ x y,A x y=true→Q x y) (hQs:∀ x y,Q x y↔Q y x)
 (hQd:∀ x,(univ.filter (Q x)).card=5) (hQl:∀ x,¬Q x x)
 (hCov:∀ x y,Q x y→stripNear A univ x y) : 10≤(edgeSet A).card := by
  by_contra! h
  obtain ⟨a,b,r,c,E,hab,hr1,hr2,hc1,hcr,ha,hb,hp,hE,hbudget,hloc⟩:=
    finite_anchor_candidate A Q (k:=5) (by decide) (by decide) hs hl hAQ hQs hQd hQl hCov (by omega)
  let E':(anchorRestEdges 8).powerset:=⟨E,mem_powerset.mpr hE⟩
  have hcases:(a=2∧b=2∧r=1∧c=1)∨(a=1∧b=2∧r=2∧c=1)∨(a=1∧b=1∧r=2∧c=2):=by omega
  rcases hcases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact anchor8_2211 E' (by change E.card≤3; omega) hloc
  · exact anchor8_1221 E' (by change E.card≤4; omega) hloc
  · exact anchor8_1122 E' (by change E.card≤3; omega) hloc
#print axioms original_twoFactor_eight_lower
end ShapeReduction
