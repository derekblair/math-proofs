import MathProofs.HasseJump.ExpressionProbeDiscovery
import MathProofs.HasseJump.ExpressionProbeDuality
import MathProofs.HasseJump.ExpressionProbeSearch

/-! # Local certificates for the only outstanding machine hypothesis

The numerical procedure need only return a triple of lists. The
independent lower witness is used in the proof and can be discarded.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Finset Exterior
open Cuts.Numeric (code)
open Profiles (target)

def VerifiedCut (p : Poset) (T W : Finset (Fin p.code.N)) (a : Answer (Fin p.code.N)) :=
  RankCertificate (target false p) T W a.side ∧ Sound (target false p) a ∧
  a.price ≤ cutRank (target false p) a.side

theorem selected (p : Poset) (T W : Finset (Fin p.code.N)) (sub : W ⊆ T) :
    ∃ a, VerifiedCut p T W a ∧ a.side = solve (target false p) T W := by
  obtain ⟨U,L,sound,near,far⟩ := rank_witnesses (target false p) (Cuts.reverse false p rfl)
    (solve (target false p) T W)
  exact ⟨⟨_,U,L⟩,⟨solve_spec sub,sound,max_le near.le far.le⟩,rfl⟩

theorem available (p : Poset) (T W : Finset (Fin p.code.N)) (sub : W ⊆ T) :
    ∃ a, VerifiedCut p T W a := by
  obtain ⟨a,h,_⟩ := selected p T W sub
  exact ⟨a,h⟩

def Returns (f : Service) :=
  ∀ (p : Poset) (T W : Finset (Fin p.code.N)), W ⊆ T →
    ∃ a, VerifiedCut p T W a ∧ f (p,code T,code W) = encode a

variable {M : CostModel} {f : Service}

theorem Returns.polynomial (h : Returns f) (time : PTS M f) : Polynomial M := by
  have each (p : Poset) (T W : Finset (Fin p.code.N)) :
      ∃ a, W ⊆ T → VerifiedCut p T W a ∧ f (p,code T,code W) = encode a := by
    by_cases sub : W ⊆ T
    · obtain ⟨a,v⟩ := h p T W sub
      exact ⟨a,fun _ => v⟩
    · exact ⟨⟨∅,∅,∅⟩,fun m => (sub m).elim⟩
  choose ask ok using each
  refine ⟨ask,f,?_,fun p T W sub => (ok p T W sub).2,time⟩
  intro p T W sub
  obtain ⟨cert,valid,price⟩ := (ok p T W sub).1
  exact ⟨cert.1,valid,fun A e =>
    price.trans ((cert.minimum A e).trans (rank_le_load _ A))⟩

theorem reduction (h : Returns f) (time : PTS M f) :
    (∀ d, Tapes M d (fun _ => True) (budget d)) ∧ Reports M (fun _ => True) :=
  ⟨fun d => (discovery (h.polynomial time) d).2,reports (h.polynomial time)⟩

end HasseJump.Clique.Search.Probe.Numeric
