import MathProofs.HasseJump.ExpressionProbeDiscovery
import MathProofs.HasseJump.ExpressionProbeDuality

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

theorem available (p : Poset) (T W : Finset (Fin p.code.N)) (sub : W ⊆ T) :
    ∃ a, VerifiedCut p T W a := by
  let G := target false p
  let options := (univ : Finset (Finset (Fin p.code.N))).filter fun A => T ∩ A = W
  have hit : W ∈ options := mem_filter.mpr ⟨mem_univ _,inter_eq_right.mpr sub⟩
  obtain ⟨A,ha,least⟩ := exists_min_image options (cutRank G) ⟨W,hit⟩
  obtain ⟨U,L,sound,near,far⟩ := rank_witnesses G (Cuts.reverse false p rfl) A
  refine ⟨⟨A,U,L⟩,certificate_of_minimum (mem_filter.mp ha).2 ?_,sound,
    max_le near.le far.le⟩
  exact fun B e => least B (mem_filter.mpr ⟨mem_univ _,e⟩)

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
