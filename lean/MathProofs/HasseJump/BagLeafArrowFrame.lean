import MathProofs.HasseJump.BagLeafArrowSpan
import MathProofs.HasseJump.BagLeafArrowDirect

/-! # A single finite indexing for all assignments on a target

The metric and root depend only on the tree shape. Bag choices are
made after the two subtrees have been connected to the new root.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide Profile.Arrow

variable {n : ℕ} {I J : Type} {d : I → I → ℕ} {e : J → J → ℕ}
  {a : I} {b : J} {B : I → Area n} {C : J → Area n} {g h : GuideTree n}
  {W : Area n}

theorem atFork_real [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : Metric d) (q : Metric e) (l : Indexing d B a univ g) (r : Indexing e C b univ h)
    (vl : ∀ x, Interval d (fun i => x ∈ B i)) (vr : ∀ x, Interval e (fun i => x ∈ C i))
    (link : (GuideTree.fork W g h).Linked) (x : Fin n) :
    Interval (atFork d e a b) (fun i => x ∈ put W B C i) := by
  obtain ⟨_,_,left,right,both⟩ := link
  rw [l.root] at left
  rw [r.root] at right
  have sl (i : I) : B i ⊆ g.names := GuideTree.subset_names_of_bag (l.host i (mem_univ i))
  have sr (j : J) : C j ⊆ h.names := GuideTree.subset_names_of_bag (r.host j (mem_univ j))
  refine weld_interval (a := .inl ()) (b := b) (weld_metric unit_metric p () a) q ?_ ?_ ?_
  · refine weld_interval (a := ()) (b := a) unit_metric p ?_ ?_ ?_
    · exact fun _ _ _ m _ _ => m
    · exact vl x
    intro _ j u v
    exact ⟨u,left (mem_inter.mpr ⟨u,sl j v⟩)⟩
  · exact vr x
  intro i j u v
  have top : x ∈ W := by
    cases i with
    | inl => exact u
    | inr i => exact both (mem_inter.mpr ⟨sl i u,sr j v⟩)
  exact ⟨top,right (mem_inter.mpr ⟨top,sr j v⟩)⟩

def Frame [DecidableEq I] [Fintype I] (s : Target n) (d : I → I → ℕ) (a : I) :=
  Metric d ∧ ∀ (U A : Area n) (k : ℕ) (g : GuideTree n), Fits U A k s g → g.Linked →
    ∃ B, Indexing d B a univ g ∧ ∀ x, Interval d (fun i => x ∈ B i)

theorem frame_exists (s : Target n) :
    ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I) (d : I → I → ℕ) (a : I), Frame s d a := by
  induction s with
  | tip V j =>
    refine ⟨Unit,inferInstance,inferInstance,_,(),unit_metric,?_⟩
    intro U A k g fit _
    cases fit with
    | @tip W _ _ _ =>
      refine ⟨fun _ => W,?_,fun _ _ _ _ u _ _ => u⟩
      rw [show (univ : Finset Unit) = {()} by ext u; simp]
      exact .tip _
  | fork V j s t il ir =>
    obtain ⟨I,di,fi,d,a,p,l⟩ := il
    obtain ⟨J,dj,fj,e,b,q,r⟩ := ir
    refine ⟨(Unit ⊕ I) ⊕ J,inferInstance,inferInstance,atFork d e a b,.inl (.inl ()),
      weld_metric (weld_metric unit_metric p () a) q _ _,?_⟩
    intro U A k g fit link
    cases fit with
    | fork _ fl fr =>
      obtain ⟨B,u,vl⟩ := l U A k _ fl link.1
      obtain ⟨C,v,vr⟩ := r U A k _ fr link.2.1
      exact ⟨_,atFork_index p q u v _,atFork_real p q u v vl vr link⟩

end HasseJump.Frontier.Detour.Leaf.Mark
