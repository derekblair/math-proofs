import MathProofs.HasseJump.ExpressionProbeTight
import MathProofs.HasseJump.ExpressionProbeClosed

/-! # The search returns the least minimizing side under inclusion

When the final matching is tight for another allowed side, all sources
belong to it. Every arc starting there ends there, since its interior
representatives span all its tags. This removes dependence of the side
on the tie choices in the search.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop} [DecidableRel G]
  {W U A T : Finset V} {B : Finset (V × Bool)} {j : ℕ}

theorem Matching.contained (h : Matching G W U B) (wa : W ⊆ A) (au : A ⊆ U)
    (size : U.card + cutRank G A ≤ B.card) : layer G W U B j ⊆ A := by
  obtain ⟨sources,span⟩ := h.tight wa au size
  induction j with
  | zero =>
    intro x hx
    obtain ⟨m,miss⟩ := source_iff.mp hx
    exact sources x (mem_sdiff.mp m).1 miss
  | succ j ih =>
    intro x hx
    rcases step_iff.mp hx with old | ⟨_,p,hp,q,_,eq,lost⟩
    · exact ih old
    by_contra out
    apply lost
    have inner := span p (mem_product.mpr ⟨ih (mem_product.mp hp).1,mem_univ _⟩)
    apply inner.trans
    intro r hr
    obtain ⟨m,inA⟩ := mem_inter.mp hr
    refine spanned_mem (mem_erase.mpr ⟨?_,m⟩)
    intro e
    exact out ((congrArg Prod.fst e).trans eq ▸ (mem_product.mp inA).1)

def Leftmost (G : V → V → Prop) [DecidableRel G] (T W S : Finset V) :=
  RankCertificate G T W S ∧ ∀ A, RankCertificate G T W A → S ⊆ A

theorem Matching.least (h : Matching G W (univ \ (T \ W)) B) (sub : W ⊆ T)
    (stop : layer G W (univ \ (T \ W)) B (j+1) = layer G W (univ \ (T \ W)) B j)
    (fail : Blocked G (layer G W (univ \ (T \ W)) B j) B) :
    Leftmost G T W (W ∪ layer G W (univ \ (T \ W)) B j) := by
  obtain ⟨best,size⟩ := h.closed sub stop fail
  refine ⟨best,?_⟩
  intro A other
  have wa : W ⊆ A := by rw [← other.1]; exact inter_subset_right
  have au : A ⊆ univ \ (T \ W) := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun m => (mem_sdiff.mp m).2 ?_⟩
    rw [← other.1]
    exact mem_inter.mpr ⟨(mem_sdiff.mp m).1,hx⟩
  exact union_subset wa (h.contained wa au
    ((Nat.add_le_add_left (other.minimum _ best.1) _).trans size))

end HasseJump.Clique.Search.Probe
