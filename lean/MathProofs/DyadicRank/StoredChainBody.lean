import MathProofs.DyadicRank.StoredChainProgram
import MathProofs.DyadicRank.StoredChainLength

/-! One zero per vertex, a final collector and a fixed price per arc. -/
namespace DyadicRank.StoredChain
open Finset Tape.Formula Tape.Ram
open Route (Input Panel)
open Sieve.Pinned.Discovery (prepare keys keys_spec keys_bound ids)
variable {n : ℕ}

theorem pair_spec (p : ℕ) (x y : Fin n) :
    SimpleFormula (pair p x y) ∧ (pair p x y).size+1 = width p+7 := by
  obtain ⟨hs,hl⟩ := fold_spec p (diff x y (p := p))
    (fun _ => ⟨⟨True.intro,True.intro,Or.inr (Or.inr rfl)⟩,rfl⟩)
  refine ⟨⟨⟨True.intro,True.intro⟩,hs⟩,?_⟩
  simp only [pair,size,hl]
  omega

theorem body_simple (b : Panel n) (p : ℕ) : SimpleFormula (body b p) :=
  (collect_simple_iff _ _).mpr fun x _ =>
    (collect_simple_iff _ _).mpr fun y _ => (pair_spec p x y).1

def edges (N : Input n) := ∑ x, (keys (prepare N).1 x).length

theorem line_size (N : Input n) (p : ℕ) (x : Fin n) :
    (line (prepare N).1 p x).size+1 =
      2 + (keys (prepare N).1 x).length*(width p+7) := by
  rw [line,size_collect,← List.sum_toFinset _ (keys_spec N x).1]
  simp only [fun y => (pair_spec p x y).2,sum_const,Nat.nsmul_eq_mul,
    List.toFinset_card_of_nodup (keys_spec N x).1]
  omega

theorem body_size (N : Input n) (p : ℕ) :
    (body (prepare N).1 p).size = 1+2*n+edges N*(width p+7) := by
  rw [body,size_collect,← List.sum_toFinset _ (List.nodup_finRange n),ids]
  simp_rw [line_size]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,← sum_mul]
  unfold edges
  ring

end DyadicRank.StoredChain
