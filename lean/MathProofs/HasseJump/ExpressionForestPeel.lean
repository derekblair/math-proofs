import MathProofs.HasseJump.ExpressionForestPeelProof
import MathProofs.HasseJump.BagPairsCost

/-! # Polynomial time for leaf elimination from the order

Every prefix contains distinct vertex numbers. This bounds the fold
accumulator on all inputs, including those where deletion gets stuck.
-/

namespace HasseJump.Clique.Search.Woods
open HasseTreedepth Param Frontier.Exact
open Frontier.Transfer (pts_member)
open Frontier.Transfer.Traversal (fold_ticks)

variable {M : CostModel} {A : Type} [Code A] {P : A → Poset}
  {S : A → List ℕ} {I : A → ℕ}

theorem pts_live (p : PTS M P) (s : PTS M S) :
    PTS M fun a => live (P a) (S a) :=
  PTS.filter₂ (P := fun a i => !decide (i ∈ S a))
    (PTS.range' ((p.comp pts_posetCode).comp pts_N)) (pts_member (pts_up s) PTS.snd).not'

theorem pts_leaf (p : PTS M P) (s : PTS M S) (i : PTS M I) :
    PTS M fun a => leaf (P a) (S a) (I a) := by
  have ns := PTS.filter₂ (P := fun a => Pairs.edge (P a) (I a))
    (pts_live p s) (Pairs.pts_edge (pts_up p) (pts_up i) PTS.snd)
  have same : PTS M fun q : (A × ℕ) × ℕ => decide (q.1.2 = q.2) :=
    PTS.eq' PTS.fst.snd' PTS.snd
  exact pts_allB ns (pts_allB (pts_up ns) same)

theorem pts_choices (p : PTS M P) (s : PTS M S) :
    PTS M fun a => choices (P a) (S a) :=
  PTS.filter₂ (P := fun a => leaf (P a) (S a)) (pts_live p s)
    (pts_leaf (pts_up p) (pts_up s) PTS.snd)

theorem pts_advance (p : PTS M P) (s : PTS M S) :
    PTS M fun a => advance (P a) (S a) := by
  have cs := pts_choices p s
  exact PTS.cond' (PTS.lt' (PTS.const 0) (PTS.length' cs))
    (PTS.append' s (PTS.cons' (PTS.getD' cs (PTS.const 0) 0) (PTS.const []))) s

theorem space (p : Poset) (t : ℕ) :
    csize ((advance p)^[t] []) ≤ p.code.N * p.code.N + p.code.N + 1 := by
  obtain ⟨xs,eq,nd,_⟩ := suffix p t []
  have len : xs.length ≤ p.code.N := by
    simpa [List.toFinset_card_of_nodup nd] using Finset.card_le_univ xs.toFinset
  rw [eq,List.nil_append]
  refine (csize_le_of_entries (m := p.code.N) ?_).trans ?_
  · intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.isLt
  · rw [List.length_map]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ len) len) _

theorem pts_order : PTS M order := by
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  have u : PolyIn (fun p : Poset => p.code.N) csize := n.2.mono fun _ => by simp
  have bound := ((u.mul u).add u).add (PolyIn.const 1)
  have op : PTS M fun q : Poset × List ℕ × ℕ => advance q.1 q.2.1 :=
    pts_advance PTS.fst PTS.snd.fst'
  refine (pts_foldl_gen op PTS.ident (PTS.const []) (PTS.range' n) bound ?_).of_eq fun p => ?_
  · intro p i _
    change csize (((List.range p.code.N).take i).foldl (fun s _ => advance p s) []) ≤ _
    rw [fold_ticks]
    exact space p _
  · change order p = (List.range p.code.N).foldl (fun s _ => advance p s) []
    rw [fold_ticks,List.length_range,order]

theorem pts_passes : PTS M passes :=
  PTS.eq' (PTS.length' pts_order) (pts_posetCode.comp pts_N)

end HasseJump.Clique.Search.Woods
