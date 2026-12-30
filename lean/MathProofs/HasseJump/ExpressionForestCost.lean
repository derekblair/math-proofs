import MathProofs.HasseJump.ExpressionForestRebuild
import MathProofs.HasseJump.ExpressionForestPeel
import MathProofs.HasseJump.ExpressionSpace
import MathProofs.HasseJump.PatternCost

/-! # Cost of the reverse leaf scan

Every prefix of the reverse scan rebuilds a suffix of a sparse list.
This remains true on cyclic inputs where the deletion list is short.
-/

namespace HasseJump.Clique.Search.Woods
open HasseTreedepth Param Frontier.Transfer
open Slots.Syntax (named encode_length OpCode Tape)

variable {M : CostModel}

private theorem pts_expand {A : Type} [Code A] {U V : A → ℕ} {B : A → Bool}
    {O : A → OpCode} (u : PTS M U) (v : PTS M V) (b : PTS M B) (op : PTS M O) :
    PTS M fun a => expand (U a) (V a) (B a) (O a) := by
  have hit := (PTS.eq' op.fst' (PTS.const 1)).and' (PTS.eq' op.snd'.snd' u)
  have link : PTS M fun a => (bif B a then (4,1,2) else (4,2,1) : OpCode) :=
    PTS.cond' b (PTS.const (4,1,2)) (PTS.const (4,2,1))
  have tail : PTS M fun a => ([(3,1,2),(2,0,0),
      (bif B a then (4,1,2) else (4,2,1)),(3,2,0)] : Tape) :=
    PTS.cons' (PTS.const (3,1,2)) (PTS.cons' (PTS.const (2,0,0))
      (PTS.cons' link (PTS.const [(3,2,0)])))
  exact PTS.cond' hit (PTS.cons' ((PTS.const 1).pair ((PTS.const 1).pair u))
    (PTS.cons' ((PTS.const 1).pair ((PTS.const 1).pair v)) tail)) (PTS.cons' op (PTS.const []))

theorem pts_put : PTS M fun q : Poset × State × ℕ => put q.1 q.2.2 q.2.1 := by
  let A := Poset × State × ℕ
  have p : PTS M fun q : A => q.1 := PTS.fst
  have v : PTS M fun q : A => q.2.2 := PTS.snd.snd'
  have xs : PTS M fun q : A => q.2.1.1 := PTS.snd.fst'.fst'
  have w : PTS M fun q : A => q.2.1.2 := PTS.snd.fst'.snd'
  have ns := PTS.filter₂ (P := fun q : A => Frontier.Exact.Pairs.edge q.1 q.2.2)
    xs (Frontier.Exact.Pairs.pts_edge (pts_up p) (pts_up v) PTS.snd)
  let parent := fun q : A => (near q.1 q.2.2 q.2.1.1).getD 0 0
  have u : PTS M parent := PTS.getD' ns (PTS.const 0) 0
  have b := pts_entry ((p.comp pts_posetCode).comp pts_coverRows) u v
  have add := PTS.flatMap₂ (F := fun q : A => expand (parent q) q.2.2
    (entry (coverRows q.1.code) (parent q) q.2.2)) w
    (pts_expand (pts_up u) (pts_up v) (pts_up b) PTS.snd)
  have separate := PTS.append' w (PTS.cons' ((PTS.const 1).pair ((PTS.const 1).pair v))
    (PTS.const [(2,0,0)]))
  exact (PTS.cons' v xs).pair (PTS.cond' (PTS.eq' (PTS.length' ns) (PTS.const 0)) separate add)

private theorem drop_sparse {V : Type} {G : V → V → Prop} {xs : List V}
    (h : Sparse G xs) (i : ℕ) : Sparse G (xs.drop i) := by
  induction i generalizing xs with
  | zero => simpa using h
  | succ i ih =>
    cases xs with
    | nil => exact True.intro
    | cons x xs => exact ih h.2

def bound (n : ℕ) := listBudget n n + listBudget (5*n+1) (2*3+n+9) + 1

theorem build_size (p : Poset) (i : ℕ) :
    csize (build p ((order p).drop i)) ≤ bound p.code.N := by
  obtain ⟨xs,e,nd,_,thin,_⟩ := suffix p p.code.N []
  have short : (xs.drop i).Nodup := nd.sublist (List.drop_sublist _ _)
  obtain ⟨t,h⟩ := rebuild (p := p) short (drop_sparse thin i)
  have len : (xs.drop i).length ≤ p.code.N := by
    simpa [List.toFinset_card_of_nodup short] using Finset.card_le_univ (xs.drop i).toFinset
  rw [order,e,List.nil_append,← List.map_drop,h.code,csize_prod,bound]
  refine Nat.add_le_add_right (Nat.add_le_add (listBudget_bound ?_ ?_)
    (listBudget_bound ?_ (fun _ m => instruction (t := t) m))) _
  · rw [List.length_map]
    exact len
  · intro j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    rw [csize_nat]
    exact x.isLt
  · refine (encode_length Fin.val Fin.val t).le.trans ?_
    exact h.size.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 len) _)

theorem pts_build : PTS M fun p => build p (order p) := by
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  have u : PolyIn (fun p : Poset => p.code.N) csize := n.2.mono fun _ => by simp
  have len := ((PolyIn.const 5).mul u).add (PolyIn.const 1)
  have width := ((PolyIn.const (2*3)).add u).add (PolyIn.const 9)
  have a := ((u.mul u).add u).add (PolyIn.const 1)
  have b := ((len.mul width).add len).add (PolyIn.const 1)
  have cap : PolyIn (fun p : Poset => bound p.code.N) csize := (a.add b).add (PolyIn.const 1)
  refine (pts_foldl_gen pts_put PTS.ident (PTS.const seed) (Frontier.pts_reverse pts_order)
    cap ?_).of_eq fun p => ?_
  · intro p i _
    change csize (((order p).reverse.take i).foldl (fun s v => put p v s) seed) ≤ _
    rw [List.take_reverse,List.foldl_reverse]
    exact build_size p _
  · rw [build,List.foldr_eq_foldl_reverse] <;> rfl

end HasseJump.Clique.Search.Woods
