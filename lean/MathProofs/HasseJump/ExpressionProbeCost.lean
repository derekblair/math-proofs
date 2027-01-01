import MathProofs.HasseJump.ExpressionIteration
import MathProofs.HasseJump.ExpressionScanCost

/-! # Cost of all rounds at a given palette

The polynomial bound needs only the number of keys, not a supplied
expression. The numerical fold is bounded at every prefix by comparing
its exact contents with the list of retained terms.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax Frontier.Transfer

theorem iterate_size (d : Bool) (P : PosetCode) (k j : ℕ) :
    csize (iterate d P k j) ≤ listBudget (capacity P.N k) (tapeBudget P.N k) := by
  cases d with
  | true =>
    rw [iterate_eq (reflects_true P)]
    exact bank_size true _ k j
  | false =>
    letI : DecidableRel (und (Covers P.rel)) := fun x y =>
      inferInstanceAs (Decidable (Covers P.rel x y ∨ Covers P.rel y x))
    rw [iterate_eq (reflects_false P)]
    exact bank_size false _ k j

variable {A : Type} [Code A] {M : CostModel} {N K : A → ℕ} {P : A → PosetCode}

private theorem space_poly (n : PolyIn N csize) (k : PolyIn K csize)
    (p : PolyIn (fun x => capacity (N x) (K x)) csize) :
    PolyIn (fun x => listBudget (capacity (N x) (K x)) (tapeBudget (N x) (K x))) csize := by
  have len := ((n.mul n).add ((PolyIn.const 3).mul n)).add (PolyIn.const 1)
  have width := (((PolyIn.const 2).mul k).add n).add (PolyIn.const 9)
  have tape := ((len.mul width).add len).add (PolyIn.const 1)
  exact ((p.mul tape).add p).add (PolyIn.const 1)

theorem pts_iterate (d : Bool) (p : PTS M P) (k : PTS M K)
    (cap : PolyIn (fun x => capacity (P x).N (K x)) csize) :
    PTS M fun x => iterate d (P x) (K x) (horizon (P x).N) := by
  have n := p.comp pts_N
  have pn : PolyIn (fun x => (P x).N) csize := n.2.mono fun _ => by simp
  have pk : PolyIn K csize := k.2.mono fun _ => by simp
  have rs := pts_rows n k cap
  have op : PTS M fun q : A × List Tape × ℕ =>
      advance d (P q.1) (K q.1) (rows (P q.1).N (K q.1)) q.2.1 :=
    ((pts_up p).pair ((pts_up k).pair ((pts_up rs).pair PTS.snd.fst'))).comp (pts_advance d)
  have ticks := PTS.range' (pts_horizon n)
  refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks (space_poly pn pk cap) ?_).of_eq
    fun x => ?_
  · intro x i _
    change csize (((List.range (horizon (P x).N)).take i).foldl
      (fun b _ => advance d (P x) (K x) (rows (P x).N (K x)) b) []) ≤ _
    rw [Traversal.fold_ticks]
    exact iterate_size d (P x) (K x) _
  · change iterate d (P x) (K x) (horizon (P x).N) =
      (List.range (horizon (P x).N)).foldl
        (fun b _ => advance d (P x) (K x) (rows (P x).N (K x)) b) []
    rw [Traversal.fold_ticks,List.length_range,iterate]

theorem pts_probe (d : Bool) (p : PTS M P) (k : PTS M K)
    (cap : PolyIn (fun x => capacity (P x).N (K x)) csize) :
    PTS M fun x => probe d (P x) (K x) :=
  (PTS.filter₂ (P := fun x => finish d (P x)) (pts_iterate d p k cap)
    (pts_finish d (pts_up p) PTS.snd)).comp pts_pick

end HasseJump.Clique.Search.Coded
