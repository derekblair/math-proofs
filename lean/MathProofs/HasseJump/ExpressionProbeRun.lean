import MathProofs.HasseJump.ExpressionProbeStack

/-! # Exact simulation of the recursive walk by the stack

The tail of the stack and the names already emitted are arbitrary.
Each internal job costs one transition in addition to its two children.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Finset
open Cuts.Numeric (code code_length)
open Profiles (width target)

variable {ask : Finder} {f : Service} {p : Poset}
  {S T : Finset (Fin p.code.N)}

theorem idle (f : Service) (p : Poset) (xs : List ℕ) :
    tick f p ([],xs) = ([],xs) := rfl

theorem leaf (f : Service) (p : Poset) (S T : Finset (Fin p.code.N)) (small : S.card ≤ 1)
    (rest : List Job) (xs : List ℕ) :
    tick f p (job S T :: rest,xs) = (rest,xs ++ code S) := by
  have nz : rest.length + 1 ≠ 0 := by omega
  simp only [tick,advance,top,job,List.getD_cons_zero,List.length_cons,
    nz,if_false,code_length,if_pos small,List.tail_cons]

theorem fork (impl : Implements f ask) (p : Poset)
    {S : Finset (Fin p.code.N)} (big : 2 ≤ S.card) (T : Finset (Fin p.code.N))
    (rest : List Job) (xs : List ℕ) :
    tick f p (job S T :: rest,xs) =
      let d := divide (ask p) S T
      (job d.left d.first :: job d.right d.second :: rest,xs) := by
  have no : ¬ S.card ≤ 1 := by omega
  have nz : rest.length + 1 ≠ 0 := by omega
  simp only [tick,advance,top,job,List.getD_cons_zero,List.length_cons,
    nz,if_false,code_length,if_neg no,List.tail_cons,children_eq impl p big,jobs]

def duration (m : ℕ) := max 1 (2*m-1)

theorem execute (ok : Correct ask) (impl : Implements f ask)
    (h : Tests (target false p) S T) (lim : T.card ≤ 3 * width false p + 1)
    {j : ℕ} (fuel : S.card < j) (rest : List Job) (xs : List ℕ) :
    (tick f p)^[duration S.card] (job S T :: rest,xs) =
      (rest,xs ++ (walk (ask p) j S T).1.map Fin.val) := by
  induction j generalizing S T rest xs with
  | zero => omega
  | succ j ih =>
    rw [walk]
    split
    · rename_i small
      rw [show duration S.card = 1 by unfold duration; omega]
      exact leaf f p S T small rest xs
    · rename_i large
      have big : 2 ≤ S.card := by omega
      have cut := divide_spec (plan p) (Parts.width_pos p false) (ok p) big h lim
      let d := divide (ask p) S T
      have sep : Disjoint d.left d.right := cut.sep
      have size : d.left.card + d.right.card = S.card :=
        (card_union_of_disjoint sep).symm.trans (congrArg Finset.card cut.cover)
      have l : 0 < d.left.card := card_pos.mpr cut.left
      have r : 0 < d.right.card := card_pos.mpr cut.right
      have time : duration S.card = duration d.right.card + duration d.left.card + 1 := by
        unfold duration
        omega
      have left := ih (S := d.left) (T := d.first) cut.first cut.small (by omega)
      have right := ih (S := d.right) (T := d.second) cut.second cut.short (by omega)
      rw [time,Function.iterate_succ_apply,fork impl p big,Function.iterate_add_apply]
      dsimp only [combine]
      rw [left,right,List.map_append,List.append_assoc]

def final (f : Service) (p : Poset) := (tick f p)^[ticks p] (seed p)

theorem final_eq (ok : Correct ask) (impl : Implements f ask) (p : Poset) :
    final f p = ([],order ask p) := by
  have raw := execute (p := p) ok impl (start _) (by simp)
    (j := p.code.N+1) (by rw [card_univ,Fintype.card_fin]; omega) [] []
  have empty : code (∅ : Finset (Fin p.code.N)) = [] := by
    simp [code,Frontier.Exact.row,Frontier.listing]
  have initial : job (univ : Finset (Fin p.code.N)) ∅ = (List.range p.code.N,[]) := by
    rw [job,Cuts.Numeric.full,empty]
  rw [initial,card_univ,Fintype.card_fin,List.nil_append] at raw
  have finish : (tick f p)^[duration p.code.N] (seed p) = ([],order ask p) := raw
  have enough : ticks p = ticks p - duration p.code.N + duration p.code.N := by
    unfold ticks duration
    omega
  rw [final,enough,Function.iterate_add_apply,finish]
  exact Function.iterate_fixed (idle f p _) _

end HasseJump.Clique.Search.Probe.Numeric
