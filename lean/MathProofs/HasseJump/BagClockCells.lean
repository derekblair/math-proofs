import MathProofs.HasseJump.BagClockJoint

/-! # Reading the question and simulating every tape cell

The finite stacks need not trim trailing blanks. Their observations
agree at all times with a pair of infinite streams, even after moves
beyond either end of the written data.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Clock
open HasseTreedepth Param

theorem unary_length (n : ℕ) : (unary n).length = n+1 := by simp [unary]

theorem unary_bit (n i : ℕ) (h : i ≤ n) :
    (unary n).getD i false = decide (i < n) := by
  rcases lt_or_eq_of_le h with lt | eq
  · have m : i < ((List.range n).map fun _ => true).length := by simpa using lt
    rw [decide_eq_true lt,unary,getD_append_left false m,getD_of_lt _ m,List.getElem_map]
  · subst i
    have last := getD_append_right ((List.range n).map fun _ => true) false false
    rw [List.length_map,List.length_range] at last
    rw [decide_eq_false (Nat.lt_irrefl n)]
    exact last

private theorem skip (l r : List Bool) (i : ℕ) :
    (l ++ r).getD (l.length + i) false = r.getD i false := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD]

private theorem matrix_flat {n : ℕ} (f : Fin n → Fin n → Bool) :
    (rowsOf f).flatten = ((List.finRange n) ×ˢ (List.finRange n)).map fun z => f z.1 z.2 := by
  suffices aux : ∀ xs : List (Fin n),
      (xs.map fun i => (List.finRange n).map (f i)).flatten =
        (xs ×ˢ (List.finRange n)).map fun z => f z.1 z.2 from aux _
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.flatten_cons,List.product_cons,List.map_append,ih,List.map_map] <;> rfl

theorem word_length (q : Question) :
    (word q).length = q.1+1 + (q.2.val.code.N+1) + q.2.val.code.N * q.2.val.code.N := by
  rw [word,matrix_flat,List.length_append,List.length_append,unary_length,unary_length,
    List.length_map,List.length_product,List.length_finRange]

theorem word_budget (q : Question) (i : ℕ) (h : i ≤ q.1) :
    (word q).getD i false = decide (i < q.1) := by
  have le : i < (unary q.1).length := by rw [unary_length]; omega
  have span : i < (unary q.1 ++ unary q.2.val.code.N).length := by
    rw [List.length_append]
    exact lt_of_lt_of_le le (Nat.le_add_right _ _)
  rw [word,getD_append_left false span,getD_append_left false le,unary_bit _ _ h]

theorem word_size (q : Question) (i : ℕ) (h : i ≤ q.2.val.code.N) :
    (word q).getD (q.1+1 + i) false = decide (i < q.2.val.code.N) := by
  have le : i < (unary q.2.val.code.N).length := by rw [unary_length]; omega
  rw [word,List.append_assoc,← unary_length q.1,skip,getD_append_left false le,unary_bit _ _ h]

theorem word_cell (q : Question) (i j : Fin q.2.val.code.N) :
    (word q).getD (q.1+1 + (q.2.val.code.N+1) + (i.val*q.2.val.code.N+j.val)) false =
      q.2.val.code.lt i j := by
  have eq : (unary q.1 ++ unary q.2.val.code.N).length = q.1+1 + (q.2.val.code.N+1) := by
    rw [List.length_append,unary_length,unary_length]
  rw [word,← eq,skip,matrix_flat]
  simpa using! Binary.product_cell (List.finRange q.2.val.code.N) (List.finRange q.2.val.code.N)
    (fun e => q.2.val.code.lt e.1 e.2) i.val j.val (by simp) (by simp)

abbrev Stream := ℕ → Bool
abbrev View := ℕ × Stream × Stream

def cells (l : List Bool) : Stream := fun i => l.getD i false

def put (b : Bool) (f : Stream) : Stream
  | 0 => b
  | i+1 => f i

def view (s : Config) : View := (s.1,cells s.2.1,cells s.2.2)

def shift (a : Action) (v : View) : View :=
  bif a.2.2 then (a.1,put a.2.1 v.2.1,fun i => v.2.2 (i+1))
  else (a.1,(fun i => v.2.1 (i+1)),put (v.2.1 0) (put a.2.1 (fun i => v.2.2 (i+1))))

def transition (p : Program) (v : View) : View :=
  if v.1 ≤ 1 then v else
    let row := p.getD v.1 (reject,reject)
    shift (bif v.2.2 0 then row.2 else row.1) v

theorem cells_cons (b : Bool) (l : List Bool) : cells (b :: l) = put b (cells l) := by
  funext i
  cases i with
  | zero => simp only [cells,put,List.getD_cons_zero]
  | succ i => simp only [cells,put,List.getD_cons_succ]

theorem cells_tail (l : List Bool) : cells l.tail = fun i => cells l (i+1) := by
  funext i
  simp only [cells,List.getD_eq_getElem?_getD,List.getElem?_tail]

theorem view_move (a : Action) (s : Config) : view (move a s) = shift a (view s) := by
  unfold move shift
  cases a.2.2 <;> simp only [Bool.cond_true,Bool.cond_false,view,cells_cons,cells_tail] <;> rfl

theorem view_step (p : Program) (s : Config) :
    view (step p s) = transition p (view s) := by
  by_cases h : s.1 ≤ 1
  · rw [halted p s h,transition,if_pos (show (view s).1 ≤ 1 from h)]
  · rw [step,if_neg h,view_move,transition,if_neg (show ¬ (view s).1 ≤ 1 from h)] <;> rfl

theorem view_run (p : Program) (j : ℕ) (l : List Bool) :
    view (run p j l) = (transition p)^[j] (2,(fun _ => false),cells l) := by
  induction j with
  | zero =>
    have blank : cells [] = fun _ => false := by
      funext i
      simp [cells]
    change (2,cells [],cells l) = (2,(fun _ : ℕ => false),cells l)
    rw [blank]
  | succ i ih =>
    have eq : run p (i+1) l = step p (run p i l) := Function.iterate_succ_apply' _ _ _
    rw [eq,view_step,ih,Function.iterate_succ_apply']

/-- The interface can equivalently be discharged using streams alone. -/
theorem solves_iff (quadratic : Bool) (p : Program) (d : ℕ) :
    Solves quadratic p d ↔
      ∀ q : Growth.Input, ∃ j ≤ ticks quadratic d q.val,
        let state := ((transition p)^[j] (2,(fun _ => false),cells (word q.val))).1
        state ≤ 1 ∧ (state = 1 ↔ TreewidthLE (HasseAdj q.val.2.val.code.rel) q.val.1) := by
  have eq (j : ℕ) (l : List Bool) : (run p j l).1 =
      ((transition p)^[j] (2,(fun _ => false),cells l)).1 :=
    congrArg Prod.fst (view_run p j l)
  simp only [Solves,eq]

end HasseJump.Frontier.Exact.Incidence.Coded.Clock
