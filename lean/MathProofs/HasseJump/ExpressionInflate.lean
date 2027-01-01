import MathProofs.HasseJump.ExpressionClone
import MathProofs.HasseJump.ExpressionQuotient
import MathProofs.HasseJump.SlotSyntaxGrid

/-! # Restoring the original names in a postorder tape -/

namespace HasseJump.Clique.Search.Profiles
open HasseTreedepth Param Slots.Syntax

def scatter (i : ℕ) (xs : List ℕ) : Tape :=
  bif decide (xs.length = 0) then [(0,i,0)] else
    xs.map (fun x => (1,i,x)) ++ (List.range (xs.length - 1)).map fun _ => (2,0,0)

def names (p : Poset) (j : ℕ) :=
  (List.range p.code.N).filter fun x => decide ((labels p).getD x 0 = j)

def spread (p : Poset) (op : OpCode) : Tape :=
  bif decide (op.1 = 1) then scatter op.2.1 (names p op.2.2) else [op]

def inflate (p : Poset) (s : Source) : Source :=
  (s.1,p.code.N,s.2.2.flatMap (spread p))

variable {k n : ℕ}

theorem scatter_eq (i : Fin k) (xs : List (Fin n)) :
    scatter i.val (xs.map Fin.val) = named (cluster i xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have step (a b : ℕ) (bs : List ℕ) :
          scatter i.val (a :: b :: bs) =
            [(1,i.val,a)] ++ scatter i.val (b :: bs) ++ [(2,0,0)] := by
        simp [scatter,List.range_succ,List.append_assoc]
      rw [List.map_cons] at ih
      rw [List.map_cons,List.map_cons,step,ih,cluster] <;> rfl

theorem names_eq (p : Poset) (x : Fin (quotient p).code.N) :
    names p x.val = (members (project p) x).map Fin.val := by
  rw [names,← List.map_coe_finRange_eq_range,List.filter_map,members]
  refine congrArg (List.map Fin.val) (List.filter_congr fun y _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,decide_eq_true_eq,← project_val,Fin.val_inj]

theorem inflate_eq (p : Poset) (t : Term (Fin (quotient p).code.N) (Fin k)) :
    inflate p (source t) = source (clone (project p) t) := by
  suffices (named t).flatMap (spread p) = named (clone (project p) t) by
    simp only [source,inflate,this]
  unfold named
  induction t with
  | empty i => rfl
  | leaf x i =>
    change scatter i.val (names p x.val) ++ [] = _
    rw [List.append_nil,names_eq,clone]
    exact scatter_eq i _
  | fork l r il ir =>
    rw [encode,List.flatMap_append,List.flatMap_append,il,ir,clone]
    rfl
  | paint i j t ih =>
    rw [encode,List.flatMap_append,ih,clone]
    rfl
  | link i j t ih =>
    rw [encode,List.flatMap_append,ih,clone]
    rfl

end HasseJump.Clique.Search.Profiles
