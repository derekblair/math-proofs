import MathProofs.HasseJump.GridOrder
import MathProofs.HasseJump.GridPadding
import MathProofs.HasseJump.GridScoreCount
import MathProofs.HasseJump.CliqueSignedBatch

/-! # Numerical weight matrices for the two grid queries

One bit switches on the sentinel, the other selects a penalty of
minus one in place of zero. The order is identical in all four cases.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param CountProgram
open Targets (Source signed)

def earns (pad : Bool) (n k : ℕ) (rows : List (List Bool)) (a c : ℕ) :=
  !upper a && upper c && decide (bank n a = bank n c) &&
    gate pad n rows (coord k (bank n a) false) (coord k (bank n a) true)
      (digit n a) (digit n c)

def square {A : Type} (m : ℕ) (f : ℕ → ℕ → A) :=
  (List.range m).map fun i => (List.range m).map (f i)

theorem get_square {A : Type} (m : ℕ) (f : ℕ → ℕ → A) (d : A) (i j : Fin m) :
    ((square m f).getD i.val []).getD j.val d = f i.val j.val := by
  have hi : i.val < (List.range m).length := by rw [List.length_range]; exact i.isLt
  have hj : j.val < (List.range m).length := by rw [List.length_range]; exact j.isLt
  rw [square,getD_map _ _ hi,List.getElem_range,getD_map _ _ hj,List.getElem_range]

def matrices (pad neg : Bool) (n k : ℕ) (rows : List (List Bool)) : Targets.Weights :=
  (square (total k n) fun i j => neg && !(earns pad n k rows i j),
   square (total k n) fun i j => bif neg || earns pad n k rows i j then [true] else [])

def query (pad neg : Bool) (q : GraphCode × ℕ) : Source :=
  (order q.2 q.1.m,matrices pad neg q.1.m q.2 (rowsOf q.1.adj))

variable (g : GraphCode) (k : ℕ) (pad neg : Bool)

def weight := signed (total k g.m) (query pad neg (g,k)).2

theorem earns_iff (a c : Site k g.m) :
    earns pad g.m k (rowsOf g.adj) a c = true ↔
      Prize block val side (test (rule g k pad)) a c := by
  simp only [earns,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    Prize,side,block,Fin.ext_iff,test,rule,index,val,and_assoc]

theorem weight_eq (a c : Site k g.m) :
    weight g k pad neg (a,c) =
      (bif earns pad g.m k (rowsOf g.adj) a c then 1 else bif neg then -1 else 0) := by
  have s : entry (query pad neg (g,k)).2.1 a.val c.val =
      (neg && !(earns pad g.m k (rowsOf g.adj) a c)) :=
    get_square _ (fun i j => neg && !(earns pad g.m k (rowsOf g.adj) i j)) false a c
  have m : Binary.weight (query pad neg (g,k)).2.2 (a.val,c.val) =
      (bif neg || earns pad g.m k (rowsOf g.adj) a c then [true] else []) :=
    get_square _ (fun i j => bif neg || earns pad g.m k (rowsOf g.adj) i j then [true] else [])
      [] a c
  simp only [weight,signed,Binary.indices,s,m]
  cases neg <;> cases earns pad g.m k (rowsOf g.adj) a c <;> rfl

theorem rewards : Rewards block val side (weight g k pad neg) (test (rule g k pad)) := by
  intro a c
  rw [← earns_iff,weight_eq]
  cases neg <;> cases earns pad g.m k (rowsOf g.adj) a c <;> simp

theorem penalty (a c : Site k g.m)
    (no : ¬ Prize block val side (test (rule g k pad)) a c) :
    weight g k pad true (a,c) < 0 := by
  rw [weight_eq,Bool.eq_false_iff.mpr (mt (earns_iff g k pad a c).mp no)]
  change (-1 : ℤ) < 0
  decide

theorem binary (a c : Site k g.m) :
    weight g k pad false (a,c) = 0 ∨ weight g k pad false (a,c) = 1 := by
  rw [weight_eq]
  cases earns pad g.m k (rowsOf g.adj) a c <;> simp

end HasseJump.Clique.Grid
