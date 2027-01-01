import URMLevelSolver
import URMCollectionCost

namespace URMChoice
variable {K R T : Type} [CommRing R] [CommRing T] (f : R →+* T)

def changeValue (x : Value R) : Value T := (x.1,f x.2)

def changeRow (x : K × Value R) : K × Value T := (x.1,changeValue f x.2)

theorem change_best (x y : Value R) :
    changeValue f (best x y) = best (changeValue f x) (changeValue f y) := by
  have atScore (v : Value R) (w : ℤ) :
      f (atWeight v w) = atWeight (changeValue f v) w := by
    by_cases eq : v.1 = w <;> simp [atWeight,changeValue,eq]
  exact Prod.ext rfl ((map_add f _ _).trans
    (congrArg₂ (· + ·) (atScore x (max x.1 y.1)) (atScore y (max x.1 y.1))))

theorem change_bind (xs : Rows K R) {g : K → Rows K R} {h : K → Rows K T}
    (step : ∀ k, (g k).map (changeRow f) = h k) :
    (bindRows xs g).map (changeRow f) = bindRows (xs.map (changeRow f)) h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold bindRows at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.map_cons,List.flatMap_cons,ih]
    change (extend x.2 (g x.1)).map (changeRow f) ++ _ =
      extend (changeValue f x.2) (h x.1) ++ _
    rw [← step x.1]
    simp only [extend,List.map_map,Function.comp_def,changeRow,changeValue,times,map_mul]

variable [DecidableEq K]

theorem change_put (k : K) (v : Value R) (xs : Rows K R) :
    (put k v xs).map (changeRow f) = put k (changeValue f v) (xs.map (changeRow f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,u⟩ := x
    by_cases h : k = j <;>
      simp only [put,List.map_cons,changeRow,h,ite_true,ite_false,change_best,ih]

theorem change_collect (xs : Rows K R) :
    (collect xs).map (changeRow f) = collect (xs.map (changeRow f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,u⟩ := x
    rw [collect,change_put,ih,List.map_cons]; rfl

theorem change_plus (a b : Option (Value R)) :
    (plus a b).map (changeValue f) =
      plus (a.map (changeValue f)) (b.map (changeValue f)) := by
  cases a <;> cases b <;> simp [plus,change_best]

theorem change_probe (k : K) (xs : Rows K R) :
    (eval (probe k) xs).map (changeValue f) =
      eval (probe k) (xs.map (changeRow f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,u⟩ := x
    rw [eval_cons,change_plus,ih,List.map_cons]
    change _ = eval (probe k) ((j,changeValue f u) :: _)
    rw [eval_cons]
    by_cases h : j = k <;> simp [h]

end URMChoice

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice
variable {R T : Type} [CommRing R] [CommRing T] {b : ℕ} (f : R →+* T)

theorem change_finish (w : ℤ) (v : R) (xs : List (Output.Entry b)) :
    (xs.map (finish w v)).map (changeRow f) = xs.map (finish w (f v)) := by
  simp [List.map_map,Function.comp_def,finish,changeRow,changeValue]

theorem change_from_incoming (X : R) (t : Tree b)
    (h : (incoming (compile X t)).map (changeRow f) = incoming (compile (f X) t)) :
    (table (compile X t)).map (changeRow f) = table (compile (f X) t) := by
  rw [table_incoming,table_incoming,change_collect,h]

theorem change_incoming (X : R) (t : Tree b) :
    (incoming (compile X t)).map (changeRow f) = incoming (compile (f X) t) := by
  induction t with
  | empty => simp [compile,incoming,changeRow,changeValue]
  | add x t ih =>
    rw [compile,compile,incoming,incoming,← change_from_incoming f X t ih]
    apply change_bind
    intro u
    simp only [introduce]
    split <;> simp [List.map_map,Function.comp_def,changeRow,changeValue]
  | drop x t ih =>
    rw [compile,compile,incoming,incoming,← change_from_incoming f X t ih]
    apply change_bind
    intro u
    rw [forget,forget,change_finish,map_one]
  | edge x y r a w t ih =>
    rw [compile,compile,incoming,incoming,← change_from_incoming f X t ih]
    apply change_bind
    intro u
    cases r <;> cases a <;> simp only [edge,Bool.false_eq_true,ite_true,ite_false,
      List.map_append,List.map_nil,change_finish,map_one,map_neg]
  | join l r il ir =>
    rw [compile,compile,incoming,incoming,← change_from_incoming f X l il,
      ← change_from_incoming f X r ir]
    apply change_bind
    intro u
    apply change_bind
    intro v
    rw [join,join,change_finish,map_one]

/-- The equality keeps the entire ordered table, including keys with
zero mass and all choices made by comparison of signed weights. -/
theorem change_table (X : R) (t : Tree b) :
    (table (compile X t)).map (changeRow f) = table (compile (f X) t) := by
  exact change_from_incoming f X t (change_incoming f X t)

theorem change_solve (X : R) (t : Tree b) :
    solve (f X) t = (solve X t).map (changeValue f) := by
  rw [solve_eval,solve_eval,change_probe,change_table]

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMChoice.change_best
#print axioms URMChoice.change_bind
#print axioms URMChoice.change_put
#print axioms URMChoice.change_collect
#print axioms URMChoice.change_plus
#print axioms URMChoice.change_probe
#print axioms URMForestLift.Reduction.Summary.Bits.Program.change_finish
#print axioms URMForestLift.Reduction.Summary.Bits.Program.change_from_incoming
#print axioms URMForestLift.Reduction.Summary.Bits.Program.change_incoming
#print axioms URMForestLift.Reduction.Summary.Bits.Program.change_table
#print axioms URMForestLift.Reduction.Summary.Bits.Program.change_solve
