import URMChoice

namespace URMChoice
variable {K R : Type} [CommRing R]

abbrev Rows (K R : Type) := List (K × Value R)

/-- Evaluate against any key-dependent continuation, possibly rejecting
some keys. Each list position contributes separately. -/
def eval (f : K → Option (Value R)) : Rows K R → Option (Value R)
  | [] => none
  | (k,x) :: xs => plus (scale x (f k)) (eval f xs)

def extend (x : Value R) (ys : Rows K R) : Rows K R :=
  ys.map fun y => (y.1,times x y.2)

def bindRows (xs : Rows K R) (g : K → Rows K R) : Rows K R :=
  xs.flatMap fun x => extend x.2 (g x.1)

theorem eval_append (f : K → Option (Value R)) (xs ys : Rows K R) :
    eval f (xs ++ ys) = plus (eval f xs) (eval f ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,x⟩ := x
    simp only [List.cons_append,eval,ih,plus_assoc]

theorem eval_extend (f : K → Option (Value R)) (x : Value R) (ys : Rows K R) :
    eval f (extend x ys) = scale x (eval f ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨k,y⟩ := y
    unfold extend at ih ⊢
    simp only [List.map_cons,eval,ih,scale_times,scale_plus]

theorem eval_bind (f : K → Option (Value R)) (xs : Rows K R) (g : K → Rows K R) :
    eval f (bindRows xs g) = eval (fun k => eval f (g k)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,x⟩ := x
    change eval f (extend x (g k) ++ bindRows xs g) = _
    rw [eval_append,eval_extend,ih]
    rfl

variable [DecidableEq K]

def put (k : K) (x : Value R) : Rows K R → Rows K R
  | [] => [(k,x)]
  | (j,y) :: ys =>
    if k = j then (j,best x y) :: ys else (j,y) :: put k x ys

def collect : Rows K R → Rows K R
  | [] => []
  | (k,x) :: xs => put k x (collect xs)

theorem eval_put (f : K → Option (Value R)) (k : K) (x : Value R) (ys : Rows K R) :
    eval f (put k x ys) = plus (scale x (f k)) (eval f ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨j,y⟩ := y
    by_cases h : k = j
    · subst j
      simp only [put,if_true,eval,scale_best,plus_assoc]
    · simp only [put,if_neg h,eval,ih]
      exact plus_swap _ _ _

theorem eval_collect (f : K → Option (Value R)) (xs : Rows K R) :
    eval f (collect xs) = eval f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,x⟩ := x
    simp only [collect,eval_put,eval,ih]

theorem keys_put (k j : K) (x : Value R) (ys : Rows K R) :
    j ∈ (put k x ys).map Prod.fst ↔ j = k ∨ j ∈ ys.map Prod.fst := by
  induction ys with
  | nil => simp [put]
  | cons y ys ih =>
    obtain ⟨i,y⟩ := y
    by_cases h : k = i
    · subst i
      simp [put]
    · simp [put,h,ih,or_left_comm]

theorem keys_collect (j : K) (xs : Rows K R) :
    j ∈ (collect xs).map Prod.fst ↔ j ∈ xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,x⟩ := x
    simp only [collect,keys_put,ih,List.map_cons,List.mem_cons]

theorem distinct_put (k : K) (x : Value R) (ys : Rows K R)
    (h : (ys.map Prod.fst).Nodup) : ((put k x ys).map Prod.fst).Nodup := by
  induction ys with
  | nil => simp [put]
  | cons y ys ih =>
    obtain ⟨i,y⟩ := y
    rw [List.map_cons,List.nodup_cons] at h
    by_cases eq : k = i
    · simpa [put,eq] using h
    · simp only [put,if_neg eq,List.map_cons,List.nodup_cons,keys_put]
      exact ⟨not_or.mpr ⟨Ne.symm eq,h.1⟩,ih h.2⟩

theorem distinct_collect (xs : Rows K R) : ((collect xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    obtain ⟨k,x⟩ := x
    exact distinct_put k x _ ih

/-- A tree of instructions with local lists indexed only by child keys. -/
inductive Plan (K R : Type) where
  | leaf (start : Rows K R)
  | unary (g : K → Rows K R) (t : Plan K R)
  | join (g : K → K → Rows K R) (l r : Plan K R)

def histories : Plan K R → Rows K R
  | .leaf xs => xs
  | .unary g t => bindRows (histories t) g
  | .join g l r => bindRows (histories l) fun k => bindRows (histories r) (g k)

def table : Plan K R → Rows K R
  | .leaf xs => collect xs
  | .unary g t => collect (bindRows (table t) g)
  | .join g l r =>
    let left := table l
    let right := table r
    collect (bindRows left fun k => bindRows right (g k))

theorem table_distinct (t : Plan K R) : ((table t).map Prod.fst).Nodup := by
  cases t <;> rw [table] <;> exact distinct_collect _

/-- All levels, including both children of every join, can be tabulated
before expansion. This preserves feasibility even at a zero coefficient. -/
theorem table_exact (t : Plan K R) (f : K → Option (Value R)) :
    eval f (table t) = eval f (histories t) := by
  induction t generalizing f with
  | leaf xs => exact eval_collect f xs
  | unary g t ih =>
    rw [table,histories,eval_collect,eval_bind,eval_bind,ih]
  | join g l r hl hr =>
    simp only [table,histories,eval_collect,eval_bind,hl,hr]

end URMChoice

#print axioms URMChoice.eval_append
#print axioms URMChoice.eval_extend
#print axioms URMChoice.eval_bind
#print axioms URMChoice.eval_put
#print axioms URMChoice.eval_collect
#print axioms URMChoice.keys_put
#print axioms URMChoice.keys_collect
#print axioms URMChoice.distinct_put
#print axioms URMChoice.distinct_collect
#print axioms URMChoice.table_distinct
#print axioms URMChoice.table_exact
