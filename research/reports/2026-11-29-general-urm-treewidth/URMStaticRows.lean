import URMStaticTerm

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
open URMChoice

abbrev Blocks (K V : Type) (m : ℕ) := List (K × Term V m)
variable {K V : Type} {m : ℕ}

/-- Binding retains every local position, including disabled positions. -/
def expand (xs : Blocks K V m) (g : K → Blocks K V m) : Blocks K V m :=
  xs.flatMap fun p => (g p.1).map fun q => (q.1,Term.mul p.2 q.2)

def literals (xs : Rows K (Word m)) : Blocks K V m :=
  xs.map fun p => (p.1,Term.fixed p.2)

section Keys
variable [DecidableEq K]

def place (k : K) (x : Term V m) : Blocks K V m → Blocks K V m
  | [] => [(k,x)]
  | (j,y) :: ys =>
    if k = j then (j,.alt x y) :: ys else (j,y) :: place k x ys

def groupRows : Blocks K V m → Blocks K V m
  | [] => []
  | (k,x) :: xs => place k x (groupRows xs)

def fetch (k : K) : Blocks K V m → Term V m
  | [] => .off
  | (j,x) :: xs => if j = k then x else fetch k xs

theorem place_keys (k j : K) (x : Term V m) (ys : Blocks K V m) :
    j ∈ (place k x ys).map Prod.fst ↔ j = k ∨ j ∈ ys.map Prod.fst := by
  induction ys with
  | nil => simp [place]
  | cons p ps ih =>
    obtain ⟨i,y⟩ := p
    by_cases eq : k = i
    · subst i; simp [place]
    · simp [place,eq,ih,or_left_comm]

theorem group_keys (j : K) (xs : Blocks K V m) :
    j ∈ (groupRows xs).map Prod.fst ↔ j ∈ xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    simp only [groupRows,place_keys,ih,List.map_cons,List.mem_cons]

theorem place_unique (k : K) (x : Term V m) (ys : Blocks K V m)
    (h : (ys.map Prod.fst).Nodup) : ((place k x ys).map Prod.fst).Nodup := by
  induction ys with
  | nil => simp [place]
  | cons p ps ih =>
    obtain ⟨j,y⟩ := p
    rw [List.map_cons,List.nodup_cons] at h
    by_cases eq : k = j
    · simpa [place,eq] using h
    · simp only [place,if_neg eq,List.map_cons,List.nodup_cons,place_keys]
      exact ⟨not_or.mpr ⟨Ne.symm eq,h.1⟩,ih h.2⟩

theorem group_unique (xs : Blocks K V m) : ((groupRows xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [groupRows]
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    exact place_unique k x _ ih

end Keys

variable [DecidableEq V] (a : Input V)
abbrev Result (m : ℕ) := Option (Value (Word m))

/-- Compare lists against all continuations. Masking before collection
can change the order of the surviving keys. -/
def fold (f : K → Result m) : Blocks K V m → Result m
  | [] => none
  | (k,x) :: xs => plus (tensor (meaning a x) (f k)) (fold f xs)

theorem fold_append (f : K → Result m) (xs ys : Blocks K V m) :
    fold a f (xs ++ ys) = plus (fold a f xs) (fold a f ys) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    simp only [List.cons_append,fold,ih,plus_assoc]

theorem fold_literals (f : K → Result m) (xs : Rows K (Word m)) :
    fold a f (literals xs) = eval f xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    change plus (scale x (f k)) (fold a f (literals ps)) = _
    rw [ih] <;> rfl

theorem tensor_sum (x y z : Result m) :
    tensor x (plus y z) = plus (tensor x y) (tensor x z) := by
  cases x with
  | none => rfl
  | some v => exact scale_plus v y z

theorem tensor_assoc (x y z : Result m) :
    tensor (tensor x y) z = tensor x (tensor y z) := by
  cases x with
  | none => rfl
  | some u =>
    cases y with
    | none => rfl
    | some v => exact scale_times u v z

theorem fold_mul (f : K → Result m) (x : Term V m) (ys : Blocks K V m) :
    fold a f (ys.map fun q => (q.1,Term.mul x q.2)) = tensor (meaning a x) (fold a f ys) := by
  induction ys with
  | nil => cases meaning a x <;> rfl
  | cons q qs ih =>
    obtain ⟨k,y⟩ := q
    simp only [List.map_cons,fold,ih,meaning,tensor_sum,tensor_assoc]

theorem fold_expand (f : K → Result m) (xs : Blocks K V m) (g : K → Blocks K V m) :
    fold a f (expand xs g) = fold a (fun k => fold a f (g k)) xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    unfold expand at ih ⊢
    rw [List.flatMap_cons,fold_append,fold_mul,ih] <;> rfl

variable [DecidableEq K]

theorem fold_place (f : K → Result m) (k : K) (x : Term V m) (ys : Blocks K V m) :
    fold a f (place k x ys) =
      plus (tensor (meaning a x) (f k)) (fold a f ys) := by
  induction ys with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,y⟩ := p
    by_cases eq : k = j
    · subst j
      rw [place,if_pos rfl,fold,meaning,fold]
      cases meaning a x <;> cases meaning a y <;>
        simp only [plus,tensor,scale_best,plus_assoc]
    · rw [place,if_neg eq,fold,ih,fold]
      exact plus_swap _ _ _

theorem fold_group (f : K → Result m) (xs : Blocks K V m) :
    fold a f (groupRows xs) = fold a f xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    rw [groupRows,fold_place,ih] <;> rfl

theorem fold_probe (k j : K) (x : Term V m) (xs : Blocks K V m) :
    fold a (probe k) ((j,x)::xs) =
      plus (if j = k then meaning a x else none) (fold a (probe k) xs) := by
  rw [fold]
  by_cases h : j = k <;> cases meaning a x <;> simp [tensor,probe,h,scale,times]

theorem fold_miss (k : K) (xs : Blocks K V m) (no : k ∉ xs.map Prod.fst) :
    fold a (probe k) xs = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,x⟩ := p
    simp only [List.map_cons,List.mem_cons,not_or] at no
    rw [fold_probe,if_neg (Ne.symm no.1),ih no.2] <;> rfl

theorem fetch_spec (k : K) (xs : Blocks K V m) (d : (xs.map Prod.fst).Nodup) :
    meaning a (fetch k xs) = fold a (probe k) xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,x⟩ := p
    rw [List.map_cons,List.nodup_cons] at d
    rw [fetch,fold_probe]
    by_cases h : j = k
    · subst j
      rw [if_pos rfl,if_pos rfl,fold_miss a k ps d.1,plus_none]
    · rw [if_neg h,if_neg h,ih d.2] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.place_keys
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.group_keys
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.place_unique
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.group_unique
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_literals
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.tensor_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.tensor_assoc
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_mul
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_expand
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_place
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_group
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_probe
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_miss
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fetch_spec
