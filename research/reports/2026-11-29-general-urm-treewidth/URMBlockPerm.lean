import URMProfileProgram

namespace URMForestLift.Reduction.Summary.Bits.Program.Blocks
variable {A B : Type}

/-- Reindex a list of blocks without quotienting repeated elements. -/
theorem transport {xs ys : List A} (p : xs.Perm ys) (f : A → List B) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction p with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (List.Perm.refl _).append ih
  | swap x y l =>
    simp only [List.flatMap_cons,← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (List.Perm.refl _)
  | trans _ _ ih jh => exact ih.trans jh

theorem reindex (xs : List A) (f g : A → List B) (h : ∀ x ∈ xs, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h x (by simp)).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Group all exclude blocks before all include blocks. -/
theorem separate (xs : List A) (f g k : A → List B)
    (h : ∀ x, (f x).Perm (g x ++ k x)) :
    (xs.flatMap f).Perm (xs.flatMap g ++ xs.flatMap k) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    refine ((h x).append ih).trans ?_
    simp only [List.append_assoc]
    refine (List.Perm.refl _).append ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (List.Perm.refl _)

theorem through {xs ys zs : List A} (p : xs.Perm (ys ++ zs)) (f : A → List B) :
    (xs.flatMap f).Perm (ys.flatMap f ++ zs.flatMap f) := by
  simpa only [List.flatMap_append] using transport p f

theorem mapped {C : Type} (xs : List A) (f : A → List B) (g : B → C) :
    (xs.flatMap f).map g = xs.flatMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.map_append,ih,List.flatMap_cons]

theorem regroup {C : Type} (xs : List A) (f : A → List B) (g : B → List C) :
    (xs.flatMap f).flatMap g = xs.flatMap (fun x => (f x).flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons]

end URMForestLift.Reduction.Summary.Bits.Program.Blocks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.transport
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.reindex
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.separate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.through
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.mapped
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.regroup
