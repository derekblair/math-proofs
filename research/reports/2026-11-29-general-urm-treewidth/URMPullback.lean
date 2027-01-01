import URMBlockPerm

namespace URMForestLift.Reduction.Summary.Bits.Program.Blocks
open scoped Classical
noncomputable section
variable {A B C : Type}

def keep (P : A → Prop) (xs : List A) := xs.filter fun x => decide (P x)

theorem keep_all (P : A → Prop) (xs : List A) (good : ∀ x ∈ xs, P x) :
    keep P xs = xs := by
  apply List.filter_eq_self.mpr
  exact fun x hx => decide_eq_true (good x hx)

theorem keep_iff (P Q : A → Prop) (xs : List A) (h : ∀ x ∈ xs, P x ↔ Q x) :
    keep P xs = keep Q xs := by
  unfold keep
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : P x
    · simp [hp,(h x (by simp)).mp hp,eq]
    · simp [hp,mt (h x (by simp)).mpr hp,eq]

/-- Pull a parent constraint through an expansion. The local test Q
can depend on the input and output simultaneously. -/
theorem pull (xs : List A) (f : A → List B) (P : A → Prop) (R : B → Prop)
    (Q : A → B → Prop) (h : ∀ x ∈ xs, ∀ y ∈ f x, R y ↔ P x ∧ Q x y) :
    keep R (xs.flatMap f) = (keep P xs).flatMap (fun x => keep (Q x) (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have head := keep_iff R (fun y => P x ∧ Q x y) (f x) (h x (by simp))
    have eq : keep R ((x :: xs).flatMap f) = keep R (f x) ++ keep R (xs.flatMap f) := by
      simp only [List.flatMap_cons,keep,List.filter_append]
    rw [eq,head,tail]
    by_cases hx : P x <;> simp [keep,hx]

theorem unary (xs : List A) (f : A → List B) (P : A → Prop) (R : B → Prop)
    (h : ∀ x ∈ xs, ∀ y ∈ f x, R y ↔ P x) :
    keep R (xs.flatMap f) = (keep P xs).flatMap f := by
  rw [pull xs f P R (fun _ _ => True) (by
    intro x hx y hy
    rw [h x hx y hy,and_true])]
  have all (x) : keep (fun _ => True) (f x) = f x := keep_all _ _ (by simp)
  simp only [all]

theorem binary (xs : List A) (ys : List B) (f : A → B → List C)
    (P : A → Prop) (Q : B → Prop) (R : C → Prop)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ f x y, R z ↔ P x ∧ Q y) :
    keep R (xs.flatMap fun x => ys.flatMap (f x)) =
      (keep P xs).flatMap fun x => (keep Q ys).flatMap (f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have eq : keep R ((x :: xs).flatMap fun i => ys.flatMap (f i)) =
        keep R (ys.flatMap (f x)) ++ keep R (xs.flatMap fun i => ys.flatMap (f i)) := by
      simp only [List.flatMap_cons,keep,List.filter_append]
    rw [eq,tail,unary ys (f x) (fun y => P x ∧ Q y) R (h x (by simp))]
    by_cases hx : P x <;> simp [keep,hx]

end
end URMForestLift.Reduction.Summary.Bits.Program.Blocks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.keep_all
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.keep_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.pull
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.unary
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Blocks.binary
