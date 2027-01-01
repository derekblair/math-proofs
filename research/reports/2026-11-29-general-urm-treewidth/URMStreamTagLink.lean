import URMTableTagFields
import URMLinkGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
open KeyBits.Canon Linker
variable {b w h n m : ℕ}

/-- The same fold and register buffer as the reference linker.
Each task that has a payload gets a freshly tagged canonical key. -/
def linkRows (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m)) :=
  Linker.foldWith (fun p => (normalized p).value) s (List.zip us js)

theorem linkRows_eq (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m)) :
    linkRows s us js = Linker.node s us js := by
  have same : (fun p : Payload b => (normalized p).value) = render := by
    funext p
    rw [normalized_eq]
  rw [linkRows,same] <;> rfl

/-- One reservation per payload suffices even if the two lists
have different lengths. A short task list can only save work. -/
theorem zip_bound {α β : Type} (f : α → ℕ) (xs : List α) (ys : List β) :
    ((List.zip xs ys).map (fun z => f z.1)).sum ≤ (xs.map f).sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact le_rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      change (f x :: (List.zip xs ys).map (fun z => f z.1)).sum ≤ (f x :: xs.map f).sum
      rw [List.sum_cons,List.sum_cons]
      exact Nat.add_le_add_left (ih ys) (f x)

theorem linkRows_reserve (us : List (Payload b)) (js : List (Linker.Task w h n m)) :
    ((List.zip us js).map (fun z => (normalized z.1).gates)).sum ≤ (us.map cost).sum ∧
    ((List.zip us js).map (fun z => (normalized z.1).tests)).sum ≤ (us.map tagChecks).sum := by
  simp only [normalized_eq]
  exact ⟨zip_bound cost us js,zip_bound tagChecks us js⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.linkRows_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.zip_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.linkRows_reserve
