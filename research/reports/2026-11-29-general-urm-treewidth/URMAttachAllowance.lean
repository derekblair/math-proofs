import URMAttachJoin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Linker.Template Selector
variable {α : Type} {w h n m : ℕ}

/-- Buy one fixed allowance for every bit of the encoded list.
Only the unary headers are needed to cover the group visits. -/
def rate (W : ℕ) := 12+9*W

def reserve (W : ℕ) (p : Codec α) (xs : List α) :=
  rate W * ((series p).write xs).length

theorem reserve_floor (W : ℕ) (p : Codec α) (xs : List α) :
    12+9*W ≤ reserve W p xs := by
  simp only [reserve,series,KeyBits.tag_length,mul_add,mul_one,rate]
  omega

theorem reserve_cons (W : ℕ) (p : Codec α) (x : α) (xs : List α) :
    reserve W p (x::xs) =
      (12+9*W) + rate W * (p.write x).length + reserve W p xs := by
  simp only [reserve,series,KeyBits.tag_length,List.length_cons,List.flatMap_cons,
    List.length_append,mul_add,mul_one,rate]
  omega

theorem seed_le (W : ℕ) (xs : List (Seed w n m)) :
    seedCost xs ≤ reserve W (seedField w n m) xs := by
  induction xs with
  | nil =>
    apply le_trans _ (reserve_floor W (seedField w n m) [])
    simp only [seedCost,List.length_nil]
    omega
  | cons x xs ih =>
    rw [reserve_cons]
    simp only [seedCost,List.length_cons] at ih ⊢
    omega

theorem single_le (xs : Entries w h n m) (gs : List (List (Seed w n m))) :
    singleCost xs gs ≤ reserve (argWidth w h n m) (series (seedField w n m)) gs := by
  let W := argWidth w h n m
  have stop (ys : List (List (Seed w n m))) :
      2 ≤ reserve W (series (seedField w n m)) ys :=
    le_trans (by omega) (reserve_floor W _ ys)
  induction xs generalizing gs with
  | nil => cases gs <;> exact stop _
  | cons x xs ih =>
    cases gs with
    | nil => exact stop []
    | cons g gs =>
      rw [singleCost,reserve_cons]
      have a := seed_le (argWidth w h n m) g
      unfold reserve at a
      have d := ih gs
      omega

theorem pass_le (ys : Entries w h n m) (gs : List (List (Seed w n m))) :
    passCost ys gs ≤ reserve (argWidth w h n m) (series (seedField w n m)) gs := by
  let W := argWidth w h n m
  have stop (zs : List (List (Seed w n m))) :
      3 ≤ reserve W (series (seedField w n m)) zs :=
    le_trans (by omega) (reserve_floor W _ zs)
  induction ys generalizing gs with
  | nil => cases gs <;> exact stop _
  | cons y ys ih =>
    cases gs with
    | nil => exact stop []
    | cons g gs =>
      rw [passCost,reserve_cons]
      have a := seed_le (argWidth w h n m) g
      unfold reserve at a
      have d := ih gs
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.reserve_floor
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.reserve_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.seed_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.single_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.pass_le
