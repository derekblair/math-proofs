import URMFiber
import URMSlots

namespace URMSignedRank.Fiber

/-- The two all-visible chains consumed by a prescribed merge. -/
def lefts : List Move → List Bool
  | [] => []
  | .right::w => lefts w
  | .left::w | .tie::w => true :: lefts w

def rights : List Move → List Bool
  | [] => []
  | .left::w => rights w
  | .right::w | .tie::w => true :: rights w

def hit (w : List Move) (z : ℤ) : Test := fun p => if p = w then z else 0

theorem mass_zero (l r : List Bool) : mass l r (fun _ => 0) = 0 := by
  simp [mass,weigh]

theorem shapes (w : List Move) :
    (lefts w = [] ∨ ∃ u, lefts w = true::u) ∧
    (rights w = [] ∨ ∃ v, rights w = true::v) := by
  induction w with
  | nil => simp [lefts,rights]
  | cons m w ih => cases m <;> simp [lefts,rights,ih.1,ih.2]

/-- Test the first visible step before expanding any further paths. -/
theorem advance_hit (x y : Move) (l r : List Bool) (w : List Move) (z : ℤ) :
    advance (some x) (mass l r) (hit (y::w) z) =
      if x = y then mass l r (hit w z) else 0 := by
  change mass l r (fun p => hit (y::w) z (x::p)) = _
  by_cases h : x = y
  · rw [if_pos h]
    exact congrArg (mass l r) (by funext p; simp [hit,h])
  · rw [if_neg h]
    have miss : (fun p => hit (y::w) z (x::p)) = (fun _ => 0) := by
      funext p
      simp [hit,h]
    rw [miss,mass_zero]

/-- On all-visible inputs a fixed path contributes exactly once. -/
theorem visible_hit (w : List Move) (z : ℤ) : mass (lefts w) (rights w) (hit w z) = z := by
  induction w with
  | nil => simp [mass,paths,weigh,hidden,picture,lefts,rights,hit]
  | cons m w ih =>
    cases m with
    | left =>
      simp only [lefts,rights]
      rcases (shapes w).2 with h|⟨v,h⟩
      · rw [h] at ih ⊢
        rw [left_mass]
        simp [single,advance_hit,ih]
      · rw [h] at ih ⊢
        rw [split_mass]
        simp [single,both,advance_hit,ih]
    | right =>
      simp only [lefts,rights]
      rcases (shapes w).1 with h|⟨u,h⟩
      · rw [h] at ih ⊢
        rw [right_mass]
        simp [single,advance_hit,ih]
      · rw [h] at ih ⊢
        rw [split_mass]
        simp [single,both,advance_hit,ih]
    | tie =>
      simp only [lefts,rights]
      rw [split_mass]
      simp [single,both,advance_hit,ih]

theorem fiber_hit (l r : List Bool) (w : List Move) (z : ℤ)
    (hl : pins l = lefts w) (hr : pins r = rights w) :
    mass l r (hit w z) = (-1 : ℤ)^(free l) * (-1 : ℤ)^(free r) * z := by
  rw [collapse,hl,hr,visible_hit]

/-- Extract the visible merge by visiting distinct ranks in increasing
order. Repeated tokens, in particular shared bag pins, cause one step. -/
def pattern (A B : Finset ℕ) : List Move :=
  ((A ∪ B).sort (· ≤ ·)).map fun x =>
    if x ∈ A then (if x ∈ B then Move.tie else Move.left) else Move.right

theorem pattern_length (A B : Finset ℕ) : (pattern A B).length = (A ∪ B).card := by
  simp [pattern]

end URMSignedRank.Fiber

namespace URMForestLift.Reduction.Summary.Bits.RowJoin
open Finset URMSignedRank.Fiber
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j) (c : ↥(orders s t))

def leftValues := univ.image fun i : Pins s.1 (Fin m) =>
  (c.val (expose s.1 Sum.inl i)).val

def rightValues := univ.image fun i : Pins s.1 (Fin j) =>
  (c.val (expose s.1 Sum.inr i)).val

def visibleMerge := pattern (leftValues s t c) (rightValues s t c)

theorem joint_values :
    leftValues s t c ∪ rightValues s t c =
      univ.image (fun i => (c.val i).val) := by
  ext z
  simp only [leftValues,rightValues,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨expose s.1 Sum.inl i,h⟩
    · exact ⟨expose s.1 Sum.inr i,h⟩
  · rintro ⟨i,h⟩
    rcases i with x|i|i
    · exact .inl ⟨.inl x,h⟩
    · exact .inl ⟨.inr i,h⟩
    · exact .inr ⟨.inr i,h⟩

theorem exposed_values :
    Output.values (terminals n k s.1) univ (rank s t c) (weights s t c) =
      leftValues s t c ∪ rightValues s t c := by
  rw [joint_values]
  ext z
  rw [Output.values,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      have live := (terminals_mem s.1 i).mp hx
      exact mem_image.mpr ⟨.inl ⟨i,live⟩,mem_univ _,(rank_pin s t c i live).symm⟩
    · obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨.inr (finSumFinEquiv.symm e),mem_univ _,rfl⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    cases i with
    | inl x =>
      exact .inl (mem_image.mpr ⟨_,(terminals_mem s.1 x.val).mpr x.property,
        rank_pin s t c x.val x.property⟩)
    | inr e =>
      exact .inr (mem_image.mpr ⟨finSumFinEquiv e,mem_univ _,by rw [weight_pin]; rfl⟩)

/-- Use the actual branch's projection sign, or zero on loss. The
hypotheses specify how many visible classes the two full chains have.
This is a local identity for one code, before any sum over keys. -/
theorem join_fiber (l r : List Bool)
    (hl : pins l = lefts (visibleMerge s t c)) (hr : pins r = rights (visibleMerge s t c)) :
    let sign := (combine s t c).elim 0 (fun z => z.2.2.2)
    mass l r (hit (visibleMerge s t c) sign) = (-1 : ℤ)^(free l) * (-1 : ℤ)^(free r) * sign :=
  fiber_hit l r _ _ hl hr

end URMForestLift.Reduction.Summary.Bits.RowJoin
#print axioms URMSignedRank.Fiber.mass_zero
#print axioms URMSignedRank.Fiber.shapes
#print axioms URMSignedRank.Fiber.advance_hit
#print axioms URMSignedRank.Fiber.visible_hit
#print axioms URMSignedRank.Fiber.fiber_hit
#print axioms URMSignedRank.Fiber.pattern_length
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.joint_values
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.exposed_values
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.join_fiber
