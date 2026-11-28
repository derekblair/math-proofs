import ExchangeClauseBridge
open Finset
namespace RootRetainedSwap
open ExchangeClauseBridge
variable {V : Type*} [DecidableEq V]

/-- Retaining the center gives one more vertex when the retained
owners are independent and every center--owner edge is nonlone.
The exterior group has no edge to either of them. -/
theorem budget {G : V → V → Prop}
    (sym : ∀ {x y}, G x y → G y x)
    {w : V} {kept outer : Finset V} {cap : Nat}
    (maxClean : ∀ T, clean G T → T.card ≤ cap)
    (notKept : w ∉ kept) (notOuter : w ∉ outer)
    (separate : Disjoint kept outer)
    (loop : ¬ G w w)
    (independent : ∀ x ∈ kept, ∀ y ∈ kept, ¬ G x y)
    (spokes : ∀ x ∈ kept, ¬ lone G w x ∧ ¬ lone G x w)
    (outerClean : clean G outer)
    (crossW : ∀ y ∈ outer, ¬ G w y)
    (crossKeep : ∀ x ∈ kept, ∀ y ∈ outer, ¬ G x y) :
    1 + kept.card + outer.card ≤ cap := by
  let U := insert w kept
  have hU : clean G U := by
    constructor
    · intro x hx y hy hl
      rcases mem_insert.mp hx with rfl | hX <;> rcases mem_insert.mp hy with rfl | hY
      · exact loop hl.1
      · exact (spokes y hY).1 hl
      · exact (spokes x hX).2 hl
      · exact independent x hX y hY hl.1
    · intro x hx y hy z hz ⟨xy, yz, xz⟩
      rcases mem_insert.mp hx with rfl | hX <;>
        rcases mem_insert.mp hy with rfl | hY <;>
        rcases mem_insert.mp hz with rfl | hZ
      · exact loop xy
      · exact loop xy
      · exact loop xz
      · exact independent y hY z hZ yz
      · exact loop yz
      · exact independent x hX z hZ xz
      · exact independent x hX y hY xy
      · exact independent x hX y hY xy
  have cross : ∀ x ∈ U, ∀ y ∈ outer, ¬ G x y := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hX
    · exact crossW y hy
    · exact crossKeep x hX y hy
  have dis : Disjoint U outer := by simp [U, notOuter, separate]
  have h := maxClean _ (clean_union (fun a => sym a) hU outerClean cross)
  rw [card_union_of_disjoint dis] at h
  have he : U.card = kept.card + 1 := card_insert_of_notMem notKept
  rw [he] at h
  omega

#print axioms budget
end RootRetainedSwap
