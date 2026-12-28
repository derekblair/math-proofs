import MathProofs.HasseJump.ExpressionTwoComponents
import MathProofs.HasseJump.ExpressionBandRange
import MathProofs.HasseJump.BagDistrictGuardCost

/-! # Testing the exact-search budget before constructing any key list

Use the largest component profile count and its trivial palette bound.
The test needs just two rounds of repeated division. Zero input size,
absent indices and the unused branch all have an explicit interpretation.
-/

namespace HasseJump.Clique.Search.Two
open HasseTreedepth Param Frontier.Exact
open Profiles (quotient width)

def size (p : Poset) :=
  maxList ((List.range p.code.N).map fun i => (quotient (Parts.part p i)).code.N)

theorem size_le (p : Poset) (r : ℕ) :
    size p ≤ r ↔ ∀ i < p.code.N, (quotient (Parts.part p i)).code.N ≤ r := by
  constructor
  · intro h i hi
    refine le_trans ?_ h
    exact le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · intro h
    apply maxList_le
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact h i (List.mem_range.mp hi)

theorem small (d : Bool) (p : Poset) (le : width d p ≤ 2) : size p ≤ 4 := by
  apply (size_le p 4).mpr
  refine local_profiles p ?_
  cases d
  · exact le
  · exact (width_comparison p).1.trans le

def ceiling (r : ℕ) := capacity r (r+1)

theorem ceiling_mono : Monotone ceiling := by
  intro i j le
  refine (Coded.capacity_mono (n := i) (Nat.succ_le_succ le)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) le)

theorem peak_le (d : Bool) (p : Poset) : Parts.peak d p ≤ ceiling (size p) := by
  have base : 2 ≤ ceiling 0 := by decide
  refine Parts.peak_le d p (base.trans (ceiling_mono (Nat.zero_le _))) fun i hi => ?_
  exact (Coded.capacity_mono (Profiles.width_le d (Parts.part p i))).trans
    (ceiling_mono ((size_le p _).mp le_rfl i hi))

def reserve (L e : ℕ) (p : Poset) := ceiling L * (p.code.N+1)^e

def test (L e : ℕ) (p : Poset) :=
  let r := size p
  decide (1 ≤ District.shrink (District.shrink (reserve L e p) (r+2) r) 2 ((r+1)*(r+1)))

theorem test_iff (L e : ℕ) (p : Poset) :
    test L e p = true ↔ ceiling (size p) ≤ reserve L e p := by
  simp only [test,decide_eq_true_eq,District.shrink_eq,Nat.div_div_eq_div_mul]
  change 1 ≤ reserve L e p / ceiling (size p) ↔ _
  have pos : 0 < ceiling (size p) := by unfold ceiling capacity; positivity
  rw [Nat.le_div_iff_mul_le pos,one_mul]

theorem passes (L e : ℕ) (p : Poset) (le : size p ≤ L) : test L e p = true :=
  (test_iff L e p).mpr ((ceiling_mono le).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

def input (L e : ℕ) (p : Poset) : Poset :=
  bif test L e p then p else ⟨PosetCode.empty,PosetCode.isPoset_empty⟩

theorem allowed (L e : ℕ) (d : Bool) (p : Poset) :
    Parts.budget d (input L e p) ≤ reserve L e p + p.code.N := by
  unfold Parts.budget input
  cases h : test L e p with
  | true => exact Nat.add_le_add_right ((peak_le d p).trans ((test_iff L e p).mp h)) _
  | false =>
    let q : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
    have zero : size q = 0 := rfl
    have le : ceiling (size q) ≤ reserve L e p :=
      (ceiling_mono (show size q ≤ L by rw [zero]; exact Nat.zero_le _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    exact Nat.add_le_add ((peak_le d q).trans le) (Nat.zero_le _)

end HasseJump.Clique.Search.Two
