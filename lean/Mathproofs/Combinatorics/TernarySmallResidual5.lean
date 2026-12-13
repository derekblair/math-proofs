import Mathproofs.Combinatorics.TernarySmallResidual4

namespace OneCenterBudget
open TernaryContingency TernaryNumericRows

def profileSlab (n p : Nat) : List ColorCounts :=
  (List.range (n-p+1)).map fun q => (p,q,n-p-q)

def checkSlab (k p : Nat) (bounds : List (Nat × Nat)) : Bool :=
  bounds.all fun (i,b) =>
    (profileSlab (3*k+1) p).all fun c => decide (badTable k i c ≤ b)

def validSlabs (k : Nat) (bounds : List (Nat × Nat)) : Prop :=
  ∀ p < 3*k+2, checkSlab k p bounds = true

theorem slab_bounds (k i b : Nat) (B : List (Nat × Nat)) (h : (i,b)∈B)
    (hs : validSlabs k B) (c : ColorCounts) (hc : c∈simplex (3*k+1)) :
    badTable k i c ≤ b := by
  rcases c with ⟨a,p,q⟩
  have hp := (mem_simplex _ _ _ _).mp hc
  have hq : (a,p,q) ∈ profileSlab (3*k+1) a := by
    unfold profileSlab
    exact List.mem_map.mpr ⟨p,List.mem_range.mpr (by omega),by congr 2 <;> omega⟩
  have ha := hs a (by omega)
  have hh := List.all_eq_true.mp ha _ h
  exact of_decide_eq_true (List.all_eq_true.mp hh _ hq)

theorem foldl_max_le_of_mem {α : Type} (f : α → Nat) (xs : List α)
    (b z : Nat) (hz : z≤b) (h : ∀ x∈xs, f x≤b) :
    xs.foldl (fun acc x => max acc (f x)) z ≤ b := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hz,h x List.mem_cons_self⟩
    · exact fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem worst_le_of_slabs (k i b : Nat) (B : List (Nat × Nat)) (h : (i,b)∈B)
    (hs : validSlabs k B) : worst k i ≤ b :=
  foldl_max_le_of_mem _ _ _ _ (Nat.zero_le _) (slab_bounds k i b B h hs)

#print axioms worst_le_of_slabs
end OneCenterBudget

namespace OneCenterBudget
set_option maxHeartbeats 55000000
set_option maxRecDepth 100000

def caps5 : List (Nat×Nat) := [(2,1133483),(3,533508),(4,177208),(5,40708),(6,7008)]
theorem slab5_0 : checkSlab 5 0 caps5 = true := by decide +kernel
#print axioms slab5_0
theorem slab5_1 : checkSlab 5 1 caps5 = true := by decide +kernel
#print axioms slab5_1
theorem slab5_2 : checkSlab 5 2 caps5 = true := by decide +kernel
#print axioms slab5_2
theorem slab5_3 : checkSlab 5 3 caps5 = true := by decide +kernel
#print axioms slab5_3
theorem slab5_4 : checkSlab 5 4 caps5 = true := by decide +kernel
#print axioms slab5_4
theorem slab5_5 : checkSlab 5 5 caps5 = true := by decide +kernel
#print axioms slab5_5
theorem slab5_6 : checkSlab 5 6 caps5 = true := by decide +kernel
#print axioms slab5_6
theorem slab5_7 : checkSlab 5 7 caps5 = true := by decide +kernel
#print axioms slab5_7
theorem slab5_8 : checkSlab 5 8 caps5 = true := by decide +kernel
#print axioms slab5_8
theorem slab5_9 : checkSlab 5 9 caps5 = true := by decide +kernel
#print axioms slab5_9
theorem slab5_10 : checkSlab 5 10 caps5 = true := by decide +kernel
#print axioms slab5_10
theorem slab5_11 : checkSlab 5 11 caps5 = true := by decide +kernel
#print axioms slab5_11
theorem slab5_12 : checkSlab 5 12 caps5 = true := by decide +kernel
#print axioms slab5_12
theorem slab5_13 : checkSlab 5 13 caps5 = true := by decide +kernel
#print axioms slab5_13
theorem slab5_14 : checkSlab 5 14 caps5 = true := by decide +kernel
#print axioms slab5_14
theorem slab5_15 : checkSlab 5 15 caps5 = true := by decide +kernel
#print axioms slab5_15
theorem slab5_16 : checkSlab 5 16 caps5 = true := by decide +kernel
#print axioms slab5_16
theorem valid5 : validSlabs 5 caps5 := by
  intro p hp
  have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slab5_0
  · exact slab5_1
  · exact slab5_2
  · exact slab5_3
  · exact slab5_4
  · exact slab5_5
  · exact slab5_6
  · exact slab5_7
  · exact slab5_8
  · exact slab5_9
  · exact slab5_10
  · exact slab5_11
  · exact slab5_12
  · exact slab5_13
  · exact slab5_14
  · exact slab5_15
  · exact slab5_16
theorem budget5_arithmetic (f : Nat → Nat)
    (h2 : f 2 ≤ 1133483) (h3 : f 3 ≤ 533508) (h4 : f 4 ≤ 177208) (h5 : f 5 ≤ 40708) (h6 : f 6 ≤ 7008) (h7 : f 7 ≤ 7008) (h8 : f 8 ≤ 7008) (h9 : f 9 ≤ 7008) (h10 : f 10 ≤ 7008) :
    ((List.range 9).map (fun j => f (j+2))).sum < 2018016 := by
  have hr : List.range 9 = [0,1,2,3,4,5,6,7,8] := by decide
  rw [hr]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (0))))))))) < 2018016
  omega

theorem budget5_lt_from_slabs (hs : validSlabs 5 caps5) : budget 5 < shellSize 5 := by
  have h2 := worst_le_of_slabs 5 2 1133483 caps5 (by decide) hs
  have h3 := worst_le_of_slabs 5 3 533508 caps5 (by decide) hs
  have h4 := worst_le_of_slabs 5 4 177208 caps5 (by decide) hs
  have h5 := worst_le_of_slabs 5 5 40708 caps5 (by decide) hs
  have h6 := worst_le_of_slabs 5 6 7008 caps5 (by decide) hs
  have h7 := Nat.le_trans (worst_antitone 5 6 7 (by decide)) h6
  have h8 := Nat.le_trans (worst_antitone 5 6 8 (by decide)) h6
  have h9 := Nat.le_trans (worst_antitone 5 6 9 (by decide)) h6
  have h10 := Nat.le_trans (worst_antitone 5 6 10 (by decide)) h6
  have hm : shellSize 5 = 2018016 := by decide +kernel
  unfold budget
  rw [hm]
  exact budget5_arithmetic (worst 5) h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem budget5_lt : budget 5 < shellSize 5 := budget5_lt_from_slabs valid5
#print axioms budget5_lt
end OneCenterBudget


namespace OneCenterBudget

theorem budget_le5 (k : Nat) (hk : k ≤ 5) : budget k < shellSize k := by
  by_cases h : k ≤ 3
  · exact budget_le3 k h
  · have he : k = 4 ∨ k = 5 := by omega
    rcases he with rfl | rfl
    · exact budget4_lt
    · exact budget5_lt

theorem small_residual_le5 (k : Nat) (hk : k ≤ 5)
    (centers : Nat → TernaryContingency.Word)
    (hsize : ∀ i, (centers i).length = 3*k+1) :
    ∃ w : TernaryContingency.Word, w.length = 3*k+1 ∧
      ∀ i, 1 ≤ i →
        good k i (TernaryContingency.wordCounts (TernaryContingency.differenceWord (centers i) w)) = true :=
  one_center_witness k centers hsize (budget_le5 k hk)

#print axioms small_residual_le5
end OneCenterBudget
