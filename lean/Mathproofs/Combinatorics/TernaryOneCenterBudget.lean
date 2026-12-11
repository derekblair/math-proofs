import Mathproofs.Combinatorics.TernaryForcedRows
import Mathproofs.Combinatorics.TernaryCartesianBudget

namespace OneCenterBudget
open TernaryContingency TernaryNumericRows TernaryForcedRows

def shell (k : Nat) : ColorCounts := (k+1,k,k)
def goodColor (k i x : Nat) : Bool := decide (k+1 ≤ x+i ∧ x ≤ k+i)
def good (k i : Nat) (x : ColorCounts) : Bool :=
  goodColor k i x.1 && goodColor k i x.2.1 && goodColor k i x.2.2
def badTable (k i : Nat) (p : ColorCounts) : Nat :=
  twoRowProducts p.1 p.2.1 p.2.2 (shell k) (fun m => !good k i (cyclicCounts m))
def worst (k i : Nat) : Nat :=
  (simplex (3*k+1)).foldl (fun x p => max x (badTable k i p)) 0
def budget (k : Nat) : Nat :=
  ((List.range (2*k-1)).map fun j => worst k (j+2)).sum
def shellSize (k : Nat) : Nat := mass (3*k+1) (shell k)

end OneCenterBudget

namespace OneCenterBudget
open TernaryCover TernaryContingency TernaryNumericRows TernaryForcedRows

theorem foldl_max_ge_start {α : Type} (f : α → Nat) (xs : List α) (z : Nat) :
    z ≤ xs.foldl (fun x y => max x (f y)) z := by
  induction xs generalizing z with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_ge_mem {α : Type} (f : α → Nat) (xs : List α) (z : Nat)
    {a : α} (h : a∈xs) : f a ≤ xs.foldl (fun x y => max x (f y)) z := by
  induction xs generalizing z with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_start f xs _)
    · exact ih _ hm

def shellWords (k : Nat) : List Word :=
  (words (3*k+1)).filter (fun w => decide (wordCounts w=shell k))

def bad (k i : Nat) (center w : Word) : Bool :=
  !(good k i (wordCounts (differenceWord center w)))

theorem count_over_filter {α : Type} (f g : α → Bool) (xs : List α) :
    count g (xs.filter f) = count (fun x => f x && g x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [List.filter_cons,count,bit,h,ih]

theorem length_filter_count {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length = count p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons,count,bit,h,ih,Nat.add_comm]

theorem shellWords_card (k : Nat) : (shellWords k).length = shellSize k := by
  rw [shellWords,length_filter_count]
  have h := count_eq_exact (3*k+1) (shell k)
  rw [count_map,TernaryMultinomial.exact_multinomial] at h
  exact h

theorem bad_count_le (k i : Nat) (center : Word) (hs : center.length=3*k+1) :
    count (bad k i center) (shellWords k) ≤ worst k i := by
  unfold shellWords
  rw [count_over_filter,← hs]
  unfold bad
  rw [count_fixed_columns center (shell k) (fun x => !good k i x)]
  have hp : wordCounts center ∈ simplex (3*k+1) :=
    words_profile_in_simplex _ _ (List.mem_map.mpr ⟨center,(mem_words_iff_length _ _).mpr hs,rfl⟩)
  exact foldl_max_ge_mem (badTable k i) _ _ hp

def chargeRows (k : Nat) (centers : Nat → Word) : List ((Word → Bool) × Nat) :=
  (List.range (2*k-1)).map fun j => (bad k (j+2) (centers (j+2)),worst k (j+2))

theorem one_center_max_union (k : Nat) (centers : Nat → Word)
    (hsize : ∀ i, (centers i).length = 3*k+1)
    (hbudget : budget k < shellSize k) :
    ∃ w ∈ words (3*k+1), wordCounts w = shell k ∧
      good k 1 (wordCounts w) = true ∧
      ∀ i, 2≤i → i≤2*k → good k i (wordCounts (differenceWord (centers i) w)) = true := by
  obtain ⟨w,hw,havoid⟩ := exists_avoiding_charges (shellWords k) (chargeRows k centers)
    (by
      intro r hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      exact bad_count_le k (j+2) _ (hsize _))
    (by
      rw [shellWords_card]
      simpa [chargeRows,budget,List.map_map,Function.comp_def] using hbudget)
  rw [shellWords,List.mem_filter] at hw
  obtain ⟨hword,hshell⟩ := hw
  have hc := of_decide_eq_true hshell
  refine ⟨w,hword,hc,?_,?_⟩
  · rw [hc]
    simp [good,goodColor,shell]
  · intro i hlow hhigh
    have hi : i-2+2=i := by omega
    have hm : (bad k i (centers i),worst k i) ∈ chargeRows k centers := by
      refine List.mem_map.mpr ⟨i-2,List.mem_range.mpr (by omega),?_⟩
      simp [hi]
    simpa [bad] using havoid _ hm

#print axioms bad_count_le
#print axioms one_center_max_union
end OneCenterBudget

namespace OneCenterBudget
open TernaryCover TernaryContingency

theorem differences_length (c w : Word) (h : c.length=w.length) :
    (differenceWord c w).length = c.length := by
  induction c generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases w with
    | nil => simp at h
    | cons y ys =>
      have hs : xs.length=ys.length := by simpa using h
      simp [differenceWord, ih ys hs]

theorem diff_zero (n : Nat) (w : Word) (h : w.length=n) :
    differenceWord (List.replicate n Digit.a) w = w := by
  induction w generalizing n with
  | nil =>
    have hw : n=0 := h.symm
    subst n; rfl
  | cons x xs ih =>
    have h' : n=xs.length+1 := h.symm
    subst n
    simp only [List.length_cons]
    rw [List.replicate_succ,differenceWord,ih xs.length rfl]
    cases x <;> rfl

theorem good_late (k i : Nat) (x : ColorCounts)
    (h : x.1+x.2.1+x.2.2=3*k+1) (hi : 2*k<i) :
    good k i x = true := by
  unfold good goodColor
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩⟩ <;> omega

theorem normalized_one_center_witness (k : Nat) (centers : Nat → Word)
    (hsize : ∀ i, (centers i).length = 3*k+1)
    (hfirst : centers 1 = List.replicate (3*k+1) Digit.a)
    (hbudget : budget k < shellSize k) :
    ∃ w : Word, w.length=3*k+1 ∧
      ∀ i, 1≤i → good k i (wordCounts (differenceWord (centers i) w)) = true := by
  obtain ⟨w,hm,hs,hg,hw⟩ := one_center_max_union k centers hsize hbudget
  have hl := (mem_words_iff_length _ _).mp hm
  refine ⟨w,hl,?_⟩
  intro i hi
  by_cases he : i=1
  · subst i
    rw [hfirst,diff_zero _ _ hl]
    exact hg
  · by_cases hb : i≤2*k
    · exact hw i (by omega) hb
    · apply good_late k i _ _ (by omega)
      have hz := TernaryNumericRows.wordCounts_total (differenceWord (centers i) w)
      rw [differences_length (centers i) w ((hsize i).trans hl.symm),hsize i] at hz
      exact hz

#print axioms normalized_one_center_witness
end OneCenterBudget

