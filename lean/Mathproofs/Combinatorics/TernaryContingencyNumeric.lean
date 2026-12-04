import Mathproofs.Combinatorics.TernaryMultinomial

namespace TernaryNumericRows
open TernaryCover TernaryContingency
open ExactPairConvolution (dot weighted)
universe u

theorem dot_map_add {α : Type u} (ks : List α) (f g w : α → Nat) :
    dot (ks.map (fun k => (k,f k + g k))) w =
      dot (ks.map (fun k => (k,f k))) w + dot (ks.map (fun k => (k,g k))) w := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,dot,Nat.add_mul,ih]
    omega

theorem dot_pick_zero {α : Type u} [DecidableEq α] (ks : List α) (x : α)
    (w : α → Nat) (h : x ∉ ks) :
    dot (ks.map (fun k => (k,if x=k then 1 else 0))) w = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk : x≠k := fun he => h (List.mem_cons.mpr (Or.inl he))
    have ht : x∉ks := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [dot,hk,ih ht]

theorem dot_pick_one {α : Type u} [DecidableEq α] (ks : List α) (x : α)
    (w : α → Nat) (hn : ks.Nodup) (hx : x ∈ ks) :
    dot (ks.map (fun k => (k,if x=k then 1 else 0))) w = w x := by
  induction ks with
  | nil => simp at hx
  | cons k ks ih =>
    obtain ⟨hk,hnd⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with he | ht
    · subst k
      simp [dot,dot_pick_zero ks x w hk]
    · have hne : x≠k := fun he => hk (he ▸ ht)
      simp [dot,hne,ih hnd ht]

/-- Partition a weighted sum into true local multiplicities over any
duplicate-free exhaustive key roster. The original list may repeat. -/
theorem weighted_count_roster {α : Type u} [DecidableEq α]
    (xs ks : List α) (w : α → Nat)
    (hn : ks.Nodup) (hc : ∀ x ∈ xs, x ∈ ks) :
    weighted w xs =
      dot (ks.map (fun k => (k,TernaryCover.count (fun x => decide (x=k)) xs))) w := by
  induction xs with
  | nil =>
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have ht := (List.nodup_cons.mp hn).2
      simpa [weighted,dot,TernaryCover.count] using ih ht (by simp)
  | cons x xs ih =>
    have hx := hc x List.mem_cons_self
    have htail (a : α) (ha : a ∈ xs) := hc a (List.mem_cons_of_mem _ ha)
    simp only [weighted,TernaryCover.count]
    have hbit (k : α) : bit (decide (x=k)) = (if x=k then 1 else 0) := by simp [bit]
    simp only [hbit]
    rw [dot_map_add, dot_pick_one ks x w hn hx, ← ih htail]

def simplex (n : Nat) : List ColorCounts :=
  (List.range (n+1)).flatMap fun a =>
    (List.range (n-a+1)).map fun b => (a,b,n-a-b)

theorem mem_simplex (n a b c : Nat) : (a,b,c) ∈ simplex n ↔ a+b+c=n := by
  unfold simplex
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,hy,rfl,rfl,h⟩
    omega
  · intro h
    exact ⟨a,by omega,b,by omega,rfl,rfl,by omega⟩

theorem simplex_nodup (n : Nat) : (simplex n).Nodup := by
  unfold simplex List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    exact map_nodup_on _ _ List.nodup_range (fun _ _ _ _ he => congrArg (fun p => p.2.1) he)
  · exact List.nodup_range.imp (by
      intro a b hab x hx y hy he
      rcases List.mem_map.mp hx with ⟨_,_,rfl⟩
      rcases List.mem_map.mp hy with ⟨_,_,rfl⟩
      exact hab (congrArg Prod.fst he))

theorem wordCounts_total (w : Word) :
    (wordCounts w).1 + (wordCounts w).2.1 + (wordCounts w).2.2 = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    unfold wordCounts at ih ⊢
    cases x <;> simp [tally,count,bit] at ih ⊢ <;> omega

theorem words_profile_in_simplex (n : Nat) (x : ColorCounts)
    (h : x ∈ (words n).map wordCounts) : x ∈ simplex n := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  rcases he : wordCounts w with ⟨a,b,c⟩
  rw [mem_simplex]
  have hk := wordCounts_total w
  rw [he] at hk
  exact hk.trans ((mem_words_iff_length w n).mp hw)

theorem count_eq_exact (n : Nat) (h : ColorCounts) :
    TernaryCover.count (fun x => decide (x=h)) ((words n).map wordCounts) =
      TernaryMultinomial.exactCount n h.1 h.2.1 h.2.2 := by
  rw [count_map]
  rcases h with ⟨a,b,c⟩
  unfold TernaryMultinomial.exactCount
  have he : (fun w => decide (wordCounts w = (a,b,c))) =
      TernaryMultinomial.hasProfile a b c := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp [wordCounts,TernaryMultinomial.hasProfile]
  rw [he]

/-- No word enumeration: an explicit O(n²)-size key roster and closed
factorial weights. -/
def numericHistogram (n : Nat) : ExactPairConvolution.Histogram ColorCounts :=
  (simplex n).map (fun h => (h,TernaryMultinomial.multinomial n h.1 h.2.1 h.2.2))

theorem histogram_dot_numeric (n : Nat) (f : ColorCounts → Nat) :
    dot (ExactPairConvolution.histogram ((words n).map wordCounts)) f =
      dot (numericHistogram n) f := by
  rw [ExactPairConvolution.dot_histogram,weighted_count_roster _ (simplex n) f
    (simplex_nodup n) (words_profile_in_simplex n)]
  unfold numericHistogram
  simp only [count_eq_exact,TernaryMultinomial.exact_multinomial]

/-- The fully numeric product of row weights, with no generated words
or literal histogram in the executable RHS. -/
def numericTableProducts (a b c : Nat) (event : CellCounts → Bool) : Nat :=
  dot (numericHistogram a) (fun x =>
    dot (numericHistogram b) (fun y =>
      dot (numericHistogram c) (fun z => bit (event (x,y,z)))))

theorem tableProducts_numeric (c : Word) (event : CellCounts → Bool) :
    tableProducts c event = numericTableProducts (tally .a c) (tally .b c) (tally .c c) event := by
  simp only [tableProducts,numericTableProducts,histogram_dot_numeric]

theorem numeric_count_contingency_event (c : Word) (event : CellCounts → Bool) :
    TernaryCover.count (fun w => event (cellCounts c w)) (words c.length) =
      numericTableProducts (tally .a c) (tally .b c) (tally .c c) event := by
  rw [count_contingency_event,tableProducts_numeric]

theorem numeric_count_balanced_differences (c : Word) (event : ColorCounts → ColorCounts → Bool) :
    TernaryCover.count (fun w => event (wordCounts w) (wordCounts (differenceWord c w)))
      (words c.length) =
      numericTableProducts (tally .a c) (tally .b c) (tally .c c)
        (fun m => event (columnCounts m) (cyclicCounts m)) := by
  rw [count_balanced_difference_event,tableProducts_numeric]

#print axioms histogram_dot_numeric
#print axioms numeric_count_contingency_event
#print axioms numeric_count_balanced_differences
end TernaryNumericRows
