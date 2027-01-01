import MathProofs.Erdos151.RamseyFivePacking
import MathProofs.Erdos151.RamseySideCover
import MathProofs.Erdos151.RamseyPrivate39

/-! At five blanks, 22 private vertices and 39 incidences the
restoration forces three triples and four doubles. Keep one unit
of charge at each triple of degree six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleWalks

structure ThreeCharges (A : SimpleGraph Point) (L : Point → Label)
    (T D : Finset Point) : Prop where
  rows : Rows A L
  total : (∑ z, (L z).card) = 39
  three : T.card = 3
  four : D.card = 4
  sep : Disjoint T D
  triple : ∀ x ∈ T, (L x).card = 3
  pair : ∀ x ∈ D, (L x).card = 2
  outside : ∀ x ∉ T, x ∉ D → (L x).card ≤ 1
  degree : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + extraCost A L x
  paid : 0 < ∑ x ∈ T, extraCost A L x
  limit : (∑ x ∈ T, extraCost A L x) ≤ 2
  need : 32 + 4*(∑ x ∈ T, extraCost A L x) ≤ 4*(links A T D + mass A T) + mass A D

variable {A : SimpleGraph Point} {L : Point → Label} {T D : Finset Point}

private theorem some_six (h : Thin A univ 8) (three : T.card = 3) (four : D.card = 4)
    (sep : Disjoint T D) (low : ∀ x ∈ D, (neighborsIn A univ x).card ≤ 7)
    (deg : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 5 + extraCost A L x) :
    0 < ∑ x ∈ T, extraCost A L x := by
  by_contra! zero
  have five (x) (i : x ∈ T) : (neighborsIn A univ x).card = 5 := by
    have := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) i
    have := deg x i
    have := min_five h x
    omega
  have small := sum_le_sum low
  have tiny := sum_congr (s₁ := T) rfl five
  have rest := sum_le_sum (s := univ \ (T ∪ D)) fun x _ => h.deg (mem_univ x)
  rw [sum_const,smul_eq_mul,four] at small
  rw [sum_const,smul_eq_mul,three] at tiny
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint sep,
    card_univ,Fintype.card_fin,three,four] at rest
  have total := sum_sdiff (f := fun x => (neighborsIn A univ x).card) (subset_univ (T ∪ D))
  rw [sum_union sep] at total
  have upper : mass A univ ≤ 258 := by
    obtain ⟨_,even⟩ := mass_even A univ
    unfold mass at even ⊢
    omega
  have := FivePacking.at_most_two h upper five
  omega

set_option synthInstance.maxSize 2048 in
theorem three_charges {X : Point → Finset Point} (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (r : ResidualGraph 118 134 X)
    (t : (blank L).card = 5) (p : (once L).card = 22) (s : (∑ z, (L z).card) = 39) :
    ∃ T D, ThreeCharges r.graph L T D := by
  have h := of_layer r ok
  have high : 32 + 4*(∑ x, extraCost r.graph L x) ≤
      weighted r.graph (fun x => extra (L x).card) := by
    have := five_charge h (covers_blanks ok) t
    have := charged_fee h
    have := sum_nine ok r long s.le
    omega
  have limit := low_load22 h t p s
  have small (x) : (L x).card ≤ 3 := by
    by_contra! large
    have four : (L x).card = 4 := by
      have := h.degree x
      have := min_five h.thin x
      omega
    have cost := single_le_sum (f := extraCost r.graph L) (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [show extraCost r.graph L x = 3 by simp [extraCost,surcharge,four]] at cost
    omega
  let U := supportOf fun x => extra (L x).card
  obtain ⟨T,sub,shape,count,low,deg,_,labels⟩ := support_profile h small (extra_weight L)
  have size : U.card = 7 := LowPairs.seven t p
  change U.card + T.card = (∑ z, (L z).card) + (blank L).card - 34 at count
  have three : T.card = 3 := by omega
  have four : (U \ T).card = 4 := by rw [card_sdiff_of_subset sub,size,three]
  have sep : Disjoint T (U \ T) := Disjoint.symm sdiff_disjoint
  have paid := some_six h.thin three four sep (fun y i => low y (mem_sdiff.mp i).1) deg
  have := sum_le_sum_of_subset (f := extraCost r.graph L) (subset_univ T)
  refine ⟨T,U \ T,h,s,three,four,sep,labels,?_,?_,deg,paid,by omega,?_⟩
  · intro x i
    have eq := shape x (mem_sdiff.mp i).1
    rw [if_neg (mem_sdiff.mp i).2,extra] at eq
    omega
  · intro x out no
    by_contra! many
    exact no (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,show 0 < (L x).card - 1 by omega⟩,out⟩)
  have split := links_split (G := r.graph) (U := T) sep.symm
  rw [sdiff_union_of_subset sub,links_self] at split
  rw [← Heavy.restrict_total,split_weight r.graph sub shape,split] at high
  omega

end Erdos151.MarkSums
