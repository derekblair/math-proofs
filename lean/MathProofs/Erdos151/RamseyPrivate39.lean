import MathProofs.Erdos151.RamseyFivePrivate
import MathProofs.Erdos151.RamseyLowLoad
import MathProofs.Erdos151.RamseyTripleContacts

/-! At 39 incidences the charged lower bound and the walk count
rule out 23 singleton labels at five blanks and 20 or more at six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen Heavy

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

private theorem six_private_contacts (h : Rows A L) (c : CoversBlanks A L) (t : (blank L).card = 6) :
    2 * (once L).card ≤ ∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card := by
  have each (a : Fin 6) (_ : a ∈ univ) :
      2 * (group L a).card ≤ links A (blank L) (row L a) := by
    have := h.private_cap a
    have floor := row_contact_floor h c a
    split at floor <;> omega
  have total := sum_le_sum each
  rw [← mul_sum,← Frozen.private_total,row_contacts] at total
  exact total

/-- Delete a four-mark vertex, paying for at most three units of
neighbor weight. Apply the weighted bound on the remaining support. -/
private theorem erase_four (h : Rows A L) (groups : ∀ i, 2 ≤ (group L i).card)
    {x : Point} (four : (L x).card = 4) :
    2 * weighted A (fun y => extra (L y).card) ≤
      36 + ((∑ y, extra (L y).card) - 3)^2 := by
  let w := fun y => extra (L y).card
  let U := supportOf w
  have val : w x = 3 := by change (L x).card - 1 = 3; omega
  have i : x ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < w x by omega⟩
  have same : (∑ y ∈ U, w y) = ∑ y, w y := by
    apply sum_subset (subset_univ U)
    intro y _ n
    exact Nat.eq_zero_of_not_pos fun q => n (mem_filter.mpr ⟨mem_univ _,q⟩)
  have left : (∑ y ∈ U.erase x, w y) = (∑ y, w y) - 3 := by
    rw [← same,← add_sum_erase _ _ i,val]
    omega
  have upper := LowPairs.square h.thin.tf w (U.erase x)
  rw [left] at upper
  have small : load A w (U.erase x) x ≤ 3 := by
    apply LowPairs.four_load_of_groups h groups four
    intro y j
    have : 0 < (L y).card - 1 := (mem_filter.mp (mem_erase.mp j).2).2
    omega
  change 2 * weighted A w ≤ 36 + ((∑ y, w y) - 3)^2
  rw [← restrict_total]
  change 2 * total A w U U ≤ _
  rw [← insert_erase i,LowPairs.total_add (notMem_erase _ _),val]
  omega

set_option maxHeartbeats 1200000 in
private theorem charged_support (h : Rows A L) (s : (∑ x, (L x).card) = 39)
    (groups : ∀ i, 2 ≤ (group L i).card) {a : ℕ}
    (cases' : ((blank L).card = 5 ∧ (once L).card = 23 ∧ a = 33) ∨
      ((blank L).card = 6 ∧ 20 ≤ (once L).card ∧ (once L).card ≤ 21 ∧ a = 8 + 2*(once L).card))
    (high : a + 4 * (∑ x, extraCost A L x) ≤ weighted A (fun x => extra (L x).card)) :
    False := by
  have weight := extra_weight L
  rw [s] at weight
  have small (x) : (L x).card ≤ 3 := by
    by_contra! large
    have four : (L x).card = 4 := by
      have := h.degree x
      have := min_five h.thin x
      omega
    have cost := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have val : extraCost A L x = 3 := by rw [extraCost,surcharge,four,if_pos rfl]
    have upper := erase_four h groups four
    rw [weight] at upper
    rcases cases' with ⟨t,p,ha⟩|⟨t,lo,hi,ha⟩ <;> rw [t] at upper <;> omega
  let w := fun x => extra (L x).card
  let U := supportOf w
  let T := U.filter fun x => (L x).card = 3
  have sub : T ⊆ U := filter_subset _ _
  have two (x) (i : x ∈ U) : 2 ≤ (L x).card := by
    have : 0 < (L x).card - 1 := (mem_filter.mp i).2
    omega
  have shape (x) (i : x ∈ U) : w x = 1 + if x ∈ T then 1 else 0 := by
    have := two x i
    have := small x
    change (L x).card - 1 = _
    simp only [T,mem_filter,i,true_and]
    split <;> omega
  have size : U.card + T.card = 39 + (blank L).card - 34 := by
    have eq : (∑ x ∈ U, w x) = 39 + (blank L).card - 34 := by
      refine Eq.trans (sum_subset (subset_univ U) ?_) weight
      intro x _ no
      exact Nat.eq_zero_of_not_pos fun p => no (mem_filter.mpr ⟨mem_univ _,p⟩)
    rw [sum_congr rfl shape,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
      ← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at eq
    exact eq
  have deg (x) (i : x ∈ T) : (neighborsIn A univ x).card ≤ 5 + extraCost A L x := by
    have three := (mem_filter.mp i).2
    have := h.degree x
    unfold extraCost surcharge
    split_ifs <;> omega
  have one (x) (i : x ∈ T) : extraCost A L x ≤ 1 := by
    have three := (mem_filter.mp i).2
    unfold extraCost surcharge
    split_ifs <;> omega
  have walk := TripleWalks.triple_links (q := extraCost A L) h.thin sub deg one
  have le := sum_le_sum_of_subset (f := extraCost A L) (subset_univ T)
  have count : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
  have rem := card_sdiff_add_card_eq_card sub
  have bound := weighted_bound h.thin.tf (fun x => extra (L x).card)
  rw [weight] at bound
  have cap := LowPairs.mass_bound h.thin.tf (U \ T)
  have lower := high
  rw [← restrict_total,TripleWalks.split_weight A sub shape] at lower
  rcases cases' with ⟨t,p,ha⟩|⟨t,lo,hi,ha⟩
  · have four : T.card = 4 := by omega
    rw [four] at walk
    obtain ⟨i,f⟩ := h.short_group p
    have loads (x) (j : x ∈ T) :
        (neighborsIn A U x).card + (neighborsIn A T x).card ≤ 4 := by
      rw [← TripleWalks.load_eq A sub shape]
      have three : (L x).card = 3 := (mem_filter.mp j).2
      exact small_load h f three.ge
    have := TripleWalks.two_doubles (b := ∑ x ∈ T, extraCost A L x) h.thin.tf sub
      four (by omega) loads (by omega)
    omega
  rw [t] at bound
  rcases (show (once L).card = 20 ∨ (once L).card = 21 by omega) with p|p
  · rw [show T.card = 3 by omega] at walk
    rw [show (U \ T).card = 5 by omega] at cap
    omega
  rw [show T.card = 4 by omega] at walk
  rw [show (U \ T).card = 3 by omega] at cap
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem private39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (s : (∑ x, (L x).card) = 39) :
    ((blank L).card = 5 → (once L).card ≤ 22) ∧ ((blank L).card = 6 → (once L).card ≤ 19) := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have c := covers_blanks ok
  have fee := charged_fee h
  have lines := sum_nine ok g long s.le
  constructor
  · intro t
    by_contra! many
    have p : (once L).card = 23 := by have := five_private long ok t; omega
    obtain ⟨a,f⟩ := h.short_group p
    have groups (i) : 2 ≤ (group L i).card := by
      by_cases eq : i = a
      · rw [eq,f.1]; decide
      rw [f.2 i eq]; decide
    have edge := five_charge h c t
    exact charged_support (a := 33) h s groups (.inl ⟨t,p,rfl⟩) (by omega)
  intro t
  by_contra! many
  have groups (i) : 2 ≤ (group L i).card := by
    have := h.six_reserve c t i
    omega
  have edge := contact_ledger h
  have lower := six_private_contacts h c t
  exact charged_support (a := 8 + 2*(once L).card) h s groups
    (.inr ⟨t,by omega,(h.reserve_caps c).1 t,rfl⟩) (by omega)

end Erdos151.MarkSums
