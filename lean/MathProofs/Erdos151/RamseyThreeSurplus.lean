import MathProofs.Erdos151.RamseyBlankDeficit
import MathProofs.Erdos151.RamseyTripleContacts
import MathProofs.Erdos151.RamseyQuadSlots

/-! With three units above the size of the positive support, the
walk count charges the same four units per degree-six triple as
the restoration bound. Compare the constant terms directly. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem three_surplus (h : Rows A L) (s : (∑ x, (L x).card) = 39)
    (counts : ((blank L).card = 4 ∧ (once L).card = 24) ∨
      ((blank L).card = 5 ∧ (once L).card = 22)) :
    weighted A (fun x => extra (L x).card) ≤
      8*(blank L).card - 4 + 4*(∑ x, extraCost A L x) := by
  by_cases small : ∀ x, (L x).card ≤ 3
  · have weight := extra_weight L
    obtain ⟨T,sub,shape,count,_,deg,one,_⟩ := support_profile h small weight
    let U := supportOf fun x => extra (L x).card
    have size : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    change U.card + T.card = (∑ x, (L x).card) + (blank L).card - 34 at count
    have three : T.card = 3 := by rcases counts with c|c <;> omega
    have walk := triple_links (q := extraCost A L) h.thin sub deg one
    rw [three] at walk
    have cap := LowPairs.mass_bound h.thin.tf (U \ T)
    have rem : (U \ T).card = (blank L).card - 1 := by
      have := card_sdiff_add_card_eq_card sub
      rcases counts with c|c <;> omega
    rw [rem] at cap
    have := sum_le_sum_of_subset (f := extraCost A L) (subset_univ T)
    have split := split_weight A sub shape
    rw [Heavy.restrict_total] at split
    rcases counts with ⟨t,p⟩|⟨t,p⟩ <;> rw [t] at cap <;> omega
  push Not at small
  obtain ⟨x,large⟩ := small
  have four : (L x).card = 4 := by
    have := min_five h.thin x
    have := h.degree x
    omega
  have cost := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have price : extraCost A L x = 3 := by simp [extraCost,surcharge,four]
  rw [price] at cost
  obtain ⟨n,slots,cap⟩ := quad_weight h four
  have priv := private_bound h (L x)
  rw [four] at priv
  rw [extra_weight,s] at cap
  rcases counts with ⟨t,p⟩|⟨t,p⟩ <;> rw [t] at cap <;> omega

set_option synthInstance.maxSize 2048 in
theorem three_surplus39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (s : (∑ x, (L x).card) = 39) (upper : (∑ x, (X x).card) ≤ 256) :
    ((∑ x, (X x).card) ≤ 254 → (blank L).card = 4 → (once L).card ≤ 23) ∧
    ((blank L).card = 5 → (once L).card ≤ 21) := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have m := g.mass_eq
  have c := covers_blanks ok
  have need := gain39 long ok g s
  rw [row_contacts] at need
  obtain ⟨basic,packed⟩ := packed_gain h (by omega)
  constructor
  · intro low t
    by_contra! many
    have p : (once L).card = 24 := by have := h.singleton_count; omega
    rw [LowPairs.extra_support,t,p] at packed
    have contacts := sum_le_sum (s := blank L) fun _ i => six_contacts c i
    rw [sum_const,smul_eq_mul,t] at contacts
    have := three_surplus h s (.inl ⟨t,p⟩)
    omega
  intro t
  by_contra! many
  have p : (once L).card = 22 := by have := (private39 long ok s).1 t; omega
  have := five_contacts h c t
  have := blank_deficit h (by omega)
  have := three_surplus h s (.inr ⟨t,p⟩)
  omega

end Erdos151.MarkSums
