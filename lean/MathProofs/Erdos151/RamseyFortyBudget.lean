import MathProofs.Erdos151.RamseyTallContacts
import MathProofs.Erdos151.RamseyFiveTriples

/-! With five units of weight beyond the size of the support,
the gain and contact bounds force five triples and too much
ordered weight on seven or eight vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

private theorem budget {t p u Q f z g w : ℕ}
    (lo : 5 ≤ t) (hi : t ≤ 7) (full : 2*t+p = 33) (size : u = t+1)
    (support : u ≤ Q+f) (cost : 4*u+3*f ≤ 18+2*Q)
    (gain : 60+3*Q+2*(u+5)+4*z ≤ g+11*u+2*f)
    (lower : (t-4)*p+2*g ≤ w+10+2*t) (upper : 2*w ≤ (u+5)^2) :
    z = 0 ∧ ((u = 7 ∧ 72 ≤ w) ∨ (u = 8 ∧ Q ≤ 10 ∧ 77 ≤ w)) := by
  subst u
  have cases : f = 0 ∨ f = 1 ∨ 2 ≤ f := by omega
  interval_cases t <;> norm_num at * <;> rcases cases with h|h|h <;> omega

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem no_five_extra (h : Rows A L) (m : mass A univ = 252)
    (s : (∑ x, (L x).card) = 40) (lo : 5 ≤ (blank L).card) (hi : (blank L).card ≤ 7)
    (full : 2*(blank L).card + (once L).card = 33)
    (lower : ((blank L).card - 4) * (once L).card + 2*gains A L ≤
      weighted A (fun x => extra (L x).card) + 10 + 2*(blank L).card) : False := by
  let U := supportOf fun x => extra (L x).card
  have size : U.card = (blank L).card + 1 := by
    have eq : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    omega
  have count : (∑ x, extra (L x).card) = U.card + 5 := by
    rw [extra_weight]
    omega
  obtain ⟨f,support,cost,gain⟩ := support_cost h m
  have upper := weighted_bound h.thin.tf (fun x => extra (L x).card)
  rw [count] at upper gain
  obtain ⟨zero,cases⟩ := budget lo hi full size support cost gain lower upper
  have small (x) : (L x).card ≤ 3 := by
    by_contra! big
    have := min_five h.thin x
    have := h.degree x
    have i : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have : 0 < (quads L).card := card_pos.mpr ⟨x,i⟩
    omega
  obtain ⟨seven,eight⟩ := five_triple_weight h small count
  rcases cases with ⟨u,high⟩|⟨u,q,high⟩
  · have := seven u
    omega
  have := eight u q
  omega

set_option synthInstance.maxSize 2048 in
theorem forty_private (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 252) (s : (∑ x, (L x).card) = 40) :
    2*(blank L).card + (once L).card ≤ 32 := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have c := covers_blanks ok
  by_contra! many
  have lo : 5 ≤ (blank L).card := by have := h.singleton_count; omega
  have hi : (blank L).card ≤ 7 := by
    have := h.blanks.excludes (ramsey_four _)
    by_contra! big
    have := h.eight_private c (by omega)
    omega
  have full : 2*(blank L).card + (once L).card = 33 := by
    have cases : (blank L).card = 5 ∨ (blank L).card = 6 ∨ (blank L).card = 7 := by omega
    rcases cases with t|t|t
    · have := five_private long ok t
      omega
    · have := (h.reserve_caps c).1 t
      omega
    have := h.seven_private c t
    omega
  have massG := g.mass_eq.trans m
  exact no_five_extra h massG s lo hi full (forty_weight long ok g massG s (by omega))

end Erdos151.MarkSums
