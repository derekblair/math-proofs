import MathProofs.Erdos151.RamseyForkBalance
import MathProofs.Erdos151.RamseyForkSlots
import MathProofs.Erdos151.RamseyFiveCost

/-! At 23 private vertices no pair occurs twice. If neither
double fits in the center, both contain the unique mark with a
smaller group. The two isolated edges then force equal pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x d f : Point}

theorem distinct_pairs (h : Rows A L) (high : 23 ≤ (once L).card)
    (i : d ∈ twice L) (j : f ∈ twice L) (ne : d ≠ f) : L d ≠ L f := by
  intro eq
  have k : (L d).card = 2 := (mem_filter.mp i).2
  have same (z) (u : z ∈ ({d,f} : Finset Point)) : L z = L d := by
    rcases mem_insert.mp u with rfl|m
    · rfl
    rw [mem_singleton.mp m,eq]
  have two (z) (u : z ∈ ({d,f} : Finset Point)) : (L z).card = 2 := by rw [same z u,k]
  have cap := inside_slots (K := L d) (S := {d,f}) h (fun z u => (same z u).subset)
    (fun z u => (two z u).ge)
  rw [sum_congr rfl two,sum_const,smul_eq_mul,card_pair_eq_two_iff.mpr ne,k] at cap
  have rest := private_bound h (other (L d))
  have four : (other (L d)).card = 4 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,k]
  rw [four] at rest
  have := private_split L (L d)
  omega

theorem Fork.two_limit (p : Fork A L x) (many : 2 ≤ (twice L).card) :
    (once L).card ≤ 22 := by
  by_contra! high
  have h := p.split.rows
  obtain ⟨d,i,f,j,ne⟩ := one_lt_card.mp (show 1 < (twice L).card by omega)
  have two : (L d).card = 2 := (mem_filter.mp i).2
  have pair : (L f).card = 2 := (mem_filter.mp j).2
  obtain ⟨a,_,small,first⟩ := p.leaf_witness two
  obtain ⟨b,_,low,last⟩ := p.leaf_witness pair
  rcases first with sub|u
  · have := p.balance two sub; omega
  rcases last with sub|v
  · have := p.balance pair sub; omega
  have count : (once L).card = 23 := by
    have := h.singleton_count
    by_contra bad
    have := h.private_full (by omega) a
    omega
  obtain ⟨w,groups⟩ := h.short_group count
  have aw : a = w := by by_contra n; have := groups.2 a n; omega
  have bw : b = w := by by_contra n; have := groups.2 b n; omega
  rw [aw] at u
  rw [bw] at v
  have inc := Or.resolve_right (p.double_side two j) (fun out => mem_other.mp (out v) u)
  exact distinct_pairs h high i j ne (eq_of_subset_of_card_le inc (by omega)).symm

end Erdos151.MarkSums.TripleBlocks
