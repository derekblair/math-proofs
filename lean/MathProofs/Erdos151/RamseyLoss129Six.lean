import MathProofs.Erdos151.RamseyLoss129Gap

/-! At six blanks the private groups demand twice their
size in contacts. Combining this with the loss bound rules
out nineteen and twenty private vertices at forty marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

namespace Loss129

private theorem lower (h : Rows A L) (p : PairFloors A L) (c : CoversBlanks A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 6) :
    2*(once L).card + 4 + 2*gains A L ≤ weighted A (fun x => extra (L x).card) := by
  have contacts := full_group_contacts h c (by omega)
  rw [t] at contacts
  have load := blanks h m cuts
  rw [extra_weight,t,s] at load
  have bonus := net_bonus h p long (n := 4) s (by decide)
  rw [show Nat.choose 4 2 = 6 by decide] at bonus
  have ledger := loaded_ledger h
  rw [row_contacts] at ledger
  have := p.total
  have := gain_fee h
  omega

set_option maxHeartbeats 800000 in
private theorem arithmetic {p u t c b n v r z w g k : ℕ}
    (lo : 19 ≤ p) (hi : p ≤ 20) (size : u+p = 28) (count : t + 2*c + 16 = p)
    (walks : n+2*b ≤ u+t*b) (edges : 2*v ≤ t^2)
    (need : 2*p+4+2*g ≤ w) (weight : w ≤ z+n+v+10*c)
    (price : r+14+2*t+14*c+2*b+5*k ≤ 16+4*u+2*g)
    (weak : z ≤ r) (strong : k = 0 → z+2+t ≤ r+b) : False := by
  have few : t ≤ 4 := by omega
  by_cases zero : k = 0
  · have := strong zero
    interval_cases t <;> norm_num at walks edges <;> omega
  interval_cases t <;> norm_num at walks edges <;> omega

theorem triple_cap (h : Rows A L) :
    links A (triples L) (positives L) + 2*(∑ x ∈ triples L, aboveFive A x) ≤
      (positives L).card + (triples L).card * (∑ x ∈ triples L, aboveFive A x) := by
  have sub : triples L ⊆ positives L := by
    intro x i
    exact mem_filter.mpr ⟨mem_univ _,show 0 < extra (L x).card by rw [mem_triple.mp i]; decide⟩
  refine TripleWalks.triple_links (q := aboveFive A) h.thin sub ?_ ?_
  · intro x _
    unfold aboveFive
    omega
  intro x i
  have := h.degree x
  have := mem_triple.mp i
  unfold aboveFive
  omega

theorem exclude (h : Rows A L) (p : PairFloors A L) (c : CoversBlanks A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 6)
    (lo : 19 ≤ (once L).card) (hi : (once L).card ≤ 20) : False := by
  have size : (positives L).card + (once L).card = 28 := by
    rw [positives,LowPairs.extra_support]
    omega
  have count := SixBlanks.count_large h
  exact arithmetic (t := (triples L).card) (c := (quads L).card) lo hi size (by omega) (triple_cap h)
    (LowPairs.mass_bound h.thin.tf (triples L)) (lower h p c long m cuts s t)
    (weighted_split h) (support_price h m cuts) (gap h)
    (fun zero => strict_gap h m cuts zero (by rw [extra_weight,s,t]))

end Loss129

theorem private_six129 (h : Rows A L) (p : PairFloors A L) (c : CoversBlanks A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 6) : (once L).card ≤ 18 := by
  by_contra! many
  have hi : (once L).card ≤ 20 := by
    by_contra! large
    have := (h.reserve_caps c).1 t
    have b : SixBudget A L := ⟨h,c,t,by omega⟩
    have := SixBlanks.only_triples b (by omega) (by omega)
    omega
  exact Loss129.exclude h p c long m cuts s t many hi

end Erdos151.MarkSums
