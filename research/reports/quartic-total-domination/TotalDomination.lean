import Mathlib

namespace TotalDomination

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rotate once around the red cycle. An independent set is disjoint
from its rotated copy. Blue is a permutation orienting the edges
of the complementary 2-factor. -/
theorem doubleCard {red blue : Equiv.Perm V} {S : Finset V}
    (hred : Disjoint S (S.map red.toEmbedding))
    (hblue : (S.map blue.toEmbedding) ∪ (S.map blue.symm.toEmbedding) = Finset.univ) :
    2 * S.card = Fintype.card V := by
  have hu : (S ∪ S.map red.toEmbedding).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hred, Finset.card_map] at hu
  have hl := Finset.card_union_le (S.map blue.toEmbedding) (S.map blue.symm.toEmbedding)
  rw [hblue, Finset.card_univ, Finset.card_map, Finset.card_map] at hl
  omega

theorem odd_no_total {red blue : Equiv.Perm V} (hodd : Odd (Fintype.card V))
    {S : Finset V} (hred : Disjoint S (S.map red.toEmbedding))
    (hblue : (S.map blue.toEmbedding) ∪ (S.map blue.symm.toEmbedding) = Finset.univ) :
    False := by
  have h := doubleCard hred hblue
  rcases hodd with ⟨k,hk⟩
  omega

theorem blue_exact {red blue : Equiv.Perm V} {S : Finset V}
    (hred : Disjoint S (S.map red.toEmbedding))
    (hblue : (S.map blue.toEmbedding) ∪ (S.map blue.symm.toEmbedding) = Finset.univ) :
    Disjoint (S.map blue.toEmbedding) (S.map blue.symm.toEmbedding) := by
  have h := doubleCard hred hblue
  have q := Finset.card_union_add_card_inter (S.map blue.toEmbedding)
    (S.map blue.symm.toEmbedding)
  rw [hblue, Finset.card_univ, Finset.card_map, Finset.card_map] at q
  have q' : ((S.map blue.toEmbedding) ∩ (S.map blue.symm.toEmbedding)).card = 0 := by
    omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp q')

/-- Any cycle using one switched edge needs an old cross path. A cycle
using both switched edges needs an old cross path, or two within-pair paths. -/
theorem switched_lengths {g a b : Nat} (hg : 2 ≤ g)
    (h : g ≤ a ∨ g-1 ≤ a ∧ g-1 ≤ b) :
    g < a+b+2 := by
  rcases h with h | ⟨ha,hb⟩ <;> omega

/-- Exact-one neighbor coverage on a complementary factor component
gives a binary word with the two-step complement rule. -/
theorem component_len_dvd_four (col : ℕ → Bool) (m : ℕ)
    (hflip : ∀ i, col (i+2) = !col i)
    (hperiod : ∀ i, col (i+m) = col i) : 4 ∣ m := by
  have h4 (i : ℕ) : col (i+4) = col i := by
    rw [show i+4 = (i+2)+2 by omega, hflip, hflip]
    simp
  have step (i k : ℕ) : col (i+4*k) = col i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i+4*(k+1) = (i+4*k)+4 by omega, h4, ih]
  have impossible (u : ℕ) (hw : u % 4 = 2) (hu : col u = col 0) : False := by
    have eq : u = 2+4*(u/4) := by omega
    rw [eq, step] at hu
    have h2 := hflip 0
    simp only [Nat.zero_add] at h2
    rw [h2] at hu
    cases h : col 0 <;> simp [h] at hu
  have hm : col m = col 0 := by simpa using hperiod 0
  have hn : col (m+m) = col 0 := (hperiod m).trans hm
  have hz : m % 4 = 0 := by
    by_contra h
    have hr : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hr with h1 | h2 | h3
    · exact impossible (m+m) (by omega) hn
    · exact impossible m h2 hm
    · exact impossible (m+m) (by omega) hn
  omega

#print axioms component_len_dvd_four
#print axioms doubleCard
#print axioms odd_no_total
#print axioms blue_exact
#print axioms switched_lengths
end TotalDomination
