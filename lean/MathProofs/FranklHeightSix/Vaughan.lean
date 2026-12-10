import MathProofs.FranklHeightSix.Floor

/-!
# Weight with sparse triples (Vaughan's three-sets theorem, `s4/ONE-EXCEPTION.md`)

Under Vaughan's three-sets theorem each point of a counterexample lies in at most two of its
three-element members (`Counterexample.card_triples_le_two`). For a union-closed subfamily `G` with
top `⋃ G` of `m` points, whose members have at least three points, this bounds its total size
below: the `t` triples satisfy `3t ≤ 2m` (count their points), every other member except the top
has at least four points, so `3 W ≥ 12|G| - 12 + m` (`top_weight_of_triples`). This is the
dossier's `E ≥ D - 4 + ⌈m/3⌉` for the excess `E = W - 3D`, and it improves the low-weight bound
`W ≥ 3|G| + m - 3` (`top_weight`) once `|G| > 9 - 2m/3`.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Weight with sparse triples.** A nonempty union-closed family of sets of at least three points,
in which each point lies in at most two members of three points, has total size `W` with
`12|G| + |⋃ G| ≤ 3W + 12`. -/
theorem top_weight_of_triples {G : Finset (Finset α)} (hcl : UnionClosed G) (hne : G.Nonempty)
    (h3 : ∀ D ∈ G, 3 ≤ D.card)
    (htri : ∀ a, (G.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    12 * G.card + (ground G).card ≤ 3 * ∑ D ∈ G, D.card + 12 := by
  have hT : ground G ∈ G := hcl.ground_mem hne
  -- the triples: `3t ≤ 2m`
  have hsum3 : ∑ D ∈ G.filter (fun A => A.card = 3), D.card =
      (G.filter (fun A => A.card = 3)).card * 3 := by
    rw [sum_congr rfl fun D hD => (mem_filter.1 hD).2, sum_const, smul_eq_mul]
  have hfreq : ∑ D ∈ G.filter (fun A => A.card = 3), D.card =
      ∑ z ∈ ground G, freq (G.filter (fun A => A.card = 3)) z :=
    sum_card_eq_sum_freq fun D hD => subset_ground (mem_filter.1 hD).1
  have hle : ∑ z ∈ ground G, freq (G.filter (fun A => A.card = 3)) z ≤ ∑ _z ∈ ground G, 2 :=
    sum_le_sum fun z _ => by unfold freq; rw [filter_filter]; exact htri z
  rw [sum_const, smul_eq_mul] at hle
  -- every member other than the top has four points, or three and is a triple
  have hsum : (ground G).card + ∑ D ∈ G.erase (ground G), D.card = ∑ D ∈ G, D.card :=
    add_sum_erase G card hT
  have hcard : (G.erase (ground G)).card + 1 = G.card := card_erase_add_one hT
  have h4 : ∑ _D ∈ G.erase (ground G), 4 ≤
      ∑ D ∈ G.erase (ground G), (D.card + if D.card = 3 then 1 else 0) :=
    sum_le_sum fun D hD => by
      have := h3 D (mem_of_mem_erase hD)
      split_ifs <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at h4
  have ht : ((G.erase (ground G)).filter (fun A => A.card = 3)).card ≤
      (G.filter (fun A => A.card = 3)).card :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  omega

/-- A family of at least two sets of at least three points has a union of at least four points. -/
theorem four_le_card_ground {G : Finset (Finset α)} (h3 : ∀ D ∈ G, 3 ≤ D.card)
    (h2 : 2 ≤ G.card) : 4 ≤ (ground G).card := by
  by_contra hlt
  have hall : ∀ D ∈ G, D = ground G := fun D hD =>
    eq_of_subset_of_card_le (subset_ground hD) (by have := h3 D hD; omega)
  have : G.card ≤ 1 := card_le_one.2 fun A hA B hB => (hall A hA).trans (hall B hB).symm
  omega

end FranklHeightSix
