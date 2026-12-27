import MathProofs.Erdos151.RamseyThreeSurplus

/-! With four blanks and 24 private vertices, a triple seeing three
positive vertices sees all three doubles. In that case there are no
edges among the doubles. Otherwise count at most six incidences
from the three triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {U T : Finset Point}

private theorem triple_places (h : Rows A L) (p : (once L).card = 24)
    (sub : T ⊆ U) (many : ∀ x ∈ U, 2 ≤ (L x).card)
    (shape : ∀ x ∈ U, extra (L x).card = 1 + if x ∈ T then 1 else 0)
    (three : (U \ T).card = 3) (labels : ∀ x ∈ T, (L x).card = 3)
    (edge : mass A (U \ T) ≠ 0) (x : Point) (i : x ∈ T) :
    (neighborsIn A U x).card ≤ 2 := by
  have slots := neighbor_slots h x many
  dsimp only at slots
  rw [other_three (labels x i),load_eq (w := fun y => extra (L y).card) A sub shape] at slots
  have cap := private_bound h (L x)
  rw [labels x i] at cap
  have split := private_split L (L x)
  by_contra! high
  have no : (neighborsIn A T x).card = 0 := by omega
  have inc : neighborsIn A U x ⊆ U \ T := by
    intro z u
    obtain ⟨m,e⟩ := mem_neighbors.mp u
    refine mem_sdiff.mpr ⟨m,fun j => ?_⟩
    have := card_pos.mpr (show (neighborsIn A T x).Nonempty from
      ⟨z,mem_neighbors.mpr ⟨j,e⟩⟩)
    omega
  have eq := eq_of_subset_of_card_le inc (by omega)
  have free : Independent A (neighborsIn A U x) :=
    (neighbors_independent h.thin.tf (mem_univ x)).subset (filter_subset_filter _ (subset_univ U))
  rw [eq] at free
  exact edge (links_independent free)

theorem full_triple_weight (h : Rows A L) (upper : mass A univ ≤ 258)
    (s : (∑ x, (L x).card) = 39) (t : (blank L).card = 4) (p : (once L).card = 24) :
    weighted A (fun x => extra (L x).card) ≤ 24 + 4*(∑ x, extraCost A L x) := by
  by_cases small : ∀ x, (L x).card ≤ 3
  · obtain ⟨T,sub,shape,count,_,deg,one,labels⟩ := support_profile h small (extra_weight L)
    let U := supportOf fun x => extra (L x).card
    have size : U.card = 6 := by
      unfold U
      rw [LowPairs.extra_support,t,p]
    change U.card + T.card = (∑ x, (L x).card) + (blank L).card - 34 at count
    have three : T.card = 3 := by omega
    have rest : (U \ T).card = 3 := by rw [card_sdiff_of_subset sub,size,three]
    have cost := sum_le_sum_of_subset (f := extraCost A L) (subset_univ T)
    have split := split_weight A sub shape
    rw [Heavy.restrict_total] at split
    change weighted A (fun x => extra (L x).card) = 4 * links A T U + mass A (U \ T) at split
    by_cases empty : mass A (U \ T) = 0
    · have walk := triple_links (q := extraCost A L) h.thin sub deg one
      rw [three,LowPairs.extra_support,t,p] at walk
      rw [empty] at split
      omega
    have many (x) (i : x ∈ U) : 2 ≤ (L x).card := by
      have : 0 < (L x).card - 1 := (mem_filter.mp i).2
      omega
    have cap := sum_le_sum (triple_places h p sub many shape rest labels empty)
    rw [sum_const,smul_eq_mul,three] at cap
    change links A T U ≤ 3*2 at cap
    have few := LowPairs.mass_bound h.thin.tf (U \ T)
    rw [rest] at few
    have pay : 1 ≤ ∑ x ∈ T, extraCost A L x := by
      by_contra! zero
      have five (x) (i : x ∈ T) : (neighborsIn A univ x).card = 5 := by
        have := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) i
        have := deg x i
        have := min_five h.thin x
        omega
      have := FivePacking.at_most_two h.thin upper five
      omega
    omega
  push Not at small
  obtain ⟨x,large⟩ := small
  have four : (L x).card = 4 := by
    have := min_five h.thin x
    have := h.degree x
    omega
  obtain ⟨n,slots,cap⟩ := quad_weight h four
  have priv := private_bound h (L x)
  rw [four] at priv
  rw [extra_weight,s,t] at cap
  omega

end Erdos151.MarkSums
