import MathProofs.Erdos151.RamseyJoinedTriples
import MathProofs.Erdos151.RamseyTripleSlots
import MathProofs.Erdos151.RamseyTripleContacts

/-! Two triples on nine positive vertices. Express the weight in terms
of the triple neighborhoods and the mass on the other seven vertices.
Only adjacent triples need the repeated-label alternative. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {U T : Finset Point} {x y : Point}

private theorem joined_slots (h : Rows A L) (sub : T ⊆ U)
    (shape : ∀ v ∈ U, extra (L v).card = 1 + if v ∈ T then 1 else 0)
    (p : (once L).card = 19) (a : (L x).card = 3) (b : (L y).card = 3)
    (e : A.Adj x y) (pair : T = {x,y}) :
    mass A T = 2 ∧ links A T U ≤ 7 := by
  have mx : x ∈ T := by rw [pair]; simp
  have my : y ∈ T := by rw [pair]; simp
  have first := card_pos.mpr (show (neighborsIn A T x).Nonempty from
    ⟨y,mem_neighbors.mpr ⟨my,e⟩⟩)
  have second := card_pos.mpr (show (neighborsIn A T y).Nonempty from
    ⟨x,mem_neighbors.mpr ⟨mx,e.symm⟩⟩)
  have left := triple_slots h sub shape a
  have right := triple_slots h sub shape b
  rw [DoubleSides.complementary h a b e,other_other] at right
  have := private_split L (L x)
  have cap := LowPairs.mass_bound h.thin.tf T
  rw [show T.card = 2 by rw [pair,card_pair_eq_two_iff.mpr e.ne]] at cap
  have split (D : Finset Point) : links A T D =
      (neighborsIn A D x).card + (neighborsIn A D y).card := by rw [pair,links,sum_pair e.ne]
  have eq := split T
  rw [links_self] at eq
  rw [split U]
  constructor <;> omega

set_option maxHeartbeats 800000 in
theorem two_triples_impossible (h : Rows A L) (p : (once L).card = 19)
    (small : ∀ v, (L v).card ≤ 3) (size : (supportOf fun v => extra (L v).card).card = 9)
    (weight : (∑ v, extra (L v).card) = 11)
    (base : 46 + 4*(∑ v, extraCost A L v) ≤ weighted A (fun v => extra (L v).card))
    (repeatBound : ∀ u v, u ≠ v → (L u).card = 2 → L u = L v →
      50 + 4*(∑ v, extraCost A L v) ≤ weighted A (fun v => extra (L v).card)) : False := by
  let U := supportOf fun v => extra (L v).card
  obtain ⟨T,sub,shape,count,low,deg,one,three⟩ := support_profile h small weight
  obtain ⟨x,y,ne,pair⟩ := card_eq_two.mp (show T.card = 2 by omega)
  have mx : x ∈ T := by rw [pair]; simp
  have my : y ∈ T := by rw [pair]; simp
  let D := U \ T
  have seven : D.card = 7 := by
    have := card_sdiff_add_card_eq_card sub
    change (U \ T).card = 7
    omega
  have two (v) (i : v ∈ D) : (L v).card = 2 := by
    have f := shape v (mem_sdiff.mp i).1
    rw [if_neg (mem_sdiff.mp i).2] at f
    unfold extra at f
    omega
  have dx := deg x mx
  have dy := deg y my
  have out : x ∉ D := fun m => (mem_sdiff.mp m).2 mx
  have out' : y ∉ D := fun m => (mem_sdiff.mp m).2 my
  have lo (v) (m : v ∈ D) := low v (mem_sdiff.mp m).1
  have cost := sum_le_sum_of_subset (f := extraCost A L) (subset_univ T)
  rw [pair,sum_pair ne] at cost
  have split := links_split (G := A) (U := T) (show Disjoint (U \ T) T from sdiff_disjoint)
  have sides : links A T (U \ T) = (neighborsIn A D x).card + (neighborsIn A D y).card := by
    change links A T D = _
    rw [pair,links,sum_pair ne]
  rw [sdiff_union_of_subset sub,links_self,sides] at split
  have eq : weighted A (fun v => extra (L v).card) = 4 * links A T U + mass A D := by
    rw [← Heavy.restrict_total,split_weight A sub shape]
  by_cases e : A.Adj x y
  · obtain ⟨edge,slots⟩ := joined_slots h sub shape p (three x mx) (three y my) e pair
    refine DoubleSides.joined h seven lo out out' dx dy (one x mx) (one y my) two
      (three x mx) (three y my) e (by omega) (by omega) ?_
    intro lt u mu v mv same
    by_contra diff
    have := repeatBound u v diff (two u mu) same
    omega
  have ind : Independent A T := by
    rw [pair]
    intro u v a b f
    simp only [mem_insert,mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · exact f.ne rfl
    · exact e f
    · exact e f.symm
    exact f.ne rfl
  have empty : mass A T = 0 := links_independent ind
  have := DoubleSides.separate h.thin seven lo ne out out' dx dy (one x mx) (one y my)
  omega

end Erdos151.MarkSums
