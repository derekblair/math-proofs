import MathProofs.Erdos151.RamseySixDoubleBudget
import MathProofs.Erdos151.RamseySixSeparate
import MathProofs.Erdos151.RamseySixJoined

/-! The remaining two triples cannot be placed on the six doubles.
At most twenty private vertices will be possible at five blanks
and 39 incidences up to 128 edges, using the earlier exclusions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixDoubles
open Frozen TripleBlocks TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

set_option maxHeartbeats 800000 in
theorem impossible (h : Rows A L) (p : (once L).card = 21)
    (size : (supportOf fun v => extra (L v).card).card = 8)
    (weight : (∑ v, extra (L v).card) = 10)
    (base : 38 + 4*(∑ v, extraCost A L v) ≤ weighted A (fun v => extra (L v).card))
    (budget : 3*links A (supportOf fun v => extra (L v).card) univ + 2*(∑ v, extraCost A L v) ≤
      weighted A (fun v => extra (L v).card) + 108) : False := by
  let U := supportOf fun v => extra (L v).card
  have small := small_labels h p weight (by omega)
  obtain ⟨T,sub,shape,count,low,deg,one,three⟩ := support_profile h small weight
  obtain ⟨x,y,ne,pair⟩ := card_eq_two.mp (show T.card = 2 by omega)
  have mx : x ∈ T := by rw [pair]; simp
  have my : y ∈ T := by rw [pair]; simp
  let D := U \ T
  have six : D.card = 6 := by
    change (U \ T).card = 6
    have := card_sdiff_add_card_eq_card sub
    omega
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
    have := support_degrees h sub size (three x mx) (three y my) ne pair
    exact SixJoined.joined h.thin six lo out out' (deg x mx) (deg y my) (one x mx) (one y my)
      e (by omega) (by omega) (by omega)
  have empty : mass A T = 0 := by rw [pair,DoubleSides.nonedge_mass e]
  have := DoubleSides.six_separate h.thin six lo ne out out' (deg x mx) (deg y my)
  omega

set_option synthInstance.maxSize 2048 in
theorem exclude39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (upper : mass g.graph univ ≤ 256) (t : (blank L).card = 5) (p : (once L).card = 21)
    (s : (∑ x, (L x).card) = 39) : False := by
  obtain ⟨base,budget⟩ := budgets long ok g upper t p s
  exact impossible (of_layer g ok) p (by rw [LowPairs.extra_support,t,p])
    (by rw [extra_weight,s,t]) base budget

end Erdos151.MarkSums.SixDoubles
