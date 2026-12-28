import MathProofs.Erdos151.RamseySixReachSplit
import MathProofs.Erdos151.RamseySharedCut

/-! The actual weight budget now excludes the entire two-triple
case, including the endpoint with no spare degree. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label}

set_option maxHeartbeats 800000 in
theorem impossible (h : Rows A L) (c : CoversBlanks A L)
    (t : (blank L).card = 5) (p : (once L).card = 21)
    (tight : Tight A L)
    (weight : (∑ v, extra (L v).card) = 10)
    (need : bill A L + 4*(∑ v, extraCost A L v) ≤
      weighted A (fun v => extra (L v).card) + 2) : False := by
  have hi (z) (three : (L z).card = 3) (five : (neighborsIn A univ z).card = 5) :
      mass A univ ≤ 260 := by
    obtain ⟨_,even⟩ := mass_even A univ
    have sum := extra_weight L
    by_contra! big
    have full := tight_entry h (by omega) (x := z) (by omega)
    omega
  let U := supportOf fun v => extra (L v).card
  have size : U.card = 8 := by unfold U; rw [LowPairs.extra_support,t,p]
  obtain ⟨T,sub,shape,count,_,_,_,three⟩ := support_profile h tight.1 weight
  change U.card + T.card = 10 at count
  obtain ⟨x,y,ne,pair⟩ := card_eq_two.mp (show T.card = 2 by omega)
  have mx : x ∈ T := by rw [pair]; simp
  have my : y ∈ T := by rw [pair]; simp
  let D := U \ T
  have six : D.card = 6 := by
    have eq : D.card + T.card = U.card := card_sdiff_add_card_eq_card sub
    omega
  have two (v) (m : v ∈ D) : (L v).card = 2 := by
    have val := shape v (mem_sdiff.mp m).1
    rw [if_neg (mem_sdiff.mp m).2] at val
    unfold extra at val
    omega
  have data : Data A L D := ⟨h,c,t,p,six,two⟩
  have out : Outside A D x y := by
    intro v i l r
    apply tight.2.1
    by_contra! big
    have onU : v ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < (L v).card - 1 by omega⟩
    exact i (mem_sdiff.mpr ⟨onU,by rw [pair,mem_insert,mem_singleton]; exact not_or.mpr ⟨l,r⟩⟩)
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
  · have edge := (SixDoubles.joined_slots h sub shape p (three x mx) (three y my) e pair).1
    exact data.adjacent_impossible (three x mx) (three y my) hi out e (by omega)
  have empty : mass A T = 0 := by rw [pair,DoubleSides.nonedge_mass e]
  exact data.separate_impossible (three x mx) (three y my) hi out ne e (by omega)

set_option synthInstance.maxSize 2048 in
theorem exclude39 {X : Point → Finset Point} (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (t : (blank L).card = 5) (p : (once L).card = 21) (s : (∑ x, (L x).card) = 39) :
    False := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have tight := tight39 long ok g t p s
  have low := gain39 long ok g s
  have gain := outer_gain h
  apply impossible h (covers_blanks ok) t p tight
  · rw [extra_weight,s,t]
  unfold bill
  omega

end Erdos151.MarkSums.SixPairs
