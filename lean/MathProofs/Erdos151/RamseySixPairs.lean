import MathProofs.Erdos151.RamseySixPairsJoined

/-! The two-triple estimate leaves less than four units above the lower bound for the ordered weight. Every blank and every private vertex has degree eight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C Z : Finset Point}
  {x y z : Point} {K : Label}

open TripleWalks

theorem no_quad (h : Rows A L) (p : (once L).card = 21)
    (weight : (∑ z, extra (L z).card) = 10)
    (need : 31 + 4*(∑ v, extraCost A L v) ≤ weighted A (fun v => extra (L v).card)) :
    ∀ z, (L z).card ≤ 3 := by
  intro z
  by_contra! big
  have four : (L z).card = 4 := by
    have := h.degree z
    have := min_five h.thin z
    omega
  have cost := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) (mem_univ z)
  rw [show extraCost A L z = 3 by simp [extraCost,surcharge,four]] at cost
  obtain ⟨c,slots,cap⟩ := quad_weight h four
  have b := private_bound h (L z)
  rw [four] at b
  rw [weight] at cap
  omega

set_option maxHeartbeats 800000 in
theorem upper (h : Rows A L) (c : CoversBlanks A L)
    (t : (blank L).card = 5) (p : (once L).card = 21)
    (size : (supportOf fun v => extra (L v).card).card = 8)
    (weight : (∑ v, extra (L v).card) = 10) :
    weighted A (fun v => extra (L v).card) < bill A L + 2 + 4*(∑ v, extraCost A L v) := by
  by_contra! excess
  let U := supportOf fun v => extra (L v).card
  have floor := basic h c t p
  have small := no_quad h p weight (by omega)
  obtain ⟨T,sub,shape,count,low,deg,_,three⟩ := support_profile h small weight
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
  have two (v) (m : v ∈ D) : (L v).card = 2 := by
    have val := shape v (mem_sdiff.mp m).1
    rw [if_neg (mem_sdiff.mp m).2] at val
    unfold extra at val
    omega
  have data : Data A L D := ⟨h,c,t,p,six,two⟩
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
    exact data.joined (three x mx) (three y my) (deg x mx) (deg y my) e (by omega)
  have empty : mass A T = 0 := by rw [pair,nonedge_mass e]
  have := six_separate h.thin six lo ne out out' (deg x mx) (deg y my)
  obtain ⟨_,even⟩ := mass_even A D
  exact apart_impossible h six two (data.distinct (by omega)) p ne
    (three x mx) (three y my) (deg x mx) (deg y my) (by omega)

def Tight (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  (∀ z, (L z).card ≤ 3) ∧ (∀ z, (L z).card ≤ 1 → (neighborsIn A univ z).card = 8) ∧
    weighted A (fun v => extra (L v).card) < bill A L + 2 + 4*(∑ v, extraCost A L v)

set_option synthInstance.maxSize 2048 in
theorem tight39 {X : Point → Finset Point} (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (t : (blank L).card = 5) (p : (once L).card = 21) (s : (∑ x, (L x).card) = 39) :
    Tight g.graph L := by
  have h := of_layer g ok
  have c := covers_blanks ok
  have weight : (∑ v, extra (L v).card) = 10 := by rw [extra_weight,s,t]
  have cap := upper h c t p (by rw [LowPairs.extra_support,t,p]) weight
  have low := gain39 long ok g s
  have price := basic h c t p
  have gain := outer_gain h
  refine ⟨no_quad h p weight ?_,?_,cap⟩
  · unfold bill at price
    omega
  intro z i
  by_contra ne
  have d := h.thin.deg (mem_univ z)
  have cost := single_le_sum
    (f := fun v => if (L v).card ≤ 1 ∧ (neighborsIn g.graph univ v).card < 8 then 3 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ z)
  rw [if_pos (And.intro i (lt_of_le_of_ne d ne))] at cost
  unfold bill at cap
  omega

end Erdos151.MarkSums.SixPairs
