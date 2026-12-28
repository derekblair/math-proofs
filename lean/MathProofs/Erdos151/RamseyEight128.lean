import MathProofs.Erdos151.RamseyEight128Sides
import MathProofs.Erdos151.RamseyEightDoubleBudget

/-! At 128 edges five blanks, twenty private vertices and 39 marks
would force one triple and eight doubles. The actual degree costs
on the two parts of the doubles exclude that configuration. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Eight128
open Frozen TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

set_option synthInstance.maxSize 2048 in
theorem contact_cost (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 256) (t : (blank L).card = 5) (p : (once L).card = 20)
    (s : (∑ x, (L x).card) = 39) :
    3*links g.graph (supportOf fun v => extra (L v).card) univ + 2*(∑ v, extraCost g.graph L v) ≤
      weighted g.graph (fun v => extra (L v).card) + 133 := by
  have h := of_layer g ok
  have hit := blank_deficit h (by omega)
  have total := gain39 long ok g s
  rw [row_contacts] at total
  have full := full_group_contacts h (covers_blanks ok) (by omega)
  rw [t,p] at full
  have out (y) (j : y ∉ supportOf fun v => extra (L v).card) : (L y).card ≤ 1 := by
    by_contra! big
    exact j (mem_filter.mpr ⟨mem_univ _,show 0 < (L y).card - 1 by omega⟩)
  have outside := outside_gain h out
  rw [LowPairs.extra_support,t,p] at outside
  omega

set_option maxHeartbeats 800000 in
theorem impossible (h : Rows A L) (m : mass A univ = 256) (t : (blank L).card = 5)
    (p : (once L).card = 20) (s : (∑ v, (L v).card) = 39)
    (exactCost : 38 + 2*(blankLoad A L + gains A L) ≤
      weighted A (fun v => extra (L v).card) + mass A (blank L))
    (budget : 3*links A (supportOf fun v => extra (L v).card) univ + 2*(∑ v, extraCost A L v) ≤
      weighted A (fun v => extra (L v).card) + 133) : False := by
  let U := supportOf fun v => extra (L v).card
  have size : U.card = 9 := by unfold U; rw [LowPairs.extra_support,t,p]
  have small (v) : (L v).card ≤ 3 := by have := label_limit L v; omega
  have weight : (∑ v, extra (L v).card) = 10 := by rw [extra_weight,s,t]
  obtain ⟨T,sub,shape,count,low,deg,one,three⟩ := support_profile h small weight
  change U.card + T.card = 10 at count
  obtain ⟨x,single⟩ := card_eq_one.mp (show T.card = 1 by omega)
  have mx : x ∈ T := by rw [single]; exact mem_singleton_self _
  let D := U \ T
  have eight : D.card = 8 := by
    change (U \ T).card = 8
    rw [card_sdiff_of_subset sub,size,single,card_singleton]
  have out : x ∉ D := fun j => (mem_sdiff.mp j).2 mx
  have lo (v) (j : v ∈ D) := low v (mem_sdiff.mp j).1
  have zero : mass A T = 0 := by
    rw [single,← links_self,links_independent (ActiveCuts.one_independent A x)]
  have split := links_split (G := A) (U := T) (show Disjoint (U \ T) T from sdiff_disjoint)
  have side : links A T (U \ T) = (neighborsIn A D x).card := by
    change links A T D = _
    rw [single,links,sum_singleton]
  rw [sdiff_union_of_subset sub,links_self,zero,side,add_zero] at split
  have eq : weighted A (fun v => extra (L v).card) = 4*(neighborsIn A D x).card + mass A D := by
    rw [← Heavy.restrict_total,split_weight A sub shape,split]
  have cost := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have support := EightDoubles.degrees h sub size (three x mx) single
  have hit := blank_deficit h (by omega)
  have cap := five_blank_edges h t (by omega)
  refine sides h.thin eight lo out (deg x mx) (one x mx) (by omega) ?_
  unfold SixJoined.charge
  omega

set_option synthInstance.maxSize 2048 in
theorem exclude39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 256) (t : (blank L).card = 5) (p : (once L).card = 20)
    (s : (∑ x, (L x).card) = 39) : False :=
  impossible (of_layer g ok) m t p s (five_exact39 long ok g s t) (contact_cost long ok g m t p s)

end Erdos151.MarkSums.Eight128
