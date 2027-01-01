import MathProofs.Erdos151.RamseyEndpointGainTwelve

/-! A triple and seven doubles. Each double outside the triple's
neighborhood sees at most two or three inside, by the common
neighbor bound. Equality at two forces a forbidden triangle. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleWalks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem seven_budget {a i m c l : ℕ}
    (small : i ≤ 1) (few : a ≤ 4) (cap : 2*m ≤ 7^2)
    (inside : 2*c ≤ (7-a)^2) (cross : l ≤ (7-a)*(2+i))
    (split : m = c + 2*l) (need : 36 + 4*i ≤ 4*a + m) :
    a = 3 ∧ i = 0 ∧ l = 8 ∧ c = 8 := by
  interval_cases a <;> interval_cases i <;> norm_num at * <;> omega

private theorem seven_doubles {D : Finset Point} {x : Point} {i : ℕ}
    (h : Thin A univ 8) (size : D.card = 7)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (deg : (neighborsIn A univ x).card ≤ 5+i)
    (small : i ≤ 1) (few : (neighborsIn A D x).card ≤ 4) :
    4*(neighborsIn A D x).card + mass A D < 36 + 4*i := by
  by_contra! need
  let B := neighborsIn A D x
  let C := D \ B
  have sub : B ⊆ D := filter_subset _ _
  have n : C.card = 7-B.card := by unfold C; rw [card_sdiff_of_subset sub,size]
  have cap := LowPairs.mass_bound h.tf D
  have inside := LowPairs.mass_bound h.tf C
  rw [size] at cap
  rw [n] at inside
  have each (z) (m : z ∈ C) : (neighborsIn A B z).card ≤ 2+i :=
    side_common h low out deg z (mem_sdiff.mp m).1
  have cross := sum_le_sum each
  rw [sum_const,smul_eq_mul,n] at cross
  change links A C B ≤ _ at cross
  have split := links_join (G := A) (show Disjoint C B from sdiff_disjoint)
  have ind : mass A B = 0 := links_independent (side_ind h.tf D x)
  rw [show C ∪ B = D from sdiff_union_of_subset sub,ind,add_zero] at split
  obtain ⟨three,rfl,full,eight⟩ := seven_budget small few cap inside cross split need
  have eq (z) (j : z ∈ C) : (neighborsIn A B z).card = 2 := by
    by_contra no
    have strict := sum_lt_sum each ⟨z,j,lt_of_le_of_ne (each z j) no⟩
    rw [sum_const,smul_eq_mul,n,three] at strict
    unfold links at full
    omega
  have free : Independent A C := by
    intro u v j k e
    have sep : Disjoint (neighborsIn A B u) (neighborsIn A B v) :=
      disjoint_left.mpr fun z a b => h.tf (mem_univ _) (mem_univ _) (mem_univ _)
        e (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
    have sub' : neighborsIn A B u ∪ neighborsIn A B v ⊆ B :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have le := card_le_card sub'
    rw [card_union_of_disjoint sep,eq u j,eq v k,three] at le
    omega
  have : mass A C = 0 := links_independent free
  omega

theorem seven_doubles_weight (h : Rows A L) (t : (blank L).card = 4)
    (p : (once L).card = 22) (s : (∑ x, (L x).card) = 39) :
    weighted A (fun x => extra (L x).card) < 36 + 4*(∑ x, extraCost A L x) := by
  let U := supportOf fun x => extra (L x).card
  have size : U.card = 8 := by unfold U; rw [LowPairs.extra_support,t,p]
  have weight : (∑ x, extra (L x).card) = 9 := by rw [extra_weight,s,t]
  have small (x) : (L x).card ≤ 3 := by have := label_limit L x; omega
  obtain ⟨T,sub,shape,count,low,deg,one,three⟩ := support_profile h small weight
  change U.card + T.card = 9 at count
  obtain ⟨x,eq⟩ := card_eq_one.mp (show T.card = 1 by omega)
  have j : x ∈ T := by rw [eq]; simp
  let D := U \ T
  have seven : D.card = 7 := by
    unfold D
    rw [card_sdiff_of_subset sub]
    omega
  have slots := triple_slots h sub shape (three x j)
  have bound := private_bound h (L x)
  rw [three x j] at bound
  have := private_split L (L x)
  have same : links A T U = (neighborsIn A D x).card := by
    have split := links_split (G := A) (U := T) (show Disjoint (U \ T) T from sdiff_disjoint)
    have zero := LowPairs.mass_bound h.thin.tf T
    rw [show T.card = 1 by omega] at zero
    rw [sdiff_union_of_subset sub,links_self,show mass A T = 0 by omega,add_zero] at split
    unfold D
    rw [split,eq,links,sum_singleton]
  have left : links A T U = (neighborsIn A U x).card := by rw [eq,links,sum_singleton]
  have limit := seven_doubles h.thin seven (fun z m => low z (mem_sdiff.mp m).1)
    (show x ∉ D from fun m => (mem_sdiff.mp m).2 j) (deg x j) (one x j) (by omega)
  have pay := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [← Heavy.restrict_total,split_weight A sub shape,same]
  change 4*(neighborsIn A D x).card + mass A D < _
  omega

end Erdos151.MarkSums
