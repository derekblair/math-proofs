import MathProofs.Erdos151.RamseyDistinctDoubles
import MathProofs.Erdos151.RamseyOneTripleSide
import MathProofs.Erdos151.RamseyTripleContacts

/-! Weight eleven on ten or eleven vertices. A repeated double
requires more weight than the outside count permits. Distinct
pairs fall short even at the smaller floor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {U : Finset Point} {x : Point}

theorem eleven_doubles (h : Rows A L) (size : U.card = 11)
    (two : ∀ y ∈ U, (L y).card = 2) (base : 44 ≤ mass A U)
    (cost : ∀ y ∈ U, ∀ z ∈ U, y ≠ z → L y = L z → 47 ≤ mass A U) : False := by
  have low (y) (j : y ∈ U) : (neighborsIn A univ y).card ≤ 7 := by
    have := h.degree y
    have := two y j
    omega
  have cap := h.thin.low_mass (by simp) (subset_univ U) low
  rw [size] at cap
  obtain ⟨_,even⟩ := mass_even A U
  have inj : Set.InjOn L ↑U := by
    intro y i z j same
    by_contra ne
    have := cost y i z j ne same
    omega
  have t := DoubleLabels.distinct_mass h two inj
  rw [size] at t
  omega

theorem nine_doubles (h : Rows A L) (size : U.card = 10) (m : x ∈ U)
    (three : (L x).card = 3) (two : ∀ y ∈ U \ {x}, (L y).card = 2)
    (low : ∀ y ∈ U, (neighborsIn A univ y).card ≤ 7)
    {i : ℕ} (deg : (neighborsIn A univ x).card ≤ 5+i) (lim : i ≤ 1)
    (base : 44 ≤ 4*(neighborsIn A U x).card + mass A (U \ {x}))
    (cost : ∀ y ∈ U \ {x}, ∀ z ∈ U \ {x}, y ≠ z → L y = L z →
      48 + 4*i ≤ mass A U + 2*(neighborsIn A U x).card) : False := by
  have cap := InternalReserve.one_triple h.thin size low m deg lim
  have inj : Set.InjOn L ↑(U \ {x}) := by
    intro y u z v same
    by_contra ne
    exact (not_lt_of_ge (cost y u z v ne same)) cap
  have count : (U \ {x}).card = 9 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr m),card_singleton,size]
  have bound := DoubleLabels.distinct_mass h two inj
  rw [count] at bound
  have eq : neighborsIn A (U \ {x}) x = neighborsIn A U x := by
    ext y
    simp only [mem_neighbors,mem_sdiff,mem_singleton]
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,p.2.ne.symm⟩,p.2⟩⟩
  have side := DoubleLabels.opposite_pairs h two inj x
  rw [eq,three] at side
  change (neighborsIn A U x).card ≤ 3 at side
  omega

theorem eleven_weight (h : Rows A L) (t : (blank L).card = 6) (p : (once L).card ≤ 18)
    (s : (∑ v, (L v).card) = 39)
    (base : 44 ≤ weighted A (fun v => extra (L v).card))
    (cost : ∀ y z, y ≠ z → (L y).card = 2 → L y = L z →
      30 + (once L).card + 4*(∑ v, extraCost A L v) ≤
        weighted A (fun v => extra (L v).card)) : False := by
  let w := fun v => extra (L v).card
  let S := supportOf w
  have small (v) : (L v).card ≤ 3 := by have := label_limit L v; omega
  have weight : (∑ v, extra (L v).card) = 11 := by rw [extra_weight,s,t]
  obtain ⟨T,sub,shape,count,low,deg,one,three⟩ := support_profile h small weight
  change S.card + T.card = 11 at count
  have size : S.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
  have two (v) (j : v ∈ S \ T) : (L v).card = 2 := by
    have a := shape v (mem_sdiff.mp j).1
    rw [if_neg (mem_sdiff.mp j).2] at a
    unfold extra at a
    omega
  by_cases empty : T.card = 0
  · have no := card_eq_zero.mp empty
    have unit (v) (j : v ∈ S) : w v = 1 := by
      have a := shape v j
      rw [no,if_neg (notMem_empty v)] at a
      exact a
    have eq : weighted A w = mass A S :=
      (Heavy.restrict_total A w).symm.trans (LowPairs.unit_total (A := A) (D := S) (w := w) unit)
    rw [no,sdiff_empty] at two
    refine eleven_doubles h (by omega : S.card = 11) two (by rw [← eq]; exact base) ?_
    intro y i z _ ne same
    have := cost y z ne (two y i) same
    omega
  obtain ⟨v,single⟩ := card_eq_one.mp (show T.card = 1 by omega)
  have j : v ∈ T := by rw [single]; exact mem_singleton_self _
  have onceMass : mass A T = 0 := by
    rw [single,← links_self,links_independent (ActiveCuts.one_independent A v)]
  have split := split_weight A sub shape
  have expanded := expand A sub shape
  rw [Heavy.restrict_total,single,links,sum_singleton] at split
  rw [Heavy.restrict_total,onceMass,single,links,sum_singleton] at expanded
  rw [single] at two
  refine nine_doubles h (by omega : S.card = 10) (sub j) (three v j) two low
    (deg v j) (one v j) (by omega) ?_
  intro y i z _ ne same
  have := cost y z ne (two y i) same
  have := single_le_sum (f := extraCost A L) (fun _ _ => Nat.zero_le _) (mem_univ v)
  omega

end Erdos151.MarkSums
