import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Finset
namespace FranklSmallFiber
variable {V : Type*} [DecidableEq V]

theorem triples_of_five {T : Finset V} {F : Finset (Finset V)} {b : V}
    (hT : T.card = 5) (hb : b ∈ T)
    (sub : ∀ A ∈ F, A ⊆ T)
    (uc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hole : ∀ A ∈ F, A.card = 4 → b ∉ A) :
    (F.filter (fun A => A.card = 3)).card ≤ 4 := by
  classical
  let P := F.filter (fun A => A.card = 3)
  have take : ∀ A ∈ P, ∃ v ∈ T.erase b, v ∉ A := by
    intro A ha
    have ac : A.card = 3 := (mem_filter.mp ha).2
    by_contra! h
    have hc := card_le_card (show T.erase b ⊆ A from h)
    rw [card_erase_of_mem hb, hT] at hc
    omega
  let ψ : Finset V → V := fun A => if h : A ∈ P then (take A h).choose else b
  have prop : ∀ A ∈ P, ψ A ∈ T.erase b ∧ ψ A ∉ A := by
    intro A h
    simpa [ψ,h] using (take A h).choose_spec
  have inj : (P : Set (Finset V)).InjOn ψ := by
    intro A ah B bh same
    have ah' : A ∈ P := ah
    have bh' : B ∈ P := bh
    by_contra diff
    have ac : A.card = 3 := (mem_filter.mp ah').2
    have bc : B.card = 3 := (mem_filter.mp bh').2
    have aF : A ∈ F := (mem_filter.mp ah').1
    have bF : B ∈ F := (mem_filter.mp bh').1
    let v := ψ A
    have vv : v ∈ T := mem_of_mem_erase (prop A ah').1
    have vb : v ≠ b := ne_of_mem_erase (prop A ah').1
    have va : v ∉ A := (prop A ah').2
    have vB : v ∉ B := by simpa [v,same] using (prop B bh').2
    have uT : A ∪ B ⊆ T.erase v := by
      intro x hx
      exact mem_erase.mpr ⟨by
        intro he
        subst x
        rcases mem_union.mp hx with hh | hh
        · exact va hh
        · exact vB hh, union_subset (sub A aF) (sub B bF) hx⟩
    have up := card_le_card uT
    rw [card_erase_of_mem vv, hT] at up
    have strict : A ⊂ A ∪ B := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨subset_union_left, ?_⟩
      intro eq
      have le : B ⊆ A := by simpa [← eq] using (subset_union_right : B ⊆ A ∪ B)
      have he : B = A := eq_of_subset_of_card_le le (by omega)
      exact diff he.symm
    have lo := card_lt_card strict
    have c4 : (A ∪ B).card = 4 := by omega
    have ueq : A ∪ B = T.erase v := eq_of_subset_of_card_le uT (by
      rw [card_erase_of_mem vv,c4,hT])
    apply hole (A ∪ B) (uc A aF B bF) c4
    rw [ueq]
    exact mem_erase.mpr ⟨Ne.symm vb,hb⟩
  have cnt : P.card ≤ (T.erase b).card :=
    card_le_card_of_injOn ψ (fun A h => (prop A h).1) inj
  rw [card_erase_of_mem hb,hT] at cnt
  exact cnt

/-- A nonempty union-closed fiber of sets of size at least three and
total excess at most three has at most six distinct members. -/
theorem low_excess_fiber {T : Finset V} {F : Finset (Finset V)}
    (hT : T ∈ F)
    (sub : ∀ A ∈ F, A ⊆ T)
    (uc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (min3 : ∀ A ∈ F, 3 ≤ A.card)
    (budget : (∑ A ∈ F, (A.card-3)) ≤ 3) : F.card ≤ 6 := by
  classical
  let E := F.erase T
  let Q := E.filter (fun A => A.card = 4)
  have htlo := min3 T hT
  have sumT : (∑ A ∈ E, (A.card-3)) + (T.card-3) =
      ∑ A ∈ F, (A.card-3) := sum_erase_add F (fun A => A.card-3) hT
  have hthi : T.card ≤ 6 := by omega
  have ecard : E.card + 1 = F.card := by
    have hf := card_pos.mpr ⟨T,hT⟩
    change (F.erase T).card + 1 = F.card
    rw [card_erase_of_mem hT]
    omega
  have subF : E ⊆ F := erase_subset _ _
  have ltTop : ∀ A ∈ E, A.card < T.card := by
    intro A hA
    have ne : A ≠ T := ne_of_mem_erase hA
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub A (subF hA),ne⟩)
  by_cases hsmall : T.card ≤ 4
  · have ss : E ⊆ T.powersetCard 3 := by
      intro A hA
      exact mem_powersetCard.mpr ⟨sub A (subF hA), by
        have l := ltTop A hA
        have r := min3 A (subF hA)
        omega⟩
    have hc := card_le_card ss
    rw [card_powersetCard] at hc
    have hd : T.card.choose 3 ≤ 4 := by
      have := Nat.choose_le_choose 3 hsmall
      exact Nat.le_trans this (by decide)
    omega
  · by_cases h5 : T.card = 5
    · have hsat : (∑ A ∈ E, (A.card-3)) ≤ 1 := by omega
      have q1 : Q.card ≤ 1 := by
        have hsum : (∑ A ∈ Q, (A.card-3)) = Q.card := by
          have h : ∀ A ∈ Q, A.card-3 = 1 := by
            intro A hA
            have hA' : A ∈ E.filter (fun A => A.card = 4) := hA
            rw [(mem_filter.mp hA').2]
          rw [sum_congr rfl h]
          simp
        rw [← hsum]
        exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)) hsat
      have hole : ∃ b ∈ T, ∀ A ∈ F, A.card = 4 → b ∉ A := by
        by_cases hq : Q.Nonempty
        · obtain ⟨A,hA⟩ := hq
          have hA' : A ∈ E.filter (fun A => A.card = 4) := hA
          have ac := (mem_filter.mp hA').2
          have ss : (T \ A).Nonempty := by
            apply sdiff_nonempty.mpr
            intro sa
            have h := card_le_card sa
            omega
          obtain ⟨b,hb⟩ := ss
          refine ⟨b,(mem_sdiff.mp hb).1,fun B hB bc => ?_⟩
          have bq : B ∈ Q := mem_filter.mpr ⟨mem_erase.mpr ⟨by
            intro eq
            rw [eq,h5] at bc
            omega, hB⟩,bc⟩
          rw [card_le_one.mp q1 B bq A hA]
          exact (mem_sdiff.mp hb).2
        · obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < T.card)
          refine ⟨b,hb,fun A hA ac => ?_⟩
          exact False.elim (hq ⟨A,mem_filter.mpr ⟨mem_erase.mpr ⟨by
            intro eq
            rw [eq,h5] at ac
            omega,hA⟩,ac⟩⟩)
      obtain ⟨b,hb,hs⟩ := hole
      have tri := triples_of_five h5 hb sub uc hs
      have cover : E ⊆ F.filter (fun A => A.card = 3) ∪ Q := by
        intro A hA
        have l := ltTop A hA
        have m := min3 A (subF hA)
        by_cases h : A.card = 3
        · exact mem_union_left _ (mem_filter.mpr ⟨subF hA,h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hA,by omega⟩)
      have cnt := card_le_card cover
      have bs := card_union_le (F.filter (fun A => A.card = 3)) Q
      omega
    · have h6 : T.card = 6 := by omega
      have h0 : (∑ A ∈ E, (A.card-3)) ≤ 0 := by omega
      have e3 : ∀ A ∈ E, A.card = 3 := by
        intro A hA
        have s : A.card - 3 ≤ ∑ B ∈ E, (B.card-3) :=
          single_le_sum (f := fun A : Finset V => A.card-3) (fun _ _ => Nat.zero_le _) hA
        have m := min3 A (subF hA)
        omega
      have paired : (E : Set (Finset V)).PairwiseDisjoint id := by
        intro A ha B hb diff
        have ah : A ∈ E := ha
        have bh : B ∈ E := hb
        have A3 := e3 A ah
        have B3 := e3 B bh
        have g := uc A (subF ah) B (subF bh)
        have ut : A ∪ B = T := by
          by_contra h
          have hg : A ∪ B ∈ E := mem_erase.mpr ⟨h,g⟩
          have e := e3 (A ∪ B) hg
          have aeq := eq_of_subset_of_card_le (subset_union_left : A ⊆ A ∪ B) (by omega)
          have beq := eq_of_subset_of_card_le (subset_union_right : B ⊆ A ∪ B) (by omega)
          exact diff (aeq.trans beq.symm)
        have bcount := card_union_add_card_inter A B
        rw [ut,h6,A3,B3] at bcount
        change Disjoint A B
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
      have subU : E.biUnion id ⊆ T := by
        intro u hu
        obtain ⟨A,hA,huA⟩ := mem_biUnion.mp hu
        exact sub A (subF hA) huA
      have cnt := card_le_card subU
      rw [card_biUnion paired,h6] at cnt
      have s3 : (∑ A ∈ E, (id A).card) = 3*E.card := by
        change (∑ A ∈ E, A.card) = 3*E.card
        rw [sum_congr rfl (fun A hA => e3 A hA)]
        simp [Nat.mul_comm]
      rw [s3] at cnt
      omega

#print axioms low_excess_fiber
#print axioms triples_of_five
end FranklSmallFiber
