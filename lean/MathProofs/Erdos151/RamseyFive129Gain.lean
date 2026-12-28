import MathProofs.Erdos151.RamseyFive129Pair
import MathProofs.Erdos151.RamseyFive127Gain

/-! Charge all missing degrees outside the five triples except
those at the unique double. A second count uses the number of
vertices of degree below eight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen Low127 TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {d : Point}

private theorem prices : ∀ i ≤ 3, ∀ k ≤ 8, 5 ≤ k → k+i ≤ 9 →
    let b := if i = 3 ∧ k = 5 then 1 else 0
    let t := if i = 3 then 1 else 0
    24 ≤ gain i k + 3*k + 4*t + 5*b + 3*(if i = 2 then 8-k else 0) ∧
    3*(if k < 8 then 1 else 0) ≤ gain i k + 2*b + t + 3*(if i = 2 then 1 else 0) :=
  by decide +kernel

theorem bills (h : Rows A L) (m : mass A univ = 258) (size : (triples L).card = 5)
    (small : ∀ z, (L z).card ≤ 3) (one : twice L = {d}) :
    22 ≤ gains A L + 5*(fives A L).card + 3*debt A d ∧
    3*(low A).card ≤ gains A L + 2*(fives A L).card + 8 := by
  have each (z) (i : z ∈ univ) := prices _ (small z) _
    (h.thin.deg i) (min_five h.thin z) (h.degree z)
  have a := sum_le_sum fun z i => (each z i).1
  have b := sum_le_sum fun z i => (each z i).2
  have eq : (univ.filter fun z => (L z).card = 3 ∧ (neighborsIn A univ z).card = 5) =
      fives A L := by
    ext z
    simp only [fives,mem_filter,mem_univ,true_and,mem_triple]
  change (univ.filter fun z => (L z).card = 2) = {d} at one
  change (univ.filter fun z => (L z).card = 3).card = 5 at size
  simp only [sum_add_distrib,← mul_sum,← card_filter,← sum_filter,eq,one,size,
    sum_singleton,card_singleton,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at a b
  unfold mass at m
  unfold gains debt low
  omega

theorem close_double (h : Rows A L) (m : mass A univ = 258)
    (size : (triples L).card = 5) (small : ∀ z, (L z).card ≤ 3) (one : twice L = {d})
    (deg : ∀ z ∈ triples L, (neighborsIn A (triples L) z).card ≤ 1)
    (cheap : gains A L ≤ 12) :
    11 ≤ gains A L ∧ (neighborsIn A (triples L) d).card ≤ 2 := by
  obtain ⟨first,last⟩ := bills h m size small one
  have few := one_five h m size deg
  have two : (L d).card = 2 := (mem_filter.mp (one.symm.subset (mem_singleton_self d))).2
  have lower := min_five h.thin d
  unfold debt at first
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (fives A L).card by omega)
  obtain ⟨tx,dx⟩ := mem_filter.mp i
  have ne : d ≠ x := by
    intro eq
    rw [eq,mem_triple.mp tx] at two
    omega
  have edge : A.Adj x d := by
    by_contra no
    let N := neighborsIn A univ x
    have out : x ∉ N := fun a => (mem_neighbors.mp a).2.ne rfl
    have other : d ∉ insert x N := fun a => no (mem_neighbors.mp ((mem_insert.mp a).resolve_left ne)).2
    have bound := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert d (insert x N)))
    have val : spare A L x = 1 := by simp [spare,tx,dx]
    have pay : spare A L d = 8 - (neighborsIn A univ d).card := by simp [spare,mem_triple,two]
    rw [sum_insert other,sum_insert out,val,pay] at bound
    have need : 2 ≤ ∑ z ∈ N, spare A L z := spare_need h m dx (deg x tx)
    have := spare_total h
    omega
  have count := apart_count h.thin m dx edge
  have sub : triples L ⊆ low A := by
    intro z j
    have := mem_triple.mp j
    have := h.degree z
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have le : (neighborsIn A (triples L) d).card ≤ (side A d).card :=
    card_le_card (filter_subset_filter _ sub)
  refine ⟨?_,by omega⟩
  by_contra! lowGain
  have dd : (neighborsIn A univ d).card = 5 := by omega
  have := (requirements h.thin m dd).1
  omega

end Erdos151.MarkSums.Five129
