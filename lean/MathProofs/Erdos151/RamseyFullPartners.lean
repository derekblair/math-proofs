import MathProofs.Erdos151.RamseyTwinRows

/-! Charge each double through a specified mark to the full
private group at its other end. Every blank removed by that
double saves at least one contact to the full group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

theorem Frozen.Rows.full_price (h : Rows A L) (ne : w ≠ a) (lab : L z = {w,a})
    (full : (group L a).card = 4) :
    2 * ((blank L).card + (group L w).card) ≤ links A (blank L) (group L a) +
      links A (group L w) (group L a) + (neighborsIn A (blank L) z).card + 4 := by
  let H := neighborsIn A (blank L) z
  let D := blank L \ H
  have sub : H ⊆ blank L := filter_subset _ _
  have s : D ⊆ blank L := sdiff_subset
  have eq : D ∪ H = blank L := sdiff_union_of_subset sub
  have dis : Disjoint D H := sdiff_disjoint
  have sum := sum_le_sum (s := H) fun _ t => h.contact (sub t) full
  rw [sum_const,smul_eq_mul,mul_one] at sum
  have saved : H.card ≤ links A H (group L a) := sum
  have cost := links_add (G := A) (U := group L a) dis
  have n := card_union_of_disjoint dis
  rw [eq] at cost n
  have cap := h.lower ne lab s (fun x u e => (mem_sdiff.mp u).2 (mem_neighbors.mpr ⟨s u,e⟩))
  rw [← union_assoc] at cap
  have d := (blank_disjoint L w).mono_left s
  have r := cap.into_maximum full (h.private_part a).2
    (disjoint_union_left.mpr ⟨(blank_disjoint L a).mono_left s,groups_disjoint ne⟩)
  change 2 * (D ∪ group L w).card ≤ links A (D ∪ group L w) (group L a) + 4 at r
  rw [card_union_of_disjoint d,links_add d] at r
  change _ ≤ _ + H.card + 4
  omega

def Frozen.through (L : Fin 34 → Finset (Fin 6)) (w : Fin 6) :=
  (twice L).filter fun z => w ∈ L z

theorem Frozen.split_twice (L : Fin 34 → Finset (Fin 6)) (w : Fin 6) :
    through L w ∪ offRow L w = twice L ∧ Disjoint (through L w) (offRow L w) := by
  constructor
  · ext x
    simp only [through,offRow,mem_filter,mem_union]
    tauto
  exact disjoint_left.mpr fun _ p q => (mem_filter.mp q).2 (mem_filter.mp p).2

theorem Frozen.Rows.full_partners (h : Rows A L) (full : ∀ i, i ≠ w → (group L i).card = 4) :
    ∃ f : Fin 34 → Fin 6, Set.InjOn f ↑(through L w) ∧
      ∀ x ∈ through L w, f x ∈ univ.erase w ∧ L x = {w,f x} := by
  have witness (x) (m : x ∈ through L w) : ∃ a ∈ univ.erase w, L x = {w,a} := by
    obtain ⟨u,v⟩ := mem_filter.mp m
    obtain ⟨a,e⟩ := card_eq_one.mp (show ((L x).erase w).card = 1 by
      rw [card_erase_of_mem v,(mem_filter.mp u).2])
    have t : a ∈ (L x).erase w := by rw [e]; simp
    exact ⟨a,mem_erase.mpr ⟨(mem_erase.mp t).1,mem_univ _⟩,by rw [← e,insert_erase v]⟩
  choose! f mem eq using witness
  refine ⟨f,?_,fun x u => ⟨mem x u,eq x u⟩⟩
  intro x p y q same
  by_contra ne
  have t := h.duplicate ne (show L x = L y by rw [eq x p,eq y q,same])
    (mem_filter.mp (mem_filter.mp p).1).2 (show f x ∈ L x by rw [eq x p]; simp)
  rw [full _ (mem_erase.mp (mem x p)).1] at t
  omega

theorem Frozen.Rows.full_star (h : Rows A L) (full : ∀ i, i ≠ w → (group L i).card = 4) :
    (through L w).card ≤ 5 ∧
      (through L w).card * (2 * ((blank L).card + (group L w).card)) ≤
        (∑ i ∈ univ.erase w, links A (blank L) (group L i)) +
        (∑ i ∈ univ.erase w, links A (group L w) (group L i)) +
        links A (through L w) (blank L) + (through L w).card * 4 := by
  obtain ⟨f,inj,data⟩ := h.full_partners full
  have sub : (through L w).image f ⊆ univ.erase w :=
    image_subset_iff.mpr fun _ u => (data _ u).1
  have count := card_le_card sub
  rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at count
  have per (x) (u : x ∈ through L w) :=
    h.full_price (mem_erase.mp (data x u).1).1.symm (data x u).2
      (full _ (mem_erase.mp (data x u).1).1)
  have t := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul] at t
  have bound (D : Finset (Fin 34)) :
      (∑ x ∈ through L w, links A D (group L (f x))) ≤
        ∑ i ∈ univ.erase w, links A D (group L i) := by
    have y := sum_le_sum_of_subset (f := fun i => links A D (group L i)) sub
    rwa [sum_image inj] at y
  exact ⟨count,t.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (bound _) (bound _)) _) _)⟩

end Erdos151
