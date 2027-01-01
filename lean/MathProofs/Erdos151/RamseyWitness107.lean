import MathProofs.Erdos151.RamseyLoss105
import MathProofs.Erdos151.RamseyRegular119

/-! For a fixed six, count all low targets needing witnesses outside
the low vertices. Each such target costs at least one unit above two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Witness107
open Parity104 Parity103 Loss105

variable {A : SimpleGraph V} {x : V} {D : Finset V}

theorem payment (six : deg A x = 6) (low : D ⊆ (below A).erase x)
    (y : V) (hit : A.Adj x y) : 2 + (neighborsIn A D y).card ≤ load A y := by
  have present : x ∈ neighborsIn A univ y := mem_neighbors.mpr ⟨mem_univ _,hit.symm⟩
  have sub : neighborsIn A D y ⊆ (neighborsIn A univ y).erase x := by
    intro z i
    obtain ⟨j,e⟩ := mem_neighbors.mp i
    exact mem_erase.mpr ⟨(mem_erase.mp (low j)).1,mem_neighbors.mpr ⟨mem_univ _,e⟩⟩
  have one (z) (i : z ∈ neighborsIn A D y) : 1 ≤ loss A z := by
    have := mem_below.mp (mem_erase.mp (low (mem_neighbors.mp i).1)).2
    change 1 ≤ 8 - deg A z
    omega
  have t := (sum_le_sum one).trans (sum_le_sum_of_subset (f := loss A) sub)
  rw [sum_const,smul_eq_mul,mul_one] at t
  have eq := add_sum_erase (neighborsIn A univ y) (loss A) present
  have two : loss A x = 2 := by change 8 - deg A x = 2; omega
  unfold load
  omega

theorem targets (six : deg A x = 6) (low : D ⊆ (below A).erase x)
    (H : Finset V) (two : ∀ y ∈ H, 2 ≤ load A y)
    (witness : ∀ z ∈ D, ∃ y ∈ H, A.Adj x y ∧ A.Adj z y) :
    2 * H.card + D.card ≤ ∑ y ∈ H, load A y := by
  have seen (z) (i : z ∈ D) : 1 ≤ (neighborsIn A (neighborsIn A H x) z).card := by
    obtain ⟨y,j,a,b⟩ := witness z i
    exact card_pos.mpr ⟨y,mem_neighbors.mpr ⟨mem_neighbors.mpr ⟨j,a⟩,b⟩⟩
  have n := sum_le_sum seen
  rw [sum_const,smul_eq_mul,mul_one] at n
  change D.card ≤ links A D (neighborsIn A H x) at n
  rw [links_flip,links] at n
  have line (y) (i : y ∈ H) :
      2 + (if A.Adj x y then (neighborsIn A D y).card else 0) ≤ load A y := by
    split
    next e => exact payment six low y e
    next => exact two y i
  have s := sum_le_sum line
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter] at s
  change H.card * 2 + (∑ y ∈ neighborsIn A H x, (neighborsIn A D y).card) ≤ _ at s
  omega

/- The frozen test still requires a common neighbor for disjoint
nonedges. Here D can be any subset of the unresolved targets. -/
set_option synthInstance.maxSize 2048 in
theorem layer {X : V → Finset V} {L : V → Hot104.Label} (r : ResidualGraph 131 131 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (two : ∀ y, deg r.graph y = 8 → 2 ≤ load r.graph y)
    (six : deg r.graph x = 6) (low : D ⊆ (below r.graph).erase x)
    (miss : ∀ z ∈ D, z ∉ X x ∧ Disjoint (L x) (L z) ∧
      ∀ y ∈ below r.graph, y ∈ X x → y ∉ X z) :
    let H := univ \ below r.graph
    2 * H.card + D.card ≤ ∑ y ∈ H, load r.graph y := by
  unfold layerTest at ok
  rw [decide_eq_true_eq] at ok
  apply targets six low
  · intro y i
    have := mt mem_below.mpr (mem_sdiff.mp i).2
    have top : deg r.graph y ≤ 8 := r.thin34.deg (mem_univ y)
    exact two y (by omega)
  intro z i
  obtain ⟨off,dis,absent⟩ := miss z i
  have ne := (mem_erase.mp (low i)).1.symm
  have both := (ok.2.2.1 x z ne off).resolve_right (not_not.mpr dis)
  obtain ⟨y,a,b⟩ := not_disjoint_iff.mp both
  exact ⟨y,mem_sdiff.mpr ⟨mem_univ _,fun j => absent y j a b⟩,a,b⟩

end Erdos151.Witness107
