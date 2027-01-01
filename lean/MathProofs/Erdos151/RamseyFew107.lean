import MathProofs.Erdos151.RamseyLoss105

/-! Count losses outside three closed neighborhoods at 131 edges.
Inside edges enlarge the available set by exactly the correction needed
in the reverse count. No local enumeration or minimum degree is used. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Few107
open Parity104 Parity103 Loss105

variable {A : SimpleGraph V}

/-- Vertices outside S missing all of S. -/
def far (A : SimpleGraph V) (S : Finset V) :=
  (univ \ S).filter fun x => neighborsIn A S x = ∅

theorem room (A : SimpleGraph V) (S : Finset V) :
    34 + mass A S ≤ S.card + links A S univ + (far A S).card := by
  have line (x) (_ : x ∈ univ \ S) :
      1 ≤ (neighborsIn A S x).card + if neighborsIn A S x = ∅ then 1 else 0 := by
    split
    · omega
    next ne =>
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
      omega
  have n := sum_le_sum line
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,sum_add_distrib,← card_filter] at n
  change 34 - S.card ≤ links A (univ \ S) S + (far A S).card at n
  have cut := links_split (G := A) (U := S)
    (show Disjoint (univ \ S) S from sdiff_disjoint)
  rw [sdiff_union_of_subset (subset_univ _),links_flip A S (univ \ S),links_self] at cut
  omega

/-- The neighbors of y in the far set can be adjoined to any independent
part of S. Use the first, linear portion of the cap-eight edge bound. -/
theorem capacity (h : Thin A univ 8) (S : Finset V) (y : V) :
    2 * (neighborsIn A (far A S) y).card + 2 * S.card ≤ 16 + mass A S := by
  let N := neighborsIn A (far A S) y
  have sep : Disjoint N S := disjoint_left.mpr fun _ i =>
    (mem_sdiff.mp (mem_filter.mp (mem_neighbors.mp i).1).1).2
  have free : Independent A N :=
    (neighbors_independent h.tf (mem_univ y)).subset (filter_subset_filter _ (subset_univ _))
  have zero : links A N S = 0 := by
    apply sum_eq_zero
    intro x i
    rw [show neighborsIn A S x = ∅ from (mem_filter.mp (mem_neighbors.mp i).1).2,card_empty]
  obtain ⟨size,edges⟩ := edge_bounds 8 (by decide) (h.restrict (subset_univ (N ∪ S)))
  have line : ∀ n < 37, n ≤ 8 + edgeFloor 8 n := by decide +kernel
  have low := line (N ∪ S).card size
  rw [links_join sep,← links_self A N,links_independent free,zero] at edges
  rw [card_union_of_disjoint sep] at edges low
  change 2 * N.card + 2 * S.card ≤ _
  omega

theorem bank (h : Thin A univ 8) (m : mass A univ = 262) :
    ∑ x, loss A x = 10 := by
  have each (x) (i : x ∈ univ) : loss A x + (neighborsIn A univ x).card = 8 := by
    have := h.deg i
    unfold loss
    omega
  have t := sum_congr (s₁ := univ) rfl each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
  rw [← mass,m] at t
  omega

theorem reverse (A : SimpleGraph V) (S : Finset V) :
    (∑ x ∈ far A S, load A x) =
      ∑ y ∈ univ \ S, (neighborsIn A (far A S) y).card * loss A y := by
  have eq (x) (i : x ∈ far A S) :
      neighborsIn A univ x = neighborsIn A (univ \ S) x := by
    ext y
    rw [mem_neighbors,mem_neighbors,mem_sdiff]
    refine ⟨fun j => ⟨⟨j.1,?_⟩,j.2⟩,fun j => ⟨j.1.1,j.2⟩⟩
    intro k
    have bad : y ∈ neighborsIn A S x := mem_neighbors.mpr ⟨k,j.2⟩
    rw [(show neighborsIn A S x = ∅ from (mem_filter.mp i).2)] at bad
    exact notMem_empty _ bad
  unfold load
  rw [sum_congr rfl (fun x i => congrArg (fun U : Finset V => ∑ y ∈ U, loss A y) (eq x i))]
  simp only [neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x, A.Adj x y ↔ A.Adj y x from fun x => A.adj_comm x y]
  rw [← sum_filter,sum_const,smul_eq_mul]

/-- A bound for any chosen S. The right hand side charges only losses
outside S, even when S has internal edges. -/
theorem inequality (h : Thin A univ 8) (need : ∀ x, 2 ≤ load A x + loss A x)
    (S : Finset V) :
    let t := ∑ y ∈ univ \ S, loss A y
    4 * (far A S).card + 2 * S.card * t ≤ (18 + mass A S) * t := by
  have low := sum_le_sum (s := far A S) (fun x _ => need x)
  rw [sum_const,smul_eq_mul,sum_add_distrib,reverse] at low
  have spare := sum_le_sum_of_subset (f := fun x => loss A x)
    (show far A S ⊆ univ \ S from filter_subset _ _)
  have hi := sum_le_sum (s := univ \ S) fun y _ =>
    Nat.mul_le_mul_right (loss A y) (capacity h S y)
  simp only [Nat.add_mul,Nat.mul_assoc,sum_add_distrib,← mul_sum] at hi
  intro t
  let p := ∑ y ∈ univ \ S, (neighborsIn A (far A S) y).card * loss A y
  have lo : (far A S).card * 2 ≤ p + t := low.trans (add_le_add le_rfl spare)
  change 2 * p + 2 * (S.card * t) ≤ 16 * t + mass A S * t at hi
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem few (h : Thin A univ 8) (m : mass A univ = 262)
    (seven : ∀ x, deg A x = 7 → 1 ≤ load A x)
    (eight : ∀ x, deg A x = 8 → 2 ≤ load A x) : (sixes A).card ≤ 2 := by
  by_contra! many
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (show 3 ≤ (sixes A).card from many)
  have need (x) : 2 ≤ load A x + loss A x := by
    have top : deg A x ≤ 8 := h.deg (mem_univ x)
    have := seven x
    have := eight x
    change 2 ≤ load A x + (8 - deg A x)
    omega
  have d (x) (i : x ∈ S) : (neighborsIn A univ x).card = 6 := mem_six.mp (sub i)
  have loss2 (x) (i : x ∈ S) : loss A x = 2 := by rw [loss,d x i]
  have outside := sum_sdiff (f := loss A) (subset_univ S)
  rw [bank h m,sum_congr rfl loss2,sum_const,smul_eq_mul,size] at outside
  have rest : (∑ y ∈ univ \ S, loss A y) = 4 := by omega
  have n := room A S
  rw [links,sum_congr rfl d,sum_const,smul_eq_mul,size] at n
  have cap := inequality h need S
  dsimp only at cap
  rw [rest,size] at cap
  omega

end Erdos151.Few107
