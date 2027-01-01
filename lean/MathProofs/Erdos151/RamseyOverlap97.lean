import MathProofs.Erdos151.RamseyParity97
import MathProofs.Erdos151.RamseyLinks

/-! Pruning partially restored rows in the 19/40 case. Pay the internal
degrees of a row and one unit per shared entry with every other row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96
open Window94
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {v w : V}

/-- A tie at a degree different from five goes to another branch. -/
theorem Priority.limit40 (p : Priority G S 5 40) (h : Thin G S 7)
    (m : mass G S = 136) (j : w ∈ S) :
    let d := (neighborsIn G S w).card
    rowsum G S w + 5*d ≤ 27 + d*d + (if d = 5 then 1 else 0) := by
  have lo := p.floor40 j
  have tie := p.five40 j
  have := h.mass_split j
  unfold atScore score at tie
  unfold score at lo
  dsimp only
  split <;> omega

theorem Priority.row40 (p : Priority G S 5 40) (h : Thin G S 7)
    (m : mass G S = 136) (i : v ∈ S) (five : (neighborsIn G S v).card = 5)
    (j : w ∈ neighborsIn G S v) {T : Finset V} (sub : T ⊆ (neighborsIn G S v).erase w) :
    let Q := dual G S v
    let R := neighborsIn G Q w
    let d := R.card + 1
    links G R Q + R.card + links G T R + 5 + 5*d ≤
      27 + d*d + (if d = 5 then 1 else 0) := by
  let Q := dual G S v
  let R := neighborsIn G Q w
  let N := neighborsIn G S v
  have apart : Disjoint Q N := disjoint_left.mpr fun _ a b =>
    (mem_dual.mp a).2.2 (mem_neighbors.mp b).2
  have inside : Q ∪ N ⊆ S := union_subset sdiff_subset (filter_subset _ _)
  have bound : links G R (Q ∪ N) ≤ links G R S :=
    sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ inside)
  rw [links_split apart,links_flip G R N] at bound
  have same : neighborsIn G R w = R := by
    ext x
    simp only [R,mem_neighbors]
    tauto
  have cost : R.card + links G (N.erase w) R = links G N R := by
    unfold links
    rw [← add_sum_erase N _ j,same]
  have le : links G T R ≤ links G (N.erase w) R :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have eq : rowsum G S w = 5 + links G R S := by
    have vw : v ∈ neighborsIn G S w := mem_neighbors.mpr ⟨i,(mem_neighbors.mp j).2.symm⟩
    unfold rowsum links R Q
    rw [← add_sum_erase _ _ vw,h.row i j,five]
  have quota := p.limit40 h m (mem_neighbors.mp j).1
  have size : R.card + 1 = (neighborsIn G S w).card := h.row_size i j
  dsimp only at quota ⊢
  rw [← size] at quota
  change links G R Q + R.card + links G T R + 5 + 5*(R.card+1) ≤
      27 + (R.card+1)*(R.card+1) + (if R.card+1 = 5 then 1 else 0)
  omega

end Erdos151.Window96
