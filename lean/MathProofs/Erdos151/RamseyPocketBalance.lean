import MathProofs.Erdos151.RamseyPocketPairs

/-! The two opposite cuts have the same graph on the 29 outsiders.
Count its edges once from each end. Only fifteen vertices remain
after setting aside the two independent sevens. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A Y : SimpleGraph (Fin 34)} {B V : Finset (Fin 34)} {z y : Fin 34}

/-- The two cases needed from a degree-seven deletion. At eighty edges
the six pair vertices belong to an independent seven of outsiders. -/
def SmallPocketCut (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) : Prop :=
  mass A (dual A univ z) ≤ 158 ∨
    (mass A (dual A univ z) = 160 ∧ ∃ I ⊆ dual A univ z \ B.erase z,
      Independent A I ∧ I.card = 7 ∧ pairVertices A B z ⊆ I)

/-- The bijection on pairs charges at most six extra contacts.
Equality places every pair vertex in the given seven. -/
theorem PairShape.seven_links (p : PairShape A B z)
    (inc : V ⊆ dual A univ z \ B.erase z) (size : V.card = 7) :
    links A V B ≤ 13 ∧ (links A V B = 13 → pairVertices A B z ⊆ V) := by
  have each (x) (i : x ∈ V) :
      (neighborsIn A B x).card = 1 + (if x ∈ pairVertices A B z then 1 else 0) := by
    split
    next j => exact p.two x j
    next j =>
      have one : (neighborsIn A B x).card = 1 :=
        Classical.byContradiction fun ne => j (mem_filter.mpr ⟨inc i,ne⟩)
      exact one
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,size,← card_filter,
    filter_mem_eq_inter] at total
  change links A V B = 7 + (V ∩ pairVertices A B z).card at total
  have sub : V ∩ pairVertices A B z ⊆ pairVertices A B z := inter_subset_right
  have upper := (card_le_card sub).trans p.count.le
  refine ⟨by omega,fun eq => ?_⟩
  have full := eq_of_subset_of_card_le sub (by rw [p.count]; omega)
  exact full.symm.subset.trans inter_subset_left

theorem PairShape.small_of_cost (p : PairShape A B z)
    (inc : V ⊆ dual A univ z \ B.erase z) (free : Independent A V) (size : V.card = 7)
    (cost : mass A (dual A univ z) ≤ 147 + links A V B) : SmallPocketCut A B z := by
  obtain ⟨bound,all⟩ := p.seven_links inc size
  obtain ⟨_,even⟩ := mass_even A (dual A univ z)
  by_cases low : mass A (dual A univ z) ≤ 158
  · exact .inl low
  exact .inr ⟨by omega,V,inc,free,size,all (by omega)⟩

theorem PairShape.outside (p : PairShape A B z) : neighborsIn A univ z ⊆ univ \ B :=
  fun _ i => mem_sdiff.mpr ⟨mem_univ _,fun j => p.ind p.root j (mem_neighbors.mp i).2⟩

private theorem across_cut (p : PairShape A B z) (out : V ⊆ univ \ B)
    (dis : Disjoint (neighborsIn A univ z) V) : V ⊆ dual A univ z \ B.erase z := by
  intro x i
  have no := (mem_sdiff.mp (out i)).2
  exact mem_sdiff.mpr ⟨mem_dual.mpr ⟨mem_univ _,fun e => no (e.symm ▸ p.root),
    fun e => disjoint_left.mp dis (mem_neighbors.mpr ⟨mem_univ _,e⟩) i⟩,
    fun j => no (mem_erase.mp j).2⟩

/-- Expand the mass of one deletion using a partition of the outsiders
into the deleted neighbors, the opposite seven, and the remaining D. -/
private theorem cut_account (p : PairShape A B z) {D : Finset (Fin 34)}
    (part : D ∪ (neighborsIn A univ z ∪ V) = univ \ B)
    (sep : Disjoint D (neighborsIn A univ z ∪ V))
    (dis : Disjoint (neighborsIn A univ z) V) :
    mass A (dual A univ z) + 2 * links A (neighborsIn A univ z) (univ \ B) =
      mass A (univ \ B) + 2 * (links A D B + links A V B) := by
  have whole := sdiff_union_of_subset (subset_univ B)
  have split := links_join (G := A) (show Disjoint (univ \ B) B from sdiff_disjoint)
  rw [whole,← links_self A B,links_independent p.ind] at split
  have pay := links_split (G := A) (U := neighborsIn A univ z)
    (show Disjoint (univ \ B) B from sdiff_disjoint)
  rw [whole] at pay
  change rowsum A univ z = _ at pay
  have cross := links_add (G := A) (U := B) sep
  rw [part,links_add dis] at cross
  have := p.thin.mass_split (mem_univ z)
  omega

/-- No equality of the two full residual edge counts is needed. -/
theorem opposite_balance (p : PairShape A B z) (q : PairShape Y B y)
    (same : ∀ x ∉ B, ∀ t ∉ B, A.Adj x t ↔ Y.Adj x t)
    (dis : Disjoint (neighborsIn A univ z) (neighborsIn Y univ y))
    (cap : ∀ x ∉ B, (neighborsIn A univ x).card + (neighborsIn Y B x).card ≤ 9) :
    mass A (dual A univ z) + mass Y (dual Y univ y) ≤
      2 * (135 + links A (neighborsIn Y univ y) B + links Y (neighborsIn A univ z) B) := by
  let C := univ \ B
  let U := neighborsIn A univ z
  let V := neighborsIn Y univ y
  let D := C \ (U ∪ V)
  have sub : U ∪ V ⊆ C := union_subset p.outside q.outside
  have part : D ∪ (U ∪ V) = C := sdiff_union_of_subset sub
  have sep : Disjoint D (U ∪ V) := sdiff_disjoint
  have size : D.card = 15 := by
    unfold D
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,p.cut.1,q.cut.1]
    unfold C
    rw [card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_fin,p.five]
  have eq (T : Finset (Fin 34)) (s : T ⊆ C) : links Y T C = links A T C := by
    unfold links
    apply sum_congr rfl
    intro x i
    apply congrArg card
    ext t
    rw [mem_neighbors,mem_neighbors]
    exact and_congr_right fun j => (same x (mem_sdiff.mp (s i)).2 t (mem_sdiff.mp j).2).symm
  have cost := sum_le_sum (s := D) fun x i => cap x (mem_sdiff.mp (mem_sdiff.mp i).1).2
  rw [sum_add_distrib,sum_const,smul_eq_mul,size] at cost
  change links A D univ + links Y D B ≤ 15 * 9 at cost
  have room := links_split (G := A) (U := D) (show Disjoint C B from sdiff_disjoint)
  rw [show C ∪ B = univ from sdiff_union_of_subset (subset_univ B)] at room
  have total := links_add (G := A) (U := C) sep
  rw [part,links_add dis] at total
  have left := cut_account p part sep dis
  have right := cut_account q (V := U) (D := D) (by rw [union_comm V U]; exact part)
    (by rw [union_comm V U]; exact sep) dis.symm
  rw [← links_self Y C,eq C (Subset.refl C),eq V q.outside] at right
  rw [← links_self A C] at left
  omega

theorem one_small_cut (p : PairShape A B z) (q : PairShape Y B y)
    (same : ∀ x ∉ B, ∀ t ∉ B, A.Adj x t ↔ Y.Adj x t)
    (dis : Disjoint (neighborsIn A univ z) (neighborsIn Y univ y))
    (cap : ∀ x ∉ B, (neighborsIn A univ x).card + (neighborsIn Y B x).card ≤ 9) :
    SmallPocketCut A B z ∨ SmallPocketCut Y B y := by
  have bound := opposite_balance p q same dis cap
  have left := across_cut p q.outside dis
  have right := across_cut q p.outside dis.symm
  have u := (p.seven_links left q.cut.1).1
  have v := (q.seven_links right p.cut.1).1
  have pass (x) (i : x ∈ univ \ B) := (mem_sdiff.mp i).2
  have a := neighbors_independent p.thin.tf (mem_univ z)
  have b := neighbors_independent q.thin.tf (mem_univ y)
  by_cases low : mass A (dual A univ z) ≤ 147 + links A (neighborsIn Y univ y) B
  · exact .inl (p.small_of_cost left (fun ⦃x t⦄ i j e =>
      b i j ((same x (pass x (q.outside i)) t (pass t (q.outside j))).mp e)) q.cut.1 low)
  obtain ⟨_,even⟩ := mass_even A (dual A univ z)
  -- Parity rules out the split into two masses of 161.
  obtain ⟨_,other⟩ := mass_even Y (dual Y univ y)
  refine .inr (q.small_of_cost right (fun ⦃x t⦄ i j e =>
    a i j ((same x (pass x (p.outside i)) t (pass t (p.outside j))).mpr e)) p.cut.1 ?_)
  omega

end Erdos151.Frozen
