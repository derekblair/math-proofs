import MathProofs.Erdos151.RamseyLinked109
import MathProofs.Erdos151.RamseyPrivate

/-! An independent set C at two below the cap. Group the outside
vertices by their sole neighbor in C and count edges to the vertices
with none. The same argument applies at orders 17 and 27. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Holes109
open Linked109

variable {V : Type*} {A : SimpleGraph V} {C O F U : Finset V}

theorem price [Fintype V] (h : Thin A (F ∪ U) 3) (d : Disjoint F U) (i : Independent A U) :
    U.card ≤ 3 ∧
    (F.card = 4 → 3 * U.card ≤ links A U F + 4) ∧
    (F.card = 5 → 4 * U.card ≤ links A U F + 5) := by
  have top := h.cap _ subset_union_right i
  refine ⟨top,?_⟩
  rw [links_flip]
  by_cases three : U.card = 3
  · have t := h.into_maximum three i d
    change 2 * F.card ≤ links A F U + 3 at t
    constructor <;> intro n <;> omega
  by_cases two : U.card = 2
  · rw [union_comm] at h
    have small := (edge_bounds 1 (by decide)
      (cover h d.symm (Subset.refl U) i (by rw [two]))).1
    change (F \ touched A U F).card < 3 at small
    rw [card_sdiff_of_subset (show touched A U F ⊆ F from filter_subset _ _)] at small
    have line (x) (_ : x ∈ F) :
        (if (neighborsIn A U x).Nonempty then 1 else 0) ≤ (neighborsIn A U x).card := by
      split
      next yes => exact card_pos.mpr yes
      exact Nat.zero_le _
    have low := sum_le_sum line
    rw [← card_filter] at low
    change (touched A U F).card ≤ links A F U at low
    constructor <;> intro n <;> omega
  constructor <;> intro n <;> omega

def group (A : SimpleGraph V) (C O : Finset V) (x : V) :=
  O.filter fun y => neighborsIn A C y = {x}

def emptyPart (A : SimpleGraph V) (C O : Finset V) := O \ touched A C O

theorem groups (A : SimpleGraph V) (C O : Finset V) :
    (C : Set V).PairwiseDisjoint (group A C O) := by
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro z i j
  exact ne (singleton_inj.mp ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2))

theorem parts (A : SimpleGraph V) (C O : Finset V) :
    (C.biUnion (group A C O)) ⊆ O \ emptyPart A C O ∧
    2 * O.card ≤ 2 * (emptyPart A C O).card + (C.biUnion (group A C O)).card + links A O C := by
  let F := emptyPart A C O
  let U := C.biUnion (group A C O)
  have sub : U ⊆ O \ F := by
    intro y i
    obtain ⟨x,_,j⟩ := mem_biUnion.mp i
    obtain ⟨m,e⟩ := mem_filter.mp j
    have t : y ∈ touched A C O := mem_filter.mpr ⟨m,by rw [e]; simp⟩
    exact mem_sdiff.mpr ⟨m,fun r => (mem_sdiff.mp r).2 t⟩
  have line (x) (i : x ∈ O) :
      2 ≤ 2*(if x ∈ F then 1 else 0) + (if x ∈ U then 1 else 0) +
        (neighborsIn A C x).card := by
    by_cases e : (neighborsIn A C x).card = 0
    · have u : x ∈ F := mem_sdiff.mpr ⟨i,fun j =>
        (Nat.ne_of_gt (card_pos.mpr (mem_filter.mp j).2)) e⟩
      rw [ite_eq_left u]
      omega
    by_cases one : (neighborsIn A C x).card = 1
    · obtain ⟨y,r⟩ := card_eq_one.mp one
      have j : y ∈ C := (mem_neighbors.mp (r.symm.subset (mem_singleton_self _))).1
      have u : x ∈ U := mem_biUnion.mpr ⟨y,j,mem_filter.mpr ⟨i,r⟩⟩
      rw [ite_eq_left u]
      omega
    omega
  have t := sum_le_sum line
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← card_filter,← card_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (show F ⊆ O from sdiff_subset),
    inter_eq_right.mpr (sub.trans sdiff_subset),Nat.mul_comm O.card] at t
  exact ⟨sub,t⟩

theorem one_group (h : Thin A (C ∪ O) (C.card + 2)) (dis : Disjoint C O)
    (free : Independent A C) (x) (i : x ∈ C) :
    Thin A (emptyPart A C O ∪ group A C O x) 3 ∧
    Disjoint (emptyPart A C O) (group A C O x) ∧ Independent A (group A C O x) := by
  have one {y} (m : y ∈ group A C O x) : y ∈ O ∧ A.Adj y x :=
    ⟨(mem_filter.mp m).1,(mem_neighbors.mp
      ((mem_filter.mp m).2.symm.subset (mem_singleton_self _))).2⟩
  have n : (C.erase x).card + 3 = C.card + 2 := by
    rw [card_erase_of_mem i]
    have := card_pos.mpr ⟨x,i⟩
    omega
  have cap := cover h dis (erase_subset x C) (free.subset (erase_subset x C)) n
  refine ⟨cap.restrict ?_,disjoint_left.mpr ?_,?_⟩
  · intro y j
    rcases mem_union.mp j with m|m
    · refine mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun t => ?_⟩
      obtain ⟨u,z,k⟩ := mem_filter.mp t
      exact (mem_sdiff.mp m).2 (mem_filter.mpr
        ⟨u,z,filter_subset_filter _ (erase_subset x C) k⟩)
    refine mem_sdiff.mpr ⟨(one m).1,fun t => ?_⟩
    obtain ⟨z,k⟩ := (mem_filter.mp t).2
    have e : z ∈ neighborsIn A C y := filter_subset_filter _ (erase_subset x C) k
    rw [(mem_filter.mp m).2] at e
    exact (mem_erase.mp (mem_neighbors.mp k).1).1 (mem_singleton.mp e)
  · intro y j m
    exact (mem_sdiff.mp j).2 (mem_filter.mpr
      ⟨(one m).1,x,mem_neighbors.mpr ⟨i,(one m).2⟩⟩)
  intro y z j m e
  exact h.tf (mem_union_left _ i) (mem_union_right _ (one j).1) (mem_union_right _ (one m).1)
    (one j).2.symm (one m).2.symm e

variable [Fintype V]

set_option maxHeartbeats 800000 in
theorem obstruction (h : Thin A (C ∪ O) (C.card + 2)) (dis : Disjoint C O)
    (free : Independent A C) {r : ℕ}
    (deg : ∀ y ∈ O, (neighborsIn A O y).card ≤ r)
    (sizes : (C.card = 3 ∧ O.card = 13 ∧ r = 4 ∧
      links A O C + (emptyPart A C O).card ≤ 13) ∨
      (C.card = 5 ∧ O.card = 18 ∧ r = 6 ∧ links A O C ≤ 14)) : False := by
  let F := emptyPart A C O
  let P := group A C O
  have line (x) (i : x ∈ C) :=
    price (one_group h dis free x i).1 (one_group h dis free x i).2.1
      (one_group h dis free x i).2.2
  have t := sum_le_sum (s := C) fun x i => (line x i).1
  have part := groups A C O
  rw [sum_const,smul_eq_mul,← card_biUnion part] at t
  obtain ⟨sub,count⟩ := parts A C O
  have incl : F ⊆ O := sdiff_subset
  have small : Thin A F 2 := cover h dis (Subset.refl C) free rfl
  obtain ⟨n,e⟩ := edge_bounds 2 (by decide) small
  change F.card < 6 at n
  have space := sum_le_sum (s := F) fun x i => deg x (incl i)
  rw [sum_const,smul_eq_mul] at space
  change links A F O ≤ F.card*r at space
  have b := links_mono (G := A) (U := F) sub
  have total := links_add (G := A) (U := F)
    (show Disjoint (O \ F) F from sdiff_disjoint)
  rw [sdiff_union_of_subset incl,links_flip A O F,links_self] at total
  change 2 * O.card ≤ 2 * F.card + (C.biUnion P).card + links A O C at count
  change (C.biUnion P).card ≤ C.card * 3 at t
  have cases : F.card = 4 ∨ F.card = 5 := by dsimp only [F,P] at *; omega
  rcases cases with f|f
  · have u := sum_le_sum (s := C) fun x i => (line x i).2.1 f
    rw [← mul_sum,← card_biUnion part,sum_add_distrib,← links_groups part,sum_const,
      smul_eq_mul] at u
    rw [f] at e space
    change 4 ≤ mass A F at e
    dsimp only [F,P] at *
    omega
  have u := sum_le_sum (s := C) fun x i => (line x i).2.2 f
  rw [← mul_sum,← card_biUnion part,sum_add_distrib,← links_groups part,sum_const,
    smul_eq_mul] at u
  rw [f] at e space
  change 10 ≤ mass A F at e
  dsimp only [F,P] at *
  omega

theorem seventeen {S : Finset V} {v : V} (h : Thin A S 5) (n : S.card = 17)
    (i : v ∈ S) : 4 ≤ (neighborsIn A S v).card := by
  by_contra! low
  let C := neighborsIn A S v
  let O := dual A S v
  have d := dual_size (G := A) i
  have cap : Thin A O 4 := h.away i
  have room : O.card < 14 := (edge_bounds 4 (by decide) cap).1
  change O.card + C.card + 1 = S.card at d
  change C.card < 4 at low
  have c : C.card = 3 := by omega
  have o : O.card = 13 := by omega
  have inc : O ⊆ S := sdiff_subset
  have sub : C ⊆ S := filter_subset _ _
  have dis : Disjoint C O :=
    disjoint_left.mpr fun _ a b => (mem_dual.mp b).2.2 (mem_neighbors.mp a).2
  have line (y) (j : y ∈ O) : (neighborsIn A C y).card ≤ 1 := by
    have small : (dual A O y).card < 9 := (edge_bounds 3 (by decide) (cap.away j)).1
    have := dual_size (G := A) j
    have := h.deg (inc j)
    have split := degree_split j
    change (neighborsIn A O y).card + (neighborsIn A C y).card =
      (neighborsIn A S y).card at split
    omega
  have slot (y) (j : y ∈ O) :
      (neighborsIn A C y).card + (if y ∈ emptyPart A C O then 1 else 0) ≤ 1 := by
    split
    next e =>
      have z : ¬ (neighborsIn A C y).Nonempty :=
        fun m => (mem_sdiff.mp e).2 (mem_filter.mpr ⟨j,m⟩)
      rw [not_nonempty_iff_eq_empty.mp z,card_empty]
    simpa only [add_zero] using line y j
  have total := sum_le_sum slot
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show emptyPart A C O ⊆ O from sdiff_subset),
    sum_const,smul_eq_mul,mul_one,o] at total
  have all : Thin A (C ∪ O) (C.card + 2) := by
    rw [c]
    exact h.restrict (union_subset sub inc)
  exact obstruction all dis (neighbors_independent h.tf i)
    (fun _ j => cap.deg j) (.inl ⟨c,o,rfl,total⟩)

/-- At order 22 and cap six, fours at distance two are impossible. -/
theorem separate {S : Finset V} {x y : V} (h : Thin A S 6) (n : S.card = 22)
    (i : x ∈ S) (j : y ∈ dual A S x)
    (dx : (neighborsIn A S x).card = 4) (dy : (neighborsIn A S y).card = 4) :
    label A S x y = ∅ := by
  have := dual_size (G := A) i
  have := seventeen (h.away i) (by omega) j
  have := degree_split j
  exact card_eq_zero.mp (by omega)

end Erdos151.Holes109
