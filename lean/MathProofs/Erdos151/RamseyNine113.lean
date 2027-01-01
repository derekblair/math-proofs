import MathProofs.Erdos151.RamseyCompat113

/-! The two rows cannot cover just eight columns. At equality the
other five rows and 18 columns would meet the cap-six mass floor.
This forces two short rows and a complete square on their two
exclusive pairs. There is then too little room for the low contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Parity104

variable {A : SimpleGraph V} {S N D L U X R Q : Finset V} {x y : V}

private theorem row_sum (h : Extension A S N D L) : links A N S = 47 := by
  have len := sum_congr rfl h.length
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr h.small,
    h.two,sum_const,smul_eq_mul,h.rows,← links] at len
  omega

private theorem inside_sum (h : Extension A S N D L) (incl : U ⊆ S) :
    links A U S + links A U N + (U ∩ L).card = U.card * 8 := by
  have t := sum_congr (s₁ := U) rfl fun z i => h.column z (incl i)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,filter_mem_eq_inter,sum_const,
    smul_eq_mul] at t
  exact t

private theorem cut_cost (h : Extension A S N D L) (inc : U ⊆ S) (rows : X ⊆ N)
    (n : U.card = 8) (p : X.card = 2) (zero : links A X (S \ U) = 0)
    (cut : Thin A ((S \ U) ∪ (N \ X)) 6) :
    12 ≤ mass A U + 2*(U ∩ L).card := by
  have d : Disjoint (S \ U) (N \ X) :=
    disjoint_left.mpr fun _ i j => disjoint_left.mp h.dis (mem_sdiff.mp i).1 (mem_sdiff.mp j).1
  have size : ((S \ U) ∪ (N \ X)).card = 23 := by
    rw [card_union_of_disjoint d,card_sdiff_of_subset inc,card_sdiff_of_subset rows,
      h.rows,h.size,n,p]
  have lower := (edge_bounds 6 (by decide) cut).2
  have free : mass A (N \ X) = 0 := links_independent (h.free.subset sdiff_subset)
  rw [size,links_join d,free] at lower
  change 132 ≤ mass A (S \ U) + 0 + 2*links A (S \ U) (N \ X) at lower
  have a : Disjoint (S \ U) U := sdiff_disjoint
  have b : Disjoint (N \ X) X := sdiff_disjoint
  have left := links_join (G := A) a
  rw [sdiff_union_of_subset inc,h.edges] at left
  have part := links_add (G := A) (U := U) a
  rw [sdiff_union_of_subset inc,links_flip A S U,links_self] at part
  have right := links_add (G := A) (U := N) a
  rw [sdiff_union_of_subset inc,links_flip A S N,row_sum h] at right
  have over := links_split (G := A) (U := S \ U) b
  rw [sdiff_union_of_subset rows,links_flip A (S \ U) X,zero] at over
  have total := inside_sum h inc
  rw [n] at total
  omega

private theorem exclusive (r : Independent A R) (q : Independent A Q)
    (a : 6 ≤ R.card) (b : 6 ≤ Q.card) (u : U = R ∪ Q) (n : U.card = 8) :
    mass A U ≤ 8 ∧ (8 ≤ mass A U →
      Q.card = 6 ∧ ∀ z ∈ U \ Q, 2 ≤ (neighborsIn A U z).card) := by
  have one : R ⊆ U := by rw [u]; exact subset_union_left
  have two : Q ⊆ U := by rw [u]; exact subset_union_right
  have inc : U \ Q ⊆ R := by
    intro z i
    obtain ⟨j,k⟩ := mem_sdiff.mp i
    rw [u] at j
    exact (mem_union.mp j).resolve_right k
  have bound (z) (i : z ∈ U \ Q) : (neighborsIn A U z).card ≤ 2 := by
    have sub : neighborsIn A U z ⊆ U \ R := by
      intro w j
      obtain ⟨k,e⟩ := mem_neighbors.mp j
      exact mem_sdiff.mpr ⟨k,fun l => r (inc i) l e⟩
    have := card_le_card sub
    rw [card_sdiff_of_subset one,n] at this
    omega
  have d : Disjoint (U \ Q) Q := sdiff_disjoint
  have eq := links_join (G := A) d
  have e₁ : mass A (U \ Q) = 0 := links_independent (r.subset inc)
  have e₂ : mass A Q = 0 := links_independent q
  rw [sdiff_union_of_subset two,e₁,e₂] at eq
  have split := links_split (G := A) (U := U \ Q) d
  rw [sdiff_union_of_subset two,links_self,e₁] at split
  have cost : mass A U = 2*(∑ z ∈ U \ Q, (neighborsIn A U z).card) := by
    change mass A U = 2*links A (U \ Q) U
    omega
  have le := sum_le_sum bound
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset two,n] at le
  refine ⟨by omega,fun high => ⟨by omega,?_⟩⟩
  intro z i
  by_contra! bad
  have lt := sum_lt_sum bound ⟨z,i,bad⟩
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset two,n] at lt
  omega

private theorem low_contacts (h : Extension A S N D L) (inc : U ⊆ S)
    (n : U.card = 8) (two : (U ∩ L).card = 2)
    (cut : Thin A ((S \ U) ∪ (N \ D)) 6)
    (zero : links A D (S \ U) = 0)
    (hit : ∀ z ∈ U ∩ L, 2 ≤ (neighborsIn A U z).card) : False := by
  let F := (S \ U) ∪ (N \ D)
  let K := U ∩ L
  have enough : 41 ≤ links A F L := by
    have dis : Disjoint (S \ U) (N \ D) :=
      disjoint_left.mpr fun _ i j => disjoint_left.mp h.dis (mem_sdiff.mp i).1 (mem_sdiff.mp j).1
    have rows : links A (N \ D) L = 5 := by
      rw [links,sum_congr (s₁ := N \ D) rfl (fun z k => h.unique z (mem_sdiff.mp k).1),
        sum_const,smul_eq_mul,card_sdiff_of_subset h.small,h.rows,h.two]
    have need := sum_le_sum (s := S \ U) fun z i => h.cover z (mem_sdiff.mp i).1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset inc,h.size,n,sum_add_distrib,
      ← links,← links,links_flip A (S \ U) D,zero] at need
    unfold F
    rw [links_add dis,rows]
    omega
  have inside : L \ K ⊆ F := by
    intro z i
    obtain ⟨a,b⟩ := mem_sdiff.mp i
    exact mem_union_left _ (mem_sdiff.mpr ⟨h.inside a,fun c => b (mem_inter.mpr ⟨c,a⟩)⟩)
  have survive := sum_le_sum (s := L \ K) fun _ i => cut.deg (inside i)
  have seven : L.card = 7 := by
    have t := inside_sum h (Subset.refl S)
    rw [links_self,h.edges,links_flip A S N,row_sum h,inter_eq_right.mpr h.inside,h.size] at t
    omega
  have low : K ⊆ L := inter_subset_right
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset low,seven,show K.card = 2 from two] at survive
  change links A (L \ K) F ≤ _ at survive
  have per (z) (i : z ∈ K) : (neighborsIn A F z).card ≤ 5 := by
    have dis : Disjoint F U := by
      apply disjoint_left.mpr
      intro w a b
      rcases mem_union.mp a with q|q
      · exact (mem_sdiff.mp q).2 b
      exact disjoint_left.mp h.dis (inc b) (mem_sdiff.mp q).1
    have sub : F ∪ U ⊆ S ∪ N := union_subset
      (union_subset_union sdiff_subset sdiff_subset) (inc.trans subset_union_left)
    have t := card_le_card (filter_subset_filter (A.Adj z) sub)
    change (neighborsIn A (F ∪ U) z).card ≤ (neighborsIn A (S ∪ N) z).card at t
    have add {B C : Finset V} (d : Disjoint B C) :
        (neighborsIn A (B ∪ C) z).card =
          (neighborsIn A B z).card + (neighborsIn A C z).card := by
      have w := links_split (G := A) (U := {z}) d
      simp only [links,sum_singleton] at w
      exact w
    rw [add dis,add h.dis] at t
    have c := h.column z (h.inside (low i))
    rw [ite_eq_left (low i)] at c
    have := hit z i
    omega
  have few := sum_le_sum per
  rw [sum_const,smul_eq_mul,show K.card = 2 from two,← links] at few
  have total := links_add (G := A) (U := F) (show Disjoint (L \ K) K from sdiff_disjoint)
  rw [sdiff_union_of_subset low,links_flip A L F] at total
  omega

set_option maxHeartbeats 1000000 in
/-- The nine-column bound follows from the extension itself. The
separate order bound at 23 vertices and cap six is not needed. -/
theorem Extension.nine (h : Extension A S N D L)
    (i : x ∈ N) (j : y ∈ N) (ne : x ≠ y) :
    9 ≤ (neighborsIn A S x ∪ neighborsIn A S y).card := by
  let R := neighborsIn A S x
  let Q := neighborsIn A S y
  let U := R ∪ Q
  let X : Finset V := {x,y}
  change 9 ≤ U.card
  by_contra! bad
  have lo : 8 ≤ U.card := h.pair_size i j ne
  have n : U.card = 8 := by omega
  have rows : X ⊆ N := insert_subset i (singleton_subset_iff.mpr j)
  have p : X.card = 2 := card_pair_eq_two_iff.mpr ne
  have inc : U ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have zero : links A X (S \ U) = 0 := by
    apply sum_eq_zero
    intro a k
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w l
    obtain ⟨m,e⟩ := mem_neighbors.mp l
    obtain ⟨s,out⟩ := mem_sdiff.mp m
    simp only [X,mem_insert,mem_singleton] at k
    rcases k with rfl|rfl
    · exact out (mem_union_left _ (mem_neighbors.mpr ⟨s,e⟩))
    exact out (mem_union_right _ (mem_neighbors.mpr ⟨s,e⟩))
  have cut : Thin A ((S \ U) ∪ (N \ X)) 6 := h.pair_cut i j ne
  have cost := cut_cost h inc rows n p zero cut
  have low (a) (k : a ∈ N) : (neighborsIn A S a ∩ L).card = 1 := by
    have eq : neighborsIn A S a ∩ L = neighborsIn A L a := by
      ext z
      simp only [mem_inter,mem_neighbors]
      exact ⟨fun ⟨⟨_,e⟩,b⟩ => ⟨b,e⟩,fun ⟨b,e⟩ => ⟨⟨h.inside b,e⟩,b⟩⟩
    rw [eq,h.unique a k]
  have parts : U ∩ L = (R ∩ L) ∪ (Q ∩ L) := by
    ext z
    simp only [U,mem_inter,mem_union]
    tauto
  have lim := card_union_add_card_inter (R ∩ L) (Q ∩ L)
  have left : (R ∩ L).card = 1 := low x i
  have right : (Q ∩ L).card = 1 := low y j
  rw [← parts,left,right] at lim
  have free (a) (k : a ∈ N) : Independent A (neighborsIn A S a) :=
    (neighbors_independent h.cap.tf (mem_union_right _ k)).subset
      (filter_subset_filter _ subset_union_left)
  have a : R.card + (if x ∈ D then 1 else 0) = 7 := h.length x i
  have b : Q.card + (if y ∈ D then 1 else 0) = 7 := h.length y j
  have r : 6 ≤ R.card := by split at a <;> omega
  have q : 6 ≤ Q.card := by split at b <;> omega
  obtain ⟨upper,eq⟩ := exclusive (free x i) (free y j) r q (U := U) rfl n
  have full : 8 ≤ mass A U := by omega
  obtain ⟨sy,hitR⟩ := eq full
  have rev : U = Q ∪ R := union_comm _ _
  obtain ⟨sx,hitQ⟩ := (exclusive (free y j) (free x i) q r rev n).2 full
  have xd : x ∈ D := by
    by_contra out
    rw [sx,ite_eq_right out] at a
    exact (by decide : (6 : ℕ)+0 ≠ 7) a
  have yd : y ∈ D := by
    by_contra out
    rw [sy,ite_eq_right out] at b
    exact (by decide : (6 : ℕ)+0 ≠ 7) b
  have xdEq : X = D := eq_of_subset_of_card_le
    (insert_subset xd (singleton_subset_iff.mpr yd)) (by rw [p,h.two])
  rw [xdEq] at cut zero
  refine low_contacts h inc n (by omega) cut zero ?_
  intro z k
  obtain ⟨zU,zL⟩ := mem_inter.mp k
  by_cases inR : z ∈ R
  · apply hitR z
    refine mem_sdiff.mpr ⟨zU,fun inQ => ?_⟩
    have t := card_pos.mpr (show ((R ∩ L) ∩ (Q ∩ L)).Nonempty from
      ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨inR,zL⟩,mem_inter.mpr ⟨inQ,zL⟩⟩⟩)
    omega
  exact hitQ z (mem_sdiff.mpr ⟨zU,inR⟩)

end Erdos151.Quiet111
