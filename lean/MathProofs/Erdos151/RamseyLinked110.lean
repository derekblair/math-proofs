import MathProofs.Erdos151.RamseyPairs109

/-! Five distinct two-element labels on four marks in a 27-vertex cut.
At degree sum 23, deleting a minimum would leave three fours with only
two marks between them. This raises the sum to 24 before any use of
the internal edge count or of the total mass of the cut. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Linked110

variable {V : Type*} {A : SimpleGraph V} {S C M O T : Finset V} {x : V}

structure Labels (A : SimpleGraph V) (S C M : Finset V) : Prop where
  thin : Thin A S 7
  size : S.card = 27
  five : C.card = 5
  four : M.card = 4
  sub : C ⊆ S
  marks : M ⊆ S
  dis : Disjoint C M
  two : ∀ x ∈ C, (neighborsIn A M x).card = 2
  unique : Set.InjOn (neighborsIn A M) ↑C

/-- At most one other label can be the complementary pair. -/
theorem Labels.partners (h : Labels A S C M) (i : x ∈ C) :
    3 ≤ ((C.erase x).filter fun y => (label A M x y).Nonempty).card := by
  let R := (C.erase x).filter fun y => (label A M x y).Nonempty
  let U := M \ neighborsIn A M x
  have n : U.card = 2 := by
    unfold U
    rw [card_sdiff_of_subset (show neighborsIn A M x ⊆ M from filter_subset _ _),h.four,h.two x i]
  have eq (y) (j : y ∈ C.erase x \ R) : neighborsIn A M y = U := by
    obtain ⟨k,no⟩ := mem_sdiff.mp j
    refine eq_of_subset_of_card_le ?_ (by rw [h.two y (mem_erase.mp k).2,n])
    intro z m
    obtain ⟨v,e⟩ := mem_neighbors.mp m
    exact mem_sdiff.mpr ⟨v,fun u => no (mem_filter.mpr
      ⟨k,z,mem_label.mpr ⟨v,(mem_neighbors.mp u).2,e⟩⟩)⟩
  have sub : C.erase x \ R ⊆ C := sdiff_subset.trans (erase_subset x C)
  have few : (C.erase x \ R).card ≤ 1 :=
    card_le_one_iff.mpr fun {a b} u v => h.unique (sub u) (sub v) ((eq a u).trans (eq b v).symm)
  have total := card_sdiff_add_card_eq_card (show R ⊆ C.erase x from filter_subset _ _)
  rw [card_erase_of_mem i,h.five] at total
  change 3 ≤ R.card
  omega

variable [Fintype V]

/-- Fours in a cut of order 22 and cap six use disjoint sets of neighbors.
Count the contacts with any chosen set of remaining marks. -/
theorem fours (h : Thin A S 6) (n : S.card = 22) (sub : T ⊆ S) (inc : M ⊆ S)
    (deg : ∀ y ∈ T, (neighborsIn A S y).card = 4)
    (hit : ∀ y ∈ T, (neighborsIn A M y).Nonempty) : T.card ≤ M.card := by
  have low := sum_le_sum (s := T) fun y j => Nat.succ_le_of_lt (card_pos.mpr (hit y j))
  rw [sum_const,smul_eq_mul,Nat.succ_eq_add_one,zero_add,mul_one] at low
  change T.card ≤ links A T M at low
  rw [links_flip] at low
  have line (z) (u : z ∈ M) : (neighborsIn A T z).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro a b p q
    obtain ⟨i,e⟩ := mem_neighbors.mp p
    obtain ⟨j,f⟩ := mem_neighbors.mp q
    by_contra ne
    have away : b ∈ dual A S a :=
      mem_dual.mpr ⟨sub j,Ne.symm ne,h.tf (inc u) (sub i) (sub j) e f⟩
    have m : z ∈ label A S a b := mem_label.mpr ⟨inc u,e.symm,f.symm⟩
    rw [Holes109.separate h n (sub i) away (deg a i) (deg b j)] at m
    exact notMem_empty _ m
  have high := sum_le_sum line
  rw [sum_const,smul_eq_mul,mul_one] at high
  exact low.trans high

/-- A four cannot share marks with three other doubles of degree five. -/
theorem Labels.fan (h : Labels A S C M) (i : x ∈ C) (dx : (neighborsIn A S x).card = 4)
    (sub : T ⊆ (C.erase x).filter fun y => (label A M x y).Nonempty)
    (small : ∀ y ∈ T, (neighborsIn A S y).card ≤ 5) : T.card ≤ 2 := by
  let U := M \ neighborsIn A M x
  have n : U.card = 2 := by
    unfold U
    rw [card_sdiff_of_subset (show neighborsIn A M x ⊆ M from filter_subset _ _),h.four,h.two x i]
  have cut := h.thin.away (h.sub i)
  have size : (dual A S x).card = 22 := by
    have := dual_size (G := A) (h.sub i)
    have := h.size
    omega
  have inc : U ⊆ dual A S x := by
    intro z p
    obtain ⟨u,no⟩ := mem_sdiff.mp p
    exact mem_dual.mpr ⟨h.marks u,fun e => disjoint_left.mp h.dis i (e ▸ u),
      fun e => no (mem_neighbors.mpr ⟨u,e⟩)⟩
  have shared (y) (j : y ∈ T) :
      y ∈ dual A S x ∧ (label A S x y).Nonempty := by
    obtain ⟨k,z,m⟩ := mem_filter.mp (sub j)
    obtain ⟨ne,r⟩ := mem_erase.mp k
    obtain ⟨u,e,f⟩ := mem_label.mp m
    exact ⟨mem_dual.mpr ⟨h.sub r,ne,h.thin.tf (h.marks u) (h.sub i) (h.sub r) e.symm f.symm⟩,
      z,mem_label.mpr ⟨h.marks u,e,f⟩⟩
  have deg (y) (j : y ∈ T) : (neighborsIn A (dual A S x) y).card = 4 := by
    obtain ⟨v,m⟩ := shared y j
    have := card_pos.mpr m
    have := degree_split v
    have := dual_size (G := A) v
    have := small y j
    have bound : (dual A (dual A S x) y).card < 18 :=
      (edge_bounds 5 (by decide) (cut.away v)).1
    omega
  have hit (y) (j : y ∈ T) : (neighborsIn A U y).Nonempty := by
    obtain ⟨ne,r⟩ := mem_erase.mp (mem_filter.mp (sub j)).1
    by_contra no
    have same : neighborsIn A M y = neighborsIn A M x := by
      refine eq_of_subset_of_card_le ?_ (by rw [h.two y r,h.two x i])
      intro z p
      obtain ⟨m,e⟩ := mem_neighbors.mp p
      by_contra miss
      exact no ⟨z,mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨m,miss⟩,e⟩⟩
    exact ne (h.unique r i same)
  exact (fours cut size (fun _ j => (shared _ j).1) inc deg hit).trans n.le

set_option maxHeartbeats 800000 in
theorem Labels.lower (h : Labels A S C M) : 24 ≤ links A C S := by
  obtain ⟨x,i,least⟩ := exists_min_image C (fun y => (neighborsIn A S y).card)
    (card_pos.mp (by rw [h.five]; decide))
  obtain ⟨T,inc,size⟩ := exists_subset_card_eq (h.partners i)
  have sub : T ⊆ C := fun _ j => (mem_erase.mp (mem_filter.mp (inc j)).1).2
  have line (y) (j : y ∈ T) :
      9 ≤ (neighborsIn A S x).card + (neighborsIn A S y).card := by
    obtain ⟨k,z,m⟩ := mem_filter.mp (inc j)
    obtain ⟨u,e,f⟩ := mem_label.mp m
    exact Pairs109.pair h.thin h.size (h.sub i) (h.sub (sub j)) (mem_erase.mp k).1
      ⟨z,mem_label.mpr ⟨h.marks u,e,f⟩⟩
  have three := sum_le_sum line
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,size] at three
  have two := sum_le_sum (s := C \ T) fun y j => least y (mem_sdiff.mp j).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,h.five,size] at two
  have all := sum_le_sum (s := C) fun y j => least y j
  rw [sum_const,smul_eq_mul,h.five] at all
  have split := sum_sdiff (f := fun y => (neighborsIn A S y).card) sub
  unfold links
  by_contra! short
  have dx : (neighborsIn A S x).card = 4 := by omega
  have small (y) (j : y ∈ T) : (neighborsIn A S y).card ≤ 5 := by
    by_contra! big
    have strict := sum_lt_sum line ⟨y,j,by omega⟩
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,size] at strict
    omega
  have := h.fan i dx inc small
  omega

/-- The shared double sees the independent subset T of C. If it
sees all of C, the independent case needs fifteen contacts into O.
Otherwise the degree sum leaves at most four contacts from T. -/
theorem Labels.contacts (h : Labels A S C M) (rest : O.card = 18)
    (cover : S = C ∪ O ∪ M) (co : Disjoint C O) (om : Disjoint O M)
    (cap : ∀ y ∈ O, (neighborsIn A O y).card ≤ 6)
    (sub : T ⊆ C) (ind : Independent A T) :
    10 + T.card ≤ links A O C + mass A C := by
  have dis : Disjoint (C ∪ O) M := disjoint_union_left.mpr ⟨h.dis,om⟩
  have total := h.lower
  have m : links A C M = 10 := by
    unfold links
    rw [sum_congr rfl h.two,sum_const,smul_eq_mul,h.five]
  rw [cover,links_split dis,links_split co,links_self,links_flip A C O,m] at total
  by_contra! short
  have five := h.five
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [eq] at ind
  have cut : Thin A (C ∪ O) (C.card + 2) := by
    rw [five]
    exact h.thin.restrict (by rw [cover]; exact subset_union_left)
  have := card_le_card sub
  exact Holes109.obstruction cut co ind cap (.inr ⟨five,rest,rfl,by omega⟩)

/-- The nine-pair upper bound requires no estimate on the number
of edges joining disjoint labels. The parameters r and l count the
contacts from C to the two private groups and to the two outer doubles.
The inequality called balance allows unused degree on C. -/
theorem Labels.nine (h : Labels A S C M) (rest : O.card = 18)
    (cover : S = C ∪ O ∪ M) (co : Disjoint C O) (om : Disjoint O M)
    (cap : ∀ y ∈ O, (neighborsIn A O y).card ≤ 6)
    (sub : T ⊆ C) (ind : Independent A T)
    {r l u v E b g price : ℕ}
    (upper : price + u + v + E + 2*b ≤ 92 + r + 2*T.card + l + g)
    (partner : 10 ≤ u + v + E + b) (single : g ≤ 1)
    (balance : r + links A O C + mass A C + l + T.card ≤ 35) :
    price ≤ 108 := by
  have := h.contacts rest cover co om cap sub ind
  omega

end Erdos151.Linked110
