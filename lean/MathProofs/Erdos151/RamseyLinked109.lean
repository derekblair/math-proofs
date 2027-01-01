import MathProofs.Erdos151.RamseyRadius108

/-! Linked six-entry rows at 132. Count the loss supplied by the
eighteen private or blank vertices to the five remaining doubles.
With one internal edge neither of its ends can be omitted at a saving. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Linked109

variable {V : Type*} {A : SimpleGraph V} {C O : Finset V}

def touched (A : SimpleGraph V) (C O : Finset V) :=
  O.filter fun y => (neighborsIn A C y).Nonempty

def payment (A : SimpleGraph V) (C O : Finset V) (w : V → ℕ) :=
  ∑ y ∈ O, (neighborsIn A C y).card * w y

/-- Each repeat spends at most three more units of loss. -/
theorem pay (A : SimpleGraph V) (C O : Finset V) (w : V → ℕ)
    (cap : ∀ y ∈ O, w y ≤ 3) :
    payment A C O w + 3*(touched A C O).card ≤ (∑ y ∈ O, w y) + 3*links A O C := by
  have line (y) (i : y ∈ O) :
      (neighborsIn A C y).card * w y + 3*(if (neighborsIn A C y).Nonempty then 1 else 0)
        ≤ w y + 3*(neighborsIn A C y).card := by
    split
    next h =>
      have n := card_pos.mpr h
      have u := Nat.mul_le_mul_left ((neighborsIn A C y).card - 1) (cap y i)
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at u
      omega
    next h =>
      rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      omega
  have s := sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,← mul_sum] at s
  exact s

theorem repeat_cost {y : V} (i : y ∈ O) (many : 2 ≤ (neighborsIn A C y).card) :
    (touched A C O).card + 1 ≤ links A O C := by
  have line (x) (_ : x ∈ O) :
      (if (neighborsIn A C x).Nonempty then 1 else 0) + (if x = y then 1 else 0)
        ≤ (neighborsIn A C x).card := by
    by_cases e : x = y
    · subst x
      split_ifs <;> omega
    rw [ite_eq_right e,add_zero]
    split
    next h => exact card_pos.mpr h
    exact Nat.zero_le _
  have s := sum_le_sum line
  have eq : O.filter (fun x => x = y) = {y} := by
    ext x
    simp only [mem_filter,mem_singleton]
    exact ⟨And.right,fun e => ⟨e.symm ▸ i,e⟩⟩
  rw [sum_add_distrib,← card_filter,← card_filter,eq,card_singleton] at s
  exact s

/-- Both independent fours must hit ten vertices. A repeat would
therefore see both ends of the internal edge. -/
theorem edge_case {a b : V} (ia : a ∈ C) (ib : b ∈ C) (adj : A.Adj a b)
    (tf : TriangleFreeOn A (C ∪ O)) (bound : links A O C ≤ 11)
    (hit : ∀ x ∈ ({a,b} : Finset V), 10 ≤ (touched A (C.erase x) O).card)
    (pos : ∀ x ∈ ({a,b} : Finset V), 1 ≤ (neighborsIn A O x).card)
    (w : V → ℕ) : payment A C O w ≤ ∑ y ∈ O, w y := by
  apply sum_le_sum
  intro y i
  suffices u : (neighborsIn A C y).card ≤ 1 by
    simpa only [one_mul] using Nat.mul_le_mul_right (w y) u
  by_contra! big
  have force (x) (u : x ∈ C) (v : x ∈ ({a,b} : Finset V)) : A.Adj y x := by
    by_contra no
    have eq : neighborsIn A (C.erase x) y = neighborsIn A C y := by
      ext z
      rw [mem_neighbors,mem_neighbors,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => no (e ▸ h.2),h.1⟩,h.2⟩⟩
    have split := add_sum_erase C (fun z => (neighborsIn A O z).card) u
    change (neighborsIn A O x).card + links A (C.erase x) O = links A C O at split
    rw [links_flip A C O,links_flip A (C.erase x) O] at split
    have many : 2 ≤ (neighborsIn A (C.erase x) y).card := by rw [eq]; exact big
    have := repeat_cost i many
    have := pos x v
    have := hit x v
    omega
  exact tf (mem_union_right _ i) (mem_union_left _ ia) (mem_union_left _ ib)
    (force a ia (by simp)) (force b ib (by simp)) adj

theorem cover {I : Finset V} {k n : ℕ} (h : Thin A (C ∪ O) n) (dis : Disjoint C O)
    (sub : I ⊆ C) (free : Independent A I) (size : I.card + k = n) :
    Thin A (O \ touched A I O) k := by
  have incl : O \ touched A I O ⊆ C ∪ O := sdiff_subset.trans subset_union_right
  refine ⟨(h.restrict incl).tf,?_⟩
  intro J j ind
  have sep : Disjoint I J := dis.mono sub (j.trans sdiff_subset)
  have miss {x y} (a : x ∈ J) (b : y ∈ I) (e : A.Adj x y) : False :=
    (mem_sdiff.mp (j a)).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp (j a)).1,y,mem_neighbors.mpr ⟨b,e⟩⟩)
  have both : Independent A (I ∪ J) := by
    intro x y i m e
    rcases mem_union.mp i with u|u <;> rcases mem_union.mp m with v|v
    · exact free u v e
    · exact miss v u e.symm
    · exact miss u v e
    exact ind u v e
  have bound := h.cap _ (union_subset (sub.trans subset_union_left) (j.trans incl)) both
  rw [card_union_of_disjoint sep] at bound
  omega

/-- The two degree sums at the deleted rows, with the common pair
subtracted once. Here r, l and t are the three classes of lost contacts. -/
theorem nine {B k p t g r l u v E h : ℕ}
    (price : 109 + p + u + v + E + 2*h ≤ 92 + r + 2*t + l + g)
    (partner : 10 ≤ u + v + E + h)
    (balance : r + B + 2*k + l + t = 35) (single : g ≤ 1) (avoid : t + k ≤ 5) :
    B + 3*k + p ≤ 14 := by omega

/-- The graph here retains only the 23 nonmarks. The demand counts
loss from the four marks separately. The strict unit for one edge
comes from a degree-four deletion which cannot leave the tight 22. -/
structure Data (A : SimpleGraph V) (C O : Finset V) (w : V → ℕ) (k p : ℕ) : Prop where
  thin : Thin A (C ∪ O) 7
  disjoint : Disjoint C O
  five : C.card = 5
  rest : O.card = 18
  cap : ∀ y ∈ O, w y ≤ 3
  size : 13 ≤ links A O C + 2*k
  budget : links A O C + 3*k + p ≤ 14
  loss : (∑ y ∈ O, w y) + 6 + 2*p = links A O C + 2*k
  empty : k = 0 → Independent A C
  one : k = 1 → ∃ a ∈ C, ∃ b ∈ C, A.Adj a b ∧
    ∀ x ∈ ({a,b} : Finset V), Independent A (C.erase x) ∧ 1 ≤ (neighborsIn A O x).card
  demand : 30 + k ≤ links A O C + 2*k + 5*p + 4 + 6*k + payment A C O w

theorem impossible [Fintype V] {w : V → ℕ} {k p : ℕ} (d : Data A C O w k p) : False := by
  have lower := d.size
  have upper := d.budget
  have loss := d.loss
  have need := d.demand
  rcases (show k = 0 ∨ k = 1 by omega) with h|h
  · have small := (edge_bounds 2 (by decide)
      (cover d.thin d.disjoint (Subset.refl C) (d.empty h) (by rw [d.five]))).1
    change (O \ touched A C O).card < 6 at small
    rw [card_sdiff_of_subset (show touched A C O ⊆ O from filter_subset _ _),d.rest] at small
    have := pay A C O w d.cap
    omega
  obtain ⟨a,i,b,j,e,z⟩ := d.one h
  have hit (x) (u : x ∈ ({a,b} : Finset V)) : 10 ≤ (touched A (C.erase x) O).card := by
    have m : x ∈ C := (insert_subset i (singleton_subset_iff.mpr j)) u
    have n : (C.erase x).card + 3 = 7 := by rw [card_erase_of_mem m,d.five]
    have small := (edge_bounds 3 (by decide)
      (cover d.thin d.disjoint (erase_subset x C) (z x u).1 n)).1
    change (O \ touched A (C.erase x) O).card < 9 at small
    rw [card_sdiff_of_subset
      (show touched A (C.erase x) O ⊆ O from filter_subset _ _),d.rest] at small
    omega
  have := edge_case i j e d.thin.tf (by omega) hit (fun x u => (z x u).2) w
  omega

end Erdos151.Linked109
