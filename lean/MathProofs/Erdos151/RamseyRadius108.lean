import MathProofs.Erdos151.RamseyFew107

/-! At 131 edges a six needs more than the two units available if
every seven leaves at least 77 and every eight leaves at least 69.
No enumeration or lower bound at a six enters this implication. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Radius108
open Parity104 Parity103

variable {A : SimpleGraph V} {x : V}

def expense (A : SimpleGraph V) (x : V) :=
  load A x + loss A x * (loss A x - 1) - 2

/-- The second term pays the correction from reversing the load sum. -/
theorem total (h : Thin A univ 8) (m : mass A univ = 262)
    (need : ∀ y, 7 ≤ deg A y → 2 ≤ load A y) :
    ∑ y, expense A y = 2 := by
  have line : ∀ d ≤ 8, d * (8-d) + (8-d) * ((8-d)-1) = 7 * (8-d) := by decide
  have each (y : V) (i : y ∈ univ) :
      deg A y * loss A y + loss A y * (loss A y - 1) = 7 * loss A y :=
    line _ (h.deg i)
  have t := sum_congr (s₁ := univ) rfl each
  rw [sum_add_distrib,← count,← mul_sum,Few107.bank h m] at t
  have cost (y : V) (_ : y ∈ univ) :
      expense A y + 2 = load A y + loss A y * (loss A y - 1) := by
    unfold expense
    apply Nat.sub_add_cancel
    by_cases large : 7 ≤ deg A y
    · exact (need y large).trans (Nat.le_add_right _ _)
    have q : 2 ≤ loss A y := by change 2 ≤ 8 - deg A y; omega
    have prod := Nat.mul_le_mul q (show 1 ≤ loss A y - 1 by omega)
    omega
  have u := sum_congr (s₁ := univ) rfl cost
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib] at u
  unfold load at u
  omega

theorem minimum (all : ∑ y, expense A y = 2) (x : V) : 6 ≤ deg A x := by
  by_contra! small
  have q : 3 ≤ loss A x := by change 3 ≤ 8 - deg A x; omega
  have prod := Nat.mul_le_mul q (show 2 ≤ loss A x - 1 by omega)
  have u := single_le_sum (f := expense A) (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [all] at u
  unfold expense at u
  omega

/-- Low vertices at distance greater than two. -/
def remote (A : SimpleGraph V) (x : V) :=
  (distant A univ x).filter fun z => deg A z < 8

def isolates (A : SimpleGraph V) (F : Finset V) :=
  F.filter fun z => neighborsIn A F z = ∅

theorem slots {F : Finset V} (h : Thin A F 2) :
    F.card + (isolates A F).card ≤ 5 := by
  have sub : isolates A F ⊆ F := filter_subset _ _
  have free : Independent A (isolates A F) := by
    intro y z i j e
    have m : z ∈ neighborsIn A F y := mem_neighbors.mpr ⟨sub j,e⟩
    rw [(mem_filter.mp i).2] at m
    exact notMem_empty _ m
  have bound := h.cap _ sub free
  by_cases yes : (isolates A F).Nonempty
  · obtain ⟨y,i⟩ := yes
    have size := (edge_bounds 1 (by decide) (h.away (sub i))).1
    change (dual A F y).card < 3 at size
    have room := dual_size (G := A) (sub i)
    rw [(mem_filter.mp i).2,card_empty] at room
    omega
  have size := (edge_bounds 2 (by decide) h).1
  change F.card < 6 at size
  rw [not_nonempty_iff_eq_empty.mp yes,card_empty]
  omega

theorem far_cost (h : Thin A univ 8) (all : ∑ y, expense A y = 2)
    (six : deg A x = 6) :
    (∑ z ∈ remote A x, loss A z) ≤ 5 + ∑ z ∈ remote A x, expense A z := by
  let F := remote A x
  have cap : Thin A F 2 :=
    (h.distant_cap (mem_univ x) six (show 8 = 2 + 6 by decide)).restrict (filter_subset _ _)
  have line (z) (i : z ∈ F) :
      loss A z ≤ 1 + (if z ∈ isolates A F then 1 else 0) + expense A z := by
    have q : loss A z ≤ 2 := by
      have := minimum all z
      change 8 - deg A z ≤ 2
      omega
    split
    · omega
    next no =>
      by_cases low : loss A z ≤ 1
      · omega
      have ne : neighborsIn A F z ≠ ∅ := fun eq => no (mem_filter.mpr ⟨i,eq⟩)
      obtain ⟨y,j⟩ := nonempty_iff_ne_empty.mpr ne
      obtain ⟨m,e⟩ := mem_neighbors.mp j
      have one : 1 ≤ loss A y := by
        have lt : deg A y < 8 := (mem_filter.mp m).2
        change 1 ≤ 8 - deg A y
        omega
      have hit : 1 ≤ load A z :=
        one.trans (single_le_sum (f := loss A) (fun _ _ => Nat.zero_le _)
          (show y ∈ neighborsIn A univ z from mem_neighbors.mpr ⟨mem_univ _,e⟩))
      unfold expense
      rw [show loss A z = 2 by omega]
      omega
  have t := sum_le_sum line
  have sub : isolates A F ⊆ F := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub] at t
  exact t.trans (Nat.add_le_add_right (slots cap) _)

/-- Every other nonneighbor with positive loss has a common neighbor
with x. The two units from x itself do not pay for such contacts. -/
theorem near_cost (A : SimpleGraph V) {x : V} (six : deg A x = 6) :
    (∑ z ∈ dual A univ x \ remote A x, loss A z) ≤
      ∑ y ∈ neighborsIn A univ x, expense A y := by
  let R := dual A univ x \ remote A x
  let N := neighborsIn A univ x
  have hit (z) (i : z ∈ R) : loss A z ≤ ∑ _y ∈ neighborsIn A N z, loss A z := by
    rw [sum_const,smul_eq_mul]
    by_cases zero : loss A z = 0
    · simp [zero]
    have pos : 1 ≤ (neighborsIn A N z).card := by
      by_contra! small
      have k : z ∈ distant A univ x :=
        mem_filter.mpr ⟨(mem_sdiff.mp i).1,by change (neighborsIn A N z).card = 0; omega⟩
      have lt : deg A z < 8 := by change 8 - deg A z ≠ 0 at zero; omega
      exact (mem_sdiff.mp i).2 (mem_filter.mpr ⟨k,lt⟩)
    exact Nat.le_mul_of_pos_left _ pos
  have reverse : (∑ z ∈ R, ∑ _y ∈ neighborsIn A N z, loss A z) =
      ∑ y ∈ N, ∑ z ∈ neighborsIn A R y, loss A z := by
    simp only [neighborsIn,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    rw [A.adj_comm z y]
  have pay (y) (i : y ∈ N) :
      (∑ z ∈ neighborsIn A R y, loss A z) ≤ expense A y := by
    have present : x ∈ neighborsIn A univ y :=
      mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp i).2.symm⟩
    have sub : neighborsIn A R y ⊆ (neighborsIn A univ y).erase x := by
      intro z j
      obtain ⟨m,e⟩ := mem_neighbors.mp j
      exact mem_erase.mpr ⟨(mem_dual.mp (mem_sdiff.mp m).1).2.1,mem_neighbors.mpr ⟨mem_univ _,e⟩⟩
    have eq := add_sum_erase _ (loss A) present
    have two : loss A x = 2 := by change 8 - deg A x = 2; omega
    have t := sum_le_sum_of_subset (f := loss A) sub
    unfold expense load
    rw [← eq,two]
    apply t.trans
    omega
  exact (sum_le_sum hit).trans (reverse.le.trans (sum_le_sum pay))

theorem no_six (h : Thin A univ 8) (m : mass A univ = 262)
    (all : ∑ y, expense A y = 2) (six : deg A x = 6) : False := by
  have outer : remote A x ⊆ dual A univ x :=
    (show remote A x ⊆ distant A univ x from filter_subset _ _).trans (filter_subset _ _)
  have sub := insert_subset (mem_univ x)
    (show neighborsIn A univ x ⊆ univ from filter_subset _ _)
  have out : x ∉ neighborsIn A univ x := fun i => (mem_neighbors.mp i).2.ne rfl
  have eq (f : V → ℕ) :
      (∑ z ∈ dual A univ x, f z) + (f x + ∑ z ∈ neighborsIn A univ x, f z) =
        ∑ z, f z := by
    have t := sum_sdiff (f := f) sub
    have split : univ \ insert x (neighborsIn A univ x) = dual A univ x := by
      ext z
      simp [mem_neighbors,mem_dual]
    rw [sum_insert out,split] at t
    exact t
  have q := eq (loss A)
  rw [Few107.bank h m] at q
  have e := eq (expense A)
  rw [all] at e
  have two : loss A x = 2 := by change 8 - deg A x = 2; omega
  have paid : expense A x = ∑ y ∈ neighborsIn A univ x, loss A y := by
    unfold expense load
    rw [two]
    omega
  have cut := sum_sdiff (f := loss A) outer
  have mono := sum_le_sum_of_subset (f := expense A) outer
  have far := far_cost h all six
  have near := near_cost A six
  have bill : (∑ z ∈ dual A univ x, loss A z) ≤
      (∑ y ∈ neighborsIn A univ x, expense A y) + (5 + ∑ z ∈ dual A univ x, expense A z) := by
    rw [← cut]
    exact add_le_add near (far.trans (add_le_add le_rfl mono))
  rw [two,← paid] at q
  omega

theorem seven (h : Thin A univ 8) (m : mass A univ = 262)
    (sevenCut : CutFloor103.At A 7 154) (eightCut : CutFloor103.At A 8 138) :
    ∀ x, 7 ≤ deg A x := by
  have need (y) (lo : 7 ≤ deg A y) : 2 ≤ load A y := by
    have top : deg A y ≤ 8 := h.deg (mem_univ y)
    have := Parity104.split h y
    have a : deg A y = 7 → 154 ≤ mass A (dual A univ y) := sevenCut y
    have b : deg A y = 8 → 138 ≤ mass A (dual A univ y) := eightCut y
    omega
  have all := total h m need
  intro x
  have := minimum all x
  by_contra! small
  exact no_six h m all (x := x) (by omega)

end Erdos151.Radius108
