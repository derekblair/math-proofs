import MathProofs.Erdos151.RamseyEdges

/-! Closed deletions from 27 vertices at independence cap seven.
The numbered covers and row searches enter only through exclusions
of specified pairs of degree and remaining edge count. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Windows109

variable {V : Type*} {A : SimpleGraph V} {S M : Finset V}

/-- The three starting edge floors at orders 21, 20 and 19. -/
def starts (d c : ℕ) : Prop :=
  (d = 5 → 51 ≤ c) ∧ (d = 6 → 44 ≤ c) ∧ (d = 7 → 37 ≤ c)

def seven (d c : ℕ) : Prop :=
  (d = 5 ∧ c = 51) ∨ (d = 6 ∧ 44 ≤ c ∧ c ≤ 46) ∨ (d = 7 ∧ 37 ≤ c ∧ c ≤ 39)

def eight (d c : ℕ) : Prop := seven d c ∨ (d = 5 ∧ c = 52)

/-- Restrict the input to cuts in the indicated set of vertices. -/
def Cuts (A : SimpleGraph V) (S T : Finset V) (p : ℕ → ℕ → Prop) : Prop :=
  ∀ x ∈ T, ∀ c : ℕ, mass A (dual A S x) = 2*c → p (neighborsIn A S x).card c

private theorem price {d c : ℕ} (cap : d ≤ 7) (rough : 168 ≤ 2*c + 14*d)
    (low : starts d c) (out : ¬ seven d c) :
    12*d + 94 ≤ 2*c + 2*(d*d) := by
  unfold starts at low
  unfold seven at out
  interval_cases d <;> omega

/-- Below degree five the degree cap alone gives the line. -/
theorem no84 [Fintype V] (h : Thin A S 7) (n : S.card = 27)
    (m : mass A S = 168) (low : Cuts A S S starts)
    (out : Cuts A S S (fun d c => ¬ seven d c)) : False := by
  have bound : S.card * 94 ≤ (S.card - 12) * mass A S := by
    apply h.line_bound
    intro x i
    obtain ⟨c,eq⟩ := mass_even A (dual A S x)
    have split := h.mass_split i
    have top := h.rowsum_le x
    rw [eq]
    exact price (c := c) (h.deg i) (by omega) (low x i c eq) (out x i c eq)
  rw [n,m] at bound
  omega

theorem floor85 [Fintype V] (h : Thin A S 7) (n : S.card = 27)
    (old : 168 ≤ mass A S)
    (inputs : mass A S = 168 → Cuts A S S starts ∧ Cuts A S S (fun d c => ¬ seven d c)) :
    170 ≤ mass A S := by
  obtain ⟨_,eq⟩ := mass_even A S
  by_contra! small
  have m : mass A S = 168 := by omega
  exact no84 h n m (inputs m).1 (inputs m).2

def loss (A : SimpleGraph V) (S : Finset V) (x : V) :=
  7 - (neighborsIn A S x).card

def load (A : SimpleGraph V) (S : Finset V) (x : V) :=
  ∑ y ∈ neighborsIn A S x, loss A S y

set_option maxHeartbeats 800000 in
private theorem need [Fintype V] (h : Thin A S 7) (m : mass A S = 170)
    (low : Cuts A S (S \ M) starts) (out : Cuts A S (S \ M) (fun d c => ¬ eight d c))
    (small : ∀ x ∈ S \ M, 4 ≤ (neighborsIn A S x).card ∧
      ((neighborsIn A S x).card = 4 → 122 ≤ mass A (dual A S x)))
    (x : V) (i : x ∈ S \ M) :
    4 ≤ load A S x + (if (neighborsIn A S x).card = 5 then 1 else 0) := by
  have each (y) (j : y ∈ neighborsIn A S x) :
      loss A S y + (neighborsIn A S y).card = 7 :=
    Nat.sub_add_cancel (h.deg (mem_neighbors.mp j).1)
  have t := sum_congr (s₁ := neighborsIn A S x) rfl each
  rw [sum_add_distrib,sum_const,smul_eq_mul] at t
  change load A S x + rowsum A S x = (neighborsIn A S x).card * 7 at t
  have split := h.mass_split (mem_sdiff.mp i).1
  have cap := h.deg (mem_sdiff.mp i).1
  obtain ⟨c,eq⟩ := mass_even A (dual A S x)
  have a := low x i c eq
  have b := out x i c eq
  have r := small x i
  unfold starts at a
  unfold eight seven at b
  split <;> omega

private theorem reverse (sub : M ⊆ S)
    (full : ∀ y ∈ M, (neighborsIn A S y).card = 7) :
    ∑ x ∈ S \ M, load A S x =
      ∑ y ∈ S \ M, (neighborsIn A (S \ M) y).card * loss A S y := by
  have split := sum_sdiff (f := fun y => (neighborsIn A (S \ M) y).card * loss A S y) sub
  have zero : ∑ y ∈ M, (neighborsIn A (S \ M) y).card * loss A S y = 0 := by
    apply sum_eq_zero
    intro y i
    simp [loss,full y i]
  rw [zero,add_zero] at split
  rw [split]
  simp only [load,neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x, A.Adj x y ↔ A.Adj y x from fun x => A.adj_comm x y]
  rw [← sum_filter,sum_const,smul_eq_mul]

private theorem rate : ∀ d ≤ 7, ∀ t ≤ d,
    (d-t)*(7-d) + (if d = 5 then 1 else 0) + (if t = 2 then 7-d else 0) ≤
      5*(7-d) + (if t = 0 then 1 else 0) := by
  decide +kernel

/-- The marked-neighbor count need not be bounded by two. -/
private theorem point (h : Thin A S 7) (sub : M ⊆ S) (y : V) (i : y ∈ S \ M) :
    (neighborsIn A (S \ M) y).card * loss A S y +
        (if (neighborsIn A S y).card = 5 then 1 else 0) +
        (if (neighborsIn A M y).card = 2 then loss A S y else 0) ≤
      5 * loss A S y + (if (neighborsIn A M y).card = 0 then 1 else 0) := by
  have inc : neighborsIn A M y ⊆ neighborsIn A S y := filter_subset_filter _ sub
  have eq : neighborsIn A (S \ M) y = neighborsIn A S y \ neighborsIn A M y := by
    ext z
    simp only [mem_neighbors,mem_sdiff]
    tauto
  have a := card_sdiff_add_card_eq_card inc
  rw [eq,show (neighborsIn A S y \ neighborsIn A M y).card =
    (neighborsIn A S y).card - (neighborsIn A M y).card by omega]
  exact rate _ (h.deg (mem_sdiff.mp i).1) _ (card_le_card inc)

def group (A : SimpleGraph V) (S M : Finset V) (t : ℕ) :=
  (S \ M).filter fun y => (neighborsIn A M y).card = t

/-- With four marks of degree seven the total loss on doubles is at
most three plus the blank count. The eight cut exclusions are required
only away from the marks. There we also assume minimum degree four
and the 61-edge floor after a degree-four deletion. -/
theorem marked [Fintype V] (h : Thin A S 7) (n : S.card = 27) (m : mass A S = 170)
    (sub : M ⊆ S) (four : M.card = 4) (full : ∀ y ∈ M, (neighborsIn A S y).card = 7)
    (low : Cuts A S (S \ M) starts) (out : Cuts A S (S \ M) (fun d c => ¬ eight d c))
    (small : ∀ x ∈ S \ M, 4 ≤ (neighborsIn A S x).card ∧
      ((neighborsIn A S x).card = 4 → 122 ≤ mass A (dual A S x))) :
    (∑ y ∈ group A S M 2, loss A S y) ≤ 3 + (group A S M 0).card := by
  have each (y) (i : y ∈ S) : loss A S y + (neighborsIn A S y).card = 7 :=
    Nat.sub_add_cancel (h.deg i)
  have total := sum_congr (s₁ := S) rfl each
  rw [sum_add_distrib,sum_const,smul_eq_mul,n] at total
  have bank := sum_le_sum_of_subset (f := loss A S) (show S \ M ⊆ S from sdiff_subset)
  have size := card_sdiff_add_card_eq_card sub
  have lower := sum_le_sum (need h m low out small)
  rw [sum_const,smul_eq_mul,sum_add_distrib,reverse sub full] at lower
  have upper := sum_le_sum (point h sub)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at upper
  unfold mass at m
  unfold group
  rw [sum_filter,card_filter]
  omega

end Erdos151.Windows109
