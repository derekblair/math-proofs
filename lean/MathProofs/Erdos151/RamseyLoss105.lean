import MathProofs.Erdos151.RamseyHot104
import MathProofs.Erdos151.RamseyLinks

/-! Count neighbor deficits at 131 edges separately on the vertices
below eight and on their complement. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Loss105
open Parity104 Parity103

variable {A : SimpleGraph V}

def below (A : SimpleGraph V) := univ.filter fun x => deg A x < 8

theorem mem_below {x : V} : x ∈ below A ↔ deg A x < 8 := by simp [below]
theorem mem_six {x : V} : x ∈ sixes A ↔ deg A x = 6 := by simp [sixes,deg]

structure Bound (A : SimpleGraph V) : Prop where
  thin : Thin A univ 8
  mass_eq : mass A univ = 262
  minDeg : ∀ x, 6 ≤ deg A x
  few : (sixes A).card ≤ 2
  hit : ∀ x, 1 ≤ load A x
  two : ∀ x, deg A x = 8 → 2 ≤ load A x

theorem bound (h : Thin A univ 8) (m : mass A univ = 262)
    (six : CutFloor103.At A 6 168) (seven : CutFloor103.At A 7 152)
    (eight : CutFloor103.At A 8 138) : Bound A := by
  obtain ⟨none,few⟩ := Parity104.degrees h m six seven eight
  have lower (x : V) : 6 ≤ deg A x := by
    by_contra! small
    have i : x ∈ low A := mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ small⟩
    exact (notMem_empty x) (card_eq_zero.mp none ▸ i)
  refine ⟨h,m,lower,few,?_,?_⟩
  · intro x
    have top : deg A x ≤ 8 := h.deg (mem_univ x)
    have := lower x
    have := Parity104.split h x
    have f : deg A x = 6 → 168 ≤ mass A (dual A univ x) := six x
    have g : deg A x = 7 → 152 ≤ mass A (dual A univ x) := seven x
    have k : deg A x = 8 → 138 ≤ mass A (dual A univ x) := eight x
    omega
  intro x d
  have := Parity104.split h x
  have := eight x d
  omega

theorem Bound.neighbor (h : Bound A) (x : V) : 1 ≤ (neighborsIn A (below A) x).card := by
  by_contra! small
  have zero (y) (i : y ∈ neighborsIn A univ x) : loss A y = 0 := by
    by_contra ne
    have j : y ∈ below A := mem_below.mpr (by change 8 - deg A y ≠ 0 at ne; omega)
    have k : y ∈ neighborsIn A (below A) x := mem_neighbors.mpr ⟨j,(mem_neighbors.mp i).2⟩
    have := card_pos.mpr (show (neighborsIn A (below A) x).Nonempty from ⟨y,k⟩)
    omega
  have t := h.hit x
  unfold load at t
  rw [sum_eq_zero zero] at t
  omega

theorem Bound.charge (h : Bound A) (U : Finset V) : U.card ≤ links A U (below A) := by
  simpa only [sum_const,smul_eq_mul,mul_one,links] using
    sum_le_sum (s := U) (fun x _ => h.neighbor x)

theorem Bound.inside (h : Bound A) :
    (∑ x ∈ below A, load A x) = mass A (below A) + links A (sixes A) (below A) := by
  have eq (x : V) (i : x ∈ below A) : loss A x = 1 + (if x ∈ sixes A then 1 else 0) := by
    have := mem_below.mp i
    have := h.minDeg x
    change 8 - deg A x = _
    simp only [mem_six]
    split <;> omega
  have line (x : V) : load A x =
      (neighborsIn A (below A) x).card + (neighborsIn A (sixes A) x).card := by
    have one (T : Finset V) :
        (neighborsIn A T x).card = ∑ y ∈ neighborsIn A univ x, if y ∈ T then 1 else 0 := by
      rw [← card_filter,filter_mem_eq_inter]
      congr 1
      ext y
      simp [mem_neighbors,and_comm]
    rw [one,one,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases j : y ∈ below A
    · rw [ite_eq_left j,eq y j]
    have no : y ∉ sixes A := fun t => j (mem_below.mpr (by rw [mem_six.mp t]; decide))
    have := mt mem_below.mpr j
    rw [ite_eq_right j,ite_eq_right no]
    change 8 - deg A y = _
    omega
  simp_rw [line]
  rw [sum_add_distrib,links_flip A (sixes A)]
  rfl

set_option maxHeartbeats 1200000 in
theorem Bound.budget (h : Bound A) :
    let T := below A
    let b := (sixes A).card
    let k := links A (sixes A) T
    mass A T + k + 4*b ≤ 22 ∧ b ≤ k ∧ k+10 ≤ mass A T + 2*b := by
  have eq (x : V) (_ : x ∈ univ) :
      (deg A x + (if x ∈ below A then 1 else 0) + (if x ∈ sixes A then 1 else 0) = 8) ∧
      (deg A x * loss A x + 7*deg A x + 2*(if x ∈ sixes A then 1 else 0) = 56) := by
    have := h.minDeg x
    have top : deg A x ≤ 8 := h.thin.deg (mem_univ x)
    change _ ∧ deg A x * (8 - deg A x) + _ + _ = _
    simp only [mem_below,mem_six]
    rcases (show deg A x = 6 ∨ deg A x = 7 ∨ deg A x = 8 by omega) with e|e|e <;>
      rw [e] <;> decide
  have tot : ∑ x, deg A x = 262 := h.mass_eq
  have n := sum_congr (s₁ := univ) rfl (fun x i => (eq x i).1)
  have u := sum_congr (s₁ := univ) rfl (fun x i => (eq x i).2)
  simp only [sum_add_distrib,← mul_sum,tot,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at n u
  rw [← count] at u
  have outside := sum_le_sum (s := univ \ below A) fun x i => h.two x (by
    have := mt mem_below.mpr (mem_sdiff.mp i).2
    have top : deg A x ≤ 8 := h.thin.deg (mem_univ x)
    omega)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin] at outside
  have balance := sum_sdiff (f := load A) (subset_univ (below A))
  rw [h.inside] at balance
  change (∑ x, load A x) + _ + _ = _ at u
  have sub : sixes A ⊆ below A := fun _ i => mem_below.mpr (by rw [mem_six.mp i]; decide)
  have rest := h.charge (below A \ sixes A)
  rw [card_sdiff_of_subset sub] at rest
  have add := links_add (G := A) (U := below A)
    (show Disjoint (below A \ sixes A) (sixes A) from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_self] at add
  have := h.charge (sixes A)
  dsimp only
  omega

end Erdos151.Loss105
