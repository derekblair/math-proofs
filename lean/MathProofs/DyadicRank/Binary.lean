import MathProofs.DyadicRank.Paths
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! Binary tags and Walsh evaluation. Distinct binary columns need at
most 2^rank labels. This is independent of rational rank. -/
noncomputable section
namespace DyadicRank.Binary
open Finset Matrix

abbrev Bit := ZMod 2
abbrev Tag (d : ℕ) := Fin d → Bit

def parity {d : ℕ} (x y : Tag d) := ∑ i, x i * y i

theorem tags {L R : Type} [Fintype L] [Fintype R] (M : Matrix L R Bit) :
    ∃ a : L → Tag M.rank, ∃ b : R → Tag M.rank, ∀ x y, M x y = parity (a x) (b y) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  let S := Submodule.span Bit (Set.range M.col)
  let e := Module.finBasis Bit S
  let c : R → S := fun y => ⟨M.col y, Submodule.subset_span ⟨y, rfl⟩⟩
  refine ⟨fun x i => (e i).val x, fun y i => e.repr (c y) i, fun x y => ?_⟩
  have h := congrArg (fun z : S => z.val x) (e.sum_repr (c y))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul] at h
  simp_rw [mul_comm ((e.repr (c y)) _) _] at h
  exact h.symm

theorem occupied {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (M : Matrix L R Bit) :
    (univ.image M.row).card ≤ 2^M.rank ∧ (univ.image M.col).card ≤ 2^M.rank := by
  obtain ⟨a,b,h⟩ := tags M
  have hc : Fintype.card (Tag M.rank) = 2^M.rank := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hr : M.row = (fun t y => parity t (b y)) ∘ a := by
    funext x y
    exact h x y
  have ht : M.col = (fun t x => parity (a x) t) ∘ b := by
    funext y x
    exact h x y
  rw [hr, ht, ← image_image, ← image_image]
  exact ⟨card_image_le.trans ((card_le_univ _).trans_eq hc),
    card_image_le.trans ((card_le_univ _).trans_eq hc)⟩

def sign (u : Bit) : ℤ := if u = 0 then 1 else -1

private theorem sign_add : ∀ u v : Bit, sign (u+v) = sign u * sign v := by decide

private theorem sum_two (f : Bit → ℤ) : ∑ i, f i = f 0 + f 1 := by
  have he : (univ : Finset Bit) = {0,1} := by decide
  rw [he, sum_pair (by decide)]

/-- Two transforms on the slices, then one butterfly per tail. -/
def walsh : (d : ℕ) → (Tag d → ℤ) → Tag d → ℤ
  | 0, H, y => H y
  | d+1, H, y =>
    let u := walsh d (fun t => H (Fin.cons 0 t)) (fun i => y i.succ)
    let v := walsh d (fun t => H (Fin.cons 1 t)) (fun i => y i.succ)
    if y 0 = 0 then u + v else u - v

theorem walsh_eq (d : ℕ) (H : Tag d → ℤ) (y : Tag d) :
    walsh d H y = ∑ t, H t * sign (parity t y) := by
  induction d with
  | zero =>
    rw [walsh, Fintype.sum_unique]
    simp [parity, sign]
    exact congrArg H (Subsingleton.elim _ _)
  | succ d ih =>
    let z : Tag d := fun i => y i.succ
    have he (u : Bit) (t : Tag d) :
        parity (Fin.cons u t) y = u * y 0 + parity t z := by
      rw [parity, Fin.sum_univ_succ]
      simp [parity, z]
    have hs (F : Tag (d+1) → ℤ) :
        (∑ t, F t) = ∑ u, ∑ t : Tag d, F (Fin.cons u t) := by
      rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bit)).sum_comp F, Fintype.sum_prod_type]
      rfl
    rw [walsh, hs, sum_two]
    simp_rw [he, sign_add, zero_mul, one_mul, ih]
    by_cases hy : y 0 = 0
    · simp [hy, sign, z]
    · simp only [ite_eq_right hy, show sign 0 = 1 by decide, show sign (y 0) = -1 by simp [sign, hy],
        z, one_mul, neg_one_mul, mul_neg, sum_neg_distrib, sub_eq_add_neg]

/-- Arithmetic cost when both subtransforms are stored once. -/
def work : ℕ → ℕ
  | 0 => 0
  | d+1 => 2 * work d + 2 * 2^d

theorem work_eq (d : ℕ) : work d = d * 2^d := by
  induction d with
  | zero => simp [work]
  | succ d ih => rw [work, ih, pow_succ]; ring

def hist {I : Type} {d : ℕ} (s : Finset I) (a : I → Tag d) (w : I → ℤ) (t : Tag d) :=
  ∑ i ∈ s with a i = t, w i

/-- The input weights can be a row of X or an oriented-edge histogram.
The equality itself certifies exact division by two. -/
theorem eval_hist {I : Type} {d : ℕ} (s : Finset I) (a : I → Tag d) (w : I → ℤ) (y : Tag d) :
    (∑ i ∈ s, w i) - walsh d (hist s a w) y =
      2 * ∑ i ∈ s, w i * if parity (a i) y = 0 then 0 else 1 := by
  have h : (s : Set I).MapsTo a (univ : Finset (Tag d)) := fun _ _ => mem_univ _
  rw [walsh_eq]
  simp only [hist, sum_mul]
  have he : ∀ t, (∑ i ∈ s with a i = t, w i * sign (parity t y)) =
      ∑ i ∈ s with a i = t, w i * sign (parity (a i) y) := by
    intro t
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [he]
  rw [sum_fiberwise_of_maps_to h, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold sign
  split <;> ring

end DyadicRank.Binary
