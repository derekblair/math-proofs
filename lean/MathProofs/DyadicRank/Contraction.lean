import MathProofs.DyadicRank.Cuts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Balanced parallel-path contraction. Outer sums index actual ranks,
so there is no need to pad singular blocks or to assume nonzero weights. -/
noncomputable section
namespace DyadicRank
open Finset Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Rank-many coordinates obtained from a basis of the column space.
This assertion concerns existence, with no cost assigned to choosing the basis. -/
theorem factor_exists (M : Mat V) :
    ∃ U W : V → Fin M.rank → ℚ, ∀ x y, M x y = ∑ i, U x i * W y i := by
  rw [Matrix.rank_eq_finrank_span_cols]
  let S := Submodule.span ℚ (Set.range M.col)
  let b := Module.finBasis ℚ S
  let c : V → S := fun y => ⟨M.col y, Submodule.subset_span ⟨y, rfl⟩⟩
  refine ⟨fun x i => (b i).val x, fun y i => b.repr (c y) i, fun x y => ?_⟩
  have h := congrArg (fun z : S => z.val x) (b.sum_repr (c y))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul] at h
  simp_rw [mul_comm ((b.repr (c y)) _) _] at h
  exact h.symm

structure Factors (M : Mat V) where
  row : V → Fin M.rank → ℚ
  col : V → Fin M.rank → ℚ
  exact_entry : ∀ x y, M x y = ∑ i, row x i * col y i

def factors (M : Mat V) : Factors M :=
  ⟨(factor_exists M).choose, (factor_exists M).choose_spec.choose,
    (factor_exists M).choose_spec.choose_spec⟩

abbrev Coord (ms : List (Mat V)) (s t : Finset V) :=
  (i : Fin ms.length) → Fin (cut (ms.get i) s t).rank

theorem coord_bound (ms : List (Mat V)) (s t : Finset V) (r : ℕ)
    (h : ∀ M ∈ ms, (cut M s t).rank ≤ r) :
    Fintype.card (Coord ms s t) ≤ r ^ ms.length := by
  unfold Coord
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _i : Fin ms.length, r :=
      Finset.prod_le_prod (fun i _ => h _ (List.get_mem _ i))
    _ = _ := by simp

def rows (ms : List (Mat V)) (s t : Finset V) (x : V) (a : Coord ms s t) : ℚ :=
  ∏ i, (factors (cut (ms.get i) s t)).row x (a i)

def cols (ms : List (Mat V)) (s t : Finset V) (y : V) (a : Coord ms s t) : ℚ :=
  ∏ i, (factors (cut (ms.get i) s t)).col y (a i)

def entries (ms : List (Mat V)) (x y : V) : ℚ := (ms.map fun M => M x y).prod

theorem expand (ms : List (Mat V)) {s t : Finset V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ t) :
    entries ms x y = ∑ a : Coord ms s t, rows ms s t x a * cols ms s t y a := by
  calc
    entries ms x y = ∏ i, ms.get i x y := by
      unfold entries
      rw [← Fin.prod_ofFn]
      exact congrArg List.prod
        (show ms.map (fun M => M x y) = List.ofFn (fun i => ms.get i x y) by
          simpa only [List.ofFn_get, Function.comp_def] using
            (List.map_ofFn (f := ms.get) (g := fun M : Mat V => M x y)))
    _ = ∏ i, ∑ a, (factors (cut (ms.get i) s t)).row x a *
        (factors (cut (ms.get i) s t)).col y a := by
      apply prod_congr rfl
      intro i _
      exact (cut_apply _ hx hy).symm.trans ((factors _).exact_entry x y)
    _ = _ := by
      rw [Fintype.prod_sum]
      simp only [rows, cols, prod_mul_distrib]

section
variable {I J : Type} [Fintype I] [Fintype J]

def moment (s : Finset V) (z : V → ℚ) (F : V → I → ℚ) (H : V → J → ℚ)
    (i : I) (j : J) : ℚ := ∑ x ∈ s, z x * F x i * H x j

omit [Fintype V] [DecidableEq V] in
/-- Two weighted moments, paired entry for entry. -/
theorem contract (s t : Finset V) (u v : V → ℚ)
    (F G : V → I → ℚ) (H K : V → J → ℚ) :
    (∑ i, ∑ j, moment s u F H i j * moment t v G K i j) =
    ∑ x ∈ s, ∑ y ∈ t, u x * v y * ((∑ i, F x i * G y i) * ∑ j, H x j * K y j) := by
  unfold moment
  simp_rw [sum_mul, mul_sum]
  rw [show (∑ i, ∑ j, ∑ x ∈ s, ∑ y ∈ t,
        u x * F x i * H x j * (v y * G y i * K y j)) =
      ∑ x ∈ s, ∑ y ∈ t, ∑ i, ∑ j,
        u x * F x i * H x j * (v y * G y i * K y j) from by
    simp_rw [Finset.sum_comm (s := (univ : Finset J)) (t := s)]
    rw [sum_comm]
    simp_rw [Finset.sum_comm (s := (univ : Finset J)) (t := t),
      Finset.sum_comm (s := (univ : Finset I)) (t := t)]]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
end

def grouped (a b : List (Mat V)) (s t : Finset V) (u v : V → ℚ) : ℚ :=
  ∑ i, ∑ j, moment s u (rows a s t) (rows b s t) i j *
    moment t v (cols a s t) (cols b s t) i j

theorem grouped_eq (a b : List (Mat V)) (s t : Finset V) (u v : V → ℚ) :
    grouped a b s t u v = ∑ x ∈ s, ∑ y ∈ t, u x * v y * entries (a ++ b) x y := by
  rw [grouped, contract]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [← expand a hx hy, ← expand b hx hy]
  simp only [entries, List.map_append, List.prod_append]

def balanced (ms : List (Mat V)) (s t : Finset V) (u v : V → ℚ) : ℚ :=
  grouped (ms.take (ms.length / 2)) (ms.drop (ms.length / 2)) s t u v

theorem balanced_eq (ms : List (Mat V)) (s t : Finset V) (u v : V → ℚ) :
    balanced ms s t u v = ∑ x ∈ s, ∑ y ∈ t, u x * v y * entries ms x y := by
  rw [balanced, grouped_eq, List.take_append_drop]

end DyadicRank
