import MathProofs.DyadicRank.Discovery
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Balanced parallel-path contraction. Outer sums index actual ranks,
so there is no need to pad singular blocks or to assume nonzero weights. -/
noncomputable section
namespace DyadicRank
open Finset Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

structure Factors (M : Mat V) where
  row : V → Fin M.rank → ℚ
  col : V → Fin M.rank → ℚ
  exact_entry : ∀ x y, M x y = ∑ i, row x i * col y i

omit [Fintype V] [DecidableEq V] in
private theorem decode_fin (ts : List (Term V)) {n : ℕ} (h : ts.length = n) (x y : V) :
    decode ts x y = ∑ i : Fin n,
      (ts.get (Fin.cast h.symm i)).1 x * (ts.get (Fin.cast h.symm i)).2 y := by
  subst n
  rw [← Fin.sum_ofFn]
  simpa only [decode, List.ofFn_get, Function.comp_def, Fin.cast_refl, id_eq] using
    congrArg List.sum (List.map_ofFn (f := ts.get) (g := fun t : Term V => t.1 x * t.2 y))

/-- The dependent type records the discovered length. The algorithm itself
only reads the entries in the given order. -/
def factors (o : Order V) (M : Mat V) : Factors M :=
  let h := (recover_spec o M).1
  let f := fun i => (recover o M).get (Fin.cast h.symm i)
  ⟨fun x i => (f i).1 x, fun y i => (f i).2 y,
    fun x y => ((recover_spec o M).2 x y).symm.trans (decode_fin _ h x y)⟩

omit [DecidableEq V] in
theorem factor_exists (M : Mat V) :
    ∃ U W : V → Fin M.rank → ℚ, ∀ x y, M x y = ∑ i, U x i * W y i := by
  classical
  let o : Order V := ⟨univ.toList, nodup_toList _, toList_toFinset _⟩
  exact ⟨_, _, (factors o M).exact_entry⟩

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

def rows (o : Order V) (ms : List (Mat V)) (s t : Finset V) (x : V) (a : Coord ms s t) : ℚ :=
  ∏ i, (factors o (cut (ms.get i) s t)).row x (a i)

def cols (o : Order V) (ms : List (Mat V)) (s t : Finset V) (y : V) (a : Coord ms s t) : ℚ :=
  ∏ i, (factors o (cut (ms.get i) s t)).col y (a i)

def entries (ms : List (Mat V)) (x y : V) : ℚ := (ms.map fun M => M x y).prod

theorem expand (o : Order V) (ms : List (Mat V)) {s t : Finset V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ t) :
    entries ms x y = ∑ a : Coord ms s t, rows o ms s t x a * cols o ms s t y a := by
  calc
    entries ms x y = ∏ i, ms.get i x y := by
      unfold entries
      rw [← Fin.prod_ofFn]
      exact congrArg List.prod
        (show ms.map (fun M => M x y) = List.ofFn (fun i => ms.get i x y) by
          simpa only [List.ofFn_get, Function.comp_def] using
            (List.map_ofFn (f := ms.get) (g := fun M : Mat V => M x y)))
    _ = ∏ i, ∑ a, (factors o (cut (ms.get i) s t)).row x a *
        (factors o (cut (ms.get i) s t)).col y a := by
      apply prod_congr rfl
      intro i _
      exact (cut_apply _ hx hy).symm.trans ((factors o _).exact_entry x y)
    _ = _ := by
      rw [Fintype.prod_sum]
      simp only [rows, cols, prod_mul_distrib]

section
variable {I J R : Type} [CommRing R] [Fintype I] [Fintype J]

def moment (s : Finset V) (z : V → R) (F : V → I → R) (H : V → J → R)
    (i : I) (j : J) : R := ∑ x ∈ s, z x * F x i * H x j

omit [Fintype V] [DecidableEq V] in
/-- Two weighted moments, paired entry for entry. -/
theorem contract (s t : Finset V) (u v : V → R)
    (F G : V → I → R) (H K : V → J → R) :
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

def grouped (o : Order V) (a b : List (Mat V)) (s t : Finset V) (u v : V → ℚ) : ℚ :=
  ∑ i, ∑ j, moment s u (rows o a s t) (rows o b s t) i j *
    moment t v (cols o a s t) (cols o b s t) i j

theorem grouped_eq (o : Order V) (a b : List (Mat V)) (s t : Finset V) (u v : V → ℚ) :
    grouped o a b s t u v = ∑ x ∈ s, ∑ y ∈ t, u x * v y * entries (a ++ b) x y := by
  rw [grouped, contract]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [← expand o a hx hy, ← expand o b hx hy]
  simp only [entries, List.map_append, List.prod_append]

def balanced (o : Order V) (ms : List (Mat V)) (s t : Finset V) (u v : V → ℚ) : ℚ :=
  grouped o (ms.take (ms.length / 2)) (ms.drop (ms.length / 2)) s t u v

theorem balanced_eq (o : Order V) (ms : List (Mat V)) (s t : Finset V) (u v : V → ℚ) :
    balanced o ms s t u v = ∑ x ∈ s, ∑ y ∈ t, u x * v y * entries ms x y := by
  rw [balanced, grouped_eq, List.take_append_drop]

end DyadicRank
