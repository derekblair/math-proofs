import MathProofs.DyadicRank.Traversal
import MathProofs.DyadicRank.Denominators

/-! Compute a signed integer parallel-path total from the shared modular
hierarchy. The magnitude promise concerns the input unary weights alone. -/
noncomputable section
namespace DyadicRank.Hier
open Finset Sparse
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Weights (V : Type) := List (V → ℤ)

def liftPath (K : Type) [CommRing K] (ws : Weights V) : List (V → K) :=
  ws.map fun w x => (w x : K)

def total (N : V → List V) (ks : List (Weights V)) (u v : V → ℤ) :=
  ∑ x, ∑ y, u x * v y * (ks.map fun ws => kernel (edge ℤ N) ws x y).prod

theorem lift_kernel (K : Type) [CommRing K] (N : V → List V) (ws : Weights V) (x y : V) :
    kernel (edge K N) (liftPath K ws) x y = ((kernel (edge ℤ N) ws x y : ℤ) : K) := by
  induction ws generalizing x with
  | nil => simp [kernel, liftPath, edge]
  | cons w ws ih =>
    rw [show liftPath K (w :: ws) = (fun i => (w i : K)) :: liftPath K ws from rfl,
      kernel, kernel, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [ih]
    simp [edge]

theorem cast_total (K : Type) [CommRing K] (N : V → List V) (ks : List (Weights V))
    (u v : V → ℤ) :
    (total N ks u v : K) = ∑ x, ∑ y, (u x : K) * (v y : K) *
      (ks.map fun ws => kernel (edge K N) (liftPath K ws) x y).prod := by
  simp [total, lift_kernel, Function.comp_def]

theorem total_parallel (o : Order V) (N : V → List V) {p : ℕ} (ws : Fin p → Weights V)
    (u v : V → ℤ) :
    (total N (List.ofFn ws) u v : ℚ) =
      parallel o (host N) (fun x => u x) (fun y => v y) (fun i => liftPath ℚ (ws i)) := by
  have e (zs : List (V → ℚ)) (x y : V) : kernel (edge ℚ N) zs x y = path (host N) zs x y := by
    induction zs generalizing x with
    | nil => rfl
    | cons z zs ih =>
      rw [kernel, path_step]
      exact sum_congr rfl fun i _ => by rw [ih]; rfl
  rw [cast_total, parallel, dyadic_eq]
  simp only [entries, List.map_ofFn, Function.comp_def, e, true_or, ite_true]

private theorem path_bound (N : V → List V) (W : ℕ) (ws : Weights V)
    (hw : ∀ w ∈ ws, ∀ i, |w i| ≤ (W : ℤ)) (x y : V) :
    |kernel (edge ℤ N) ws x y| ≤ ((Fintype.card V : ℤ)*W)^ws.length := by
  induction ws generalizing x with
  | nil => simp [kernel, edge]; split <;> norm_num
  | cons w ws ih =>
    rw [kernel, List.length_cons, pow_succ']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : V, (W:ℤ)*((Fintype.card V : ℤ)*W)^ws.length := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_mul]
        have h₁ : |edge ℤ N x i| ≤ 1 := by unfold edge; split <;> norm_num
        have h₂ := mul_le_mul h₁ (hw w (by simp) i) (abs_nonneg _) zero_le_one
        rw [one_mul] at h₂
        exact mul_le_mul h₂ (ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)) i)
          (abs_nonneg _) (by positivity)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

def roles (ks : List (Weights V)) := 2 + (ks.map List.length).sum

def masked (diag : Bool) (N : V → List V) (ks : List (Weights V)) (u v : V → ℤ) :=
  ∑ x, ∑ y, summand diag ks u v (fun ws => kernel (edge ℤ N) ws) x y

theorem masked_true (N : V → List V) (ks : List (Weights V)) (u v : V → ℤ) :
    masked true N ks u v = total N ks u v := by simp [masked, summand, total]

theorem masked_bound (diag : Bool) (N : V → List V) (ks : List (Weights V)) (u v : V → ℤ) (W : ℕ)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hw : ∀ ws ∈ ks, ∀ w ∈ ws, ∀ i, |w i| ≤ (W:ℤ)) :
    |masked diag N ks u v| ≤ ((Fintype.card V * W)^roles ks : ℕ) := by
  have h (x y : V) : |(ks.map fun ws => kernel (edge ℤ N) ws x y).prod| ≤
      ((Fintype.card V : ℤ)*W)^(ks.map List.length).sum := by
    induction ks with
    | nil => simp
    | cons ws ks ih =>
      rw [List.map_cons, List.prod_cons, abs_mul, List.map_cons, List.sum_cons, pow_add]
      exact mul_le_mul (path_bound N W ws (hw ws (by simp)) x y)
        (ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))) (abs_nonneg _) (by positivity)
  unfold masked summand
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : V, ∑ _y : V, (W:ℤ)*W*((Fintype.card V : ℤ)*W)^(ks.map List.length).sum := by
      refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro y _
      split
      case isFalse => rw [abs_zero]; positivity
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hu _) (hv _) (abs_nonneg _) (by positivity))
        (h x y) (abs_nonneg _) (by positivity)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, roles, Nat.cast_pow, Nat.cast_mul, pow_add]
      ring

theorem total_bound (N : V → List V) (ks : List (Weights V)) (u v : V → ℤ) (W : ℕ)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hw : ∀ ws ∈ ks, ∀ w ∈ ws, ∀ i, |w i| ≤ (W:ℤ)) :
    |total N ks u v| ≤ ((Fintype.card V * W)^roles ks : ℕ) := by
  rw [← masked_true]
  exact masked_bound _ _ _ _ _ _ hu hv hw

/-- The host evaluation accepts either endpoint convention. The same
code works with coefficients lifted to an arbitrary commutative ring. -/
theorem count_cast (K : Type) [CommRing K] (diag : Bool) (o : Order V) (N : V → List V)
    (a : Store V K (depth o)) (ha : Holds (edge K N) (depth o) o.vertices a)
    (R : ℕ) (ks : List (Weights V)) (u v : V → ℤ) :
    count R diag (ks.map (liftPath K)) (fun i => (u i : K)) (fun i => (v i : K))
      (depth o) o.vertices (stored o a) = (masked diag N ks u v : K) := by
  rw [count_eq _ _ _ _ _ (kernel (edge K N)) _ _ _ o.nodup (fun _ => stored_kernel _ _ _ _ ha),
    o.covers, rect]
  simp [masked, summand, lift_kernel, Function.comp_def]

def fieldOn (diag : Bool) (p : ℕ) [Fact p.Prime] (o : Order V) (N : V → List V) (R : ℕ)
    (ks : List (Weights V)) (u v : V → ℤ) :=
  let a := buildOver (ZMod p) N (depth o) o.vertices
  count R diag (ks.map (liftPath (ZMod p))) (fun i => (u i : ZMod p)) (fun i => (v i : ZMod p))
    (depth o) o.vertices (stored o a)

theorem fieldOn_eq (diag : Bool) (p : ℕ) [Fact p.Prime] (o : Order V) (N : V → List V) (R : ℕ)
    (ks : List (Weights V)) (u v : V → ℤ) (hg : p.Coprime (common N (depth o) o.vertices)) :
    fieldOn diag p o N R ks u v = (masked diag N ks u v : ZMod p) := by
  exact count_cast _ _ _ _ _ (build_mod _ _ _ _ hg) _ _ _ _

def exactOn (diag : Bool) (o : Order V) (N : V → List V) (R W : ℕ)
    (ks : List (Weights V)) (u v : V → ℤ) : ℤ :=
  reconstruct _ (common_pos N (depth o) o.vertices) ((Fintype.card V * W)^roles ks) fun p =>
    if h : p.Prime then
      letI : Fact p.Prime := ⟨h⟩
      fieldOn diag p o N R ks u v
    else 0

theorem exactOn_eq (diag : Bool) (o : Order V) (N : V → List V) (R W : ℕ)
    (ks : List (Weights V)) (u v : V → ℤ)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hw : ∀ ws ∈ ks, ∀ w ∈ ws, ∀ i, |w i| ≤ (W:ℤ)) :
    exactOn diag o N R W ks u v = masked diag N ks u v := by
  apply reconstruct_exact _ _ _ _ _ (masked_bound diag N ks u v W hu hv hw)
  intro p hp hg
  let inst : Fact p.Prime := ⟨hp⟩
  rw [dite_eq_left hp]
  exact fieldOn_eq diag _ _ _ _ _ _ _ hg

def fieldRun (p : ℕ) [Fact p.Prime] (o : Order V) (N : V → List V) (R : ℕ)
    (ks : List (Weights V)) (u v : V → ℤ) :=
  fieldOn true p o N R ks u v

theorem fieldRun_eq (p : ℕ) [Fact p.Prime] (o : Order V) (N : V → List V) (R : ℕ)
    (ks : List (Weights V)) (u v : V → ℤ) (hg : p.Coprime (common N (depth o) o.vertices)) :
    fieldRun p o N R ks u v = (total N ks u v : ZMod p) := by
  rw [fieldRun, fieldOn_eq _ _ _ _ _ _ _ _ hg, masked_true]

def exactRun (o : Order V) (N : V → List V) (R W : ℕ)
    (ks : List (Weights V)) (u v : V → ℤ) : ℤ :=
  exactOn true o N R W ks u v

theorem exactRun_eq (o : Order V) (N : V → List V) (R W : ℕ)
    (ks : List (Weights V)) (u v : V → ℤ)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hw : ∀ ws ∈ ks, ∀ w ∈ ws, ∀ i, |w i| ≤ (W:ℤ)) :
    exactRun o N R W ks u v = total N ks u v := by
  rw [exactRun, exactOn_eq _ _ _ _ _ _ _ _ hu hv hw, masked_true]

end DyadicRank.Hier
