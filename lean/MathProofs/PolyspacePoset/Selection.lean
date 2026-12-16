import MathProofs.PolyspacePoset.BothSides
import MathProofs.PolyspacePoset.Headline

/-! Joint price selection. Only the chosen branch is evaluated.
The measured units are A slots or U/B/C stream steps. Computing the
prices and converting these units to bit costs are separate obligations. -/
namespace PolyspacePoset.Volume
open Finset Machine
variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

inductive Method where
  | U | A | B | C
  deriving DecidableEq

def quoteFor (xs : List α) : Method → ℚ :=
  let n := xs.length
  let m := pairs (units xs)
  let x := doubleLinks (groups xs)
  let y := mixedLinks (groups xs)
  let s := pairs (bundles xs)
  fun
    | .U => priceU n m x
    | .A => priceA n m x y s
    | .B => priceB n m x y
    | .C => priceC n m x y s

def cheaper (q : Method → ℚ) (a b : Method) := if q a ≤ q b then a else b

theorem cheap (q : Method → ℚ) (a b : Method) :
    q (cheaper q a b) = min (q a) (q b) := by
  unfold cheaper
  split
  next h => exact (min_eq_left h).symm
  next h => exact (min_eq_right (le_of_not_ge h)).symm

def select (xs : List α) : Method :=
  let f := cheaper (quoteFor xs)
  f (f .U .A) (f .B .C)

theorem selected_price (xs : List α) : quoteFor xs (select xs) ≤ target^xs.length := by
  simp only [select,cheap]
  exact least_price ..

def decomposition (xs : List α) : Method → List (Component α) × List (Component α)
  | .U => (paired (units xs),singles (units xs))
  | .A => (units xs,[])
  | .B => (hit (groups xs),keepB comparable (units xs))
  | .C => (promotedC (bundles xs),keepC comparable (units xs))

theorem decomp_perm (xs : List α) (i : Method) :
    ((decomposition xs i).1 ++ (decomposition xs i).2).Perm (units xs) := by
  cases i with
  | U => exact paired_perm _
  | A => simp [decomposition]
  | B => exact (hit_perm (groups xs)).trans (partition_spec _ _).cover
  | C => exact (choicesC comparable (units xs)).1

theorem inside_size (xs : List α) (i : Method) :
    mass (decomposition xs i).1 ≤ xs.length := by
  have h := ((decomp_perm xs i).flatMap_right members).trans (units_cover xs)
  rw [List.flatMap_append] at h
  rw [mass_eq,← h.length_eq,List.length_append]
  exact Nat.le_add_right ..

def branchTime (xs : List α) (i : Method) : ℕ :=
  if i = .A then (run xs).cost.time else
    let d := decomposition xs i
    (route xs.length d.1 d.2).cost.time

def allowance (n : ℕ) := (runRate n + 1 : ℚ) * (5*overhead n + 3)

theorem allowance_poly : Poly (fun n => (runRate n + 1) * (5*(n+1)^6 + 3)) :=
  (run_rate_poly.add (.const 1)).mul
    (((Poly.const 5).mul ((Poly.var.add (.const 1)).pow 6)).add (.const 3))

theorem stream_allowance {m n : ℕ} (h : m ≤ n) : 2 * overhead m + 3 ≤ allowance n := by
  have x := overhead_mono h
  have y : 0 ≤ overhead n := by unfold overhead; positivity
  exact (show 2 * overhead m + 3 ≤ 5*overhead n + 3 by linarith).trans
    (le_mul_of_one_le_left (by positivity) (by simp))

theorem quote_nonneg (xs : List α) (i : Method) : 0 ≤ quoteFor xs i := by
  cases i <;> simp only [quoteFor,priceU,priceA,priceB,priceC,correction] <;> positivity

theorem common_bound {xs : List α} (hn : xs.Nodup) (i : Method) :
    (branchTime xs i : ℚ) ≤ allowance xs.length * quoteFor xs i := by
  have nn := quote_nonneg xs i
  cases i with
  | U => exact (route_U hn).trans (mul_le_mul_of_nonneg_right (stream_allowance le_rfl) nn)
  | B => exact (routes xs).1.trans (mul_le_mul_of_nonneg_right (stream_allowance (inside_size xs .B)) nn)
  | C => exact (routes xs).2.trans (mul_le_mul_of_nonneg_right (stream_allowance (inside_size xs .C)) nn)
  | A =>
    have h := run_limits xs
    dsimp only at h
    rw [List.toFinset_card_of_nodup hn] at h
    have t : (branchTime xs .A : ℚ) ≤ (runRate xs.length : ℚ) * totalWork xs := by
      change ((run xs).cost.time : ℚ) ≤ _
      exact_mod_cast h.1
    apply t.trans
    apply (mul_le_mul_of_nonneg_left (route_A hn) (by positivity : (0:ℚ) ≤ runRate xs.length)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (by norm_num : (0:ℚ) ≤ 1))
        (le_add_of_nonneg_right (by norm_num : (0:ℚ) ≤ 3)) (by unfold overhead; positivity)
        (by positivity)) nn

theorem chosen_time {xs : List α} (hn : xs.Nodup) :
    (branchTime xs (select xs) : ℚ) ≤ allowance xs.length * target^xs.length :=
  (common_bound hn _).trans (mul_le_mul_of_nonneg_left (selected_price xs)
    (by unfold allowance overhead; positivity))

end PolyspacePoset.Volume
