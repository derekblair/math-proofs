import MathProofs.DyadicRank.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Signed injective bicliques. Instead of materializing a partition lattice,
remove a role and subtract its possible coincidences with an injective tail.
At each terminal call all remaining independent roles are contracted together. -/
noncomputable section
namespace DyadicRank
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

section
variable {R : Type} [CommRing R]

def injSum (w : Fin n → V → R) : R :=
  ∑ f : Fin n → V, if Function.Injective f then ∏ i, w i (f i) else 0

def mergeRole (w : Fin (n+1) → V → R) (i j : Fin n) (x : V) : R :=
  (if i = j then w 0 x else 1) * w j.succ x

theorem inj_step (w : Fin (n+1) → V → R) :
    injSum w = (∑ x, w 0 x) * injSum (fun i : Fin n => w i.succ) -
      ∑ i : Fin n, injSum (mergeRole w i) := by
  unfold injSum
  rw [sum_tuples, sum_comm, mul_sum,
    sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin n → V))),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  simp only [Fin.cons_injective_iff, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mergeRole, prod_mul_distrib, Fintype.prod_ite_eq]
  by_cases hf : Function.Injective f
  · have e : univ.filter (fun x => x ∉ Set.range f) = univ \ univ.image f := by
      ext x
      simp [Set.mem_range]
    simp only [hf, and_true, ite_true]
    rw [← sum_filter, e, sum_mul, sum_sdiff_eq_sub (subset_univ _), sum_image hf.injOn]
  · simp [hf]

end

/-- A linear combination of calls to a parallel-path counter. -/
def sieve : (n : ℕ) → (Fin n → V → ℚ) → (List (V → ℚ) → ℚ) → ℚ
  | 0, _, F => F []
  | n + 1, w, F =>
      sieve n (fun i => w i.succ) (fun ws => F (w 0 :: ws)) -
      ∑ i : Fin n, sieve n (mergeRole w i) F

def middle (N : V → Finset V) (x y : V) (z : V → ℚ) (a : V) : ℚ :=
  adj N x a * z a * adj N a y

omit [Fintype V] in
private theorem merge_middle (N : V → Finset V) (x y : V)
    (w : Fin (n+1) → V → ℚ) (i : Fin n) :
    (fun j => middle N x y (mergeRole w i j)) =
      mergeRole (fun j => middle N x y (w j)) i := by
  funext j a
  by_cases h : i = j <;> by_cases ha : a ∈ N x <;> by_cases hb : y ∈ N a <;>
    simp [middle, mergeRole, adj, h, ha, hb]

def twoSteps (N : V → Finset V) (ws : List (V → ℚ)) :=
  ws.map (fun z => path (adj N) [z])

private theorem sieve_eq (N : V → Finset V) (w : Fin n → V → ℚ)
    (c : V → V → ℚ) (F : List (V → ℚ) → ℚ)
    (hF : ∀ ws, F ws = ∑ x, ∑ y, c x y * entries (twoSteps N ws) x y) :
    sieve n w F = ∑ x, ∑ y, c x y * injSum (fun i => middle N x y (w i)) := by
  induction n generalizing c F with
  | zero =>
    simp [sieve, hF, twoSteps, entries, injSum, Function.injective_of_subsingleton]
  | succ n ih =>
    have hhead : ∀ ws, F (w 0 :: ws) = ∑ x, ∑ y,
        (c x y * ∑ a, middle N x y (w 0) a) * entries (twoSteps N ws) x y := by
      intro ws
      rw [hF]
      simp only [twoSteps, entries, List.map_cons, List.prod_cons, path_step,
        show path (adj N) [] = adj N from rfl, middle, mul_assoc]
    rw [sieve, ih _ _ _ hhead]
    simp_rw [fun i => ih (mergeRole w i) c F hF, merge_middle]
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset V)), ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset V)), ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rw [inj_step, mul_sub, ← mul_sum (s := (univ : Finset (Fin n))), mul_assoc]

def biclique (o : Order V) (N : V → Finset V) (u v : V → ℚ) (w : Fin n → V → ℚ) : ℚ :=
  sieve n w (fun ws => dyadic o false (twoSteps N ws) u v)

/-- Literal signed labeled injections. Each middle role is a different common
neighbor, and a loopless host forces all of them away from both endpoints. -/
theorem biclique_literal (o : Order V) (N : V → Finset V) (hN : ∀ x, x ∉ N x)
    (u v : V → ℚ) (w : Fin n → V → ℚ) :
    biclique o N u v w = ∑ x, ∑ y, if x ≠ y then u x * v y *
      ∑ f : Fin n → V, if Function.Injective f ∧
        ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
        then ∏ i, w i (f i) else 0 else 0 := by
  let c := fun x y => if x ≠ y then u x * v y else 0
  have h : ∀ ws, dyadic o false (twoSteps N ws) u v =
      ∑ x, ∑ y, c x y * entries (twoSteps N ws) x y := by
    intro ws
    rw [dyadic_eq]
    simp [c, ite_mul]
  rw [biclique, sieve_eq N w c _ h]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hxy : x ≠ y
  · simp only [c, ite_eq_left hxy, injSum]
    congr 1
    apply sum_congr rfl
    intro f _
    by_cases hf : Function.Injective f
    · simp only [hf, true_and, ite_true]
      by_cases hgood : ∀ i, f i ∈ N x ∧ y ∈ N (f i)
      · have ha : ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i) := by
          intro i
          obtain ⟨hi, hj⟩ := hgood i
          exact ⟨fun he => hN x (he ▸ hi), fun he => hN y (he ▸ hj), hi, hj⟩
        rw [ite_eq_left ha]
        apply prod_congr rfl
        intro i _
        simp [middle, adj, (hgood i).1, (hgood i).2]
      · rw [ite_eq_right (fun h' => hgood fun i => (h' i).2.2)]
        obtain ⟨i, hi⟩ := not_forall.mp hgood
        apply prod_eq_zero (mem_univ i)
        by_cases hh : f i ∈ N x
        · simp [middle, adj, show y ∉ N (f i) from fun hy => hi ⟨hh, hy⟩]
        · simp [middle, adj, hh]
    · simp [hf]
  · simp [c, hxy]

end DyadicRank
