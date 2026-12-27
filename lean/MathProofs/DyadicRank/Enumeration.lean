import MathProofs.DyadicRank.Profiles
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-! A reference compiler for sums of square-free monomials. Two scratch
registers suffice. A faster circuit with the same dual-number semantics
can be substituted in the profile theorem without changing the sweep. -/
noncomputable section
namespace DyadicRank.Tape
open Finset TrivSqZeroExt
variable {I R Ω : Type} [DecidableEq I] [CommRing R]

abbrev Reg (I : Type) := Option (Option I)
def input (i : I) : Reg I := some (some i)
def tmp : Reg I := some none

def load (x : I → R) : Reg I → R
  | some (some i) => x i
  | _ => 0

private def times (xs : List I) : Code (Reg I) :=
  xs.map (fun i => (tmp, .mul tmp (input i)))

private def emit (tags : Ω → Finset I) : List Ω → Code (Reg I)
  | [] => []
  | a :: as => (tmp, .const 1) :: (times (tags a).toList ++
      (none, .add none tmp) :: emit tags as)

def compile (s : Finset Ω) (tags : Ω → Finset I) : Code (Reg I) :=
  (none, .const 0) :: emit tags s.toList

theorem run_append (p q : Code I) (x : I → R) : run (p ++ q) x = run q (run p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons c p ih =>
    obtain ⟨j,g⟩ := c
    rw [List.cons_append, run, run, ih]

private theorem run_times (xs : List I) (x : Reg I → R) :
    run (times xs) x = Function.update x tmp
      (x tmp * (xs.map fun i => x (input i)).prod) := by
  induction xs generalizing x with
  | nil => simp [times, run]
  | cons a xs ih =>
    rw [show times (a :: xs) = (tmp, .mul tmp (input a)) :: times xs from rfl,
      run, ih]
    simp [eval, tmp, input, Function.update_idem, mul_assoc]

private theorem run_emit (tags : Ω → Finset I) (as : List Ω) (x : Reg I → R) :
    run (emit tags as) x none = x none +
      (as.map fun a => ∏ i ∈ tags a, x (input i)).sum := by
  induction as generalizing x with
  | nil => simp [emit, run]
  | cons a as ih =>
    rw [emit, run, run_append, run_times, run, ih]
    simp [eval, input, tmp, Finset.prod_map_toList, add_assoc]

theorem compile_correct (s : Finset Ω) (tags : Ω → Finset I) (x : Reg I → R) :
    run (compile s tags) x none = ∑ a ∈ s, ∏ i ∈ tags a, x (input i) := by
  rw [compile, run, run_emit]
  simp [eval, input, Finset.sum_map_toList]

omit [DecidableEq I] in
theorem compile_length (s : Finset Ω) (tags : Ω → Finset I) :
    (compile s tags).length = (∑ a ∈ s, ((tags a).card + 2)) + 1 := by
  have he (as : List Ω) : (emit tags as).length =
      (as.map fun a => (tags a).card + 2).sum := by
    induction as with
    | nil => simp [emit]
    | cons a as ih => simp only [emit, times, List.length_cons, List.length_append,
        List.length_map, length_toList, ih, List.map_cons, List.sum_cons]; omega
  rw [compile, List.length_cons, he, sum_map_toList]

private def pair (a b : R) : DualNumber R := (a,b)

omit [CommRing R] in
private theorem pair_fst (a b : R) : (pair a b).fst = a := rfl
omit [CommRing R] in
private theorem pair_snd (a b : R) : (pair a b).snd = b := rfl

private theorem jet_monomial (x : I → R) (i : I) (s : Finset I) :
    (∏ j ∈ s, jet x (mark x i) j) =
      pair (∏ j ∈ s, x j) (if i ∈ s then ∏ j ∈ s, x j else 0) := by
  induction s using Finset.induction_on with
  | empty => apply TrivSqZeroExt.ext <;> simp [pair_fst, pair_snd]
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih]
    apply TrivSqZeroExt.ext
    · rfl
    · rw [DualNumber.snd_mul, pair_snd, pair_fst, pair_snd]
      by_cases h : a = i
      · subst a
        simp [jet, mark, ha]
      · simp [jet, mark, h, Ne.symm h, mul_ite]

/-- The marked direction retains the whole product exactly on the
monomials using the marked input, in every characteristic. -/
theorem jet_product (x : I → R) (i : I) (s : Finset I) :
    (∏ j ∈ s, jet x (mark x i) j).snd =
      if i ∈ s then ∏ j ∈ s, x j else 0 := by
  rw [jet_monomial,pair_snd]

variable [Fintype I]

/-- Correctness for any division-free program realizing the indicated
polynomial over dual numbers. The admissible assignment set s may depend
on the graph but must be independent of the unary weights. -/
theorem conditioned (p : Code (Reg I)) (s : Finset Ω) (tags : Ω → Finset I)
    (he : ∀ z : Reg I → DualNumber R,
      run p z none = ∑ a ∈ s, ∏ j ∈ tags a, z (input j)) (x : I → R) (i : I) :
    x i * (sweep none p (load x)).1 (input i) =
      ∑ a ∈ s with i ∈ tags a, ∏ j ∈ tags a, x j := by
  have ht (j : I) : jet (load x) (mark (load x) (input i)) (input j) = jet x (mark x i) j := by
    apply TrivSqZeroExt.ext <;> simp [jet, mark, input, load]
  have h := profile_entry none p (load x) (input i)
  rw [he, snd_sum] at h
  simp_rw [ht, jet_monomial, pair_snd] at h
  rw [sum_filter]
  exact h

/-- The sweep is shared across all profiles. -/
def profiles (s : Finset Ω) (tags : Ω → Finset I) (x : I → R) : I → R :=
  let g := (sweep none (compile s tags) (load x)).1
  fun i => x i * g (input i)

theorem profiles_eq (s : Finset Ω) (tags : Ω → Finset I) (x : I → R) (i : I) :
    profiles s tags x i = ∑ a ∈ s with i ∈ tags a, ∏ j ∈ tags a, x j :=
  conditioned _ s tags (compile_correct s tags) x i

end DyadicRank.Tape
