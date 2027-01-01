import MathProofs.DyadicRank.Enumeration
import MathProofs.DyadicRank.Reconstruction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi

/-! Modular totals and all role-conditioned outputs from unsorted adjacency
lists. This reference compiler enumerates assignments. The differentiation
and reconstruction theorems apply separately to faster circuits. -/
noncomputable section
namespace DyadicRank.Raw
open Finset
open scoped Classical
variable {I V R : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Fixed pattern roles I, required oriented edges E. Symmetric neighbor
lists specialize this to an undirected pattern. -/
def maps (E : Finset (I × I)) (N : V → List V) (inj : Bool) : Finset (I → V) :=
  univ.filter (fun f => (inj = true → Function.Injective f) ∧
    ∀ e ∈ E, f e.2 ∈ N (f e.1))

theorem mem_maps (E : Finset (I × I)) (N : V → List V) (inj : Bool) (f : I → V) :
    f ∈ maps E N inj ↔ (inj = true → Function.Injective f) ∧
      ∀ e ∈ E, f e.2 ∈ N (f e.1) := by
  simp only [maps, mem_filter, mem_univ, true_and]

def labels (f : I → V) : Finset (I × V) := univ.image (fun i => (i, f i))

omit [Fintype V] in
theorem labels_mem (f : I → V) (i : I) (v : V) : (i,v) ∈ labels f ↔ f i = v := by
  simp [labels]

omit [Fintype V] in
theorem labels_size (f : I → V) : (labels f).card = Fintype.card I := by
  rw [labels, card_image_of_injective, card_univ]
  exact fun _ _ h => congrArg Prod.fst h

omit [Fintype V] in
theorem labels_prod [CommRing R] (f : I → V) (z : I × V → R) :
    (∏ j ∈ labels f, z j) = ∏ i, z (i, f i) := by
  unfold labels
  exact prod_image (fun _ _ _ _ h => congrArg Prod.fst h)

def mass [CommRing R] (s : Finset (I → V)) (z : I × V → R) : R :=
  ∑ f ∈ s, ∏ i, z (i, f i)

def pinned (s : Finset (I → V)) (i : I) (v : V) := s.filter (fun f => f i = v)

def radius (z : I × V → ℤ) : ℕ :=
  Fintype.card (I → V) * (univ.sup (fun j => (z j).natAbs)) ^ Fintype.card I

omit [DecidableEq V] in
theorem mass_bound (s : Finset (I → V)) (z : I × V → ℤ) : |mass s z| ≤ radius z := by
  let W := univ.sup (fun j => (z j).natAbs)
  have hw (j : I × V) : |z j| ≤ (W : ℤ) := by
    have h : (z j).natAbs ≤ W := le_sup (f := fun k => (z k).natAbs) (mem_univ j)
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr h
  unfold mass
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _f ∈ s, (W : ℤ) ^ Fintype.card I := by
      apply sum_le_sum
      intro f _
      rw [abs_prod, ← card_univ (α := I), ← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hw _)
    _ = (s.card : ℤ) * (W : ℤ) ^ Fintype.card I := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      simp only [radius, Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (card_le_univ s)) (by positivity)

/-- The scalar program and its reverse pass share the same sequence of
instructions. A zero unary weight never needs to be inverted. -/
def modular (s : Finset (I → V)) (z : I × V → ℤ) (p : ℕ) :
    ZMod p × (I × V → ZMod p) :=
  let x := fun j => (z j : ZMod p)
  (Tape.run (Tape.compile s labels) (Tape.load x) none, Tape.profiles s labels x)

theorem modular_spec (s : Finset (I → V)) (z : I × V → ℤ) (p : ℕ) :
    (modular s z p).1 = ((mass s z : ℤ) : ZMod p) ∧
    ∀ i v, (modular s z p).2 (i,v) = ((mass (pinned s i v) z : ℤ) : ZMod p) := by
  constructor
  · simp only [modular, Tape.compile_correct, Tape.load, Tape.input]
    simp [labels_prod, mass]
  · intro i v
    simp only [modular, Tape.profiles_eq, labels_mem]
    simp [labels_prod, mass, pinned]

omit [Fintype V] in
theorem reverse_cost [CommRing R] (s : Finset (I → V)) (z : I × V → R) :
    (Tape.sweep none (Tape.compile s labels) (Tape.load z)).2 ≤
      5 * (s.card * (Fintype.card I + 2) + 1) := by
  apply (Tape.sweep_cost _ _ _).trans
  simp [Tape.compile_length, labels_size]

def output (E : Finset (I × I)) (N : V → List V) (inj : Bool) (z : I × V → ℤ) :
    ℤ × (I × V → ℤ) :=
  let residues := modular (maps E N inj) z
  (reconstruct 1 Nat.one_pos (radius z) (fun p => (residues p).1),
   fun j => reconstruct 1 Nat.one_pos (radius z) (fun p => (residues p).2 j))

/-- All signed totals and profiles for either homomorphisms or injections.
No rank, prime list, positivity, or supplied bound on the weights is required. -/
theorem output_exact (E : Finset (I × I)) (N : V → List V) (inj : Bool) (z : I × V → ℤ) :
    (output E N inj z).1 = ∑ f ∈ maps E N inj, ∏ i, z (i, f i) ∧
    ∀ i v, (output E N inj z).2 (i,v) =
      ∑ f ∈ maps E N inj with f i = v, ∏ j, z (j, f j) := by
  constructor
  · exact reconstruct_exact 1 Nat.one_pos _ _ _ (mass_bound (maps E N inj) z)
      (fun p _ _ => (modular_spec _ _ p).1)
  · intro i v
    exact reconstruct_exact 1 Nat.one_pos _ _ _ (mass_bound (pinned (maps E N inj) i v) z)
      (fun p _ _ => (modular_spec _ _ p).2 i v)

end DyadicRank.Raw
