import MathProofs.DyadicRank.IntegerCount

/-! Combine the bit length of the output, the shared excluded product and
the operation prices of all field runs. This does not assign a bit cost to
finding the primes, constructing adjugates, moving data or doing CRT. -/
noncomputable section
namespace DyadicRank.Hier
open Sparse
variable {V : Type} [Fintype V] [DecidableEq V]

def chosen (o : Order V) (N : V → List V) (ks : List (Weights V)) (W : ℕ) :=
  moduli (common N (depth o) o.vertices) ((Fintype.card V * W)^roles ks)

def primeCountBound (n W h : ℕ) := 2 + (Nat.clog 2 n + Nat.clog 2 W)*h

theorem chosen_le (o : Order V) (N : V → List V) (ks : List (Weights V)) (W : ℕ) :
    (chosen o N ks W).length ≤ primeCountBound (Fintype.card V) W (roles ks) := by
  rw [chosen, (moduli_spec _ _ (common_pos _ _ _)).1]
  apply Nat.clog_le_of_le_pow
  let n := Fintype.card V
  have he : (n*W)^roles ks ≤ 2^((Nat.clog 2 n + Nat.clog 2 W)*roles ks) := by
    rw [pow_mul, pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
      (Nat.le_pow_clog (by decide) _)) _
  rw [primeCountBound, pow_add]
  have hp : 0 < 2^((Nat.clog 2 n + Nat.clog 2 W)*roles ks) := by positivity
  unfold n at he hp
  omega

def price (o : Order V) (N : V → List V) (ks : List (Weights V)) (R : ℕ) (w : ℝ) (p : ℕ) : ℝ :=
  if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    work o N (ks.map (liftPath (ZMod p))) R w
  else 0

def budget (o : Order V) (N : V → List V) (ks : List (Weights V)) (r R : ℕ) (w : ℝ) : ℝ :=
  (probeRate (Fintype.card V) r * ((∑ i, (N i).length : ℕ) : ℝ) +
   rowRate V (Fintype.card V) r w * Fintype.card V * depth o) +
  ((internal ks * o.vertices.length * pathRate (depth o) r R : ℕ) : ℝ) +
  o.vertices.length * traversalRate (depth o) ks.length R w

theorem budget_nonneg (o : Order V) (N : V → List V) (ks : List (Weights V))
    (r R : ℕ) (w : ℝ) : 0 ≤ budget o N ks r R w := by
  unfold budget probeRate rowRate traversalRate overhead
  positivity

omit [Fintype V] [DecidableEq V] in
theorem len_le (ks : List (Weights V)) (ws : Weights V) (h : ws ∈ ks) :
    ws.length ≤ internal ks := by
  induction ks with
  | nil => simp at h
  | cons z ks ih =>
    rw [internal, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem price_at (o : Order V) (N : V → List V) (ks : List (Weights V)) (r : ℕ) (w : ℝ)
    (hr : 1 ≤ r) (hw : 2 ≤ w)
    (h : bounded (host N) r (depth o) o.vertices) (p k : ℕ) (hk : internal ks ≤ k) :
    let R := width (depth o) r k
    price o N ks R w p ≤ budget o N ks r R w := by
  unfold price
  dsimp only
  split
  next hq =>
    let inst : Fact p.Prime := ⟨hq⟩
    let R := width (depth o) r k
    have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
    have hf : ∀ ws ∈ ks.map (liftPath (ZMod p)), width (depth o) r ws.length ≤ R := by
      intro ws hm
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      simp only [liftPath, List.length_map]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((len_le _ _ hz).trans hk)) _
    have he := work_le o N _ r R w hr hR hw h hf
    refine he.trans_eq ?_
    simp [budget, R, internal, liftPath, Function.comp_def]
  next => exact budget_nonneg _ _ _ _ _ _

theorem price_le (o : Order V) (N : V → List V) (ks : List (Weights V)) (r : ℕ) (w : ℝ)
    (hr : 1 ≤ r) (hw : 2 ≤ w)
    (h : bounded (host N) r (depth o) o.vertices) (p : ℕ) :
    let R := width (depth o) r (internal ks)
    price o N ks R w p ≤ budget o N ks r R w := by
  exact price_at o N ks r w hr hw h p _ le_rfl

/-- The same width and list of primes govern the exact output and price.
The Boolean branch for primality is true on every selected modulus. -/
theorem signed_schedule (o : Order V) (N : V → List V) (ks : List (Weights V)) (u v : V → ℤ)
    (W r : ℕ) (w : ℝ) (hr : 1 ≤ r) (hw : 2 ≤ w)
    (h : bounded (host N) r (depth o) o.vertices)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hz : ∀ ws ∈ ks, ∀ z ∈ ws, ∀ i, |z i| ≤ (W:ℤ)) :
    let R := width (depth o) r (internal ks)
    exactRun o N R W ks u v = total N ks u v ∧
    ((chosen o N ks W).map (price o N ks R w)).sum ≤
      primeCountBound (Fintype.card V) W (roles ks) * budget o N ks r R w := by
  refine ⟨exactRun_eq _ _ _ _ _ _ _ hu hv hz, ?_⟩
  let R := width (depth o) r (internal ks)
  have he (ps : List ℕ) : (ps.map (price o N ks R w)).sum ≤
      (ps.length:ℝ) * budget o N ks r R w := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm, List.map_cons, List.sum_cons]
      exact add_le_add (price_le o N ks r w hr hw h p) ih
  exact (he _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (chosen_le _ _ _ _))
    (budget_nonneg _ _ _ _ _ _))

end DyadicRank.Hier
