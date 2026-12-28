import MathProofs.DyadicRank.StoredJetCost

/-! Sum the chain and rectangle allowances over the collision tree
at one prime. These are arithmetic prices, not emitted tape lengths. -/
noncomputable section
namespace DyadicRank.StoredJet
open Finset Hier
open MomentGrid (w rankScale)
open Sieve.Pinned (Role)
variable {n r p : ℕ} {K : Type} [CommRing K]

def accumulate : (j : ℕ) → (Fin j → Fin n → K) → (List (Fin n → K) → ℝ) → ℝ
  | 0, _, f => f []
  | j+1, z, f =>
    accumulate j (fun i => z i.succ) (fun zs => f (z 0 :: zs)) +
      ∑ i : Fin j, accumulate j (mergeRole z i) f

theorem accumulate_le (z : Fin p → Fin n → K) (f : List (Fin n → K) → ℝ) (c : ℝ)
    (hf : ∀ zs, zs.length ≤ p → f zs ≤ c) : accumulate p z f ≤ (p.factorial:ℝ)*c := by
  induction p generalizing f with
  | zero => simpa [accumulate] using hf [] (by simp)
  | succ p ih =>
    rw [accumulate]
    have he := ih (fun i => z i.succ) (fun zs => f (z 0 :: zs))
      (fun zs hz => hf _ (by simpa using hz))
    have hs (i : Fin p) := ih (mergeRole z i) f (fun zs hz => hf zs (by omega))
    refine (add_le_add he (sum_le_sum fun i _ => hs i)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ]
    push_cast
    ring

theorem cap_scale (n d : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    cap n d r p ≤ (rankScale r p : ℝ)*cap n d 1 p := by
  have hx := (MomentGrid.pathRate_scale d r 1 hr).trans
    (Nat.mul_le_mul_right _ (MomentGrid.square_le_scale hr hp))
  have hy := MomentGrid.traversalRate_scale d 1 hr hp (le_refl p)
  refine (add_le_add (Nat.cast_le.mpr (Nat.mul_le_mul_left (p*n) hx) :
    ((p*n*pathRate d r (width d r 1) : ℕ) : ℝ) ≤ ((p*n*(rankScale r p * pathRate d 1 (width d 1 1)) : ℕ) : ℝ))
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n))).trans_eq ?_
  unfold cap
  push_cast
  ring

def charge (q : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (R : ℕ) (v : Role p × Fin n → DualNumber (ZMod q)) :=
  accumulate p (mids v) (leafCost o (dualHost q o N) R) + (Sieve.overheadCost n p : ℝ)

def unitCost (n d p : ℕ) := (p.factorial:ℝ)*cap n d 1 p + (Sieve.overheadCost n p : ℝ)

theorem charge_le (q : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (v : Role p × Fin n → DualNumber (ZMod q)) :
    charge q o N (width (depth o) r 1) v ≤ (rankScale r p : ℝ)*unitCost n (depth o) p := by
  have he := accumulate_le (mids v) _ _ (leafCost_le (p := p) o _ hr (dual_fits q o N r h))
  have ht := he.trans (mul_le_mul_of_nonneg_left (cap_scale n (depth o) hr hp) (by positivity))
  have hu := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (Sieve.overheadCost n p))
    (show (1:ℝ) ≤ rankScale r p by exact_mod_cast MomentGrid.scale_pos hr hp)
  exact (add_le_add ht hu).trans_eq (by unfold unitCost; ring)

end DyadicRank.StoredJet
