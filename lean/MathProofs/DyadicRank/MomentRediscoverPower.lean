import MathProofs.DyadicRank.MomentRediscoverPool
import MathProofs.DyadicRank.MomentTracePower

/-! At dimension v the two dictionaries together cost degree 2v.
Use the integer test for twice the dimension against the exact
blocked exponent, including the floor at odd p. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Finset
open MomentGrid (rankScale)
open MomentLocal (quota)
open MomentPrune (Masks prune)
open MomentTwin (Undirected canonical)
open Route (Input)
variable {n r p v c : ℕ} {N G : Input n}

theorem power_le (hr : 1 ≤ r) (hv : 10*v + p/2 ≤ 5*p) :
    r^(v+v) ≤ rankScale r p := by
  have ha : (10:ℝ)*v + ((p/2 : ℕ) : ℝ) ≤ 5*p := by exact_mod_cast hv
  have he : ((v+v : ℕ) : ℝ) ≤ exponent p MomentGrid.w := by
    rw [Nat.cast_add,exponent,MomentGrid.w]
    linarith
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) he).trans (Nat.le_ceil _)

theorem volume_le (e : ℕ) (hr : 1 ≤ r) (hv : 10*v + p/2 ≤ 5*p)
    (hl : (univ.image (canonical G).left).card ≤ c*r^v)
    (hb : (univ.image (canonical G).right).card ≤ c*r^v) :
    (panel G).volume ≤ c^2 * quota n e r p := by
  rw [volume,MomentTwin.Maps.volume]
  calc
    _ ≤ c*r^v*(c*r^v)*(n+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hb)
    _ = c^2*((n+1)*r^(v+v)) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (power_le hr hv)).trans
      (Nat.le_add_left _ _))

theorem trace_price (e : ℕ) (hr : 1 ≤ r) (hv : 10*v + p/2 ≤ 5*p)
    {A : Finset (Finset (Fin n))} {s : Masks n} (h : Undirected N)
    (ha : ∅ ∈ A) (hx : A.card ≤ c*r^v+1)
    (hl : Visible N (prune s N) A) (hb : Visible N (prune (reverseMasks s) N) A) :
    (panel (prune s N)).volume ≤ (3*c+1)^2 * quota n e r p := by
  obtain ⟨hu,hw⟩ := class_counts h ha hl hb
  have ht : 0 < r^v := pow_pos (show 0 < r from hr) v
  have hk : (3*c+1)*r^v = 3*(c*r^v)+r^v := by ring
  exact volume_le (G := prune s N) (c := 3*c+1) e hr hv (by rw [hk]; omega) (by rw [hk]; omega)

theorem cover_price (e : ℕ) (hr : 1 ≤ r) (hv : 10*v + p/2 ≤ 5*p)
    {D : Finset (Region n)} {s : Masks n} (h : Undirected N)
    (hl : Covers (prune s N) D) (hb : Covers (prune (reverseMasks s) N) D)
    (R V : Region n → ℕ)
    (hR : ∀ a ∈ D, (cut (Sparse.host N) a.1 a.2).rank ≤ R a)
    (hV : ∀ a ∈ D, MomentTrace.VC (MomentTrace.rows N a.1 a.2) (V a))
    (hs : (∑ a ∈ D, MomentTrace.bound (R a) (V a)) ≤ c*r^v) :
    (panel (prune s N)).volume ≤ (3*c+1)^2 * quota n e r p :=
  trace_price (c := c) (A := pool N D) e hr hv h (mem_insert_self _ _)
    ((pool_bound N D R V hR hV).trans (Nat.succ_le_succ hs)) hl.visible hb.visible

end DyadicRank.MomentRediscover
