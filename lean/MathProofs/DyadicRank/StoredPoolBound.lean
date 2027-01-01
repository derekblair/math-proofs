import MathProofs.DyadicRank.StoredPoolCost

/-! Compaction, directory construction and the last gather are
charged on every directed call. Recharging the raw rows is allowed. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)

open Batch (bits bits_mono)
open Project (allowance)

variable {r L x v y u h q : ℕ} {N : Rows} {xs ys : List ℕ} {t : Shore}

theorem ends_le (w : ℕ) (hr : 1 ≤ r) (hy : y ≤ x) (hu : u ≤ v) (hl : bits v ≤ L) :
    Raw.fee w x v + x*(3*w) + gatherFee w y u ≤ allowance w r L x v := by
  have hx := Nat.le_mul_of_pos_left x (Nat.one_le_pow 2 r hr)
  have h₁ := Nat.mul_le_mul_right (r^2*x) (show 11 ≤ 49+2*L by omega)
  have h₂ := Nat.mul_le_mul_right v (show 5+6*bits v+3 ≤ 9+48*L by omega)
  rw [Nat.add_mul (5+6*bits v)] at h₂
  unfold Raw.fee gatherFee allowance
  rw [show x*(3*w) = w*(3*x) by ring,← Nat.mul_add,← Nat.mul_add,Nat.mul_assoc (49+2*L)]
  exact Nat.mul_le_mul_left _ (by omega)

def callPrice (q w d : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :=
  gatherFee w xs.length (volume N xs) + fullPrice q w d N t xs

theorem direction_le (w : ℕ) (hr : 1 ≤ r) (hx : 1 ≤ xs.length)
    (hh : xs.length ≤ 2^h) (hp : (merge (Raw.compact N) (pick q) t h xs).peak ≤ r)
    (hl : bits (volume N xs) ≤ L) :
    callPrice q w h N t xs ≤ (3*(h+1)+3)*allowance w r L xs.length (volume N xs) := by
  let M := Raw.compact N
  let z := merge M (pick q) t h xs
  have hz := merge_good (pick_selects q) hr hx hh hp
  have hv := Raw.compact_volume N xs
  have hu := hz.pool.2.trans hv
  have he := ends_le w hr hz.pool.1 hu hl
  have hg := layers_le (d := h+1) w hr hz.bounds hv hl
  have hf := Project.budget_le (l := Project.frame M t xs z.chosen 0 w)
    hr hz.width hz.pool.1 hx hu ((hits_le M t xs).trans hv) (hits_le M t z.chosen) hl
  have hs : gatherFee w xs.length (volume N xs) ≤ allowance w r L xs.length (volume N xs) :=
    (Nat.le_add_left ..).trans (ends_le w hr le_rfl le_rfl hl)
  unfold callPrice
  have hf' : Project.budget xs.length (keys M t xs).length (volume M xs)
      (volume M z.chosen) (Project.frame M t xs z.chosen 0 w) ≤
      allowance w r L xs.length (volume N xs) := by
    refine le_trans ?_ hf
    unfold Project.budget Sort.fee
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left hv _) le_rfl))
      le_rfl) le_rfl) le_rfl
  refine (Nat.add_le_add hs (le_trans (le_of_eq ?_)
    (Nat.add_le_add (Nat.add_le_add he hg) hf'))).trans_eq (by ring)
  unfold fullPrice price setup
  dsimp only
  ac_rfl

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
