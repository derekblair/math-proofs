import MathProofs.DyadicRank.StoredQuotMeter

/-! Compare the exact expansion with a supplied cap U. The
comparison itself is a word subtraction with a carry test. -/
namespace DyadicRank.StoredQuot
open Finset Batch
open Route (Input)
open MomentTwin (Maps)
open Sieve.Pinned.Discovery (keys ids)
variable {n : ℕ}

theorem cube (N : Input n) (C : Maps n) : count N C ≤ n*(n*n) := by
  refine (count_le N C).trans ?_
  calc
    _ ≤ ∑ _a : Fin n, n*n := sum_le_sum fun _ _ => Nat.mul_le_mul
      ((card_le_univ _).trans_eq (Fintype.card_fin n))
      ((card_le_univ _).trans_eq (Fintype.card_fin n))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

def width (n U : ℕ) := bits (n+n*(n*n)+U)

def over (N : Input n) (C : Maps n) (U : ℕ) :=
  let w := width n U
  let u := meter w (restrict (turn N) C.left).1 (restrict N C.right).1 (List.finRange n)
  let v := TileController.below w U u.1
  (v.1,u.2+v.2)

theorem volume_le (N : Input n) (f : Fin n → Fin n) :
    volume (restrict N f).1 (List.finRange n) ≤ Arena.entries N := by
  rw [volume,← List.sum_toFinset _ (List.nodup_finRange n),ids]
  refine sum_le_sum fun i _ => ?_
  rw [restrict_length]
  exact (card_le_card inter_subset_left).trans (N i).toFinset_card_le

theorem over_spec (N : Input n) (C : Maps n) (U : ℕ) :
    let w := width n U
    let e := Arena.entries N
    (over N C U).1 = decide (U < count N C) ∧ (over N C U).2 ≤ columns w n e e+w := by
  let w := width n U
  have h : n+n*(n*n)+U < 2^w := lt_two_pow _
  have hc : count N C < 2^w := (cube N C).trans_lt (by omega)
  have hv (B : Input n) (f : Fin n → Fin n) (i : Fin n) :
      (keys (restrict B f).1 i).length < 2^w := by
    rw [restrict_length]
    exact ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans_lt (by omega)
  have ht := meter_eq _ _ (hv (turn N) C.left) (hv N C.right) (List.finRange n) hc
  have he := TileController.below_spec w U (count N C) (by omega) hc
  have hl := (volume_le (turn N) C.left).trans (MomentTwin.transpose_length N)
  have hr := volume_le N C.right
  dsimp only [over]
  rw [ht,List.length_finRange]
  unfold count measure at he
  unfold score
  rw [he]
  refine ⟨rfl,Nat.add_le_add_right ?_ _⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right w (Nat.add_le_add hl hr)) _

end DyadicRank.StoredQuot
