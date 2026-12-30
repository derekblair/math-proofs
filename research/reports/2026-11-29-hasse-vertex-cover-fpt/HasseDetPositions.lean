import HasseDeterminant

/-! The determinant scans each digit and each strictly earlier position.
Keep the two sums separate since only permutations pay for the sign scan. -/
namespace HasseCounting.Stack.Det

def singles (m : ℕ) (g : ℕ → ℕ) (w : List ℕ) :=
  ∑ i : Fin m, g (w.getD i.val 0)

def doubles (m : ℕ) (f : ℕ → ℕ → ℕ) (w : List ℕ) :=
  ∑ i : Fin m, ∑ j ∈ Finset.Iio i, f (w.getD i.val 0) (w.getD j.val 0)

def digitFee (x : ℕ) := 7*x+14

def filterFee (x y : ℕ) := 7*y+18+3*min x y+(if x = y then 2 else 0)

def signFee (W x y : ℕ) := 7*y+20+6*min x y+(if x < y then 6*W+16 else 0)

theorem sum_indices (m : ℕ) : (∑ i ∈ Finset.range m, i) = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    change _ = (m+1).choose (1+1)
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]

theorem doubles_const (m c : ℕ) :
    (∑ i : Fin m, ∑ _j ∈ Finset.Iio i, c) = m.choose 2 * c := by
  have inner (i : Fin m) : (∑ _j ∈ Finset.Iio i, c) = i.val * c := by
    have h : (∑ _j ∈ Finset.range i.val, c) = i.val * c := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rwa [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map] at h
  simp only [inner]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => i), sum_indices]

end HasseCounting.Stack.Det
