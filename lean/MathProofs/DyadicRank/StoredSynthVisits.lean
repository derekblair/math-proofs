import MathProofs.DyadicRank.StoredSynthCount

/-! Count one full table for the reference and one for each
candidate, allowing for every comparison even on a miss. The
actual Boolean test can stop at any earlier row. -/
namespace DyadicRank.StoredSynth
variable {n b : ℕ}

def visits (N : Fin n → List (Fin n)) (p L : ℕ) (qs : List ℕ) :=
  let T := baseline N p
  if T.code.length ≤ L then 0
  else (qs.map fun q => ((chooseCode T L q).2+1)*q^((2+p)*n)).sum

theorem visits_zero (N : Fin n → List (Fin n)) (p L : ℕ) (qs : List ℕ)
    (hf : (baseline N p).code.length ≤ L) : visits N p L qs = 0 := by
  dsimp only [visits]
  rw [ite_eq_left hf]

theorem visits_bound (N : Fin n → List (Fin n)) (p L : ℕ) (qs : List ℕ)
    (hq : ∀ q ∈ qs, q ≤ 2^b) :
    let s := (2+p)*n
    visits N p L qs ≤ qs.length*((trials s (cutoff n p L)+1)*(2^b)^s) := by
  let s := (2+p)*n
  let c := chooseCode (baseline N p) L
  have ht : ∀ x ∈ qs.map (fun q => ((c q).2+1)*q^s),
      x ≤ (trials s (cutoff n p L)+1)*(2^b)^s := by
    intro x hx
    obtain ⟨q,he,rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_le_mul (Nat.succ_le_succ (test_bound N p L q))
      (Nat.pow_le_pow_left (hq q he) s)
  dsimp only [visits]
  split
  · exact Nat.zero_le _
  · exact (List.sum_le_length_nsmul _ _ ht).trans_eq (by rw [List.length_map,smul_eq_mul])

end DyadicRank.StoredSynth
