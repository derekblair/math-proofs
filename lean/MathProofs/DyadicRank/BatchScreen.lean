import MathProofs.DyadicRank.Screen
import MathProofs.DyadicRank.RemainderTree

/-! Screen the whole prime table against the exclusion product with one
product tree and one remainder tree. This replaces a division of the
full product per candidate. Products and remainders are charged
through a cost function of their bit lengths. -/
namespace DyadicRank.PrimeTable
open Batch

/-- Keep the candidates whose residue is nonzero. -/
def survivors : List ℕ → List ℕ → List ℕ
  | q :: qs, x :: xs => if x = 0 then survivors qs xs else q :: survivors qs xs
  | _, _ => []

theorem survivors_eq (D : ℕ) (qs : List ℕ) :
    survivors qs (qs.map (D % ·)) = qs.filter (fun q => decide (¬ q ∣ D)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, survivors, ih, List.filter_cons, Nat.dvd_iff_mod_eq_zero]
    by_cases h : D % q = 0 <;> simp [h]

/-- The last summand charges one column per residue bit for zero tests. -/
def batch (μ : ℕ → ℕ) (D k : ℕ) :=
  let N := limitFor D k
  let z := enumerate N
  let t := remainders μ z.1 D
  ((survivors z.1 t.1).take k, z.2 + t.2 + (z.1.map bits).sum)

/-- A bound on the leaf weight of the table tree. -/
def tableBits (N : ℕ) := (N+1) * bits N + 1

def batchColumns (μ : ℕ → ℕ) (D N : ℕ) :=
  μ (bits D + tableBits N) + 3 * Nat.clog 2 (N+1) * μ (2 * tableBits N) + tableBits N

theorem scan_pos (N : ℕ) : ∀ q ∈ scan N, 0 < q ∧ q ≤ N := by
  intro q hq
  rw [scan_sorted, Finset.mem_sort, Nat.mem_primesLE] at hq
  exact ⟨hq.2.pos, hq.1⟩

theorem scan_length (N : ℕ) : (scan N).length ≤ N+1 :=
  (List.length_filter_le _ _).trans_eq List.length_range

theorem scan_bits (N : ℕ) : ((scan N).map bits).sum ≤ (N+1) * bits N := by
  have h : ∀ x ∈ (scan N).map bits, x ≤ bits N := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact bits_mono (scan_pos N q hq).2
  refine (List.sum_le_length_nsmul _ _ h).trans ?_
  rw [List.length_map, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (scan_length N)

theorem batch_spec {μ : ℕ → ℕ} (hμ : Rate μ) (D k : ℕ) :
    let N := limitFor D k
    (batch μ D k).1 = primes D k ∧
      (batch μ D k).2 ≤ searchColumns N + batchColumns μ D N := by
  intro N
  obtain ⟨he, hc⟩ := enumerate_eq N
  obtain ⟨hr, ht⟩ := remainders_spec hμ (scan N) (fun q hq => (scan_pos N q hq).1) D
  have hs := scan_bits N
  have hl : Nat.clog 2 (scan N).length ≤ Nat.clog 2 (N+1) :=
    Nat.clog_mono_right 2 (scan_length N)
  constructor
  · change (survivors (enumerate N).1 (remainders μ (enumerate N).1 D).1).take k = _
    rw [he, hr, survivors_eq]
    exact congrArg (List.take k) (filtered D k)
  · change (enumerate N).2 + (remainders μ (enumerate N).1 D).2 + ((enumerate N).1.map bits).sum ≤ _
    rw [he]
    have h₁ : μ (bits D + (((scan N).map bits).sum + 1)) ≤ μ (bits D + tableBits N) :=
      hμ.mono (by unfold tableBits; omega)
    have h₂ : 3 * Nat.clog 2 (scan N).length * μ (2 * (((scan N).map bits).sum + 1)) ≤
        3 * Nat.clog 2 (N+1) * μ (2 * tableBits N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (hμ.mono (by unfold tableBits; omega))
    unfold batchColumns tableBits searchColumns
    unfold tableBits at h₁ h₂
    have := enumerate_eq N
    omega

theorem batch_eq_find {μ : ℕ → ℕ} (hμ : Rate μ) (D k : ℕ) : (batch μ D k).1 = (find D k).1 :=
  (batch_spec hμ D k).1.trans (find_spec D k).1.symm

/-- With a quasi-linear multiplication charge the whole screen is
quasi-linear in the bit length of D plus the table size. -/
theorem batch_quasi (D N : ℕ) :
    let X := bits D + 2 * tableBits N
    batchColumns (fun x => x * (Nat.clog 2 x + 1)) D N ≤
      (3 * Nat.clog 2 (N+1) + 2) * (X * (Nat.clog 2 X + 1)) := by
  intro X
  let μ := fun x => x * (Nat.clog 2 x + 1)
  have h₁ : μ (bits D + tableBits N) ≤ μ X := quasi.mono (by omega)
  have h₂ : μ (2 * tableBits N) ≤ μ X := quasi.mono (by omega)
  have h₃ : tableBits N ≤ μ X := by
    change tableBits N ≤ X * (Nat.clog 2 X + 1)
    exact (show tableBits N ≤ X by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  change μ (bits D + tableBits N) + 3 * Nat.clog 2 (N+1) * μ (2 * tableBits N) + tableBits N ≤
    (3 * Nat.clog 2 (N+1) + 2) * μ X
  have h₄ := Nat.mul_le_mul_left (3 * Nat.clog 2 (N+1)) h₂
  have e : (3 * Nat.clog 2 (N+1) + 2) * μ X = 3 * Nat.clog 2 (N+1) * μ X + 2 * μ X := by ring
  rw [e]
  omega

/-- The tree screen with multiplication charge μ. -/
def tree {μ : ℕ → ℕ} (hμ : Rate μ) : Screening := ⟨batch μ, batchColumns μ, batch_spec hμ⟩

end DyadicRank.PrimeTable
