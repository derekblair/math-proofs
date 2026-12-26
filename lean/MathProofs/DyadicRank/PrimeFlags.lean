import MathProofs.DyadicRank.Composite

/-! Sieve all composites, including those with two or more distinct
proper divisors. A monotonically increasing scan returns the primes in
the order used by the rank and reconstruction specifications. -/
namespace DyadicRank.PrimeTable
open Finset

def layers (N : ℕ) : ℕ → Marks
  | 0 => ⟨Array.replicate (N+1) false,0⟩
  | k+1 => cross N (k+2) (layers N k)

theorem layers_size (N k : ℕ) : (layers N k).bits.size = N+1 := by
  induction k with
  | zero => simp [layers]
  | succ k ih => rw [layers,cross,strike_size,ih]

theorem layers_mem (N k i : ℕ) (hi : i ≤ N) :
    (layers N k).bits[i]? = some true ↔ ∃ d, d ∣ i ∧ 2 ≤ d ∧ d < i ∧ d ≤ k+1 := by
  induction k with
  | zero =>
    simp only [layers,Array.getElem?_replicate,ite_eq_left (Nat.lt_succ_of_le hi)]
    simp; omega
  | succ k ih =>
    rw [layers,cross_mem _ _ _ (layers_size N k) _ hi (by omega),ih]
    constructor
    · rintro (⟨d,h,a,b,c⟩|⟨h,a⟩)
      · exact ⟨d,h,a,b,by omega⟩
      · exact ⟨k+2,h,by omega,a,le_rfl⟩
    · rintro ⟨d,h,a,b,c⟩
      by_cases e : d = k+2
      · exact Or.inr (e ▸ And.intro h b)
      · exact Or.inl ⟨d,h,a,b,by omega⟩

def accept (bits : Array Bool) (i : ℕ) := decide (2 ≤ i ∧ bits[i]? ≠ some true)

theorem accept_iff (N i : ℕ) (hi : i ≤ N) :
    accept (layers N N).bits i = true ↔ i.Prime := by
  rw [accept,decide_eq_true_eq,Ne,layers_mem _ _ _ hi]
  by_cases h : 2 ≤ i
  · have he : (∃ d, d ∣ i ∧ 2 ≤ d ∧ d < i ∧ d ≤ N+1) ↔ ¬i.Prime := by
      rw [Nat.not_prime_iff_exists_dvd_lt h]
      exact ⟨fun ⟨d,a,b,c,_⟩ => ⟨d,a,b,c⟩,fun ⟨d,a,b,c⟩ => ⟨d,a,b,c,by omega⟩⟩
    simp [h,he]
  · simp [h,show ¬i.Prime from fun hp => h hp.two_le]

def scan (N : ℕ) :=
  let t := layers N N
  (List.range (N+1)).filter (accept t.bits)

theorem scan_eq (N : ℕ) :
    scan N = (List.range (N+1)).filter (fun i => decide i.Prime) := by
  apply List.filter_congr
  intro i hi
  exact Bool.eq_iff_iff.mpr ((accept_iff N i (Nat.le_of_lt_succ (List.mem_range.mp hi))).trans
    (by simp))

theorem scan_sorted (N : ℕ) : scan N = (Nat.primesLE N).sort (· ≤ ·) := by
  unfold scan
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (List.pairwise_le_range.filter _) (pairwise_sort _ _) ?_
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (sort_nodup _ _)]
  intro i
  rw [List.mem_filter,List.mem_range,Nat.lt_succ_iff,mem_sort,Nat.mem_primesLE]
  exact and_congr_right (accept_iff N i)

end DyadicRank.PrimeTable
