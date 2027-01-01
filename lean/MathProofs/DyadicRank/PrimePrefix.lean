import MathProofs.DyadicRank.SieveWrites
import MathProofs.DyadicRank.WordBasis

/-! All Gram batches read prefixes of a single ordered list. The
list for a smaller search limit is a literal prefix, which preserves
the tie breaking of the rank scan in singular characteristics. -/
namespace DyadicRank.PrimeTable
open Sparse Finset

theorem scan_prefix {N M : ℕ} (h : N ≤ M) : ∃ ts, scan M = scan N ++ ts := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ h)
  change M+1 = N+1+k at hk
  rw [scan_eq,scan_eq,hk,List.range_add,List.filter_append]
  exact ⟨_,rfl⟩

theorem filtered (D k : ℕ) :
    (scan (searchLimit (k + Nat.clog 2 D))).filter (fun p => decide (¬p ∣ D)) =
      (pool D k).sort (· ≤ ·) := by
  rw [scan_sorted]
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    ((pairwise_sort _ _).filter _) (pairwise_sort _ _) ?_
  rw [List.perm_ext_iff_of_nodup ((sort_nodup _ _).filter _) (sort_nodup _ _)]
  simp [pool]

theorem first (k : ℕ) : (scan (searchLimit k)).take k = primes 1 k := by
  have he := filtered 1 k
  simp only [show Nat.clog 2 1 = 0 by simp,add_zero] at he
  have hf : (scan (searchLimit k)).filter (fun p => decide (¬p ∣ 1)) = scan (searchLimit k) := by
    apply List.filter_eq_self.mpr
    intro p hp
    rw [scan_sorted,mem_sort] at hp
    exact decide_eq_true (Nat.prime_of_mem_primesLE hp).not_dvd_one
  rw [hf] at he
  rw [he,primes]

theorem monotone : Monotone searchLimit := by
  intro a b h
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.succ_le_succ h))
    (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.succ_le_succ h)))

theorem take_eq {k m : ℕ} (h : k ≤ m) :
    (scan (searchLimit m)).take k = primes 1 k := by
  obtain ⟨ys,he⟩ := scan_prefix (monotone h)
  have hh := (primes_spec 1 Nat.one_pos k).1
  rw [← first,List.length_take] at hh
  rw [he,List.take_append_of_le_length (by omega),first]

def ceiling (n W : ℕ) := (n+1) * logs n W

def supply (n W : ℕ) := scan (searchLimit (ceiling n W))

def request (d W : ℕ) := Nat.clog 2 (2*Gram.cap d W + 1)

theorem request_le (n W d : ℕ) (hd : d ≤ n) :
    request d W ≤ ceiling n W := by
  by_cases hz : d = 0
  · subst d
    have ht : request 0 W = 2 := by
      simp only [request,Gram.cap,Nat.factorial_zero,pow_zero,mul_one]
      decide
    rw [ht]
    exact (show 2 ≤ logs n W by unfold logs; omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  · rw [request,← (moduli_spec 1 _ Nat.one_pos).1]
    exact (rounds_le hd (Nat.pos_of_ne_zero hz)).trans (Nat.mul_le_mul_right _ (by omega))

theorem supply_eq (n W d : ℕ) (hd : d ≤ n) :
    (supply n W).take (request d W) = moduli 1 (Gram.cap d W) :=
  take_eq (request_le n W d hd)

end DyadicRank.PrimeTable
