import MathProofs.DyadicRank.StoredReuseBudget
import MathProofs.DyadicRank.StoredFastLoopPeak

/-! Use the maximum returned by the selector on the actual list of
primes. Only the supplied program's ledger bound remains as a size
premise. The number of arithmetic instructions is not a rank claim. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit (Shape)
open StoredBit.FastLoop (Rows peak peak_spec volume)
open StoredBit.Shape
variable (s : Shape) (N : Rows) (d : (q : ℕ) → Round q) (b : Bank)

def width := peak s.n N s.screened
def quota (t : ℕ) := s.e * width s N + (s.n+1)*t

theorem observed_bits {t : ℕ} (hp : 1 ≤ s.p)
    (ht : (width s N)^2 ≤ t) (hu : t ≤ (width s N)^s.p)
    (hv : volume N (List.range s.n) ≤ s.e) (hb : s.cells*s.machine.word ≤ b.size)
    (hd : ∀ q ∈ s.screened, fitsRound (d q) s.p.factorial ∧
      endPos (d q) ≤ StoredBit.words s.n s.e + s.ledger (quota s N t)) :
    (∀ q ∈ s.screened, (run (d q) b s.machine.word).answers =
      (d q).inputs.map (reply (d q).body (d q).out (d q).sites)) ∧
    ((PrimeTable.find 2 s.count).2 + (s.screened.map (perPrime s N d b)).sum) * s.tariff ≤
      (factor s.p (coefficient s.p) 0 * (600 * (16 * heapFactor s.p)^7)) *
        quota s N t * s.logSize ^ (s.p+10) := by
  obtain ⟨hr,hm,hs⟩ := peak_spec s.n N s.screened
  have ha : 1 ≤ width s N := hr
  have hn : s.n+1 ≤ quota s N t :=
    (Nat.le_mul_of_pos_right _ ((Nat.one_le_pow 2 _ ha).trans ht)).trans (Nat.le_add_left ..)
  have he : s.e ≤ quota s N t :=
    (Nat.le_mul_of_pos_right s.e ha).trans (Nat.le_add_right ..)
  have hx : width s N*s.e ≤ quota s N t := by
    rw [Nat.mul_comm]
    exact Nat.le_add_right ..
  have hy : width s N^2*s.n ≤ quota s N t := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul (Nat.le_succ _) ht).trans (Nat.le_add_left ..)
  have hz (q : ℕ) (hq : q ∈ s.screened) : sized s N d (quota s N t) (width s N) q :=
    ⟨hs q hq,(hd q hq).1,(hd q hq).2, (hd q hq).2.trans (s.cells_cover hm hu)⟩
  exact ⟨fun q hq => (prime_spec s N d b hp ha hn he hx hy hv hb hq (hz q hq)).1,
    budget_bits s N d b hp ha hn he hx hy hv hb hz⟩

end DyadicRank.StoredReuse.Machine
