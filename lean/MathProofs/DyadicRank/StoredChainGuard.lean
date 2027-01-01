import MathProofs.DyadicRank.StoredChainGuardScan

/-! Reserve all scans, even after rejection. An incidence pays
two degree reads, one comparison, one membership probe, an ID
comparison and list control in addition to the census columns.
The row allowance includes the census write, panel reads, the
diagonal probe, two degree reads, the increment and equality test.
Trie nodes and list steps here are logical operations. -/
namespace DyadicRank.StoredChain
open Finset Batch
open Route (Input Panel height)
open MomentSep (tally tally_eq)
open Sieve.Pinned.Discovery (prepare prepare_cost keys keys_length keys_bound)
variable {n : ℕ}

def incidenceRate (n : ℕ) := 3*(height n+1)+bits n+height n+6

def headerRate (n : ℕ) := 8*(height n+1)+2*bits n+8

def scanFee (b : Panel n) (x : Fin n) :=
  let l := keys b x
  (tally (bits n) l).2 + l.length * incidenceRate n + headerRate n

def testFee (N : Input n) := (prepare N).2 + ∑ x, scanFee (prepare N).1 x

def testPrice (n e : ℕ) :=
  (n+e)*Route.step n+n*(height n+2)+
    (e*(bits n+incidenceRate n)+n*headerRate n)

theorem scanFee_eq (N : Input n) (x : Fin n) :
    scanFee (prepare N).1 x =
      (keys (prepare N).1 x).length * (bits n+incidenceRate n)+headerRate n := by
  have h : (keys (prepare N).1 x).length < 2^bits n := by
    rw [keys_length]
    exact degree_fit N x
  simp only [scanFee,tally_eq _ h,Nat.mul_add]

theorem test_bound (N : Input n) : testFee N ≤ testPrice n (Arena.entries N) := by
  unfold testFee testPrice
  simp_rw [scanFee_eq]
  rw [sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  exact Nat.add_le_add (prepare_cost N)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (keys_bound N)) _)

end DyadicRank.StoredChain
