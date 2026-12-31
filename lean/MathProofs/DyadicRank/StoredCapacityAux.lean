import MathProofs.DyadicRank.StoredCapacityPlan

/-! Split off one common rank quota. All directory and packet
bounds use the raw occurrence count, including repetitions. -/
noncomputable section
namespace DyadicRank.StoredCapacity
open Batch (bits)
open StoredIndex (address)
open StoredTrie (stride)
open Route (height step)
variable {n e Q x y a b : ℕ}

theorem add_rate (hx : x ≤ Q*a) (hy : y ≤ Q*b) : x+y ≤ Q*(a+b) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add hx hy

theorem mul_rate (hx : x ≤ Q*a) (c : ℕ) : x*c ≤ Q*(a*c) := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hx

theorem max_rate (hx : x ≤ Q*a) (hy : y ≤ Q*b) : max x y ≤ Q*max a b :=
  max_le (hx.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    (hy.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

def linkedRate (n e : ℕ) :=
  let u := StoredLinked.width n e
  1+u+2*stride u

theorem linked_le (hn : n+1 ≤ Q) (he : e ≤ Q) :
    StoredLinked.footprint (StoredLinked.width n e) n e ≤ Q*linkedRate n e := by
  let u := StoredLinked.width n e
  have ht : 1 ≤ Q*1 := by omega
  exact add_rate (add_rate ht (Nat.mul_le_mul_right u hn))
    (mul_rate (show e+n ≤ Q*2 by omega) _)

def packetRate (n e : ℕ) :=
  let K := address (n+n) (e+2*n)
  max (1+height (n+n)*stride K) (12*bits (n+n))

theorem packet_le (hn : n+1 ≤ Q) (he : e ≤ Q) :
    StoredThread.space n e ≤ Q*packetRate n e := by
  let K := address (n+n) (e+2*n)
  have ht : 1 ≤ Q*1 := by omega
  have hh := Nat.le_mul_of_pos_left (height (n+n)*stride K) (show 0 < Q by omega)
  have hu : 3*(e+2*n)+(n+n)+1 ≤ Q*12 := by omega
  exact max_rate (add_rate ht hh) (mul_rate hu (bits (n+n)))

def routeRate (n : ℕ) :=
  height (n+n)*(5*step (n+n)+2*(height (n+n)+2)+6)

theorem route_le (hn : n+1 ≤ Q) (he : e ≤ Q) :
    StoredStream.routing (n+n) (e+2*n) ≤ Q*routeRate n := by
  have hs := mul_rate (show (n+n)+(e+2*n) ≤ Q*5 by omega) (step (n+n))
  have ht := mul_rate (show n+n ≤ Q*2 by omega) (height (n+n)+2)
  have hv : 3*(n+n) ≤ Q*6 := by omega
  exact (Nat.mul_le_mul_left (height (n+n)) (add_rate (add_rate hs ht) hv)).trans_eq
    (Nat.mul_left_comm _ _ _)

def directoryRate (n e : ℕ) :=
  let K := address (n+n) (e+2*n)
  1+routeRate n*stride K+8*K

theorem directory_le (hn : n+1 ≤ Q) (he : e ≤ Q) :
    StoredPath.dataEnd (n+n) (e+2*n) + StoredPath.rootEnd (n+n) (e+2*n) ≤
      Q*directoryRate n e := by
  let K := address (n+n) (e+2*n)
  have ht : 1 ≤ Q*1 := by omega
  exact add_rate (add_rate ht (mul_rate (route_le hn he) (stride K)))
    (mul_rate (show 4*(n+n) ≤ Q*8 by omega) K)

theorem work_le {r : ℕ} (hn : n+1 ≤ Q) (hr : r^2 ≤ Q) (b : ℕ) :
    StoredDispatch.area (n+n) b r ≤ Q*(4*b) ∧
      2*r*StoredDispatch.addr b r ≤ Q*(2*StoredDispatch.addr b r) := by
  have hh : r ≤ Q := by
    cases r with
    | zero => exact Nat.zero_le _
    | succ r =>
      rw [sq] at hr
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos r)).trans hr
  have hz : 2*r*(2*r*b) ≤ Q*(4*b) := by
    rw [show 2*r*(2*r*b) = r^2*(4*b) by ring]
    exact Nat.mul_le_mul_right _ hr
  exact ⟨max_le hz (mul_rate (show n+n ≤ Q*4 by omega) b),
    mul_rate (show 2*r ≤ Q*2 by omega) _⟩

end DyadicRank.StoredCapacity
