import MathProofs.DyadicRank.MomentStreamBoot

/-! The external parameters are order and raw count. In particular no
degree, offset table, reversed listing or list of universal rows is used. -/
noncomputable section
namespace DyadicRank.MomentStream
open Batch (bits lt_two_pow)
open MomentSep.Marks (hits)
open Route (Input)
open Sieve.Pinned.Discovery (ids)
open Sieve.Pinned.Discovery.Neighbor (vertices vertices_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n e : ℕ} {N : Input n} {a b : Bank}

def size (n e : ℕ) := (n+e)*bits n
def width (n e : ℕ) := bits (size n e)

theorem fits (n e : ℕ) : n*bits n < 2^width n e :=
  (Nat.mul_le_mul_right _ (Nat.le_add_right n e)).trans_lt (lt_two_pow _)

def Encoded (N : Input n) (b : Bank) :=
  Reads (width n (Arena.entries N)) b 0 (stream N (List.finRange n))

def scan (n e : ℕ) (b a : Bank) := vertices (visit b e) (boot (width n e) n a)

def cost (n e j : ℕ) :=
  let A := width n e
  startCost A (bits n) n + bill A (bits n) n e j

def found (N : Input n) := hits N (List.finRange n)

theorem raw_eq (N : Input n) : raw N (List.finRange n) = Arena.entries N := by
  rw [raw,← List.sum_toFinset _ (List.nodup_finRange n),ids,Arena.entries]

theorem scan_spec (hr : Encoded N b) (hb : n*bits n ≤ a.size) :
    Done (scan n (Arena.entries N) b a) (size n (Arena.entries N)) (found N)
      (cost n (Arena.entries N) (found N).length) := by
  have ha := fits n (Arena.entries N)
  obtain ⟨hf,hc⟩ := boot_spec ha hb
  have h := fold N (List.finRange n) [] (boot (width n (Arena.entries N)) n a)
    ha hf (List.nodup_finRange n) (k := 0) rfl (empty_valid n) hr (raw_eq N).le
  rw [raw_eq,List.length_finRange,zero_add,add_comm (Arena.entries N) n,
    List.nil_append,hc] at h
  rw [scan,vertices_spec]
  exact h

end DyadicRank.MomentStream
