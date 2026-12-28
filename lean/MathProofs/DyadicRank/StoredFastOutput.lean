import MathProofs.DyadicRank.StoredFastDirect
import MathProofs.DyadicRank.StoredFastSigned

/-! A concrete screening algorithm and a packed answer interval for
every signed site. The fixed charge is kept separate. The per-site
price includes the copy into the caller's destination. -/
noncomputable section
namespace DyadicRank.StoredFast
open Batch (bits lt_two_pow)
open StoredBatch.Packed (space)
open StoredJet (Site)
open Sieve.Pinned (Rows entry tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open MomentLocal (quota)
open WordSieve (bound)
variable {n M r p k : ℕ} {N : Fin n → List (Fin n)}

def write (N : Fin n → List (Fin n)) (M L : ℕ) (w : Rows n p) (d : Bank)
    (old : OddBank 2 (bound n M p)) (k : ℕ) (a : Bank) :=
  let y := profile PrimeTable.direct N M L w d old
  let z := output k (bits (bound n M p)) y.1 a
  (z.1,y.2+z.2)

def writeRate (n M p Q C k : ℕ) :=
  oddRate 2 n M p Q C + (2+p)*outCost k ((2+p)*n) (bits (bound n M p))

set_option maxHeartbeats 1200000 in
theorem write_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (d : Bank) (hd : space n p (oddBits 2 (bound n M p)) (oddLength o N M r p) ≤ d.size)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (hu : k+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let Q := quota n (Arena.entries N) r p
    let C := coefficient (depth o) p (oddBits 2 (bound n M p))
    let h := bits (bound n M p)
    let z := write N M (Q*C) w d old k a
    Window k (k+(2+p)*n*(h+1)) a z.1 ∧
      (∀ i : Site n p, answer k h z.1 i = entry N w i.1 i.2) ∧
      z.2 ≤ directFixed n M p (Q*C) + Q*writeRate n M p Q C k := by
  let Q := quota n (Arena.entries N) r p
  let C := coefficient (depth o) p (oddBits 2 (bound n M p))
  let h := bits (bound n M p)
  let y := profile PrimeTable.direct N M (Q*C) w d old
  have hQ : n ≤ Q := (Nat.le_succ n).trans (MomentLocal.quota_base n (Arena.entries N) hr hp).1
  have hs : Fintype.card (Site n p) = (2+p)*n := by
    simp only [Site,Sieve.Pinned.Role,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_bool,Fintype.card_fin]
  obtain ⟨he,hc⟩ := direct o hn w hm hw hr hp ha d hd old
  have hz (i : Site n p) : |y.1 i| < ((2^h : ℕ) : ℤ) := by
    have ey : y.1 = (fun j => entry N w j.1 j.2) := he
    rw [ey]
    exact (tape_entry_bound o N hn w hm hw i).trans_lt (Int.ofNat_lt.mpr (lt_two_pow _))
  have hv := output_spec y.1 hz (k := k) (a := a) (by rw [hs]; exact hu)
  rw [hs] at hv
  obtain ⟨hf,hi,ht⟩ := hv
  refine ⟨hf,fun i => (hi i).trans (congrFun he i),?_⟩
  exact (Nat.add_le_add hc (ht.le.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left (2+p) hQ)))).trans_eq (by unfold writeRate; ring)

end DyadicRank.StoredFast
