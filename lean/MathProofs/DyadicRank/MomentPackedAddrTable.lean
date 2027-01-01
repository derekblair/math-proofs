import MathProofs.DyadicRank.MomentPackedAddrScatter

/-! Use the same array first for linked lists and then for two sums.
The two executions produce identical bits. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Batch (bits)
open MomentDensity (degree batches)
open MomentTrial (width)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k A : ℕ}

def build (A k : ℕ) (N : Input n) (a : Bank) :=
  bind (discover A k N a) fun x =>
  bind (accumulate A k (heads k n) (2*bits n) (degree N) x) fun y =>
    accumulate A k (atRecords k n) (width n) (batches N) y

theorem sum_bounds (hk : limit k n < 2^A) :
    heads k n+n*(2*bits n) < 2^A ∧ atRecords k n+n*width n < 2^A ∧
    bits n ≤ width n := by
  have h : atRecords k n ≤ limit k n := Nat.le_add_right _ _
  exact ⟨h.trans_lt hk,hk,by unfold width MomentTicket.width; omega⟩

theorem build_bill (hk : limit k n < 2^A) (N : Input n) (a : Bank)
    (ha : limit k n ≤ a.size) :
    Bill A (build A k N a) (prepare k N a).1 (probesTotal N) := by
  have hs := (fitsScan k n).trans_lt hk
  have ht := (bounds hs).1
  obtain ⟨he,hr,hw⟩ := sum_bounds hk
  rw [build,probesTotal,Nat.add_assoc (scanProbes N)]
  apply Bill.next (discover_bill hs N a ((fitsScan k n).trans ha))
  apply Bill.next (accumulate_bill ht he (by omega) (degree N) _)
  exact accumulate_bill ht hr hw (batches N) _

theorem ready (p : ℕ) (N : Input n) (a : Bank) (ha : limit (room n p) n ≤ a.size) :
    let k := room n p
    let b := addr (bits n) p
    let y := build b k N a
    Window k (limit k n) a y.1 ∧ Ready k N y.1 ∧ y.2.1 = probesTotal N ∧
      y.2.2 ≤ probesTotal N*(4*b) := by
  have t := build_bill (address_lt n p _ le_rfl) N a ha
  obtain ⟨e,r,_⟩ := prepare_spec N ha
  dsimp only
  rw [t.1]
  exact ⟨e,r,t.2⟩

end DyadicRank.MomentPacked.Cursor
