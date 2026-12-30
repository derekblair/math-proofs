import MathProofs.DyadicRank.StoredEdgeRecycle
import MathProofs.DyadicRank.StoredLinkedRun

/-! After the last linked read, the pair tape, directory and cells
are dead. Hand precisely this bank to the eight-span allocator.
The packet bank stays live and supplies the validated graph. -/
noncomputable section
namespace DyadicRank.StoredEdge
open Batch (bits)
open StoredLinked (width write write_spec extra)
open StoredFast (OddBank)
open StoredCover (reply)
open StoredPhysical (paid)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n e p r M j l : ℕ} {N : Route.Input n} {o : Order (Fin n)} {m d u : Bank}

def Ready (n e : ℕ) (m : Bank) :=
  ∃ (o : Order (Fin n)) (N : Route.Input n), Arena.entries N = e ∧ Input o N m

theorem capacity (h : Ready n e m) (hd : StoredThread.space n e ≤ d.size) :
    StoredThread.space n e ≤ (write (width n e) n e (unpack n e m).1 d).1.size := by
  obtain ⟨o,N,rfl,hi⟩ := h
  exact StoredLinked.capacity ⟨o,N,rfl,(unpack_spec hi).2.1⟩ hd

def run (n e p r M : ℕ) (m : Bank) (h : Ready n e m) (d : Bank)
    (hd : StoredThread.space n e ≤ d.size) (l : ℕ) (u : Bank)
    (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :=
  let x := unpack n e m
  let y := write (width n e) n e x.1 d
  let z := recycle n e p r M y.1 (capacity h hd) x.1 l u prev j a
  (z.1,z.2.1,z.2.2+(x.2+y.2))

def reading (n e : ℕ) :=
  price n e + (StoredInput.stamp n e + extra (width n e) n e)

def charge (n e p r M j l cap : ℕ) :=
  allowance n e p r M j l (bits cap) + reading n e

set_option maxHeartbeats 3000000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : Input o N m) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : space n (Arena.entries N) p r M ≤ m.size)
    (prev : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := run n e p r M m ⟨o,N,rfl,hg⟩ d hd l u prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (WordSieve.bound n M p) ≤ charge n e p r M j l m.size := by
  obtain ⟨he,hx,hc⟩ := unpack_spec hg
  obtain ⟨hu,hy,hf⟩ := write_spec hx ((StoredInput.size_le _ _).trans hd)
  have ht := (Nat.zero_add _).trans_le ((max_le_iff.mp hs).2.trans_eq he.size.symm)
  obtain ⟨hb,hz⟩ := recycle_spec o hn rows hm hw hi hr hp ha hy
    (hd.trans_eq hu.size.symm) ht prev a hout
  rw [he.size] at hz
  exact ⟨hb,StoredDispatch.add_price hz (Nat.add_le_add hc.le hf.le)⟩

theorem run_short (hg : Input o N m) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : m.size < StoredArena.room n (Arena.entries N) p r M)
    (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :
    let e := Arena.entries N
    run n e p r M m ⟨o,N,rfl,hg⟩ d hd l u prev j a =
      (false,a,StoredOrder.fee n e+bits n+StoredReserve.checkFee (bits m.size) 8+reading n e) := by
  obtain ⟨he,hx,hc⟩ := unpack_spec hg
  obtain ⟨hu,hy,hf⟩ := write_spec hx ((StoredInput.size_le _ _).trans hd)
  have ht := he.size.trans_lt (hs.trans_eq (Nat.zero_add _).symm)
  have hz := recycle_short (l := l) (u := u) hy (hd.trans_eq hu.size.symm) ht prev j a
  rw [he.size] at hz
  dsimp only [run]
  rw [hz,hc,hf]
  rfl

end DyadicRank.StoredEdge
