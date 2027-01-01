import MathProofs.DyadicRank.StoredThreadRoute

/-! Fit the frame stack at the same address width as the node bank.
The return value includes the dirty stack bank for a different use. -/
noncomputable section
namespace DyadicRank.StoredThread
open StoredPath (Heap Cursor rate start)
open StoredIndex (Space address)
open StoredStream (clean routing)
open Route (Input height)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e : ℕ} {s : Space} {d : Bank}

def slots (n e : ℕ) := StoredStack.capacity (address n e) (height n)

theorem slots_le (n e : ℕ) : slots n e ≤ StoredPath.dataEnd n e := by
  have h : height n ≤ routing n e := by
    cases n with
    | zero => simp [height]
    | succ n =>
      have hv : 0 < Route.level (n+1) (n+1) e := by unfold Route.level; omega
      exact Nat.le_mul_of_pos_right _ hv
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def extra (n e : ℕ) := 2*(routing n e*rate (address n e))

def install (o : Order (Fin n)) (N : Input n) (e : ℕ) (s : Space) (d : Bank) :=
  stream (address n e) N (depth o) o.vertices ⟨1,s.data,0⟩ (start s.roots) ⟨d,0⟩

set_option maxHeartbeats 1400000 in
theorem install_spec (o : Order (Fin n)) (N : Input n)
    (hs : StoredPath.Fits n (Arena.entries N) s) (hd : slots n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let z := install o (clean N) e s d
    z.1 = StoredPath.install o (clean N) e s ∧ Window 1 (slots n e) d z.2.mem ∧
      z.2.cost ≤ extra n e := by
  let e := Arena.entries N
  let A := address n e
  let u : Heap := ⟨1,s.data,0⟩
  obtain ⟨hn,ha,_⟩ := StoredPath.widths n e
  have hf : Fits A (height n) ⟨d,0⟩ := ⟨hd,(slots_le n e).trans_lt ha⟩
  obtain ⟨he,hc⟩ := stream_spec (clean N) (depth o) o.vertices u (start s.roots) hf
  have hm : StoredPath.Room A u (routing n e) := ⟨Nat.zero_lt_one,hs.data,ha⟩
  have hb := ((StoredPath.build_spec hn (clean N) (depth o) o.vertices
    (hm.less (StoredStream.routing_le o N))).1.more (StoredStream.routing_le o N)).cost
  refine ⟨he,hc.edit,?_⟩
  have h := hc.fee
  rw [he,StoredPath.stream_eq] at h
  dsimp only [install,extra,u,e,A] at hb h ⊢
  omega

end DyadicRank.StoredThread
