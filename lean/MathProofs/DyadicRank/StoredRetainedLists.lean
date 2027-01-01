import MathProofs.DyadicRank.StoredRetainedWrite
import MathProofs.DyadicRank.StoredRetainedSigned

/-! Canonical instance from a graph with its order. The given rank
bound sizes the archive. The second bank uses the observed code sizes. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBit StoredLift
open StoredBit.FastLoop.Pivot.Access.Machine
open StoredBit.FastLoop.Pivot.Access.Machine.Archive (plan perm width fits)
open StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained (write write_spec input
  input_length input_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M : ℕ} (N : Route.Input n) (o : Order (Fin n))

def fileWidth (b : ℕ) := width (n+Arena.entries N+0+2^b+1)

def pack (r b : ℕ) :=
  let w := fileWidth N b
  let len := (plan n (Arena.entries N) 0 w).stop r
  write w 0 (input N o) (Array.replicate len 0)

def fromLists (a : Fin n) (r b : ℕ) : Input n :=
  ⟨N,o,a,Arena.entries N,0,fileWidth N b,(pack N o r b).bank⟩

theorem ready (a : Fin n) (b : ℕ) (hr : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (hb : DyadicRank.bounded (Sparse.host N) r (depth o) o.vertices) :
    (fromLists N o a r b).Valid r b ∧
    (pack N o r b).probes = fileWidth N b*(n+Arena.entries N+n) := by
  let e := Arena.entries N
  let w := fileWidth N b
  let t := plan n e 0 w
  have h := fits n e 0 (2^b)
  have hu : n+n < 2^w := h.count
  have hv : Arena.entries N+2*n < 2^w := h.hits
  have hd : Archive.file n e 0 w ≤ t.ids :=
    (show Archive.file n e 0 w ≤ Archive.seq n e 0 w from Nat.le_add_right ..).trans
      (Nat.le_add_right ..)
  have hl : 0+w*(input N o).length ≤ t.stop r := by
    rw [input_length,Nat.mul_add w (_+_) n,← Nat.add_assoc]
    exact hd.trans (t.ids_raw.trans (t.raw_stop r))
  have hz := write_spec (b := (Array.replicate (t.stop r) 0 : Bank))
    (input_bound N o (w := w) (by omega) (by omega))
    (by rw [Array.size_replicate]; exact hl)
  obtain ⟨hx,hy⟩ := StoredBit.FastLoop.Pivot.Access.Machine.Emit.packed_append.mp hz.packed
  rw [StoredBit.FastLoop.Pivot.Access.Machine.Double.source_size] at hy
  refine ⟨⟨rfl,h,hr,hn,hb,hx,hy,?_⟩,hz.probes.trans ?_⟩
  · exact (hz.window.size.trans (Array.size_replicate ..)).symm.le
  · rw [Nat.zero_add,input_length]

end DyadicRank.StoredRetained
