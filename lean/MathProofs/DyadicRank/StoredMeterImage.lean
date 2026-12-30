import MathProofs.DyadicRank.StoredMeterPrice
import MathProofs.DyadicRank.StoredThreadGenerate

/-! The root certificate refers to the final heap after every insertion.
This lets the reader charge queries even when a view survives its turn. -/
noncomputable section
namespace DyadicRank.StoredMeter
open StoredPath (Heap Cursor PanelAt Forest start build)
open StoredIndex (Space address)
open StoredStream (clean routing)
open StoredFlat (panels)
open Route (Panel Input route)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A p : ℕ} {s : Space} {d : Bank} {m : Heap}
  {ps : List (Panel n)} {rs : List ℕ}

theorem member (hf : Forest A m ps rs) {i : ℕ} (hi : i ∈ rs) :
    ∃ P : Panel n, PanelAt A m P i := by
  induction hf with
  | nil => simp at hi
  | cons h _ ih =>
    rcases List.mem_cons.mp hi with rfl|ha
    · exact ⟨_,h⟩
    · exact ih ha

def roots (A : ℕ) (ps : List (Panel n)) (c : Cursor) :=
  (StoredRoots.scan A c.bank ps.length 0).1

set_option maxHeartbeats 1500000 in
theorem image (o : Order (Fin n)) (N : Input n)
    (hs : StoredPath.Fits n (Arena.entries N) s) (hd : StoredThread.slots n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let A := address n e
    let z := (StoredThread.install o (clean N) e s d).1
    let ps := panels n (depth o) (route (clean N) (depth o) o.vertices).1
    Forest A z.1 ps (roots A ps z.2) := by
  let e := Arena.entries N
  let A := address n e
  let v : Heap := ⟨1,s.data,0⟩
  let b := build A (clean N) (depth o) o.vertices v
  obtain ⟨hn,ha,hr⟩ := StoredPath.widths n e
  have hm : StoredPath.Room A v (routing n e) := ⟨Nat.zero_lt_one,hs.data,ha⟩
  obtain ⟨_,hf⟩ := StoredPath.build_spec hn (clean N) (depth o) o.vertices
    (hm.less (StoredStream.routing_le o N))
  have hk : b.1.length ≤ 4*n := hf.length_eq.symm.trans_le (StoredFlat.panels_le o _)
  have hl : b.1.length*A ≤ StoredPath.rootEnd n e := Nat.mul_le_mul_right A hk
  have he := (StoredRoots.write_spec b.1 (StoredPath.forest_fits hf)
    (hl.trans hs.roots) (hl.trans_lt hr)).2.2
  have hu := (StoredPath.dump_spec A b.1 (start s.roots)).1
  change (StoredPath.dump _ _ _).bank = (StoredRoots.write A b.1 s.roots).1 at hu
  dsimp only [roots]
  rw [(StoredThread.install_spec o N hs hd).1,StoredPath.install,StoredPath.stream_eq]
  dsimp only
  rw [hu,hf.length_eq]
  unfold StoredRoots.read at he
  rw [he]
  exact hf

theorem installed_le (o : Order (Fin n)) (N : Input n)
    (hs : StoredPath.Fits n (Arena.entries N) s) (hd : StoredThread.slots n (Arena.entries N) ≤ d.size)
    (z : Run n p) (xs : List (ℕ × Fin n × Fin n)) (ys : List (ℕ × Fin n))
    (hi : xs.length ≤ z.binary) (hj : ys.length ≤ z.filters) :
    let e := Arena.entries N
    let A := address n e
    let t := (StoredThread.install o (clean N) e s d).1
    let ps := panels n (depth o) (route (clean N) (depth o) o.vertices).1
    let rs := roots A ps t.2
    (∀ a ∈ xs, a.1 ∈ rs) → (∀ a ∈ ys, a.1 ∈ rs) →
      readPairs A t.1.mem xs + readMasks A t.1.mem ys ≤ fee A z := by
  intro e A t ps rs hx hy
  have hf := image o N hs hd
  exact read_le z xs ys (fun a ha => member hf (hx a ha)) (fun a ha => member hf (hy a ha)) hi hj

end DyadicRank.StoredMeter
