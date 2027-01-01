import MathProofs.DyadicRank.StoredBucketVisit
import MathProofs.DyadicRank.StoredWalkRun

/-! Infer the node capacity and width from the immutable file. Any
sufficiently large dirty scratch bank works. Only the correctness
argument refers to the heads made of lists. -/
noncomputable section
namespace DyadicRank.StoredWalk.Bucket
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Batch (bits lt_two_pow)
open StoredBit (Shape)
open StoredBit.Pattern (Role)
open File (shape pairs front)
variable {p n M : ℕ} {u b : Bank} {N : Graph n} {z : StoredBit.Pattern.Weight p n}

def width (s : Shape) := bits (s.e+s.n)
def span (s : Shape) := base s.n s.e * width s

def ingest (p n M : ℕ) (u b : Bank) :=
  let w := width (shape p n M u)
  scan n w (bits n) u (pairs p n M u) (front p n M) (clear w n b)

theorem ingest_spec (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) :
    let r := ingest p n M u b
    let v := (File.collect u (bits n) (pairs p n M u) (front p n M) (File.empty n)).1
    Ready (width (shape p n M u)) (raw N) r v ∧ r.used = raw N ∧
      r.probes = (raw N+n)*(bits n+bits n) ∧ r.heap.size = b.size := by
  obtain ⟨xs,hl,ht,_,_,ho⟩ := h.payload
  let w := width (shape p n M u)
  have hr : base n (raw N) * w ≤ b.size := by rw [h.edge_count]; exact hb
  have hf : raw N+n < 2^w := by rw [h.edge_count]; exact lt_two_pow _
  obtain ⟨hs,hk,_,_,hp,_⟩ := clear_spec
    ((Nat.mul_le_mul_right w (show n ≤ base n (raw N) by unfold base; omega)).trans hr)
  have hc : (clear w n b).used + xs.length = raw N + (File.select n xs).length := by
    rw [hk,hl,ho.length_eq,List.length_finRange,Nat.zero_add]
  obtain ⟨ha,hu,hp',hs'⟩ := scan_spec xs ht hc (boot hr)
    (show n ≤ 2^w by omega) (by omega)
  dsimp only [ingest]
  rw [h.count, ← hl]
  exact ⟨ha,hu,hp'.trans (by rw [hp, Nat.zero_add]),hs'.trans hs⟩

def rows (p n M : ℕ) (u b : Bank) :=
  compact n (width (shape p n M u)) (ingest p n M u b)

theorem rows_spec (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) :
    let r := rows p n M u b
    r.1 = File.rows p n M u ∧ r.2 = n + 2*raw N := by
  obtain ⟨hu,hc⟩ := compact_spec (ingest_spec h hb).1.rows
  refine ⟨hu,?_⟩
  change (rows p n M u b).1 = File.rows p n M u at hu
  change 3*(rows p n M u b).2 = 2*(rows p n M u b).1.reads + n at hc
  rw [hu, h.read.1, (Stamp.compact_spec N).2.2.1] at hc
  omega

def run (p n M : ℕ) (u b : Bank) :=
  let s := shape p n M u
  let a := (rows p n M u b).1
  let f := plan s (Stamp.recover a) (File.weight M u) (order p n)
  s.pinScan ((p+2)*n) (s.pairs f (File.allocate s a))

theorem run_eq (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) :
    run p n M u b = File.run p n M u := by
  dsimp only [run, File.run]
  rw [(rows_spec h hb).1]

def pin (p n M : ℕ) (u b : Bank) (j : Role p × Fin n) :=
  (StoredBit.Pins.read (shape p n M u).radius (run p n M u b) ((order p n).symm j)).1

theorem pins (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) (hp : 0 < p) :
    (∀ j, pin p n M u b j = StoredBit.Pattern.target N z j) ∧
    ∀ r : Role p, ∑ x, pin p n M u b (r,x) = Raw.mass (Raw.maps (StoredBit.Pattern.edges p) N true) z := by
  simp only [pin, run_eq h hb]
  exact ⟨h.pins hp, h.total hp⟩

end DyadicRank.StoredWalk.Bucket
