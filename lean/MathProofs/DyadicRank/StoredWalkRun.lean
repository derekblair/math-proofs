import MathProofs.DyadicRank.StoredWalkInput

/-! The inputs of the direct run are the three parameters p,n,M and
one immutable bit file. The survey precedes the choice of bank size.
All signed replies share a single result frame. -/
noncomputable section
namespace DyadicRank.StoredWalk.File
open StoredBit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

def allocate (s : Shape) (a : Stamp.State s.n) : Bank :=
  let cap := 7 + 2*((s.p+2)*s.n) + 6*(partitions s.p).length*(1+(3*s.p+2)*(Stamp.measure a).1)
  Array.replicate (cap * s.machine.word) 0

def run (p n M : ℕ) (u : Bank) :=
  let s := shape p n M u
  let a := rows p n M u
  let f := plan s (Stamp.recover a) (weight M u) (order p n)
  s.pinScan ((p+2)*n) (s.pairs f (allocate s a))

def pin (p n M : ℕ) (u : Bank) (j : Pattern.Role p × Fin n) :=
  (Pins.read (shape p n M u).radius (run p n M u) ((order p n).symm j)).1

variable {p n M : ℕ} {u : Bank} {N : Graph n} {z : Pattern.Weight p n}

theorem plan_recover (s : Shape) (G : Graph s.n) (w : Pattern.Weight s.p s.n) :
    plan s (Stamp.recover (Stamp.compact G)) w (order s.p s.n) =
      plan s G w (order s.p s.n) := by
  simp only [plan, compile, Stamp.build_recover]

theorem Valid.frame (h : Valid M u N z) :
    run p n M u = output (shape p n M u) N z := by
  obtain ⟨hr, hw, _⟩ := h.read
  have ha : allocate (shape p n M u) (Stamp.compact N) = bank (shape p n M u) N := by
    simp only [shape, allocate, Stamp.measure_eq, bank, capacity]
  dsimp only [run, shape]
  unfold shape at ha
  rw [hr, hw, ha, plan_recover]
  rfl

theorem Valid.edge_count (h : Valid M u N z) : raw N = (shape p n M u).e := by
  simp [shape, h.count]

theorem Valid.pins (h : Valid M u N z) (hp : 0 < p) (j : Pattern.Role p × Fin n) :
    pin p n M u j = Pattern.target N z j := by
  rw [pin, h.frame]
  exact answer_eq (shape p n M u) N z hp h.edge_count h.read.2.2.1 h.bound j

theorem Valid.total (h : Valid M u N z) (hp : 0 < p) (r : Pattern.Role p) :
    ∑ x, pin p n M u (r,x) = Raw.mass (Raw.maps (Pattern.edges p) N true) z := by
  simp only [pin, h.frame]
  exact sum_answers (shape p n M u) N z hp h.edge_count h.read.2.2.1 h.bound r

end DyadicRank.StoredWalk.File
