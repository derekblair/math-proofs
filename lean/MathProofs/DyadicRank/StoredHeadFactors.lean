import MathProofs.DyadicRank.StoredHeadTree

/-! Replay against the same directory used to stage keys. Only
the transcript reader changes at the final basis. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open Route (Input Panel panel)
open StoredStream (clean bit)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n q : ℕ} [Fact q.Prime] {N : Input n} {d : Bank}

def project (A b q : ℕ) (d : Bank) (P : Panel n) {s : Finset (Fin n)} (u : Finset s) :=
  let w := (batch A b q d P u).1
  (StoredWord.targets b q (Matrix.of fun i : u => bit P i.val.val)
    (Matrix.of fun x : s => bit P x.val) w.1).1

theorem project_eq (hd : capacity N ≤ d.size) (b : ℕ) (xs ys : List (Fin n))
    (u : Finset xs.toFinset) :
    let P := (panel (clean N) xs ys).1
    project (bits (capacity N)) b q d P u = StoredStream.project b q P u := by
  simp only [project,(batch_spec (q := q) hd b xs ys u).1,StoredStream.project]

def factors (I : Type) (A b q : ℕ) (d : Bank) (P : Panel n) (s : Finset (Fin n)) :
    StoredBuild.Col n I :=
  let u := tree A b q d P s (Nat.clog 2 (Fintype.card s)) (StoredPivot.order s)
  let C := project A b q d P u
  (StoredPivot.order u).map fun i =>
    (fun x => StoredDigit.numeral b (if hx : x ∈ s then C ⟨x,hx⟩ i else 0),
     fun y => StoredDigit.numeral b (bit P i.val.val y))

theorem factors_eq (I : Type) (hd : capacity N ≤ d.size) (b : ℕ) (xs ys : List (Fin n)) :
    let P := (panel (clean N) xs ys).1
    factors I (bits (capacity N)) b q d P xs.toFinset =
      StoredStream.factors I b q P xs.toFinset := by
  dsimp only [factors,StoredStream.factors,StoredStream.plan]
  rw [tree_eq (q := q) hd b xs ys,project_eq (q := q) hd b xs ys]
  rfl

end DyadicRank.StoredHead
