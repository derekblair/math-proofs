import MathProofs.DyadicRank.StoredHeadCompile
import MathProofs.DyadicRank.StoredWordPanelSupply

/-! Every prime gets the same capacity, selected before specialization.
The empty original host bypasses all support storage. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open Route (Input route)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n : ℕ} {N : Input n} {d : Bank}

def builder (n p b : ℕ) (d : Bank) : StoredPad.Builder n p := fun o N =>
  let B := (StoredBuild.prepare N).1
  let T := (route B.rows (depth o) o.vertices).1
  let A := bits (capacity N)
  fun q =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    StoredNet.program (compile (p := p) A b q.val d B (depth o) o.vertices T 0 (fun _ => []))

theorem builder_eq (hd : capacity N ≤ d.size) (o : Order (Fin n)) (p b : ℕ) :
    builder n p b d o N = StoredStream.builder n p b o N := by
  funext q
  letI : Fact q.val.Prime := ⟨q.property⟩
  exact congrArg StoredNet.program (compile_eq (p := p) (q := q.val) hd b (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => []))

def room (n e : ℕ) := space (n+n) (e+2*n)

theorem enlarged (a : Fin n) : capacity (StoredPad.hostList N a) = room n (Arena.entries N) := by
  rw [capacity,StoredPad.entries_eq,room]

theorem family_eq (hd : room n (Arena.entries N) ≤ d.size) (o : Order (Fin n)) (p b : ℕ) :
    StoredPad.family o N (builder (n+n) p b d) =
      StoredPad.family o N (StoredStream.builder (n+n) p b) := by
  by_cases h : 0 < n
  · have hs := (enlarged (N := N) ⟨0,h⟩).trans_le hd
    simp only [StoredPad.family,dite_eq_left h,builder_eq hs]
  · simp only [StoredPad.family,dite_eq_right h]

end DyadicRank.StoredHead
