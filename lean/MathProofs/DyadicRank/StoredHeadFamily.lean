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

def envelope (n h : ℕ) := (h+1)*n+1

def choices (n p h : ℕ) :=
  controls (decisionFee (precision n p (envelope n h)) p) h

def build (o : Order (Fin n)) (N : Input n) (p b : ℕ) (d : Bank) :=
  let B := (StoredBuild.prepare N).1
  let T := (route B.rows (depth o) o.vertices).1
  let A := bits (capacity N)
  fun q : Radix.PrimeTape.Entry =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    let z := compile (p := p) (envelope n (depth o)) A b q.val d B (depth o) o.vertices T 0
      (fun _ => [])
    (StoredNet.program z.1,z.2)

theorem build_eq (hd : capacity N ≤ d.size) (o : Order (Fin n)) (p b : ℕ)
    (q : Radix.PrimeTape.Entry) :
    build o N p b d q = (StoredStream.builder n p b o N q,choices n p (depth o)) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hs : 0+(depth o+1)*n+1 ≤ envelope n (depth o) := by simp [envelope]
  have he := compile_eq (p := p) (q := q.val) hd b (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => []) hs
  exact congrArg (fun z : StoredNet.Net (StoredJet.Site n p) Unit × ℕ =>
    (StoredNet.program z.1,z.2)) he

def builder (n p b : ℕ) (d : Bank) : StoredPad.Builder n p := fun o N =>
  let F := build o N p b d
  fun q => (F q).1

theorem builder_eq (hd : capacity N ≤ d.size) (o : Order (Fin n)) (p b : ℕ) :
    builder n p b d o N = StoredStream.builder n p b o N := by
  funext q
  exact congrArg Prod.fst (build_eq hd o p b q)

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
