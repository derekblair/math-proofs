import MathProofs.DyadicRank.StoredSinkWrapped
import MathProofs.DyadicRank.StoredIndexGenerator

/-! Compare the entire dirty-bank result, measured cursor and issue
charge with the program from the installed index. This is pointwise
at the incoming work state of each admissible prime request. -/
noncomputable section
namespace DyadicRank.StoredSink
open Route (Input)
open StoredDispatch (Ready Work)
open StoredIndex (priced Fits Space)
open StoredNet (family)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Input n} {g d : Bank} {s : Space} {x : Work}

theorem index_program (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hd : StoredDispatch.space n (Arena.entries N) ≤ d.size)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) (w : ℕ)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) (hx : Ready (n+n) b r x) :
    let e := Arena.entries N
    let a := StoredIndex.prepare o e p b r w g d s
    (priced e a q x).1 = family o N p b q := by
  obtain ⟨he,_,_⟩ := StoredIndex.prepare_spec o p b r w hg d hs
  obtain ⟨hf,_,_⟩ := StoredDispatch.launch_spec o hr hp ha hd q hq hx
  dsimp only [priced]
  rw [he]
  dsimp only [StoredDispatch.generate]
  rw [StoredRaw.read_spec hg]
  exact hf

theorem indexed_eq (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : MomentStream.Encoded N g) (hd : StoredDispatch.space n (Arena.entries N) ≤ d.size)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) (w : ℕ)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) (hx : Ready (n+n) b r x)
    (L : ℕ) (src : Bank) :
    let e := Arena.entries N
    let a := StoredIndex.prepare o e p b r w g d s
    prepare L (priced e a q x).1 src = wrapped o N p b L q src := by
  dsimp only
  rw [index_program o hr hp ha hg hd hs w q hq hx,wrapped_eq]

end DyadicRank.StoredSink
