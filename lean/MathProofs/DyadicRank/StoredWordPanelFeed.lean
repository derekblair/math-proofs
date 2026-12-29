import MathProofs.DyadicRank.StoredWordPanelTree
import MathProofs.DyadicRank.StoredWordFactors

/-! Probe the target and the retained rows in the same directory.
Replay reads just the pivot columns, then the right bank uses the
selected rows themselves. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Input Panel panel)
variable {n b q : ℕ} [Fact q.Prime]

def project (b q : ℕ) (P : Panel n) {s : Finset (Fin n)} (u : Finset s) :=
  let w := transcript b q P u
  (StoredWord.targets b q (Matrix.of fun i : u => bit P i.val.val)
    (Matrix.of fun x : s => bit P x.val) w.1).1

theorem project_eq (b q : ℕ) (N : Input n) (xs ys : List (Fin n)) (u : Finset xs.toFinset) :
    project b q (panel (clean N) xs ys).1 u =
      (StoredWord.project b q (Sparse.support N xs.toFinset ys.toFinset) u).1 := by
  have he (i : xs.toFinset) : bit (panel (clean N) xs ys).1 i.val =
      StoredPivot.mat ℕ (Sparse.support N xs.toFinset ys.toFinset) i :=
    funext (bit_eq N xs ys i)
  simp only [project,transcript_eq,he,StoredWord.project]
  rfl

def factors (I : Type) (b q : ℕ) (P : Panel n) (s : Finset (Fin n)) : StoredBuild.Col n I :=
  let u := plan b q P s
  let C := project b q P u
  (StoredPivot.order u).map fun i =>
    (fun x => StoredDigit.numeral b (if hx : x ∈ s then C ⟨x,hx⟩ i else 0),
     fun y => StoredDigit.numeral b (bit P i.val.val y))

theorem factors_eq (I : Type) (hq : q ≤ 2^b) (N : Input n) (xs ys : List (Fin n)) :
    factors I b q (panel (clean N) xs ys).1 xs.toFinset =
      StoredBuild.factors I q b N xs.toFinset ys.toFinset := by
  refine Eq.trans ?_ (StoredWord.factors_spec I hq N xs.toFinset ys.toFinset).1
  unfold factors
  rw [plan_eq b q N xs ys]
  simp only [project_eq,bit_eq,StoredWord.factors,StoredWord.bank]

end DyadicRank.StoredStream
