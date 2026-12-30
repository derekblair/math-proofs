import MathProofs.DyadicRank.StoredWordPanel
import MathProofs.DyadicRank.StoredWordTree

/-! Select IDs directly from a routed panel. At each merge the
head comparison scan receives the ordered keys for this pool. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Input Panel panel row)
variable {n : ℕ}

def transcript (b q : ℕ) (P : Panel n) {s : Finset (Fin n)} (u : Finset s) :=
  (run b q (fun i : u => (row P i.val.val).keys)).1

theorem transcript_eq (b q : ℕ) (N : Input n) (xs ys : List (Fin n)) (u : Finset xs.toFinset) :
    transcript b q (panel (clean N) xs ys).1 u =
      StoredWord.run b q (fun i : u => Sparse.support N xs.toFinset ys.toFinset i.val) := by
  simp only [transcript,panel_keys N xs ys]
  exact prepared_run b q N xs.toFinset ys.toFinset u

def keep (b q : ℕ) (P : Panel n) {s : Finset (Fin n)} (u : Finset s) :=
  ((transcript b q P u).1.map StoredPivot.Step.row).toFinset.image Subtype.val

def tree (b q : ℕ) (P : Panel n) (s : Finset (Fin n)) : ℕ → List s → Finset s
  | 0, vs => keep b q P vs.toFinset
  | d+1, vs =>
    let l := tree b q P s d (left vs)
    let r := tree b q P s d (right vs)
    keep b q P (l ∪ r)

theorem tree_eq (b q : ℕ) (N : Input n) (xs ys : List (Fin n)) (d : ℕ)
    (vs : List xs.toFinset) :
    tree b q (panel (clean N) xs ys).1 xs.toFinset d vs =
      (StoredWord.tree b q (Sparse.support N xs.toFinset ys.toFinset) d vs).1 := by
  have h (v u : Finset xs.toFinset) (hv : v = u) :
      keep b q (panel (clean N) xs ys).1 v =
        (StoredWord.keep b q (Sparse.support N xs.toFinset ys.toFinset) u).1 := by
    subst u
    rw [keep,transcript_eq]
    ext x
    simp only [StoredWord.keep,Finset.mem_image,List.mem_toFinset]
  induction d generalizing vs with
  | zero =>
    rw [tree,StoredWord.tree]
    apply h
    ext
    simp
  | succ d ih =>
    rw [tree,StoredWord.tree,ih,ih]
    apply h
    ext
    simp

def plan (b q : ℕ) (P : Panel n) (s : Finset (Fin n)) :=
  tree b q P s (Nat.clog 2 (Fintype.card s)) (StoredPivot.order s)

theorem plan_eq (b q : ℕ) (N : Input n) (xs ys : List (Fin n)) :
    plan b q (panel (clean N) xs ys).1 xs.toFinset =
      (StoredWord.plan b q (Sparse.support N xs.toFinset ys.toFinset)).1 :=
  tree_eq b q N xs ys _ _

end DyadicRank.StoredStream
