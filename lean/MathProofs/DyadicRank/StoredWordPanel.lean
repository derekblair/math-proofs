import MathProofs.DyadicRank.StoredWordBatches
import MathProofs.DyadicRank.RouteTree

/-! Route sorted, duplicate-free rows once. Reverse-recursive trie
insertion then preserves the order needed by the merge, while
the same panel supports individual bit probes for replay. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Input Panel pack member row panel)
variable {n : ℕ}

def clean (N : Input n) := (StoredBuild.prepare N).1.rows

theorem clean_eq (N : Input n) (x : Fin n) :
    clean N x = (N x).toFinset.sort (· ≤ ·) := by
  simpa [StoredBuild.screen,StoredCut.outSet,clean] using
    StoredBuild.row_eq N x Finset.univ

theorem pack_keys (ok : Fin n → Bool) (xs : List (Fin n)) (hd : xs.Nodup) :
    (pack ok xs).keys = xs.filter ok := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have hm : member (pack ok xs) x ≠ true := fun h =>
      hx (((Route.pack_spec ok xs).2 x).mp (((Route.pack_spec ok xs).1.2 x).mp h)).1
    unfold member at hm
    have hf := Bool.eq_false_iff.mpr hm
    cases e : ok x <;> simp [pack,Route.insertKey,e,hf,ih ht]

theorem panel_keys (N : Input n) (xs ys : List (Fin n)) (i : xs.toFinset) :
    (row (panel (clean N) xs ys).1 i.val).keys =
      StoredBuild.screen (clean N i.val) ys.toFinset := by
  have hd : (clean N i.val).Nodup := by rw [clean_eq]; exact Finset.sort_nodup _ _
  have he : member (Route.mask ys) = fun j => decide (j ∈ ys.toFinset) := by
    funext j
    exact Bool.eq_iff_iff.mpr (by simp)
  simp only [panel,Route.row_fill (clean N) (Route.mask ys) xs i.val
    (List.mem_toFinset.mp i.property),
    pack_keys _ _ hd,he,StoredBuild.screen]

def bit (P : Panel n) (x y : Fin n) := if member (row P x) y then 1 else 0

theorem bit_eq (N : Input n) (xs ys : List (Fin n)) (i : xs.toFinset) (y : Fin n) :
    bit (panel (clean N) xs ys).1 i.val y =
      StoredPivot.mat ℕ (Sparse.support N xs.toFinset ys.toFinset) i y := by
  obtain ⟨hg,he⟩ := Route.panel_spec (clean N) xs ys i.val (List.mem_toFinset.mp i.property)
  rw [clean_eq,Finset.sort_toFinset] at he
  have hm : member (row (panel (clean N) xs ys).1 i.val) y = true ↔
      y ∈ Sparse.support N xs.toFinset ys.toFinset i :=
    (hg.2 y).trans (List.mem_toFinset.symm.trans (by rw [he]; rfl))
  simp only [bit,hm,StoredPivot.mat,Matrix.of_apply]

end DyadicRank.StoredStream
