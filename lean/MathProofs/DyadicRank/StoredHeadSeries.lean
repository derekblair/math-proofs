import MathProofs.DyadicRank.StoredHeadTree

/-! Candidate sets may have different sizes. Pass the entire dirty
bank on to the next scan without a clearing pass. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open Route (Input Panel panel)
open StoredStream (clean)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n q : ℕ} [Fact q.Prime] {N : Input n} {d : Bank}

def series (A b q : ℕ) (P : Panel n) {s : Finset (Fin n)} :
    List (Finset s) → Bank → List (Finset s) × Bank × ℕ
  | [], d => ([],d,0)
  | u :: us, d =>
    let a := batch A b q d P u
    let v := (a.1.1.map StoredPivot.Step.row).toFinset.image Subtype.val
    let c := series A b q P us a.2.1
    (v :: c.1,c.2.1,a.2.2+c.2.2)

theorem series_spec (hd : capacity N ≤ d.size) (b : ℕ) (xs ys : List (Fin n))
    (us : List (Finset xs.toFinset)) :
    let P := (panel (clean N) xs ys).1
    let a := series (bits (capacity N)) b q P us d
    a.1 = us.map (StoredStream.keep b q P) ∧ a.2.1.size = d.size ∧
      a.2.2 ≤ (us.map (StoredPivot.batch (ZMod q)
        (Sparse.support N xs.toFinset ys.toFinset))).sum * rate (bits (capacity N)) n := by
  induction us generalizing d with
  | nil => simp [series]
  | cons u us ih =>
    obtain ⟨_,hs,hc⟩ := batch_spec (q := q) hd b xs ys u
    obtain ⟨ht,hw,hr⟩ := ih (hd.trans_eq hs.symm)
    dsimp only
    rw [series,List.map_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    exact ⟨congrArg₂ List.cons (keep_eq (q := q) hd b xs ys u) ht,hw.trans hs,
      Nat.add_le_add hc hr⟩

end DyadicRank.StoredHead
