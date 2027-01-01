import MathProofs.DyadicRank.MomentLocalOutput
import MathProofs.DyadicRank.MomentPruneOutput

/-! Test the local condition after support and degree filtering.
Retain the original incidence allowance. No bound on the rank of
the filtered graph is required. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Batch (bits)
open MomentPrune (build buildPrice selected prune)
open MomentWire (Cells need port run)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def reduced (N : Input n) (M : ℕ) (w : Rows n p) := prune (selected N M w) N

def filtered (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s t : Cells) :=
  let x := build N M w
  let y := run o x.1 M w s t
  (y.1,x.2+y.2)

theorem filtered_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (s t : Cells) :
    let y := run o (reduced N M w) M w s t
    filtered o N M w s t = (y.1,(build N M w).2+y.2) := by
  simp only [filtered,(MomentPrune.build_spec N hw).1,reduced]

theorem filtered_iff (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (s t : Cells) :
    (filtered o N M w s t).1 ≠ none ↔
      need o (reduced N M w) M p ≤ s.length ∧ port n M p ≤ t.length := by
  rw [filtered_eq o N M w hw s t]
  exact MomentWire.run_iff _ _ _ _ _ _

theorem price_mono {e E : ℕ} (he : e ≤ E) (n h g u p : ℕ) :
    MomentWire.price n e h g u p ≤ MomentWire.price n E h g u p := by
  simp only [MomentWire.price,key_eq]
  gcongr

def filteredPrice (n e r p M : ℕ) :=
  buildPrice n e (bits n) (bits M) p +
    quota n e r p * rankRate (bits n) (bits e) (bits r) (bits M) p

end DyadicRank.MomentLocal
