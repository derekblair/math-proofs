import MathProofs.DyadicRank.MomentShelterTag
import MathProofs.DyadicRank.MomentTraceExamples
import MathProofs.DyadicRank.MomentTransferRows

/-! Count only nonempty directed traces. The alphabet at a split
contains one blank shared between both directions. -/
noncomputable section
namespace DyadicRank.MomentShelter
open Finset
open MomentTrace (Width onCuts)
open MomentLocal (letters)
open Route (Input)
variable {n q d r : ℕ} {N : Input n} {vs : List (Fin n)}

def Active (N : Input n) (q : ℕ) :=
  onCuts N (fun F => (F.erase ∅).card ≤ q)

theorem of_width (h : Width N q d vs) : Active N q d vs :=
  MomentTrace.onCuts_map h fun F hf => (card_le_card (erase_subset ∅ F)).trans hf

theorem of_rank (h : bounded (Sparse.host N) r d vs) : Active N (2^r-1) d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hx,hy,hl,hr⟩ := Sparse.split_bounds h
    rw [Active,onCuts]
    exact ⟨nonblank_le N _ _ hx,nonblank_le N _ _ hy,ih hl,ih hr⟩

theorem merged (A B : Finset (Finset (Fin n))) (ha : (A.erase ∅).card ≤ q)
    (hb : (B.erase ∅).card ≤ q) : (insert ∅ (A ∪ B)).card ≤ 2*q+1 := by
  have hs : insert ∅ (A ∪ B) ⊆ insert ∅ (A.erase ∅ ∪ B.erase ∅) := by
    intro u hu
    by_cases h : u = ∅
    · exact mem_insert.mpr (Or.inl h)
    rcases mem_union.mp ((mem_insert.mp hu).resolve_left h) with ha'|hb'
    · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨h,ha'⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨h,hb'⟩))
  rw [two_mul]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add ha hb))))

theorem letters_le (h : Active N q (d+1) vs) : letters N vs ≤ 2*q+1 := by
  rw [Active,onCuts] at h
  exact merged (MomentTrace.rows N _ _) (MomentTrace.rows N _ _) h.1 h.2.1

end DyadicRank.MomentShelter
