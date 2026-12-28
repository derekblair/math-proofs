import MathProofs.DyadicRank.ElasticWrite
import MathProofs.DyadicRank.ElasticDrop

/-! A finite set of handles is used only in the proof. Growing
one slot certifies that a new simultaneous demand was reached. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Arena (Word)
open Finset
variable {w : ℕ} {s : Store w}

def Store.live (s : Store w) := (range s.count).filter fun i => s.read i ≠ none

theorem mem_live (s : Store w) (i : ℕ) : i ∈ s.live ↔ s.read i ≠ none := by
  rw [Store.live,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨((read_live s i).mp h).1,h⟩⟩

theorem live_le (s : Store w) : s.live.card ≤ s.count := by
  have hs : s.live ⊆ range s.count := filter_subset _ _
  exact (card_le_card hs).trans_eq (card_range _)

theorem insert_live (h : s.Fits) (x : Word w) :
    (s.insert x).live = insert s.next s.live := by
  obtain ⟨_,hr,ha,_⟩ := insert_spec h x
  ext j
  rw [mem_insert,mem_live,mem_live]
  by_cases hj : j = s.next
  · subst j
    simp [hr]
  · simp only [ha j hj,hj,false_or]

theorem retire_live (h : s.Fits) (i : ℕ) :
    (s.retire i).2.live = s.live.erase i := by
  obtain ⟨_,_,hr,ha,_⟩ := retire_spec h i
  ext j
  rw [mem_erase,mem_live,mem_live]
  by_cases hj : j = i
  · subst j
    simp [hr]
  · rw [ha j hj,and_iff_right hj]

theorem insert_peak (h : s.Fits) (x : Word w) :
    (s.insert x).count = max s.count (s.insert x).live.card := by
  have hc := (insert_spec h x).2.2.2
  have hu := live_le (s.insert x)
  by_cases he : s.next = s.count
  · rw [ite_eq_left he] at hc
    have hs : range s.count ⊆ s.live := by
      intro i hi
      exact (mem_live s i).mpr ((next_spec s).2.2.1 i ((mem_range.mp hi).trans_eq he.symm))
    have hl := card_le_card hs
    rw [card_range] at hl
    have hn : s.next ∉ s.live := fun e => (mem_live s _).mp e (next_spec s).2.1
    have ha := congrArg Finset.card (insert_live h x)
    rw [card_insert_of_notMem hn] at ha
    omega
  · rw [ite_eq_right he] at hc
    omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
