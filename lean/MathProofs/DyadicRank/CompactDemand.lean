import MathProofs.DyadicRank.CompactBoot
import MathProofs.DyadicRank.CompactTrace

/-! A capacity-independent specification on lengths alone. Its least
vacancy is used only for sizing, never to drive the bounded allocator. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open scoped Classical
variable {m c i : ℕ} {a : Pool m c}

structure Demand where
  len : ℕ → ℕ
  used : ℕ

def start : Demand := ⟨fun _ => 0,0⟩

def Demand.gap (b : Demand) :=
  if h : ∃ i, b.len i = 0 then Nat.find h else 0

def Demand.edit (b : Demand) (i w total : ℕ) : Demand :=
  ⟨fun j => if j = i then w else b.len j,total⟩

def Demand.next (b : Demand) : Op → Demand
  | .put w _ => b.edit b.gap w (b.used+w)
  | .drop j => b.edit j 0 (b.used-b.len j)

structure Matches (a : Pool m c) (b : Demand) : Prop where
  fits : a.Fits
  size : b.used = a.pos m
  inside : ∀ j < m, b.len j = a.len j
  outside : ∀ j, m ≤ j → b.len j = 0

theorem initial (m c : ℕ) : Matches (boot m c).1 start := by
  obtain ⟨hf,hp,hl,_⟩ := boot_spec m c
  exact ⟨hf,hp.symm,fun j hj => (hl j hj).symm,fun _ _ => rfl⟩

variable {b : Demand}

theorem Matches.gap (h : Matches a b) : b.gap = a.gap := by
  obtain ⟨_,hg,hp,_⟩ := gap_spec a
  have hz : b.len a.gap = 0 := by
    by_cases hi : a.gap < m
    · exact (h.inside _ hi).trans (hg hi)
    · exact h.outside _ (le_of_not_gt hi)
  have hx : ∃ i, b.len i = 0 := ⟨_,hz⟩
  rw [Demand.gap,dite_eq_left hx]
  refine le_antisymm (Nat.find_min' hx hz) (le_of_not_gt ?_)
  intro hs
  have hi := hs.trans_le (gap_spec a).1
  exact hp _ hs ((h.inside _ hi).symm.trans (Nat.find_spec hx))

theorem Matches.idle (h : Matches a b) (hz : b.len i = 0) :
    Matches a (b.next (.drop i)) := by
  have he : b.next (.drop i) = b := by
    have hl : (fun j => if j = i then 0 else b.len j) = b.len := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left rfl,hz]
      · rw [ite_eq_right hj]
    change Demand.mk (fun j => if j = i then 0 else b.len j) (b.used-b.len i) = b
    rw [hl,hz,Nat.sub_zero]
  rw [he]
  exact h

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
