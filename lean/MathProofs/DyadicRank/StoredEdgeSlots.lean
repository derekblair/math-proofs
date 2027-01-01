import MathProofs.DyadicRank.StoredEdgeTape

/-! The live suffix contains only completed cells. Its lower bound
moves down by one stride. The only other edit is one head word in
the prefix. Both edits preserve every older cell. -/
noncomputable section
namespace DyadicRank.StoredEdge
open StoredLinked (Above firstCell source)
open StoredTrie (Cell stride)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load)
variable {A n k p q r c b : ℕ} {m d : Bank} {vs : List (Fin n)} {f : Lists n}

def Slots (A p : ℕ) (m : Bank) (f : Lists n) :=
  ∀ i ≤ n, Above A p (source m) (f i) (load A (i*A) m).val

theorem cell_before (h : Cell A m.size m p c q 0) (hw : Window 0 p m d) :
    Cell A d.size d p c q 0 := by
  have hr := h.room.trans_eq hw.size.symm
  refine ⟨h.pos,hr,hr,h.fits,?_,?_,?_⟩
  · rw [hw.read (Or.inr le_rfl),h.left]
  · rw [hw.read (Or.inr (Nat.le_add_right _ _)),h.right]
  · rw [hw.read (Or.inr (by omega : p ≤ p+A+A)),h.mark]

theorem lower (h : Above A r (source m) vs q) (hp : p ≤ r) (hw : Window 0 r m d) :
    Above A p (source d) vs q := by
  induction h with
  | nil => exact .nil
  | cons lo hc _ ih => exact .cons (hp.trans lo) (cell_before hc (hw.widen le_rfl lo)) ih

theorem head_bound (hi : c ≤ n) (A : ℕ) : c*A+A ≤ (n+1)*A := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right A hi) _

theorem disjoint (A : ℕ) (h : c ≠ r) : c*A+A ≤ r*A ∨ r*A+A ≤ c*A := by
  rcases lt_or_gt_of_ne h with u|u
  · left
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right A u
  · right
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right A u

theorem change_head {t : Bank} (a : Item n) (h : Slots A (p+stride A) m f)
    (hb : firstCell A n ≤ p)
    (hw : Window p (p+stride A) m t)
    (hc : Cell A (p+stride A) t p a.2.val (load A (a.1.val*A) m).val 0)
    (he : Window (a.1.val*A) (a.1.val*A+A) t d)
    (hz : (load A (a.1.val*A) d).val = p) :
    Slots A p d (prepend f a) := by
  have hb' : (n+1)*A ≤ p := (Nat.le_add_left _ _).trans hb
  have hj := (head_bound (Nat.le_of_lt_succ a.1.isLt) A).trans hb'
  have hpre := he.widen (Nat.zero_le _) hj
  have both := (hw.widen (Nat.zero_le _) le_rfl).trans
    (hpre.widen le_rfl (Nat.le_add_right _ _))
  intro i hi
  have old := lower (h i hi) (Nat.le_add_right p (stride A)) both
  by_cases ha : i = a.1.val
  · subst i
    rw [prepend,ite_eq_left rfl,hz]
    have hcell : Cell A t.size t p a.2.val (load A (a.1.val*A) m).val 0 :=
      ⟨hc.pos,hc.room,hc.room,hc.fits,hc.left,hc.right,hc.mark⟩
    exact .cons le_rfl (cell_before hcell hpre) old
  · rw [prepend,ite_eq_right ha,he.read (disjoint A ha),
      hw.read (Or.inl ((head_bound hi A).trans hb'))]
    exact old

end DyadicRank.StoredEdge
