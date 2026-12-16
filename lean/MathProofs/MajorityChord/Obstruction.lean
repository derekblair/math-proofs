import MathProofs.MajorityChord.Enumeration
import MathProofs.MajorityChord.Localization

/-! # Exact failure of adjacency at a maximizer -/

namespace MajorityChord

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Exact, attained optima in the same uniform sample. Uniqueness is for
ordered pairs oriented by the majority, so the reversed copy is immaterial. -/
structure Obstruction (r : α → α → Prop) (M : List α) (x y : α) (N g a : ℕ) : Prop where
  strict : IsStrictOrder α r
  majority : Majority r M
  total : (extensions r).card = N
  far : M.idxOf x < M.idxOf y ∧ votes r y x = g
  unique : ∀ u v, M.idxOf u < M.idxOf v → g ≤ votes r v u → u = x ∧ v = y
  adjacent_bound : ∀ u v, Adjacent M u v → votes r v u ≤ a
  attained : ∃ u v, Adjacent M u v ∧ votes r v u = a
  gap : a < g
  threshold : N < 3 * a

variable {r : α → α → Prop} {M : List α} {x y : α} {N g a : ℕ}

theorem Obstruction.global_max (h : Obstruction r M x y N g a) :
    minority r x y = g ∧ ∀ u v, u ≠ v → minority r u v ≤ g := by
  have win : ∀ u v, M.idxOf u < M.idxOf v → minority r u v ≤ g := by
    intro u v huv
    rw [h.majority.minority_eq huv]
    by_contra! he
    obtain ⟨rfl,rfl⟩ := h.unique u v huv he.le
    exact he.ne h.far.2.symm
  refine ⟨(h.majority.minority_eq h.far.1).trans h.far.2,?_⟩
  intro u v huv
  rcases lt_or_gt_of_ne (h.majority.toListing.ne huv) with he | he
  · exact win u v he
  · rw [minority_comm]; exact win v u he

theorem Obstruction.not_adjacent_max (h : Obstruction r M x y N g a) :
    ¬HasAdjacentMax r M := by
  rintro ⟨u,v,hadj,hmax⟩
  have hv := h.adjacent_bound u v hadj
  have hi := hmax x y (fun e => h.far.1.ne (congrArg M.idxOf e))
  unfold Adjacent at hadj
  rw [h.global_max.1,h.majority.minority_eq (show M.idxOf u < M.idxOf v by omega)] at hi
  exact h.gap.not_ge (hi.trans hv)

theorem Obstruction.above_third (h : Obstruction r M x y N g a) :
    ∃ u v, Adjacent M u v ∧ (extensions r).card < 3 * minority r u v := by
  obtain ⟨u,v,huv,hv⟩ := h.attained
  refine ⟨u,v,huv,?_⟩
  unfold Adjacent at huv
  rw [h.total,h.majority.minority_eq (show M.idxOf u < M.idxOf v by omega),hv]
  exact h.threshold

def WidthLE4 (r : α → α → Prop) : Prop :=
  ∀ a b c d e, Inc r a b → Inc r a c → Inc r a d → Inc r a e →
    Inc r b c → Inc r b d → Inc r b e → Inc r c d → Inc r c e → Inc r d e → False

/-- The bit numbered i in row j records the strict relation i ≺ j. -/
def fromMasks {n : ℕ} (masks : Array ℕ) (i j : Fin n) : Prop :=
  (masks[j.val]?.getD 0).testBit i.val = true

instance {n : ℕ} (masks : Array ℕ) : DecidableRel (fromMasks (n := n) masks) :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem defect_eq (r : α → α → Prop) [DecidableRel r] (hs : Listing M) (x y : α) :
    defect r x y = ((generate r M.length M).filter fun L =>
      decide ((∃ d, r d x ∧ L.idxOf y < L.idxOf d) ∨
              (∃ u, r y u ∧ L.idxOf u < L.idxOf x))).length := by
  unfold defect Blocked
  convert filter_count r hs (fun L => (∃ d, r d x ∧ L.idxOf y < L.idxOf d) ∨
    (∃ u, r y u ∧ L.idxOf u < L.idxOf x)) using 2
  all_goals ext L; simp only [Finset.mem_filter]

theorem loss_eq (r : α → α → Prop) [DecidableRel r] (hs : Listing M) (x y z : α) :
    loss r x y z = ((generate r M.length M).filter fun L =>
      decide (((∃ d, r d x ∧ L.idxOf y < L.idxOf d) ∨
               (∃ u, r y u ∧ L.idxOf u < L.idxOf x)) ∧
               ¬(L.idxOf y < L.idxOf z ∧ L.idxOf z < L.idxOf x))).length := by
  unfold loss Blocked Between
  convert filter_count r hs (fun L => ((∃ d, r d x ∧ L.idxOf y < L.idxOf d) ∨
    (∃ u, r y u ∧ L.idxOf u < L.idxOf x)) ∧
    ¬(L.idxOf y < L.idxOf z ∧ L.idxOf z < L.idxOf x)) using 2
  all_goals ext L; simp only [Finset.mem_filter]

end MajorityChord
