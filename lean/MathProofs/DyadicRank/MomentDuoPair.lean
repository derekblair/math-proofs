import MathProofs.DyadicRank.MomentDuo

/-! Keep one answer and reclaim the remainder of the first prefix.
Positioning for the second call costs two crossings
even if its selector or its own writer refuses. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentWire (Cells answerBits)
open MomentChoice (Reply)
open MomentIsland (Closed part)
open MomentSplice (edge)
open Route (Input)
open Sieve.Pinned
variable {n p M C D F G P Q : ℕ} {N : Input n} {f : Fin n → Bool} {w : Rows n p}
  {s : Cells} {x : Reply n M p} {next : Cells → Reply n M p}

theorem fits {Y : ℕ} (h : Y ≤ C) (l : ℕ) :
    capacity C D Y ≤ l ↔ C ≤ l ∧ D ≤ l-Y := by
  unfold capacity
  omega

theorem saving {Y : ℕ} (h : Y ≤ C) (D : ℕ) :
    capacity C D Y + min (C-Y) D = C+D := by
  unfold capacity
  omega

set_option maxHeartbeats 1200000 in
theorem pair_spec (hc : Closed N f) (hp : 0 < p) (h : answerBits n M p ≤ C)
    (hl : Spec (part N f false) M w s C F P x)
    (hr : ∀ t, Spec (part N f true) M w t D G Q (next t)) :
    Spec N M w s (capacity C D (answerBits n M p)) (edge F G (answerBits n M p))
      (P+Q+price n M p) (pair f x next) := by
  have hx := hl.2.2
  have hd : capacity C D (answerBits n M p) ≤ C+D :=
    (Nat.le_add_right _ _).trans_eq (saving h D)
  by_cases a : C ≤ s.length
  · obtain ⟨l,el,al,sl⟩ := accept hl a
    let t := l.tape.drop (answerBits n M p)
    have ht : t.length = s.length-answerBits n M p := by simp only [t,List.length_drop,sl]
    have ha : capacity C D (answerBits n M p) ≤ s.length ↔ D ≤ t.length := by
      rw [fits h,ht,and_iff_right a]
    have hy := (hr t).2.2
    by_cases b : D ≤ t.length
    · obtain ⟨r,er,ar,_⟩ := accept (hr t) b
      obtain ⟨hz,hv⟩ := MomentSplice.merged hc hp (h.trans a) al ar
      unfold t at er hy
      simp only [Spec,pair,el,er]
      refine ⟨iff_of_true (by simp) (ha.mpr b),fun _ => hz,?_⟩
      rw [hv,price]
      omega
    · have he := decline (hr t) b
      unfold t at he hy
      have hn := mt ha.mp b
      simp only [Spec,pair,el,he]
      refine ⟨iff_of_false (fun g => g rfl) hn,fun g => (hn g).elim,?_⟩
      rw [price]
      omega
  · have hn : ¬ capacity C D (answerBits n M p) ≤ s.length := fun g => a ((fits (D := D) h s.length).mp g).1
    have hy := (hr s).2.2
    simp only [Spec,pair,decline hl a]
    refine ⟨iff_of_false (fun g => g rfl) hn,fun g => (hn g).elim,?_⟩
    rw [price]
    omega

end DyadicRank.MomentDuo
