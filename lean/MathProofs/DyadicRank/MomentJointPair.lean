import MathProofs.DyadicRank.MomentJointSumStored
import MathProofs.DyadicRank.MomentDuoPair

/-! The joint writer needs only the first signed image while
the second call runs. Include repositioning on either exit. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentWire (Cells answerBits)
open MomentChoice (Reply)
open MomentDuo (Spec capacity accept decline fits saving)
open MomentSplice (edge)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M C D F G P Q : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool} {w : Rows n p}
  {s : Cells} {x : Reply n M p} {next : Cells → Reply n M p}

def pair (x : Reply n M p) (next : Cells → Reply n M p) :
    Reply n M p :=
  match x.1 with
  | none => (none,x.2)
  | some l =>
    let y := next (l.tape.drop (answerBits n M p))
    let a := x.2+y.2+2*answerBits n M p
    match y.1 with
    | none => (none,a)
    | some r =>
      let z := merge (n := n) M p l.tape r.tape
      (some z,a+z.cost)

set_option maxHeartbeats 1200000 in
theorem pair_spec (hc : Closed N u f) (hp : 2 ≤ p) (hw : ∀ j, small M (w j))
    (h : answerBits n M p ≤ C)
    (hl : Spec (part N u f false) M w s C F P x)
    (hr : ∀ t, Spec (part N u f true) M w t D G Q (next t)) :
    Spec N M w s (capacity C D (answerBits n M p)) (edge F G (answerBits n M p))
      (P+Q+22*answerBits n M p) (pair x next) := by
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
      obtain ⟨hz,hv⟩ := merged hc hp hw (h.trans a) al ar
      unfold t at er hy
      simp only [Spec,pair,el,er]
      refine ⟨iff_of_true (by simp) (ha.mpr b),fun _ => hz,?_⟩
      omega
    · have he := decline (hr t) b
      unfold t at he hy
      have hn := mt ha.mp b
      simp only [Spec,pair,el,he]
      refine ⟨iff_of_false (fun g => g rfl) hn,fun g => (hn g).elim,?_⟩
      omega
  · have hn : ¬ capacity C D (answerBits n M p) ≤ s.length := fun g => a ((fits (D := D) h s.length).mp g).1
    have hy := (hr s).2.2
    simp only [Spec,pair,decline hl a]
    refine ⟨iff_of_false (fun g => g rfl) hn,fun g => (hn g).elim,?_⟩
    omega

end DyadicRank.MomentJoint
