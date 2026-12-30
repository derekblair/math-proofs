import MathProofs.DyadicRank.StoredThreadPanel
import MathProofs.DyadicRank.StoredPathInstall

/-! Run the shared stack across the whole preorder stream. Comparing
the two heap bills telescopes over both orientations and both children. -/
noncomputable section
namespace DyadicRank.StoredThread
open StoredPath (Heap Cursor send)
open Route (Input height)
variable {n A : ℕ} {a : Scratch}

def stream (A : ℕ) (N : Input n) : ℕ → List (Fin n) → Heap → Cursor → Scratch →
    (Heap × Cursor) × Scratch
  | 0, _, s, c, a => ((s,c),a)
  | d+1, vs, s, c, a =>
    let u := panel A N (left vs) (right vs) s a
    let v := panel A N (right vs) (left vs) u.1.2 u.2
    let l := stream A N d (left vs) v.1.2 (send A v.1.1 (send A u.1.1 c)) v.2
    stream A N d (right vs) l.1.1 l.1.2 l.2

set_option maxHeartbeats 1500000 in
theorem stream_spec (N : Input n) (d : ℕ) (vs : List (Fin n)) (s : Heap)
    (c : Cursor) (ha : Fits A (height n) a) :
    let z := stream A N d vs s c a
    z.1 = StoredPath.stream A N d vs s c ∧ Covered A (height n) s z.1.1 a z.2 := by
  induction d generalizing s vs c a with
  | zero => exact ⟨rfl,Covered.refl _ _ _ _⟩
  | succ d ih =>
    let u := panel A N (left vs) (right vs) s a
    let v := panel A N (right vs) (left vs) u.1.2 u.2
    let c' := send A v.1.1 (send A u.1.1 c)
    let l := stream A N d (left vs) v.1.2 c' v.2
    obtain ⟨eu,hu⟩ := panel_spec N (left vs) (right vs) s ha
    obtain ⟨ev,hv⟩ := panel_spec N (right vs) (left vs) u.1.2 (hu.next ha)
    obtain ⟨el,hl⟩ := ih (left vs) v.1.2 c' ((hu.trans hv).next ha)
    obtain ⟨er,hr⟩ := ih (right vs) l.1.1 l.1.2 (((hu.trans hv).trans hl).next ha)
    refine ⟨er.trans ?_,((hu.trans hv).trans hl).trans hr⟩
    change l.1 = _ at el
    change v.1 = _ at ev
    change u.1 = _ at eu
    rw [StoredPath.stream,el]
    dsimp only [c']
    rw [ev,eu]

end DyadicRank.StoredThread
