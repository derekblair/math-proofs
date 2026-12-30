import MathProofs.DyadicRank.StoredThreadCost
import MathProofs.DyadicRank.StoredStackRun
import MathProofs.DyadicRank.StoredPathExtend

/-! Reuse a single stack for successive accepted keys. The next
scan inherits every bit left behind by the previous ascent. -/
noncomputable section
namespace DyadicRank.StoredThread
open StoredPath (Heap Line emit tick)
open Route (height)
variable {A d n : ℕ} {a : Scratch}

def insert (A x y d j p : ℕ) (s : Heap) (a : Scratch) : (ℕ × Heap) × Scratch :=
  let z := StoredStack.run A x y d j p s a.mem
  (z.tree,⟨z.stack.mem,a.cost+z.stack.cost⟩)

theorem insert_spec (x y j p : ℕ) (s : Heap) (ha : Fits A d a) :
    let z := insert A x y d j p s a
    z.1 = StoredPath.insert A x y d j p s ∧ Covered A d s z.1.2 a z.2 := by
  obtain ⟨he,hw,hc⟩ := StoredStack.run_spec x y j p s ha.1 ha.2
  refine ⟨he,hw,?_⟩
  dsimp only [insert]
  rw [he,hc]
  have hu := insert_fee A x y d j p s
  omega

def extend (A : ℕ) (m : Option ℕ) (v : Fin n) (z : Line) (a : Scratch) : Line × Scratch :=
  let l := StoredPath.allow A z.heap m v
  let r := StoredPath.test A z.heap z.seen v
  let s := tick z.heap (l.2+r.2+1)
  if l.1 && !r.1 then
    let u := insert A 0 0 (height n) v.val z.seen s a
    (⟨u.1.1,u.1.2.endPos,emit A v.val z.keys 0 u.1.2⟩,u.2)
  else (⟨z.seen,z.keys,s⟩,a)

theorem extend_spec (m : Option ℕ) (v : Fin n) (z : Line) (ha : Fits A (height n) a) :
    let u := extend A m v z a
    u.1 = StoredPath.extend A m v z ∧ Covered A (height n) z.heap u.1.heap a u.2 := by
  let s := tick z.heap ((StoredPath.allow A z.heap m v).2+(StoredPath.test A z.heap z.seen v).2+1)
  have hh : z.heap.fee ≤ s.fee := Nat.le_add_right _ _
  dsimp only [extend,StoredPath.extend]
  split
  · obtain ⟨he,hc⟩ := insert_spec 0 0 v.val z.seen s ha
    refine ⟨?_,hc.widen hh (Nat.le_add_right _ _)⟩
    dsimp only [StoredPath.add,s] at he ⊢
    rw [he]
  · exact ⟨rfl,(Covered.refl _ _ _ _).widen le_rfl hh⟩

end DyadicRank.StoredThread
