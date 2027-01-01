import MathProofs.DyadicRank.StoredThreadKey
import MathProofs.DyadicRank.StoredPathPanel

/-! The target mask, the membership sets and the outer directory
share the same scratch bank, even across repeated source updates. -/
noncomputable section
namespace DyadicRank.StoredThread
open StoredPath (Heap Line tick)
open Route (height Input)
variable {A n : ℕ} {a : Scratch}

def pack (A : ℕ) (m : Option ℕ) (s : Heap) (a : Scratch) : List (Fin n) → Line × Scratch
  | [] => (⟨0,0,s⟩,a)
  | v::vs =>
    let z := pack A m s a vs
    extend A m v z.1 z.2

theorem pack_spec (m : Option ℕ) (s : Heap) (vs : List (Fin n)) (ha : Fits A (height n) a) :
    let z := pack A m s a vs
    z.1 = StoredPath.pack A m s vs ∧ Covered A (height n) s z.1.heap a z.2 := by
  induction vs with
  | nil => exact ⟨rfl,Covered.refl _ _ _ _⟩
  | cons v vs ih =>
    obtain ⟨he,hc⟩ := ih
    obtain ⟨hu,ht⟩ := extend_spec m v (pack A m s a vs).1 (hc.next ha)
    rw [he] at hu ht
    dsimp only [pack,StoredPath.pack]
    rw [he] at hc ⊢
    exact ⟨hu,hc.trans ht⟩

def fill (A : ℕ) (N : Input n) (p : ℕ) (s : Heap) (a : Scratch) :
    List (Fin n) → (ℕ × Heap) × Scratch
  | [] => ((0,s),a)
  | x::xs =>
    let u := fill A N p s a xs
    let v := pack A (some p) u.1.2 u.2 (N x)
    let z := insert A v.1.seen v.1.keys (height n) x.val u.1.1 v.1.heap v.2
    ((z.1.1,tick z.1.2 1),z.2)

theorem fill_spec (N : Input n) (p : ℕ) (s : Heap) (xs : List (Fin n))
    (ha : Fits A (height n) a) :
    let z := fill A N p s a xs
    z.1 = StoredPath.fill A N p s xs ∧ Covered A (height n) s z.1.2 a z.2 := by
  induction xs with
  | nil => exact ⟨rfl,Covered.refl _ _ _ _⟩
  | cons x xs ih =>
    let u := fill A N p s a xs
    let v := pack A (some p) u.1.2 u.2 (N x)
    obtain ⟨he,hc⟩ := ih
    obtain ⟨hv,ht⟩ := pack_spec (some p) u.1.2 (N x) (hc.next ha)
    obtain ⟨hi,hg⟩ := insert_spec v.1.seen v.1.keys x.val u.1.1 v.1.heap (ht.next (hc.next ha))
    refine ⟨?_,((hc.trans ht).trans hg).widen le_rfl (Nat.le_succ _)⟩
    change v.1 = _ at hv
    change u.1 = _ at he
    dsimp only [fill,StoredPath.fill]
    simp only [u,v] at hi hv he
    rw [hi,hv,he]

def panel (A : ℕ) (N : Input n) (xs ys : List (Fin n)) (s : Heap) (a : Scratch) :=
  let z := pack A none s a ys
  fill A N z.1.seen z.1.heap z.2 xs

theorem panel_spec (N : Input n) (xs ys : List (Fin n)) (s : Heap)
    (ha : Fits A (height n) a) :
    let z := panel A N xs ys s a
    z.1 = StoredPath.panel A N xs ys s ∧ Covered A (height n) s z.1.2 a z.2 := by
  let z := pack A none s a ys
  obtain ⟨he,hc⟩ := pack_spec none s ys ha
  obtain ⟨hv,ht⟩ := fill_spec N z.1.seen z.1.heap xs (hc.next ha)
  refine ⟨hv.trans ?_,hc.trans ht⟩
  unfold StoredPath.panel
  dsimp only [z]
  rw [he]

end DyadicRank.StoredThread
