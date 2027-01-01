import MathProofs.DyadicRank.StoredTranslatePins
import MathProofs.DyadicRank.CompactBoot

/-! Stream a map from wide words to shorter words on the same span.
The operation on a word may read any other span. It sees the old word
even when the replacement overlaps the field that was just read. -/
noncomputable section
namespace DyadicRank.StoredFinish
open Arena (Word)
open StoredReserve (Files Program localRun)
open StoredTranslate (Block chain Runs)
open MomentPacked (view edit edit_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (field_end load store_spec)
variable {ws : List ℕ} {s k w A C : ℕ} {f g : Files ws}

def Sized (f : Files ws) := ∀ i, (f i).size = ws[i.val]

theorem size_run {R : Type} (A : ℕ) (p : Program ws R) (hf : Sized f) :
    Sized (localRun A p f).2.1 := by
  induction p generalizing f with
  | done => exact hf
  | read i j w h more ih => exact ih (load w j (f i)) hf
  | write i j w h x more ih =>
    refine ih (f := StoredReserve.replace f i j x) ?_
    intro t
    by_cases ht : t = i
    · subst t
      rw [StoredReserve.replace,Function.update_self]
      exact (store_spec x (h.trans_eq (hf i).symm)).1.size.trans (hf i)
    rw [StoredReserve.replace,Function.update_of_ne ht,hf t]

theorem sized {R : Type} {p : Program ws R} {r : R} (hf : Sized f)
    (h : Runs A f p r g C) : Sized g := by
  obtain ⟨_,_,he⟩ := h
  have ht := size_run A p hf
  rw [he] at ht
  exact ht

def Apart (t : Fin ws.length) (f g : Files ws) := ∀ i, i ≠ t → g i = f i

def sweep (src : Block ws s k) (dst : Block ws s w)
    (op : Fin s → Word k → Program ws (Word w)) : ℕ → Program ws Unit
  | 0 => .done ()
  | j+1 =>
    if h : j < s then
      let i : Fin s := ⟨j,h⟩
      chain (sweep src dst op j) fun _ =>
      chain (src.get i) fun x =>
      chain (op i x) fun y => dst.put i y
    else sweep src dst op j

/-- After j writes, the new prefix and the unread old suffix coexist. -/
structure Frontier (t : Fin ws.length) (f g : Files ws) (j : ℕ)
    (x : Fin s → Word k) (y : Fin s → Word w) : Prop where
  shape : Sized g
  rest : Apart t f g
  ready : ∀ i : Fin s, i.val < j → view 0 s w (g t) i = y i
  unread : ∀ i : Fin s, j ≤ i.val → view 0 s k (g t) i = x i

theorem Frontier.next {t : Fin ws.length} {j : ℕ} {x : Fin s → Word k}
    {y : Fin s → Word w} (h : Frontier t f g j x y) (hj : j < s)
    (hw : w ≤ k) (hr : 0+s*w ≤ ws[t.val]) :
    let i : Fin s := ⟨j,hj⟩
    Frontier t f (Function.update g t (edit 0 i (y i) (g t))) (j+1) x y := by
  intro i
  have room := hr.trans_eq (h.shape t).symm
  obtain ⟨hwnd,hv⟩ := edit_spec i (y i) room
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    by_cases ha : a = t
    · subst a
      rw [Function.update_self]
      exact hwnd.size.trans (h.shape t)
    rw [Function.update_of_ne ha,h.shape a]
  · intro a ha
    rw [Function.update_of_ne ha,h.rest a ha]
  · intro a ha
    rw [Function.update_self,hv]
    by_cases he : a = i
    · subst a
      rw [Function.update_self]
    have hn : a.val ≠ j := fun e => he (Fin.ext e)
    rw [Function.update_of_ne he,h.ready a (by omega)]
  · intro a ha
    have he : 0+i.val*w+w ≤ 0+a.val*k := (field_end 0 w ha).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left a.val hw) 0)
    rw [Function.update_self]
    have hold := (store_spec (y i) ((field_end 0 w hj).trans room)).1
    exact (hold.read (w := k) (Or.inr he)).trans (h.unread a (by omega))

end DyadicRank.StoredFinish
