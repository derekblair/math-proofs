import MathProofs.DyadicRank.SlabBits

/-! Consecutive cells, low digit first. Short reads are totalized
with zero. The driver checks capacity before using the decoder. -/
noncomputable section
namespace DyadicRank.MomentWire
open Arena (Word narrow)
open Radix.PrimeTape (concatWord splitWord)
open Sieve.Pinned.Discovery.Bitmap.Slab (concat_split)

abbrev Cells := List (Word 1)

structure Code (α : Type) where
  width : ℕ
  emit : α → Cells
  read : Cells → α × Cells
  size : ∀ x, (emit x).length = width
  round : ∀ x s, read (emit x ++ s) = (x,s)

def digits : (w : ℕ) → Word w → Cells
  | 0, _ => []
  | w+1, x =>
    let t := splitWord w 1 x
    t.2 :: digits w t.1

def fetch : (w : ℕ) → Cells → Word w × Cells
  | 0, s => (narrow 0 0,s)
  | w+1, [] => (narrow (w+1) 0,[])
  | w+1, x :: s =>
    let t := fetch w s
    (concatWord t.1 x,t.2)

theorem digits_size (w : ℕ) (x : Word w) : (digits w x).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => exact congrArg Nat.succ (ih (splitWord w 1 x).1)

theorem fetch_digits (w : ℕ) (x : Word w) (s : Cells) :
    fetch w (digits w x ++ s) = (x,s) := by
  induction w with
  | zero =>
    have h : (narrow 0 0 : Word 0) = x := by
      apply Fin.ext
      have hx : x.val < 1 := x.isLt
      change 0 = x.val
      omega
    exact Prod.ext h rfl
  | succ w ih =>
    simp only [digits,List.cons_append,fetch,ih,concat_split]

def word (w : ℕ) : Code (Word w) :=
  ⟨w,digits w,fetch w,digits_size w,fetch_digits w⟩

variable {α β : Type}

def Code.pair (c : Code α) (d : Code β) : Code (α × β) where
  width := c.width + d.width
  emit x := c.emit x.1 ++ d.emit x.2
  read s :=
    let a := c.read s
    let b := d.read a.2
    ((a.1,b.1),b.2)
  size x := by rw [List.length_append,c.size,d.size]
  round x s := by simp only [List.append_assoc,c.round,d.round]

def Code.via (c : Code α) (pack : β → α) (unpack : α → β)
    (h : ∀ x, unpack (pack x) = x) : Code β where
  width := c.width
  emit x := c.emit (pack x)
  read s := (unpack (c.read s).1,(c.read s).2)
  size x := c.size _
  round x s := by simp only [c.round,h]

end DyadicRank.MomentWire
