import MathProofs.DyadicRank.StoredHeadPack
import MathProofs.DyadicRank.StoredWordPackets

/-! A lookahead computes both the current key and the address
after it. Commit the new address exactly on a hit. In particular,
a cursor at the null code never moves to the next row. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open Batch (bits)
open MomentStream (Reads readWord readWord_eq inputCost)
open StoredStream (test)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A : ℕ} {d : Bank} {c : Option (Word A)} {xs : List (Fin n)}

def look (n : ℕ) (d : Bank) (c : Option (Word A)) :=
  (readWord n d c).1.toList

def move (j : Fin n) (d : Bank) (c : Option (Word A)) :=
  let a := readWord n d c
  if (test j a.1.toList).1 then a.2.1 else c

theorem Points.read (h : Points d c xs) :
    look n d c = xs.head?.toList ∧ (readWord n d c).2.2 = inputCost A (bits n) := by
  obtain ⟨k,rfl,hr⟩ := h
  cases xs with
  | nil =>
    change Reads A d k [(none : Option (Fin n))] at hr
    rw [look,(readWord_eq hr).1]
    exact ⟨rfl,rfl⟩
  | cons x xs =>
    change Reads A d k (some x :: line xs) at hr
    rw [look,(readWord_eq hr).1]
    exact ⟨rfl,rfl⟩

theorem Points.move (h : Points d c xs) (j : Fin n) :
    Points d (StoredHead.move j d c) (if (test j xs).1 then xs.tail else xs) := by
  obtain ⟨k,rfl,hr⟩ := h
  cases xs with
  | nil =>
    change Reads A d k [(none : Option (Fin n))] at hr
    rw [StoredHead.move,(readWord_eq hr).1]
    exact ⟨k,rfl,hr⟩
  | cons x xs =>
    change Reads A d k (some x :: line xs) at hr
    obtain ⟨he,ht⟩ := readWord_eq hr
    simp only [StoredHead.move,he,Option.toList_some,test,List.tail_cons]
    by_cases hx : (StoredStream.atMost x j).1 = true
    · erw [ite_eq_left hx,ite_eq_left hx]
      exact ⟨k+bits n,rfl,ht⟩
    · erw [ite_eq_right hx,ite_eq_right hx]
      exact ⟨k,rfl,hr⟩

end DyadicRank.StoredHead
