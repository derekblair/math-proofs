import MathProofs.HasseJump.BagGuideOrder
import MathProofs.HasseJump.BagLeafHidden

/-! # Reading first derivations in the leaf tables

A table keeps its original set of keys. The reader is used only on a
member. At a union it prefers the old table. At a join the output fixes
the parent bag, so two row selections suffice to find both predecessors.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n : ℕ} {α β γ : Type} {v a b : Row n} {L R : Rows n}
  {G : Fin n → Fin n → Bool} {U B : Area n}

/-- The default is immaterial on every successful lookup. -/
def firstRow (L : Rows n) : Row n := (pickPair L).getD (∅,∅)

theorem firstRow_mem (h : L.Nonempty) : firstRow L ∈ L := by
  unfold firstRow
  cases e : pickPair L with
  | none => exact (pickPair_none.mp e h).elim
  | some x => exact pickPair_some e

structure Book (n : ℕ) (α : Type) where
  keys : Rows n
  read : Row n → α

namespace Book

def Records (T : Book n α) (L : Rows n) (P : Row n → α → Prop) : Prop :=
  T.keys = L ∧ ∀ v ∈ L, P v (T.read v)

def keep (T S : Book n α) : Book n α :=
  ⟨T.keys ∪ S.keys, fun v => if v ∈ T.keys then T.read v else S.read v⟩

def run (next : Book n α → Book n α) (start : Book n α) : ℕ → Book n α
  | 0 => start
  | j+1 => let T := run next start j; keep T (next T)

variable {P : Row n → α → Prop} {T S : Book n α}

theorem Records.keep (t : T.Records L P) (s : S.Records R P) :
    (T.keep S).Records (L ∪ R) P := by
  refine ⟨congrArg₂ (· ∪ ·) t.1 s.1,?_⟩
  intro v m
  simp only [Book.keep,t.1]
  split
  · exact t.2 _ ‹v ∈ L›
  exact s.2 _ ((mem_union.mp m).resolve_left ‹v ∉ L›)

theorem Records.run {next : Book n α → Book n α} {step : Rows n → Rows n}
    (t : T.Records L P) (h : ∀ {S R}, Records S R P → Records (next S) (step R) P)
    (j : ℕ) : (Book.run next T j).Records (rounds step L j) P := by
  induction j with
  | zero => exact t
  | succ j ih => exact ih.keep (h ih)

/-- The right-hand side may depend on the left row, as at a graft. -/
def back (G : Fin n → Fin n → Bool) (U : Area n) (T : Book n α) (S : Book n β)
    (ok : Area n → Row n → Row n → Bool) (make : Area n → α → β → γ) (v : Row n) : γ :=
  let right := fun a => S.keys.filter fun b => ok v.1 a b = true ∧ v ∈ combine G U v.1 a b
  let x := firstRow (T.keys.filter fun a => (right a).Nonempty)
  make v.1 (T.read x) (S.read (firstRow (right x)))

theorem combine_bag (m : v ∈ combine G U B a b) : v.1 = B := by
  unfold combine at m
  split at m
  · rw [mem_singleton.mp m]
  exact (notMem_empty _ m).elim

theorem back_spec {S : Book n β} {ok : Area n → Row n → Row n → Bool} {make : Area n → α → β → γ}
    (ha : a ∈ T.keys) (hb : b ∈ S.keys) (e : ok B a b = true)
    (m : v ∈ combine G U B a b) :
    ∃ x ∈ T.keys, ∃ y ∈ S.keys, ok B x y = true ∧ v ∈ combine G U B x y ∧
      back G U T S ok make v = make B (T.read x) (S.read y) := by
  unfold back
  rw [combine_bag m]
  let right := fun x => S.keys.filter fun y => ok B x y = true ∧ v ∈ combine G U B x y
  have ne : (T.keys.filter fun x => (right x).Nonempty).Nonempty :=
    ⟨a,mem_filter.mpr ⟨ha,b,mem_filter.mpr ⟨hb,e,m⟩⟩⟩
  obtain ⟨hx,hit⟩ := mem_filter.mp (firstRow_mem ne)
  obtain ⟨hy,h,c⟩ := mem_filter.mp (firstRow_mem hit)
  exact ⟨_,hx,_,hy,h,c,rfl⟩

end Book
end HasseJump.Frontier.Detour.Leaf
