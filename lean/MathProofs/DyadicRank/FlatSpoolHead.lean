import MathProofs.DyadicRank.FlatInPlaceExtend

/-! A semi-infinite bit tape, with blank distinct from zero.
A list denotes its finite written prefix. Pattern matching inspects
the symbol under the head. Recursing on the tail and returning costs
two moves. A write at a blank is reserved for the growth pass. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)

abbrev Strip := List (Word 1)

def price (n : ℕ) := 3*n+2

def peek : ℕ → Strip → Word 1 × ℕ
  | _, [] => (narrow 1 0,1)
  | 0, x::_ => (x,1)
  | i+1, _::s =>
    let t := peek i s
    (t.1,t.2+3)

def poke (x : Word 1) : ℕ → Strip → Strip × ℕ
  | _, [] => ([],1)
  | 0, _::s => (x::s,2)
  | i+1, y::s =>
    let t := poke x i s
    (y::t.1,t.2+3)

theorem peek_list (i : ℕ) (s : Strip) :
    (peek i s).1 = s[i]?.getD (narrow 1 0) ∧ (peek i s).2 = 3*min i s.length+1 := by
  induction s generalizing i with
  | nil => simp [peek]
  | cons y s ih =>
    cases i with
    | zero => simp [peek]
    | succ i =>
      obtain ⟨he,hc⟩ := ih i
      simp only [peek,he,hc,List.getElem?_cons_succ,List.length_cons]
      exact ⟨rfl,by omega⟩

theorem poke_list (x : Word 1) (i : ℕ) (s : Strip) :
    (poke x i s).1 = s.set i x ∧
      (poke x i s).2 = 3*min i s.length + (if i < s.length then 2 else 1) := by
  induction s generalizing i with
  | nil => simp [poke]
  | cons y s ih =>
    cases i with
    | zero => simp [poke]
    | succ i =>
      obtain ⟨he,hc⟩ := ih i
      simp only [poke,he,hc,List.length_cons,Nat.succ_lt_succ_iff]
      refine ⟨rfl,?_⟩
      split <;> omega

theorem peek_spec (i : ℕ) (b : Bank) :
    (peek i b.toList).1 = b[i]?.getD (narrow 1 0) ∧
      (peek i b.toList).2 ≤ price b.size := by
  obtain ⟨he,hc⟩ := peek_list i b.toList
  refine ⟨by simpa using he,?_⟩
  rw [hc]
  simp only [Array.length_toList,price]
  omega

theorem poke_spec (x : Word 1) (i : ℕ) (b : Bank) :
    (poke x i b.toList).1 = (b.setIfInBounds i x).toList ∧
      (poke x i b.toList).2 ≤ price b.size := by
  obtain ⟨he,hc⟩ := poke_list x i b.toList
  refine ⟨he.trans ?_,?_⟩
  · by_cases hi : i < b.size
    · simp [Array.setIfInBounds,hi]
    · have hl : b.toList.length ≤ i := by simpa using not_lt.mp hi
      rw [List.set_eq_of_length_le hl]
      simp [Array.setIfInBounds,hi]
  · rw [hc]
    simp only [Array.length_toList,price]
    split <;> omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
