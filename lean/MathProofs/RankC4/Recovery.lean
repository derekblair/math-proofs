import MathProofs.RankC4.Pivot

/-! Rank is an output bound, never an input. The last dimension may
cross the cubic cutoff. No transform is built at that dimension. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical

variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K] [Fintype K]

def order (X Y : Type) [Fintype X] [Fintype Y] := Fintype.card X + Fintype.card Y + 2

def large (b : Frame K X Y) := order X Y ^ 3 < Fintype.card K ^ b.dim

structure Run (K X Y : Type) where
  last : Frame K X Y
  trace : List ℕ

namespace Frame

variable [LinearOrder X] [LinearOrder Y] (A : Adj X Y)

def loop : ℕ → Frame K X Y → Run K X Y
  | 0, b => ⟨b, [b.dim]⟩
  | n+1, b =>
    if large b then ⟨b, [b.dim]⟩ else
    match b.pivot A with
    | none => ⟨b, [b.dim]⟩
    | some (i,j) =>
      let r := loop n (b.grow A i j)
      ⟨r.last, b.dim :: r.trace⟩

structure Good (b : Frame K X Y) (r : Run K X Y) : Prop where
  fits : r.last.dim + (r.last.rem A).rank ≤ b.dim + (b.rem A).rank
  complete : large r.last ∨ r.last.Exact A
  space : Fintype.card K ^ r.last.dim ≤ Fintype.card K * order X Y ^ 3
  length : r.trace.length + b.dim = r.last.dim + 1
  levels : ∀ t ∈ r.trace, t ≤ r.last.dim
  grows : b.dim ≤ r.last.dim

theorem loop_good (n : ℕ) (b : Frame K X Y) (h : (b.rem A).rank < n)
    (hs : Fintype.card K ^ b.dim ≤ Fintype.card K * order X Y ^ 3) :
    Good A b (loop A n b) := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    have done (hc : large b ∨ b.Exact A) : Good A b ⟨b,[b.dim]⟩ :=
      ⟨le_rfl,hc,hs,by simp [add_comm],by simp,le_rfl⟩
    rw [loop]
    split
    · exact done (.inl ‹_›)
    next small =>
      have hp := b.pivot_spec A
      cases he : b.pivot A with
      | none =>
        rw [he] at hp
        exact done (.inr hp)
      | some ij =>
        obtain ⟨i,j⟩ := ij
        rw [he] at hp
        have hd := b.drop A i j hp
        have hm : Fintype.card K ^ (b.grow A i j).dim ≤ Fintype.card K * order X Y ^ 3 := by
          change Fintype.card K ^ (b.dim + 1) ≤ _
          rw [pow_succ']
          exact Nat.mul_le_mul_left _ (le_of_not_gt small)
        obtain ⟨hf,hc,hs',hl,ht,hg⟩ := ih (b.grow A i j) (by omega) hm
        have eq : (b.grow A i j).dim = b.dim+1 := rfl
        refine ⟨?_,hc,hs',?_,?_,?_⟩
        · dsimp only; omega
        · simp only [List.length_cons]; omega
        · intro t ht'
          rcases List.mem_cons.mp ht' with rfl | hm'
          · exact le_trans (Nat.le_succ _) hg
          · exact ht _ hm'
        · exact le_trans (Nat.le_succ _) hg

end Frame

variable [LinearOrder X] [LinearOrder Y]

def recover (K : Type) [Field K] [Fintype K] (A : Adj X Y) :=
  Frame.loop A (Fintype.card Y + 1) (Frame.empty K X Y)

theorem recovered (K : Type) [Field K] [Fintype K] (A : Adj X Y) :
    Frame.Good A (Frame.empty K X Y) (recover K A) := by
  apply Frame.loop_good
  · exact Nat.lt_succ_of_le (Matrix.rank_le_card_width _)
  · change Fintype.card K ^ 0 ≤ _
    rw [pow_zero]
    exact Nat.mul_pos Fintype.card_pos (pow_pos (by unfold order; omega) _)

theorem dimension (K : Type) [Field K] [Fintype K] (A : Adj X Y) :
    (recover K A).last.dim ≤ (matrix K A).rank := by
  have h := (recovered K A).fits
  rw [Frame.initial] at h
  exact le_trans (Nat.le_add_right ..) (h.trans (by simp [Frame.empty]))

end RankC4
