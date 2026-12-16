import MathProofs.PolyspacePoset.StackStash

/-! Use a contiguous block of fresh registers for a binary
subroutine. The first holds its argument and result. The remaining
ones are the work bank, indexed relative to the block. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def place (j : ℕ) : Pin → Pin
  | .dim => .cell j
  | .input => .input
  | .cell i => .cell (j+1+i)

def nest (j : ℕ) (base s : File) : File :=
  {base with input := s.input, bank := fun i =>
    if i < j then base.bank i else if i = j then s.dim else s.bank (i-(j+1))}

def localEdit (j : ℕ) (c : Change) : Change :=
  {consume := c.consume, update := fun i =>
    if i < j then .keep else if i = j then c.dim else c.update (i-(j+1))}

def isolate (j w : ℕ) (base : File) : Adapter w where
  file := nest j base
  pin := place j
  edit := localEdit j
  sense := by
    intro s p _
    cases p with
    | input => rfl
    | dim => simp [place,Pin.sense,nest]
    | cell i =>
      simp [place,Pin.sense,nest,show ¬ j+1+i < j by omega,show j+1+i ≠ j by omega]
  act := by
    intro s c
    simp only [nest,localEdit,Change.act,Edit.apply,Option.toList_none,List.nil_append]
    congr 1
    funext i
    split_ifs <;> rfl

def spool (u : Strip) : File := ⟨u,[],fun _ => [],[]⟩

theorem nest_spool (tape : Strip) (s : Reg) (z : Source) {j : ℕ}
    (empty : ∀ i, j ≤ i → s i = 0) (u : Strip) :
    nest j (layout tape s z) (spool u) = loaded tape s z j u := by
  simp only [nest,spool,loaded,layout]
  congr 1
  funext i
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne]
  · simp [h]
  · simp [h.not_gt,h.ne',bankAt,show i ≠ 0 by omega,empty i h.le,dimension]

theorem isolate_fixed (j w : ℕ) (base : File) (p : Prog) :
    (isolate j w base).program p = (isolate j w (spool [])).program p := by
  induction p with
  | atom => rfl
  | seq _ _ l r => rw [Adapter.program,Adapter.program,l,r]
  | cond _ _ _ l r => rw [Adapter.program,Adapter.program,l,r]; rfl
  | loop _ _ l => rw [Adapter.program,Adapter.program,l]; rfl

theorem Runs.isolate_bits {u v tape : Strip} {p : Prog} {t j : ℕ} {s : Reg}
    (h : Runs p (spool u) (spool v) t) (z : Source) (empty : ∀ i, j ≤ i → s i = 0) :
    Runs ((isolate j p.width (spool [])).program p)
      (loaded tape s z j u) (loaded tape s z j v) t := by
  have r := h.translate (isolate j p.width (layout tape s z)) le_rfl
  rw [isolate_fixed] at r
  change Runs _ (nest j _ _) (nest j _ _) _ at r
  rwa [nest_spool _ _ _ empty,nest_spool _ _ _ empty] at r

end PolyspacePoset.Store.Physical.Builder
