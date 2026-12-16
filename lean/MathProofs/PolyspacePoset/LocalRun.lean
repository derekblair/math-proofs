import MathProofs.PolyspacePoset.Online

/-! Executing a block leaves the following instructions untouched,
even when the block branches. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n k room u v i : ℕ} {p : Machine.Matrix n} {x y t : Strip} {m r z : Memory}

def Executes (p : Machine.Matrix n) (k room u : ℕ) (x t : Strip) (m r : Memory) :=
  Within p room u (restrictTo k (x ++ t) m) (restrictTo k t r)

theorem Executes.pair (a : Executes p k room u x (y ++ t) m r)
    (b : Executes p k room v y t r z)
    (size : (emitWord (p := p) .idle ++ x ++ y).length + t.length ≤ room) :
    Executes p k room (u+v+1) (emitWord (p := p) .idle ++ x ++ y) t m z := by
  refine (Within.trans a b).prepend ?_ ?_
  · change (_ ++ t).length ≤ room
    rwa [List.length_append]
  · rw [List.append_assoc,List.append_assoc,fetch_step]
    rfl

theorem execute_test (a : Aligned p u x) (b : Aligned p v y) (h : i < k)
    (size : (emitWord (p := p) (.test i u v) ++ x ++ y).length + t.length ≤ room)
    (g : Executes p k room (if m i then u else v) (if m i then x else y) t m z) :
    Executes p k room (u+v+1) (emitWord (p := p) (.test i u v) ++ x ++ y) t m z := by
  refine Within.prepend (Within.more g (w := u+v) (by split <;> omega)) ?_ (test_step h a b t m)
  change (_ ++ t).length ≤ room
  rwa [List.length_append]

theorem local_run (p : Machine.Matrix n) (c : Code) (m : Memory) (t : Strip)
    (h : ceilingOf c ≤ k) (size : (codeBits p c).length + t.length ≤ room) :
    Executes p k room (nodes c) (codeBits p c) t m (run c m).mem := by
  induction c generalizing m t with
  | done =>
    exact one_step (by rw [List.length_append]; exact size) (by omega)
      (fetch_step k .idle t m)
  | set i g =>
    exact one_step (by rw [List.length_append]; exact size) (by omega)
      (write_step (max_le_iff.mp h).2 p i t m)
  | seq c d a b =>
    obtain ⟨l,r⟩ := max_le_iff.mp h
    refine (a m (codeBits p d ++ t) l ?_).pair (b _ t r ?_) size
    all_goals simp only [codeBits,List.length_append] at size ⊢; omega
  | branch i c d a b =>
    obtain ⟨hi,s⟩ := max_le_iff.mp h
    obtain ⟨l,r⟩ := max_le_iff.mp s
    refine execute_test (code_aligned p c) (code_aligned p d) hi size ?_
    rw [run]
    simp only [codeBits,List.length_append] at size
    split
    · exact a _ _ l (by omega)
    · exact b _ _ r (by omega)

end PolyspacePoset.Store
