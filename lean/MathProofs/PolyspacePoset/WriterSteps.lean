import MathProofs.PolyspacePoset.WriterMachine

/-! The bound applies also inside an address expansion. A single
writer step can add at most two slots, independently of the input. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

theorem write_growth (a : Writer) : writerSlots (writeMove a) ≤ writerSlots a + 2 := by
  rcases a with ⟨phase,s,p,l,t⟩
  cases phase with
  | tree | gate | payload =>
    cases s with
    | nil => exact Nat.le_add_right ..
    | cons o s =>
      cases o <;> simp only [writeMove,writerSlots,atPhase,List.length_cons,List.length_nil] <;>
        omega
  | seek i =>
    cases s with
    | nil => exact Nat.le_add_right ..
    | cons o s =>
      cases o with
      | bit b =>
        cases b <;> simp only [writeMove,writerSlots,List.length_cons] <;> omega
      | _ => exact Nat.le_add_right ..
  | home i =>
    cases l with
    | nil =>
      cases i <;> simp only [writeMove,afterAccess,atPhase,writerSlots,
        List.length_cons,List.length_nil] <;> omega
    | cons b l => simp only [writeMove,writerSlots,List.length_cons]; omega
  | finish =>
    cases p with
    | nil => simp only [writeMove,finishNode,atPhase,writerSlots,List.length_nil]; omega
    | cons a p =>
      cases a <;> simp only [writeMove,finishNode,atPhase,writerSlots,List.length_cons,
        List.length_nil] <;> omega
  | stop => exact Nat.le_add_right ..

theorem growth_iter (z : Writer) (i : ℕ) :
    writerSlots (writeMove^[i] z) ≤ writerSlots z + 2*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (write_growth _).trans (by omega)

def Writes (n : ℕ) (x y : Writer) := ∃ t ≤ n, writeMove^[t] x = y

variable {m n k : ℕ} {x y z : Writer}

theorem Writes.more (h : Writes m x y) (e : m ≤ n) : Writes n x y := by
  obtain ⟨t,u,g⟩ := h
  exact ⟨t,u.trans e,g⟩

theorem Writes.trans (a : Writes m x y) (b : Writes n y z) : Writes (m+n) x z := by
  obtain ⟨i,u,rfl⟩ := a
  obtain ⟨j,v,rfl⟩ := b
  exact ⟨j+i,by omega,Function.iterate_add_apply ..⟩

theorem Writes.before (a : Writes m y z) (e : writeMove x = y) : Writes (m+1) x z := by
  obtain ⟨i,u,rfl⟩ := a
  exact ⟨i+1,by omega,by rw [Function.iterate_succ_apply,e]⟩

theorem write_one (e : writeMove x = y) : Writes 1 x y := ⟨1,le_rfl,e⟩

end PolyspacePoset.Store.Physical
