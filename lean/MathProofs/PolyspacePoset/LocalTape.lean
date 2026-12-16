import MathProofs.PolyspacePoset.PhysicalExec

/-! Compile straight-line code and conditionals to the moving
head machine. There are no jumps with computed displacements.
Even a discarded subtree is charged its full length. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {n k d i : ℕ} {f : Supply} {p : Machine.Matrix n} {x y : Script}

def localTape : Code → Script
  | .done => []
  | .set j g => assign j g
  | .seq c e => localTape c ++ localTape e
  | .branch j c e => arms j (localTape c) (localTape e)

def invoke (l : Strip) : Script := l.map Op.arg ++ [.request]

def emit : Chunk p → Script
  | .block c => localTape c
  | .ask r => invoke (putTask r)
  | .seq c e => emit c ++ emit e
  | .branch j c e => arms j (emit c) (emit e)

theorem local_balanced (c : Code) : Balanced (localTape c) := by
  induction c with
  | done => exact balanced_nil
  | set j g => exact balanced_assign j g
  | seq _ _ a b => exact a.append b
  | branch j _ _ a b => exact a.arms b j

theorem balanced_invoke (l : Strip) : Balanced (invoke l) := by
  induction l with
  | nil => exact balanced_one fun _ _ _ => rfl
  | cons v _ ih =>
    have a : Balanced [.arg v] := balanced_one fun _ _ _ => rfl
    exact a.append ih

theorem balanced (c : Chunk p) : Balanced (emit c) := by
  induction c with
  | block c => exact local_balanced c
  | ask r => exact balanced_invoke _
  | seq _ _ a b => exact a.append b
  | branch j _ _ a b => exact a.arms b j

theorem exec_local {c : Code} (h : ceilingOf c ≤ k) (m : Memory) :
    Execute f k d (localTape c) m (run c m).mem 0 := by
  induction c generalizing m with
  | done => exact exec_nil m
  | set j g => exact exec_run (assign_run h m)
  | seq c e a b =>
    obtain ⟨l,r⟩ := max_le_iff.mp h
    exact (a l m).append (b r _)
  | branch j c e a b =>
    obtain ⟨i,h'⟩ := max_le_iff.mp h
    obtain ⟨l,r⟩ := max_le_iff.mp h'
    rw [run]
    cases u : m j
    · exact exec_false i u (local_balanced _) (b r m)
    · exact exec_true i u (a l m) (local_balanced _)

def unitWidth (n k : ℕ) := taskBits n k+6*k+5

theorem arms_length (i : ℕ) (x y : Script) :
    (arms i x y).length = x.length+y.length+(2*i+4) := by
  simp only [arms,List.length_append,List.length_singleton,visit_length]
  omega

theorem local_size (n : ℕ) {c : Code} (h : ceilingOf c ≤ k) :
    (localTape c).length ≤ nodes c * unitWidth n k := by
  induction c with
  | done => exact Nat.zero_le _
  | set j g =>
    rw [localTape,nodes,Nat.one_mul]
    exact (assign_size h).trans (by unfold unitWidth; omega)
  | seq c e a b =>
    obtain ⟨l,r⟩ := max_le_iff.mp h
    rw [localTape,nodes,List.length_append,Nat.succ_mul,Nat.add_mul]
    exact (Nat.add_le_add (a l) (b r)).trans (Nat.le_add_right ..)
  | branch j c e a b =>
    obtain ⟨i,h'⟩ := max_le_iff.mp h
    obtain ⟨l,r⟩ := max_le_iff.mp h'
    rw [localTape,nodes,arms_length,Nat.succ_mul (nodes c+nodes e),Nat.add_mul (nodes c)]
    exact Nat.add_le_add (Nat.add_le_add (a l) (b r)) (by unfold unitWidth; omega)

theorem invoke_length (l : Strip) : (invoke l).length = l.length+1 := by simp [invoke]

theorem emitted_size {c : Chunk p} (h : Legal k c) :
    (emit c).length ≤ cells c * unitWidth n k := by
  induction c with
  | block c => exact local_size _ h
  | ask r =>
    have := putTask_len h.1 h.2
    rw [emit,cells,invoke_length,Nat.one_mul]
    unfold unitWidth
    omega
  | seq c e a b =>
    rw [emit,cells,List.length_append,Nat.succ_mul,Nat.add_mul]
    exact (Nat.add_le_add (a h.1) (b h.2)).trans (Nat.le_add_right ..)
  | branch j c e a b =>
    have := h.1
    rw [emit,cells,arms_length,Nat.succ_mul (cells c+cells e),Nat.add_mul (cells c)]
    exact Nat.add_le_add (Nat.add_le_add (a h.2.1) (b h.2.2)) (by unfold unitWidth; omega)

end PolyspacePoset.Store.Physical
