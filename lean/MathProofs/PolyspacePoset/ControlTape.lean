import MathProofs.PolyspacePoset.ControlWord

/-! Flatten one local block. A request is a single word, never
inlined here. The same bound applies to skipped instructions. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n k u v i : ℕ} {p : Machine.Matrix n} {x y : Strip}

def codeBits (p : Machine.Matrix n) : Code → Strip
  | .done => emitWord (p := p) .idle
  | .set j g => emitWord (p := p) (.write j g)
  | .seq c d => emitWord (p := p) .idle ++ codeBits p c ++ codeBits p d
  | .branch j c d =>
    emitWord (p := p) (.test j (nodes c) (nodes d)) ++ codeBits p c ++ codeBits p d

def flatten : Chunk p → Strip
  | .block c => codeBits p c
  | .ask r => emitWord (.ask r)
  | .seq c d => emitWord (p := p) .idle ++ flatten c ++ flatten d
  | .branch j c d =>
    emitWord (p := p) (.test j (cells c) (cells d)) ++ flatten c ++ flatten d

theorem code_aligned (p : Machine.Matrix n) (c : Code) : Aligned p (nodes c) (codeBits p c) := by
  induction c with
  | done => exact aligned_one .idle
  | set i g => exact aligned_one (.write i g)
  | seq _ _ a b => exact a.pair b .idle
  | branch j c d a b => exact a.pair b (.test j (nodes c) (nodes d))

theorem aligned (c : Chunk p) : Aligned p (cells c) (flatten c) := by
  induction c with
  | block c => exact code_aligned p c
  | ask r => exact aligned_one (.ask r)
  | seq _ _ a b => exact a.pair b .idle
  | branch j c d a b => exact a.pair b (.test j (cells c) (cells d))

def wordRoom (n k : ℕ) := taskBits n k+3*k+5

def InRoom (n k u : ℕ) (x : Strip) := x.length ≤ u*wordRoom n k

theorem room_idle (p : Machine.Matrix n) : InRoom n k 1 (emitWord (p := p) .idle) := by
  change 2 ≤ 1*wordRoom n k
  unfold wordRoom
  omega

theorem room_test (p : Machine.Matrix n) (h : i < k) (sz : u+v+1 ≤ k) :
    InRoom n k 1 (emitWord (p := p) (.test i u v)) := by
  simp only [InRoom,emitWord,List.length_cons,List.length_append,nat_len,wordRoom]
  omega

theorem InRoom.pair {z : Strip} (c : InRoom n k 1 z) (a : InRoom n k u x)
    (b : InRoom n k v y) : InRoom n k (u+v+1) (z ++ x ++ y) := by
  unfold InRoom at *
  rw [List.length_append,List.length_append,Nat.add_mul,Nat.add_mul]
  omega

theorem code_room (p : Machine.Matrix n) {c : Code} (g : ceilingOf c ≤ k) (sz : nodes c ≤ k) :
    InRoom n k (nodes c) (codeBits p c) := by
  induction c with
  | done => exact room_idle p
  | set j f =>
    obtain ⟨a,b⟩ := max_le_iff.mp g
    have := gate_len b
    simp only [InRoom,nodes,codeBits,emitWord,List.length_cons,List.length_append,nat_len,wordRoom]
    omega
  | seq c d a b =>
    obtain ⟨l,r⟩ := max_le_iff.mp g
    rw [nodes] at sz
    exact (room_idle p).pair (a l (by omega)) (b r (by omega))
  | branch j c d a b =>
    obtain ⟨e,f⟩ := max_le_iff.mp g
    obtain ⟨l,r⟩ := max_le_iff.mp f
    rw [nodes] at sz
    exact (room_test p e sz).pair (a l (by omega)) (b r (by omega))

theorem flatten_room {c : Chunk p} (g : Legal k c) (sz : cells c ≤ k) :
    InRoom n k (cells c) (flatten c) := by
  induction c with
  | block c => exact code_room p g sz
  | ask r =>
    have := putTask_len g.1 g.2
    simp only [InRoom,cells,flatten,emitWord,List.length_cons,wordRoom]
    omega
  | seq c d a b =>
    rw [cells] at sz
    exact (room_idle p).pair (a g.1 (by omega)) (b g.2 (by omega))
  | branch j c d a b =>
    rw [cells] at sz
    exact (room_test p g.1 sz).pair (a g.2.1 (by omega)) (b g.2.2 (by omega))

end PolyspacePoset.Store
