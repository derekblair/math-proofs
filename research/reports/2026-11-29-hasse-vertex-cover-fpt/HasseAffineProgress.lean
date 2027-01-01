import HasseAffineSearch

/-! A total single-instruction fallback. Even a malformed compressed
word with empty blocks cannot strand the interpreter at a live label.
No wide stack is expanded when issuing this fallback. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

def popOne : Tape → Option Bool × Tape
  | [] => (none,[])
  | (b,a) :: t =>
    match a.size 0 with
    | 0 => popOne t
    | 1 => (some b,t)
    | n+2 => (some b,(b,⟨(n : ℤ)+1,0⟩) :: t)

theorem pop_one (s : Tape) :
    (popOne s).1 = (bitsAt 0 s).head? ∧ bitsAt 0 (popOne s).2 = (bitsAt 0 s).tail := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p s ih =>
    obtain ⟨b,a⟩ := p
    rw [popOne,bitsAt]
    cases h : a.size 0 with
    | zero => exact ih
    | succ n =>
      cases n with
      | zero => exact ⟨rfl,rfl⟩
      | succ n =>
        have sz : (Span.mk ((n : ℤ)+1) 0).size 0 = n+1 := by
          simp [Span.size,Span.val]
        simp only [bitsAt,sz,List.replicate_succ,List.cons_append,List.head?_cons,
          List.tail_cons,and_self]

variable {K L : Type} [DecidableEq K]

def literal : Code K L → File K → Exit K L
  | .jump l,s => (some l,s,[])
  | .halt,s => (none,s,[])
  | .put k b q,s =>
    let r := literal q (writeTape k (push 0 Span.one b (read k s)) s)
    (r.1,r.2.1,(k,if b then 4 else 3) :: r.2.2)
  | .take k f,s =>
    let x := popOne (read k s)
    let r := literal (f x.1) (writeTape k x.2 s)
    (r.1,r.2.1,(k,popDigit x.1) :: r.2.2)

theorem literal_effect (c : Code K L) (s : File K) :
    Effect c (memory s 0) (memory (literal c s).2.1 0) (literal c s).1 (literal c s).2.2 := by
  induction c generalizing s with
  | jump | halt => exact ⟨rfl,rfl⟩
  | put k b q ih =>
    let t := writeTape k (push 0 Span.one b (read k s)) s
    have e := ih t
    have mem : memory t 0 = Function.update (memory s 0) k (b :: memory s 0 k) := by
      unfold t
      rw [memory_write,push_bits le_rfl (by decide : 0 < Span.one.val 0)]
      rfl
    rw [mem] at e
    exact ⟨e.1,congrArg ((k,if b then 4 else 3) :: ·) e.2⟩
  | take k f ih =>
    let x := popOne (read k s)
    have head : (memory s 0 k).head? = x.1 := (pop_one (read k s)).1.symm
    have tail : (memory s 0 k).tail = bitsAt 0 x.2 := (pop_one (read k s)).2.symm
    have e := ih x.1 (writeTape k x.2 s)
    rw [memory_write] at e
    rw [Effect,execute,actions,head,tail]
    exact ⟨e.1,congrArg ((k,popDigit x.1) :: ·) e.2⟩

def compiledLiteral (P : Program K L) (l : L) (v : File K) :=
  stepExit P l (literal (P l) v)

theorem compiledLiteral_eq (P : Program K L) (l : L) (v : File K) :
    compiledLiteral P l v = literal (P l) v := by
  have step := (literal_effect (P l) v).compiled (P := P) (l := l)
  unfold compiledLiteral stepExit
  rw [step.1]

def single (P : Program K L) (l : L) (v : File K) : Jump K L :=
  let x := compiledLiteral P l v
  (x.1,x.2.1,⟨[(Span.one,word x.2.2)],1⟩)

theorem single_ok (P : Program K L) (l : L) (v : File K) :
    Follows P (some l) (memory v 0) (single P l v).1
      (memory (single P l v).2.1 0) (single P l v).2.2.expand := by
  rw [single,compiledLiteral_eq]
  exact follows_one (literal_effect (P l) v)

def advance (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L) (v : File K) : Jump K L :=
  match jump P eq depth l v with
  | some r => if 0 < r.2.2.count ∧ 0 < (r.2.2.runs.head?.map (fun b => b.1.size 0)).getD 0
      then r else single P l v
  | none => single P l v

private theorem nonempty (x : Tile) (h : 0 < x.count ∧
    0 < (x.runs.head?.map (fun b => b.1.size 0)).getD 0) : 0 < x.expand.length := by
  obtain ⟨runs,n⟩ := x
  cases n with
  | zero => exact (Nat.lt_irrefl 0 h.1).elim
  | succ n =>
    cases runs with
    | nil => exact (Nat.lt_irrefl 0 h.2).elim
    | cons b bs =>
      have pos : 0 < b.1.size 0 := h.2
      simp only [Tile.expand,List.range_succ_eq_map,List.flatMap_cons,expand,
        List.length_append,List.length_replicate]
      omega

theorem advance_ok (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L) (v : File K) :
    let r := advance P eq depth l v
    Follows P (some l) (memory v 0) r.1 (memory r.2.1 0) r.2.2.expand ∧
      0 < r.2.2.expand.length := by
  have base : Follows P (some l) (memory v 0) (single P l v).1
      (memory (single P l v).2.1 0) (single P l v).2.2.expand ∧
      0 < (single P l v).2.2.expand.length :=
    ⟨single_ok P l v, Nat.zero_lt_one⟩
  unfold advance
  cases h : jump P eq depth l v with
  | none => exact base
  | some r =>
    dsimp only
    split
    · rename_i ok
      exact ⟨jump_ok h, nonempty _ ok⟩
    · exact base

end HasseCounting.Stack.Replay.Batch
