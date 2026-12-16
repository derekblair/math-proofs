import MathProofs.PolyspacePoset.TaskCodec

/-! A prefix instruction stream. Branch displacements count
instructions, so nested branches do not duplicate their own
encoded bit lengths in unary. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n k u v i : ℕ} {p : Machine.Matrix n} {x y : Strip}

inductive Control (p : Machine.Matrix n)
  | idle
  | write (i : ℕ) (g : Gate)
  | ask (r : Request p)
  | test (i u v : ℕ)

def putGate : Gate → Strip
  | .lit b => [false,b]
  | .load i => true::false::putNat i
  | .nand i j => true::true::(putNat i ++ putNat j)

def takeGate : Strip → Gate × Strip
  | false::b::t => (.lit b,t)
  | true::false::t =>
    let (i,t) := takeNat t
    (.load i,t)
  | true::true::t =>
    let (i,t) := takeNat t
    let (j,t) := takeNat t
    (.nand i j,t)
  | _ => (.lit false,[])

theorem gate_tail (g : Gate) (t : Strip) :
    takeGate (putGate g ++ t) = (g,t) := by
  cases g <;> simp only [putGate,List.cons_append,List.nil_append,List.append_assoc,
    takeGate,nat_tail]

theorem gate_len {g : Gate} (h : g.high ≤ k) : (putGate g).length ≤ 2*k+2 := by
  cases g <;> simp only [Gate.high,putGate,List.length_cons,List.length_nil,
    List.length_append,nat_len] at * <;> omega

def emitWord : Control p → Strip
  | .idle => [false,false]
  | .write j g => false::true::(putNat j ++ putGate g)
  | .ask r => true::false::putTask r
  | .test j a b => true::true::(putNat j ++ putNat a ++ putNat b)

def fetchWord (p : Machine.Matrix n) : Strip → Control p × Strip
  | false::false::t => (.idle,t)
  | false::true::t =>
    let (j,t) := takeNat t
    let (g,t) := takeGate t
    (.write j g,t)
  | true::false::t =>
    let (r,t) := takeTask p t
    (.ask r,t)
  | true::true::t =>
    let (j,t) := takeNat t
    let (a,t) := takeNat t
    let (b,t) := takeNat t
    (.test j a b,t)
  | _ => (.idle,[])

theorem fetch_emit (c : Control p) (t : Strip) :
    fetchWord p (emitWord c ++ t) = (c,t) := by
  cases c <;> simp only [emitWord,List.cons_append,List.nil_append,
    List.append_assoc,fetchWord,nat_tail,gate_tail,putTask_tail]

def skipWords (p : Machine.Matrix n) : ℕ → Strip → Strip
  | 0,t => t
  | a+1,t => skipWords p a (fetchWord p t).2

def Aligned (p : Machine.Matrix n) (a : ℕ) (s : Strip) :=
  ∀ t, skipWords p a (s ++ t) = t

theorem aligned_one (c : Control p) : Aligned p 1 (emitWord c) := by
  intro t
  rw [skipWords,fetch_emit]
  rfl

theorem skip_add (p : Machine.Matrix n) (u v : ℕ) (t : Strip) :
    skipWords p (u+v) t = skipWords p v (skipWords p u t) := by
  induction u generalizing t with
  | zero => rw [Nat.zero_add,skipWords]
  | succ u ih => rw [Nat.succ_add,skipWords,skipWords,ih]

theorem Aligned.pair (a : Aligned p u x) (b : Aligned p v y) (c : Control p) :
    Aligned p (u+v+1) (emitWord c ++ x ++ y) := by
  intro t
  rw [List.append_assoc,List.append_assoc,skipWords,fetch_emit,skip_add]
  exact (congrArg (skipWords p v) (a (y++t))).trans (b t)

def selectArm (p : Machine.Matrix n) (flag : Bool) (u v : ℕ) (t : Strip) : Strip :=
  let r := skipWords p u t
  if flag then t.take (t.length-r.length) ++ skipWords p v r else r

theorem select_aligned (a : Aligned p u x) (b : Aligned p v y) (t : Strip) (flag : Bool) :
    selectArm p flag u v (x ++ (y ++ t)) = (if flag then x else y) ++ t := by
  simp only [selectArm,a _,b _,List.length_append,Nat.add_sub_cancel,List.take_left]
  split <;> rfl

end PolyspacePoset.Store
