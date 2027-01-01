import URMPostorderGraphFineInsert
import URMPostorderGraphOperands

/-!
One proposal payload holds two little-endian words back to back.
Count one unary mark per pair of bits while turning the payload.
Move the second word back against the marks and the first word
against the end of the stack. Neither the splitter nor the adder
takes a width parameter. Both passes precede measured insertion.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.HalfSum
open Trial (Word)
variable {R n : Nat}

inductive State where
  | even (u b : Word) (k : Nat)
  | odd (u b : Word) (k : Nat)
  | second (b y : Word) (k : Nat)
  | first (b x y : Word)
  | play (d : Ripple.State)
  deriving DecidableEq, Repr

def step : State → Option State
  | .even (i::u) b k => some (.odd u (i::b) k)
  | .odd (i::u) b k => some (.even u (i::b) (k+1))
  | .even [] b k => some (.second b [] k)
  | .second b y 0 => some (.first b [] y)
  | .second (i::b) y (k+1) => some (.second b (i::y) k)
  | .first (i::b) x y => some (.first b (i::x) y)
  | .first [] x y => some (.play (.add false x y []))
  | .play d => (Ripple.step d).map .play
  | _ => none

def cells : State → Nat
  | .even u b k | .odd u b k => 4+u.length+b.length+k
  | .second b y k => 4+b.length+y.length+k
  | .first b x y => 4+b.length+x.length+y.length
  | .play d => 1+Ripple.cells d

def start (u : Word) := State.even u [] 0
def finish (v : Word) := State.play (.done v)
def time (R : Nat) := 6*R+5
def space (R : Nat) := 4+3*R

private theorem count (u b : Word) (k : Nat) (len : u.length = 2*n)
    (ticks : k+n = R) (held : b.length = 2*k) :
    Span step cells (space R) (.even u b k) (2*n+1) (.second (u.reverse++b) [] R) := by
  induction n generalizing u b k with
  | zero =>
    simp only [Nat.mul_zero] at len
    have := List.length_eq_zero_iff.mp len
    subst u
    rw [Nat.add_zero] at ticks
    subst k
    exact .next (by simp only [cells,space,List.length_nil]; omega) rfl
      (.stop (by simp only [cells,space,List.length_nil]; omega))
  | succ n ih =>
    cases u with
    | nil => simp only [List.length_nil] at len; omega
    | cons i u =>
      cases u with
      | nil => simp only [List.length_cons,List.length_nil] at len; omega
      | cons j u =>
        simp only [List.length_cons] at len
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
        rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega]
        refine .next (by simp only [cells,space,List.length_cons]; omega) rfl
          (.next (by simp only [cells,space,List.length_cons]; omega) rfl ?_)
        exact ih u (j::i::b) (k+1) (by omega) (by omega) (by simp only [List.length_cons]; omega)

private theorem second (u b y : Word) (len : b.length = R) (hy : u.length+y.length = R) :
    Span step cells (space R) (.second (u++b) y u.length) (u.length+1)
      (.first b [] (u.reverse++y)) := by
  induction u generalizing y with
  | nil =>
    exact .next (by simp only [cells,space,List.length_append,List.length_nil] at *; omega) rfl
      (.stop (by simp only [cells,space,List.length_append,List.length_nil] at *; omega))
  | cons i u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [List.length_cons] at hy
    exact .next (by simp only [cells,space,List.length_append,List.length_cons]; omega) rfl
      (ih (i::y) (by rw [List.length_cons]; omega))

private theorem first (b x y : Word) (hx : b.length+x.length = R) (hy : y.length = R) :
    Span step cells (space R) (.first b x y) (b.length+1)
      (.play (.add false (b.reverse++x) y [])) := by
  induction b generalizing x with
  | nil =>
    exact .next (by simp only [cells,space,List.length_nil] at *; omega) rfl
      (.stop (by simp only [cells,space,Ripple.cells,
        List.length_nil] at *; omega))
  | cons i b ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [List.length_cons] at hx
    exact .next (by simp only [cells,space,List.length_cons]; omega) rfl
      (ih (i::x) (by rw [List.length_cons]; omega))

theorem pass (x y : BitVec R) :
    Span step cells (space R) (start (word x ++ word y)) (time R) (finish (word (x+y))) := by
  have a := count (n := R) (word x ++ word y) [] 0
    (by rw [List.length_append,length_word,length_word]; omega) (Nat.zero_add R) rfl
  have b := second (R := R) (word y).reverse (word x).reverse [] (by rw [List.length_reverse,length_word])
    (by simp only [List.length_reverse,length_word,List.length_nil,Nat.add_zero])
  have c := first (word x).reverse [] (word y)
    (by simp only [List.length_reverse,length_word,List.length_nil,Nat.add_zero]) (length_word y)
  simp only [List.reverse_append,List.append_nil,List.length_reverse,List.reverse_reverse,
    length_word] at a b c
  have d := (Ripple.pass x y).lift (g := step) (space := cells) (limit := space R) State.play
    (by intro v h; simp only [cells,space,Ripple.space] at h ⊢; omega)
    (by intro v u e; simp only [step,e,Option.map_some])
  rw [show time R = 2*R+1+(R+1)+(R+1)+Ripple.time R by unfold time Ripple.time; omega]
  exact ((a.append b).append c).append d

end URMBitRun.Graph.HalfSum

#print axioms URMBitRun.Graph.HalfSum.step
#print axioms URMBitRun.Graph.HalfSum.pass

namespace URMBitRun.Graph.RippleWorker
open Trial Width Script
open Uniform (Rule candidate splitRow changeTable)
variable {w t R C D n B : Nat} {e : Env t} {x : Table}
  {g : Rule} {branch : Keyed.Branch t (key (t+1))}

inductive State where
  | front (a : Uniform.State)
  | add (s : Switch.State) (zero : Bool) (x : Splice.State) (d : HalfSum.State)
  | write (s : Switch.State) (zero : Bool) (x : FineInsert.State)

abbrev Port := Dispatch.Port State

def cells : State → Nat
  | .front a => 2+Uniform.cells a
  | .add s _ x d => 5+Switch.credit s+Splice.cells x+HalfSum.cells d
  | .write s _ x => 5+Switch.credit s+FineInsert.cells x

def load : Commit.Store Uniform.State → Commit.Store State
  | .worker (.write s z x) =>
    .worker (.add s z {x with payload := []} (HalfSum.start x.payload))
  | .worker a => .worker (.front a)
  | .post z s => .post z s
  | .ready s => .ready s
  | .flush s => .flush s

def mount (a : Uniform.Port) : Port :=
  (a.1,⟨a.2.script,a.2.slots,a.2.data.map load⟩)

def add (u : Word) (cs : Lookup.Tape) (b : Nat) (s : Switch.State)
    (z : Bool) (x : Splice.State) (d : HalfSum.State) : Port :=
  (u,⟨cs,b,some (.worker (.add s z x d))⟩)

def write (u : Word) (cs : Lookup.Tape) (b : Nat) (s : Switch.State)
    (z : Bool) (x : FineInsert.State) : Port :=
  (u,⟨cs,b,some (.worker (.write s z x))⟩)

private def front (g : Rule) := Uniform.worker (fun _ _ => []) g

def worker (g : Rule) : Dispatch.Worker State := fun a =>
  let u := a.1
  let cs := a.2.script
  let b := a.2.slots
  match a.2.data with
  | some (.ready s) => mount (front g (u,⟨cs,b,some (.ready s)⟩))
  | some (.worker (.front y)) => mount (front g (u,⟨cs,b,some (.worker y)⟩))
  | some (.worker (.add s z x d)) => match HalfSum.step d with
    | some y => add u cs b s z x y
    | none => match d with
      | .play (.done v) => write u cs b s z (.scan {x with payload := v})
      | _ => a
  | some (.worker (.write s z x)) => match FineInsert.step x with
    | some y => write u cs b s z y
    | none => match x with
      | .scan v => (u,⟨cs,b,some (.post z {s with acc := v.input})⟩)
      | _ => a
  | _ => a

def step (g : Rule) := Dispatch.step (worker g)
def cost := Dispatch.cost cells
def space (t R D C : Nat) := Uniform.space t R D C + 3 + Measure.space R + HalfSum.space R
def time (b R C : Nat) := Uniform.time b R C + (Measure.time R+1) + (HalfSum.time R+1)

private def early (a : Uniform.Port) : Prop :=
  match a.2.data with
  | some (.worker (.write ..)) | some (.post ..) => False
  | _ => True

private theorem prior (a b : Uniform.Port)
    (e : Uniform.step (fun _ _ => []) g a = some b) (h : early b) : early a := by
  rcases a with ⟨u,cs,k,_ | (job | _ | _ | _)⟩
  all_goals try first | exact True.intro | contradiction
  cases job with
  | fetch | parse => exact True.intro
  | write s z x =>
    rw [Uniform.running] at e
    simp only [Uniform.worker] at e
    split at e <;> cases e <;> exact h

private theorem move (a b : Uniform.Port) (h : early a)
    (e : Uniform.step (fun _ _ => []) g a = some b) :
    step g (mount a) = some (mount b) := by
  rcases a with ⟨u,cs,k,_ | (job | _ | _ | _)⟩
  · contradiction
  · rw [Uniform.running] at e
    cases e
    cases job <;> first | rfl | contradiction
  · contradiction
  · contradiction
  · cases cs <;> first | contradiction | (cases e; rfl)

private theorem budget (a : Uniform.Port) (h : early a) : cost (mount a) ≤ Uniform.cost a + 3 := by
  rcases a with ⟨u,cs,k,_ | (job | _ | _ | _)⟩
  all_goals try cases job
  all_goals try contradiction
  all_goals
    simp only [cost,Dispatch.cost,Uniform.cost,mount,Option.map_some,Option.map_none,
      Handoff.cells,load,Commit.bits,cells,Uniform.cells]
    omega

private theorem prepare {a b : Uniform.Port}
    (h : Span (Uniform.step (fun _ _ => []) g) Uniform.cost B a n b) (last : early b) :
    early a ∧ Span (step g) cost (B+3+Measure.space R+HalfSum.space R) (mount a) n (mount b) := by
  have fit (x : Uniform.Port) (ok : early x) (small : Uniform.cost x ≤ B) : cost (mount x) ≤ B+3+Measure.space R+HalfSum.space R :=
    Nat.le_trans (budget x ok) (by omega)
  induction h with
  | stop small => exact ⟨last,.stop (fit _ last small)⟩
  | next small e _ ih =>
    obtain ⟨ok,q⟩ := ih last
    have hp := prior _ _ e ok
    exact ⟨hp,.next (fit _ hp small) (move _ _ hp e) q⟩

private theorem store (g : Rule) (pos : 0 < R)
    (lim : Ledger.Limited (Bitmap.compete R R) branch R)
    (s : Ledger.Valid w (key (t+1)) R D C e x)
    (u : Word) (z : Bool) (raw c : Option (Keyed.Entry (key (t+1))))
    (pair : Operands.Paired R raw c) :
    ∃ n, n ≤ HalfSum.time R + FineInsert.time (key (t+1)) R + 2 ∧
      Span (step g) cost (u.length+space t R D C)
        (mount (Uniform.applyRow u (Trial.Cursor.file w e.1) (t+1) (Commit.bank e x) z
          (raw.map splitRow))) n
        (u,Commit.post w e (changeTable (Bitmap.compete R R) x c) z) := by
  let B := u.length+space t R D C
  have after (y : Table) (ok : Ledger.Packed (key (t+1)) R y) :
      cost (u,Commit.post w e y z) ≤ B := by
    have a := Nat.le_trans (Teller.capacity cells w e y z).2 (Teller.reserve {s with acc := ok})
    change u.length+Handoff.cells (Commit.bits cells) (Commit.post w e y z) ≤ B
    simp only [B,space,Uniform.space]
    omega
  rcases pair with ⟨rfl,rfl⟩ | ⟨k,l,r,rfl,rfl⟩
  · exact ⟨0,Nat.zero_le _,.stop (after x s.acc)⟩
  · let y : Keyed.Entry (key (t+1)) := (k,word (l+r))
    let v := Keyed.insert (key (t+1)) (Bitmap.compete R R) (Keyed.pack y) x
    have endRoom := after v (Ledger.insert lim s.acc y (length_word _))
    have a := Nat.le_trans (Teller.capacity cells w e [] z).1
      (Teller.reserve {s with acc := Ledger.vacant})
    have size : Splice.cells (Splice.start (Lookup.encode x) (word k) []) ≤
        Splice.space (key (t+1)) R := by
      have b := Ledger.size s.acc
      unfold Switch.size at b
      simp only [Splice.cells,Splice.start,length_word,List.length_nil,Splice.space]
      omega
    have h := (HalfSum.pass l r).lift (g := step g) (space := cost) (limit := B)
      (add u (Trial.Cursor.file w e.1) (t+1) (Commit.bank e []) z
        (Splice.start (Lookup.encode x) (word k) []))
      (by
        intro d hd
        simp only [cost,Dispatch.cost,add,Handoff.cells,Commit.bits,cells,B,space,Uniform.space,
          Commit.result] at a ⊢
        omega)
      (by intro d d' hd; simp only [add,step,Dispatch.step,worker,hd])
    obtain ⟨n,le,p⟩ := FineInsert.pass pos lim s.acc y (length_word _)
    have q := p.lift (g := step g) (space := cost) (limit := B)
      (write u (Trial.Cursor.file w e.1) (t+1) (Commit.bank e []) z)
      (by
        intro d hd
        simp only [cost,Dispatch.cost,write,Handoff.cells,Commit.bits,cells,B,space,Uniform.space,
          FineInsert.space,Commit.result] at a hd ⊢
        omega)
      (by intro d d' hd; simp only [write,step,Dispatch.step,worker,hd])
    have done := q.append (m := 1) (.next
      (q.bound q.run (Nat.le_refl _)) rfl (.stop endRoom))
    exact ⟨HalfSum.time R+(n+1+1),by omega,h.append
      (.next (h.bound h.run (Nat.le_refl _)) rfl done)⟩

theorem computes {raw : Keyed.Branch t (key (t+1))} (pos : 0 < R)
    (lim : Ledger.Limited (Bitmap.compete R R) branch R)
    (law : Uniform.Implements g raw)
    (align : ∀ e u, Operands.Paired R (candidate raw e u) (candidate branch e u)) (w D C : Nat) :
    Dispatch.Computes (worker g) cells (Bitmap.compete R R) branch w (proposal (t+1)) R D C
      (space t R D C) (time (t+1) R C) := by
  intro e x s live u len y
  obtain ⟨n,o,eq,le,a⟩ := Uniform.prepare (fun _ _ => []) g s live u len
  have first := (prepare (R := R) a True.intro).2
  rw [Nat.add_assoc u.length,Nat.add_assoc u.length,Nat.add_assoc u.length] at first
  have same := (Uniform.effect lim e x u).1
  obtain ⟨m,fee,b⟩ := store g pos lim s u (decide (value u = 0)) _ _ (align e u)
  unfold y
  rw [same]
  have issue := move (Uniform.opened w e x u o) _ True.intro
    (Uniform.offer (fun _ _ => []) g law w e x u len o eq)
  refine ⟨n+(m+1),?_,first.append (.next (first.bound first.run (Nat.le_refl _)) issue b)⟩
  unfold time Uniform.time
  unfold FineInsert.time at fee
  omega

end URMBitRun.Graph.RippleWorker

#print axioms URMBitRun.Graph.RippleWorker.worker
#print axioms URMBitRun.Graph.RippleWorker.computes
