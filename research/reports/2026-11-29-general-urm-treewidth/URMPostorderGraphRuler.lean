import URMPostorderGraphCounters
import URMPostorderGraphColumns

/-!
Generate a zero query and the unary reply clock from the terminal
slot count and trial word, given the node count and weight width.
The coefficient width is 2J+H+HD+2. Keep both factors of the first
product so that the same node marks can drive the second product.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Ruler
open Trial

inductive Mode where
  | outer | inner | reset
  deriving DecidableEq, Repr

structure Loop where
  pc : Mode
  x : Nat
  spent : Nat
  y : Nat
  back : Nat
  out : Nat
  deriving DecidableEq, Repr

def tick : Loop → Option Loop
  | ⟨.outer,x+1,u,y,0,z⟩ => some ⟨.inner,x,u+1,y,0,z⟩
  | ⟨.inner,x,u,y+1,b,z⟩ => some ⟨.inner,x,u,y,b+1,z+1⟩
  | ⟨.inner,x,u,0,b,z⟩ => some ⟨.reset,x,u,0,b,z⟩
  | ⟨.reset,x,u,y,b+1,z⟩ => some ⟨.reset,x,u,y+1,b,z⟩
  | ⟨.reset,x,u,y,0,z⟩ => some ⟨.outer,x,u,y,0,z⟩
  | _ => none

def size (s : Loop) := s.x + s.spent + s.y + s.back + s.out
def price (x y : Nat) := x*(2*y+3)

private theorem grow (s t : Loop) (e : tick s = some t) : size t ≤ size s + 1 := by
  unfold tick at e
  split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals subst t; simp only [size]; omega

private theorem inner (x u y b z : Nat) :
    Run tick ⟨.inner,x,u,y,b,z⟩ (y+1) ⟨.reset,x,u,0,b+y,z+y⟩ := by
  induction y generalizing b z with
  | zero => exact .one rfl
  | succ y ih =>
    rw [show b+(y+1) = b+1+y by omega,show z+(y+1) = z+1+y by omega]
    exact .next rfl (ih _ _)

private theorem reset (x u y b z : Nat) :
    Run tick ⟨.reset,x,u,y,b,z⟩ (b+1) ⟨.outer,x,u,y+b,0,z⟩ := by
  induction b generalizing y with
  | zero => exact .one rfl
  | succ b ih =>
    rw [show y+(b+1) = y+1+b by omega]
    exact .next rfl (ih _)

private theorem outer (x u y z : Nat) :
    Run tick ⟨.outer,x,u,y,0,z⟩ (price x y) ⟨.outer,0,u+x,y,0,z+x*y⟩ := by
  induction x generalizing u z with
  | zero => simp only [price,Nat.zero_mul,Nat.add_zero]; exact .nil _
  | succ x ih =>
    have f := inner x (u+1) y 0 z
    have g := reset x (u+1) 0 y (z+y)
    rw [Nat.zero_add] at f g
    rw [price,Nat.succ_mul x (2*y+3),Nat.succ_mul x y,show u+(x+1) = u+1+x by omega,
      show z+(x*y+y) = z+y+x*y by omega,
      show x*(2*y+3)+(2*y+3) = y+1+(y+1)+price x y+1 by unfold price; omega]
    exact .next rfl ((f.append g).append (ih _ _))

theorem multiply (x y z : Nat) :
    Run tick ⟨.outer,x,0,y,0,z⟩ (price x y) ⟨.outer,0,x,y,0,z+x*y⟩ := by
  simpa only [Nat.zero_add] using outer x 0 y z

inductive State where
  | count (s : Counters.State) (d w : Nat) (u : Word)
  | drain (b j h d w : Nat) (u q : Word) (a : Nat)
  | bump (h d w : Nat) (q : Word) (a : Nat)
  | first (q : Word) (w : Nat) (s : Loop)
  | second (q : Word) (h : Nat) (s : Loop)
  | clear (q : Word) (h d y v : Nat)
  | done (q : Word) (v : Nat)
  deriving DecidableEq, Repr

def step : State → Option State
  | .count c d w u => match Counters.step c with
    | some a => some (.count a d w u)
    | none => some (.drain c.slots c.j c.h d w u [] 0)
  | .drain (b+1) j h d w u q a => some (.drain b j h d w u q a)
  | .drain 0 (j+1) h d w u q a => some (.drain 0 j h d w u (false::q) a)
  | .drain 0 0 h d w (_::u) q a => some (.drain 0 0 h d w u q (a+1))
  | .drain 0 0 h d w [] q a => some (.bump h d w q (a+1))
  | .bump h d w q a => some (.first q w ⟨.outer,d,0,h,0,a+1⟩)
  | .first q w s => match tick s with
    | some t => some (.first q w t)
    | none => some (.second q s.y ⟨.outer,s.spent+1,0,s.out,0,w+1⟩)
  | .second q h s => match tick s with
    | some t => some (.second q h t)
    | none => some (.clear q h s.spent s.y s.out)
  | .clear q (h+1) d y v => some (.clear q h d y v)
  | .clear q 0 (d+1) y v => some (.clear q 0 d y v)
  | .clear q 0 0 (y+1) v => some (.clear q 0 0 y v)
  | .clear q 0 0 0 v => some (.done q v)
  | .done .. => none

def cells (s : State) := 5 + match s with
  | .count c d w u => Counters.cells c+d+w+u.length
  | .drain b j h d w u q a => b+2*j+h+d+w+u.length+q.length+a
  | .bump h d w q a => h+d+w+q.length+a
  | .first q w a => q.length+w+size a
  | .second q h a => q.length+h+size a
  | .clear q h d y v => q.length+h+d+y+v
  | .done q v => q.length+v

theorem growth (s t : State) (e : step s = some t) : cells t ≤ cells s + 2 := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals
    subst t
    try have := Counters.growth _ _ (by assumption)
    try have := grow _ _ (by assumption)
    simp only [cells,Counters.cells,size,List.length_cons,List.length_nil] at *
    omega

private theorem lift {α : Type} {f : α → Option α} {x y : α} {n : Nat}
    (r : Run f x n y) (i : α → State) (e : ∀ a b, f a = some b → step (i a) = some (i b)) :
    Run step (i x) n (i y) := by
  induction r with
  | nil => exact .nil _
  | next q _ ih => exact .next (e _ _ q) ih

private theorem drain (b j h d w : Nat) (u q : Word) (a : Nat) :
    Run step (.drain b j h d w u q a) (b+(j+(u.length+2)))
      (.first (List.replicate j false ++ q) w ⟨.outer,d,0,h,0,a+u.length+2⟩) := by
  induction b with
  | succ b ih => rw [Nat.succ_add]; exact .next rfl ih
  | zero =>
    rw [Nat.zero_add]
    induction j generalizing q with
    | succ j ih =>
      rw [Nat.succ_add,List.replicate_succ',List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
    | zero =>
      rw [Nat.zero_add]
      induction u generalizing a with
      | nil => exact .next rfl (.one rfl)
      | cons x u ih =>
        rw [List.length_cons,show a+(u.length+1) = a+1+u.length by omega]
        exact .next rfl (ih _)

private theorem clear (q : Word) (h d y v : Nat) :
    Run step (.clear q h d y v) (h+(d+(y+1))) (.done q v) := by
  induction h with
  | succ h ih => rw [Nat.succ_add]; exact .next rfl ih
  | zero =>
    rw [Nat.zero_add]
    induction d with
    | succ d ih => rw [Nat.succ_add]; exact .next rfl ih
    | zero =>
      rw [Nat.zero_add]
      induction y with
      | zero => exact .one rfl
      | succ y ih => exact .next rfl ih

def coeff (b d : Nat) := Width.total b+2+d*Width.proposal b
def width (b d w : Nat) := w+1+(d+1)*coeff b d
def query (b : Nat) := BitVec.ofNat (Width.key b) 0

def time (b d : Nat) :=
  let j := Width.key b
  let h := Width.proposal b
  let k := Width.total b
  let y := coeff b d
  Counters.time b + (b+j+k+3) + price d h + 1 + price (d+1) y + 1 + (h+d+1+y+1)

def space (b d w : Nat) := 18+b+d+w+Width.total b+2*time b d

def start (b d w : Nat) (u : Word) := State.count (Counters.start b) d w u
def finish (b d w : Nat) := State.done (word (query b)) (width b d w)

theorem generate (b d w : Nat) (u : Word) (len : u.length = Width.total b) :
    ∃ n, n ≤ time b d ∧ Span step cells (space b d w) (start b d w u) n (finish b d w) ∧
      step (finish b d w) = none := by
  let j := Width.key b
  let h := Width.proposal b
  let k := Width.total b
  let y := coeff b d
  let q := word (query b)
  have zeros : q = List.replicate j false := by
    apply List.ext_getElem
    · simp [q,query,length_word,j]
    · intro i f g
      simp [q,query,word]
  obtain ⟨n,le,t⟩ := Counters.generate b
  have a := lift t.run (fun c => State.count c d w u) (by intro c r e; simp only [step,e])
  have r := drain b j h d w u [] 0
  rw [List.append_nil,← zeros,Nat.zero_add,len] at r
  have f := lift (multiply d h (k+2)) (State.first q w) (by intro s t e; simp only [step,e])
  have g := lift (multiply (d+1) y (w+1)) (State.second q h) (by intro s t e; simp only [step,e])
  have z := clear q h (d+1) y (width b d w)
  have run := a.append (.next rfl ((r.append f).append (.next rfl (g.append (.next rfl z)))))
  have limit : n + ((b+(j+(k+2))+price d h)+(price (d+1) y+(h+(d+1+(y+1))+1)+1)+1) ≤
      time b d := by
    change n ≤ Counters.time b at le
    simp only [time,j,h,k,y]
    omega
  have bound {s t : State} {i : Nat} (tr : Run step s i t)
      (ok : cells s + 2*i ≤ space b d w) : Span step cells (space b d w) s i t := by
    induction tr with
    | nil => exact .stop (by omega)
    | next e _ ih =>
      have := growth _ _ e
      exact .next (by omega) e (ih (by omega))
  refine ⟨_,limit,bound run ?_,rfl⟩
  simp only [start,cells,Counters.start,Counters.cells,len,space]
  unfold k at limit
  omega

end URMBitRun.Graph.Ruler

#print axioms URMBitRun.Graph.Ruler.multiply
#print axioms URMBitRun.Graph.Ruler.step
#print axioms URMBitRun.Graph.Ruler.growth
#print axioms URMBitRun.Graph.Ruler.generate
