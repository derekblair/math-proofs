import URMPostorderTrialFields
import URMPostorderPacketPass

/-!
A worker receives the three disjoint address stacks and the close flag.
It can use, shorten or overwrite those fields without access to the clock.
The gate drains whatever remains and returns with all three width stacks
restored. Only the worker's own local steps and storage are parameters.
-/
namespace URMBitRun.Trial

/-- Remove one delivered bit, or signal that all fields are empty. -/
def Fields.pop : Fields → Option Fields
  | ⟨_::p,y,x,z⟩ => some ⟨p,y,x,z⟩
  | ⟨[],_::y,x,z⟩ => some ⟨[],y,x,z⟩
  | ⟨[],[],_::x,z⟩ => some ⟨[],[],x,z⟩
  | ⟨[],[],[],_⟩ => none

abbrev Worker (α : Type) := Fields × α → Option (Fields × α)

namespace Gate

variable {α : Type}

def dispatch (work : Worker α) : Handler (Gate × α) := fun (w,g,x) =>
  match step (w,g) with
  | some (v,g') => (false,v,g',x)
  | none => match g with
    | .use h r l f => match work (f,x) with
      | some (b,y) => (false,w,.use h r l b,y)
      | none => (false,w,.drain h r l f,x)
    | .drain h r l f => match f.pop with
      | some b => (false,w,.drain h r l b,x)
      | none => (true,w,.pull h r l [] [] [] true,x)
    | _ => (false,w,g,x)

def size (bits : α → Nat) (s : Gate × α) := s.1.cells + bits s.2

def need (bits : α → Nat) (s : Fields × α) := s.1.bits + bits s.2

def init (j h : Nat) (good : α → Prop) (s : Gate × α) := s.1 = ready j h ∧ good s.2

def applyField (j h : Nat) (act : Fields → α → α) (w : Word) (s : Gate × α) :=
  (ready j h,act (Fields.read j h w) s.2)

variable {work : Worker α} {bits : α → Nat} {j h n m P T cap : Nat}
    {w : Word} {x y : α} {good : α → Prop} {act : Fields → α → α}

/-- Allow arbitrary changes to the delivered field stacks. At handback
at most a word's worth of bits remain on them. The worker's peak
includes these stacks. The gate accounts for the close bit. -/
structure Local (work : Worker α) (bits : α → Nat) (j h P T : Nat)
    (good : α → Prop) (act : Fields → α → α) : Prop where
  fits : ∀ x, good x → bits x ≤ P
  run : ∀ f : Fields, f.Fits j h → ∀ x, good x →
    good (act f x) ∧ ∃ (n : Nat) (b : Fields), n ≤ T ∧ b.bits ≤ j+(j+h) ∧
      Span work (need bits) (j+(j+h)+P) (f,x) n (b,act f x) ∧ work (b,act f x) = none

private theorem prepare {s t : Word × Gate} {u : Word × Gate × α}
    (r : Run step s n t)
    (budget : s.1.length + s.2.cells + s.2.reserve + bits x ≤ cap)
    (tail : Call (dispatch work) (size bits) cap (t.1,t.2,x) m u) :
    Call (dispatch work) (size bits) cap (s.1,s.2,x) (n+m) u := by
  induction r with
  | nil => simpa using tail
  | next e _ ih =>
    have bound := conserve _ _ e
    rw [Nat.succ_add]
    exact .more (by simp only [size]; omega) (by simp [dispatch,e]) (ih (by omega) tail)

private theorem clear (work : Worker α) (f : Fields)
    (le : w.length + (h+j+j+f.bits+3) + bits x ≤ cap) :
    Call (dispatch work) (size bits) cap (w,.drain h j j f,x) f.bits (w,ready j h,x) := by
  have stop : step (w,.drain h j j f) = none := by cases w <;> rfl
  cases e : f.pop with
  | none =>
    have small : f.bits = 0 := by
      unfold Fields.pop at e
      split at e <;> first | contradiction | rfl
    rw [small]
    exact .ret (by simp only [size,cells]; omega) (by simp [dispatch,stop,e,ready])
  | some b =>
    have small : f.bits = b.bits + 1 := by
      unfold Fields.pop at e
      split at e <;> first | contradiction |
        (cases Option.some.inj e; simp only [Fields.bits,List.length_cons]; omega)
    rw [small]
    exact .more (by simp only [size,cells]; omega) (by simp [dispatch,stop,e])
      (clear work b (by omega))
termination_by f.bits

private theorem local_run {s t : Fields × α}
    (r : Span work (need bits) (j+(j+h)+P) s n t)
    (done : work t = none) (len : w.length = j+(j+h)) :
    Call (dispatch work) (size bits) (j+(j+h)+(2*(j+(j+h))+3+P))
      (w,.use h j j s.1,s.2) (n+1+t.1.bits) (w,ready j h,t.2) := by
  have stop (f : Fields) : step (w,.use h j j f) = none := by cases w <;> rfl
  induction r with
  | @stop s le =>
    simp only [need] at le
    rw [Nat.succ_add 0 s.1.bits,Nat.zero_add]
    exact .more (by simp only [size,cells]; omega) (by simp [dispatch,stop,done])
      (clear work s.1 (by omega))
  | @next s t u n le e _ ih =>
    simp only [need] at le
    rw [show n.succ+1+u.1.bits = n+1+u.1.bits+1 by omega]
    exact .more (by simp only [size,cells]; omega) (by simp [dispatch,stop,e]) (ih done)

/-- Exact bill for a particular invocation. A worker consuming its
inputs saves one cleanup transition per consumed bit. -/
theorem call {b : Fields} (len : w.length = j+(j+h)) (small : bits x ≤ P)
    (r : Span work (need bits) (j+(j+h)+P) (Fields.read j h w,x) n (b,y))
    (done : work (b,y) = none) :
    let a := j+(j+h)
    Call (dispatch work) (size bits) (a+(2*a+3+P))
      (w,ready j h,x) (2*a+2+(n+1+b.bits)) (w,ready j h,y) := by
  exact prepare (issue w len)
    (by simp only [ready,cells,reserve,List.length_nil]; omega) (local_run r done len)

/-- Restoring the address costs 2a+2 transitions. Charge one switch
after the worker and at most a data pops before the final return bit.
The service budget excludes that last transition. -/
theorem service (localWork : Local work bits j h P T good act) :
    let a := j+(j+h)
    Service (dispatch work) (size bits) a (2*a+3+P) (3*a+3+T)
      (init j h good) (applyField j h act) := by
  intro a
  constructor
  · rintro ⟨g,x⟩ ⟨rfl,hx⟩
    have := localWork.fits x hx
    simp only [size,ready,cells,List.length_nil,a]
    omega
  · rintro w len ⟨g,x⟩ ⟨rfl,hx⟩
    obtain ⟨hy,n,b,time,small,r,done⟩ :=
      localWork.run _ (Fields.read_fit len) x hx
    exact ⟨⟨rfl,hy⟩,_,by unfold a; omega,call len (localWork.fits x hx) r done⟩

/-- The remaining refinement obligation is stated on physical fields.
Only scheduled suffix states need to simulate the jobs. Neither the
numeric grid index nor a final-index test is supplied to the worker. -/
theorem tables {E A B R C : Type} (jobs : Jobs E A B R C) (d : Nat) (e : E)
    (fits : jobs.Fits j h d e) (decode : α → E × C)
    (initial : decode x = (e,jobs.empty))
    (localWork : Local work bits j h P T good act) (hx : good x)
    (event : ∀ pre w post, rounds (j+(j+h)) d = pre ++ w::post →
      w.length = j+(j+h) → ∀ z, good z →
      z = post.foldr (fun v => act (Fields.read j h v)) x →
      decode (act (Fields.read j h w) z) = Fields.event jobs (Fields.read j h w) (decode z)) :
    decode (((rounds (j+(j+h)) d).foldr (applyField j h act) (ready j h,x)).2) =
      (jobs.eval h d e,jobs.empty) := by
  have snd (ws : List Word) : (ws.foldr (applyField j h act) (ready j h,x)).2 =
      ws.foldr (fun v => act (Fields.read j h v)) x := by
    induction ws with
    | nil => rfl
    | cons w ws ih => simp only [List.foldr_cons,applyField,ih]
  refine Process.tables (x := (ready j h,x)) jobs e fits (fun s => decode s.2)
    initial (service localWork) ⟨rfl,hx⟩ ?_
  intro pre w post eq len z ok reach
  have dec := event pre w post eq len z.2 ok.2 (by rw [reach,snd])
  exact dec.trans (Fields.event_eq jobs j h w len _)

end Gate
end URMBitRun.Trial

#print axioms URMBitRun.Trial.Gate.dispatch
#print axioms URMBitRun.Trial.Gate.call
#print axioms URMBitRun.Trial.Gate.service
#print axioms URMBitRun.Trial.Gate.tables
