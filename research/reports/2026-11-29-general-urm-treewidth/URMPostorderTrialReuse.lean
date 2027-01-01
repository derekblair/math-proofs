import URMPostorderTrialLookup

/-!
Reuse a fixed pair of operand tables. Each trial reads the two rows
and lends the resulting stacks, the proposal and close bit to a local
worker. Neither numerical row addresses nor tables enter that worker.
The wrapper drains residual payloads and resets the readers for the
next call. Switching tables between jobs is a separate operation.
-/
namespace URMBitRun.Trial.Reuse
open Lookup

structure Request where
  left : Option Word
  right : Option Word
  proposal : Word
  close : Bool
  deriving DecidableEq, Repr

def ask (xs ys : List Word) (f : Fields) : Request :=
  ⟨xs[value f.left]?,ys[value f.right]?,f.proposal,f.close⟩

def rows (l r : Option Word) := (l.getD []).length + (r.getD []).length

def volume (xs ys : List Word) := (encode xs).length + (encode ys).length

def Eligible (xs ys : List Word) (h : Nat) (q : Request) :=
  (∀ x, q.left = some x → x ∈ xs) ∧ (∀ y, q.right = some y → y ∈ ys) ∧
    q.proposal.length = h

theorem eligible (xs ys : List Word) {j h : Nat} {f : Fields} (fit : f.Fits j h) :
    Eligible xs ys h (ask xs ys f) :=
  ⟨fun _ e => List.mem_of_getElem? e,fun _ e => List.mem_of_getElem? e,fit.1⟩

abbrev Client (α : Type) := Request × α → Option (Request × α)

variable {α : Type}

def localBits (bits : α → Nat) (p : Request × α) :=
  rows p.1.left p.1.right+p.1.proposal.length+bits p.2

/-- The wrapper accounts for the two presence bits and the close bit.
A worker can overwrite or consume its inputs. Only the stated bounds
on residual lengths are needed for cleanup. -/
structure Contract (work : Client α) (bits : α → Nat) (xs ys : List Word)
    (h P T : Nat) (good : α → Prop) (act : Request → α → α) : Prop where
  fits : ∀ x, good x → bits x ≤ P
  run : ∀ q, Eligible xs ys h q → ∀ x, good x →
    good (act q x) ∧ ∃ (k : Nat) (u : Request),
      k ≤ T ∧ u.proposal.length ≤ h ∧ rows u.left u.right ≤ volume xs ys ∧
      Span work (localBits bits) (volume xs ys+h+P) (q,x) k (u,act q x) ∧
      work (u,act q x) = none

inductive Phase where
  | fetch (p : Pair)
  | serve (a b : Tape) (l r : Option Word)
  | clean (a b : Tape) (l r : Option Word)
  | stopped (p : Pair)
  deriving DecidableEq, Repr

def used : Phase → Nat
  | .fetch p | .stopped p => store p+2
  | .serve a b l r | .clean a b l r => 2*(a.length+b.length)+rows l r+8+2

def size (bits : α → Nat) (s : Phase × α) := used s.1 + bits s.2

def reset (t : Tape) : Lookup.State := ⟨.seek,[],0,t,[],[],false⟩

def discard : Option Word → Option Word → Option (Option Word × Option Word)
  | some (_::l),r => some (some l,r)
  | l,some (_::r) => some (l,some r)
  | _,_ => none

/-- The proposal is shared with the worker. Spent row counters are
parked in their original stacks for the gate's own cleanup. -/
def step (work : Client α) : Worker (Phase × α) := fun (f,s,x) =>
  match s with
  | .fetch p => match route (f,p) with
    | some (g,t) => some (g,.fetch t,x)
    | none => some (f,.serve p.1.input p.2.input (output p.1) (output p.2),x)
  | .serve a b l r => match work (⟨l,r,f.proposal,f.close⟩,x) with
    | some (q,y) => some ({f with proposal := q.proposal, close := q.close},.serve a b q.left q.right,y)
    | none => some (f,.clean a b l r,x)
  | .clean a b l r => match discard l r with
    | some (u,v) => some (f,.clean a b u v,x)
    | none => some (f,.stopped (reset a,reset b),x)
  | .stopped _ => none

variable {work : Client α} {bits : α → Nat} {j h P T n cap : Nat} {xs ys : List Word}
    {x : α} {good : α → Prop} {act : Request → α → α}

private theorem drain (work : Client α) (a b : Tape) (f : Fields) (l r : Option Word)
    (le : f.bits+2*(a.length+b.length)+rows l r+10+bits x ≤ cap) :
    Span (step work) (Gate.need (size bits)) cap (f,.clean a b l r,x) (rows l r + 1)
      (f,.stopped (reset a,reset b),x) := by
  have now : Gate.need (size bits) (f,.clean a b l r,x) ≤ cap := by
    simp only [Gate.need,size,used]; omega
  cases e : discard l r with
  | none =>
    have empty : rows l r = 0 := by
      cases l with
      | none => cases r with
        | none => rfl
        | some y => cases y <;> first | rfl | contradiction
      | some y =>
        cases y with
        | cons => contradiction
        | nil => cases r with
          | none => rfl
          | some z => cases z <;> first | rfl | contradiction
    rw [empty]
    exact .next now (by simp [step,e]) (.stop
      (by simp only [Gate.need,size,used,store,Lookup.cells,reset,List.length_nil]; omega))
  | some z =>
    obtain ⟨u,v⟩ := z
    have less : rows l r = rows u v + 1 := by
      unfold discard at e
      split at e <;> first | contradiction |
        (cases Option.some.inj e; simp only [rows,Option.getD_some,List.length_cons]; omega)
    rw [less]
    exact .next now (by simp [step,e]) (drain work a b f u v (by omega))
termination_by rows l r

private def attach (a b : Tape) (l r : Word) (s : Request × α) : Fields × Phase × α :=
  (⟨s.1.proposal,r,l,s.1.close⟩,.serve a b s.1.left s.1.right,s.2)

private theorem serve {s t : Request × α} (l r : Word) (hl : l.length = j) (hr : r.length = j)
    (run : Span work (localBits bits) (volume xs ys+h+P) s n t) :
    Span (step work) (Gate.need (size bits)) (j+(j+h)+(space xs ys+2+P))
      (attach (encode xs) (encode ys) l r s) n (attach (encode xs) (encode ys) l r t) := by
  apply run.lift
  · intro u le
    unfold localBits volume at le
    simp only [attach,Gate.need,size,used,Fields.bits,space]
    omega
  · rintro ⟨q,x⟩ ⟨u,y⟩ e
    simp [step,attach,e]

private theorem deliver (xs ys : List Word) (f : Fields) (l r : Word) (x : α)
    (work : Client α) :
    step work ({f with left := l,right := r},.fetch (result xs ys f),x) =
      some (attach (encode xs) (encode ys) l r (ask xs ys f,x)) := by
  have eq (t : Tape) (q : Option Word) : output (finish t [] q) = q := by cases q <;> rfl
  simp only [step,attach,ask,result,eq]
  rfl

def allowance (xs ys : List Word) (P : Nat) := space xs ys+2+P

def overhead (xs ys : List Word) (j T : Nat) :=
  time xs j + time ys j + T + volume xs ys + 3

private theorem process (ok : Contract work bits xs ys h P T good act)
    (f : Fields) (fit : f.Fits j h) (hx : good x) :
    let a := j+(j+h)
    let y := act (ask xs ys f) x
    good y ∧ ∃ (k : Nat) (u : Fields), k ≤ overhead xs ys j T ∧ u.bits ≤ a ∧
      Span (step work) (Gate.need (size bits)) (a+allowance xs ys P)
        (f,.fetch (tables xs ys),x) k (u,.stopped (tables xs ys),y) := by
  intro a y
  have fitx := ok.fits x hx
  obtain ⟨l,r,m,hl,hr,mt,lookup,_⟩ := operands xs ys f
  rw [fit.2.2] at hl
  rw [fit.2.1] at hr
  rw [fit.2.2,fit.2.1] at mt
  have eq : f.bits = a := by unfold Fields.bits a; rw [fit.1,fit.2.1,fit.2.2]; omega
  obtain ⟨hy,n,q,time,small,short,run,done⟩ := ok.run _ (eligible xs ys fit) x hx
  have first := lookup.lift (g := step work) (space := Gate.need (size bits))
    (limit := a+allowance xs ys P) (fun s => (s.1,.fetch s.2,x))
    (by intro s le; unfold Gate.need at le; simp only [Gate.need,size,used,allowance]; omega)
    (by rintro ⟨i,p⟩ ⟨k,t⟩ e; simp [step,e])
  have localRun := serve l r hl hr run
  let u : Fields := ⟨q.proposal,r,l,q.close⟩
  have ub : u.bits ≤ a := by simp only [u,Fields.bits,a]; omega
  have fity : bits y ≤ P := ok.fits y hy
  have last := drain (x := y) (bits := bits) (cap := a+allowance xs ys P)
    work (encode xs) (encode ys) u q.left q.right (by
      unfold volume at short
      unfold allowance space
      omega)
  have endBound := localRun.bound localRun.run (Nat.le_refl _)
  have switch := Span.next (f := step work) endBound (t := (u,.clean (encode xs) (encode ys)
    q.left q.right,y)) (by simp [step,attach,done,u,y]) last
  have second := Span.next (f := step work) (first.bound first.run (Nat.le_refl _))
    (deliver xs ys f l r x work) (localRun.append switch)
  exact ⟨hy,_,u,by unfold overhead; omega,ub,first.append second⟩

/-- Rearm only on the final return. Thus the same trigger works even
if every field and both operand tables are empty. -/
def rearm (s : Word × Gate × Phase × α) : Word × Gate × Phase × α :=
  match s with
  | (w,g,.stopped p,x) => (w,g,.fetch p,x)
  | _ => s

def dispatch (work : Client α) : Handler (Gate × Phase × α) := fun s =>
  match Gate.dispatch (step work) s with
  | (true,t) => (true,rearm t)
  | (false,t) => (false,t)

private theorem restart {s t : Word × Gate × Phase × α}
    (r : Call (Gate.dispatch (step work)) (Gate.size (size bits)) cap s n t) :
    Call (dispatch work) (Gate.size (size bits)) cap s n (rearm t) := by
  induction r with
  | ret le e => exact .ret le (by simp [dispatch,e])
  | more le e _ ih => exact .more le (by simp [dispatch,e]) ih

def ready (j h : Nat) (xs ys : List Word) (x : α) : Gate × Phase × α :=
  (Gate.ready j h,.fetch (tables xs ys),x)

def valid (j h : Nat) (xs ys : List Word) (good : α → Prop) (s : Gate × Phase × α) :=
  s.1 = Gate.ready j h ∧ s.2.1 = .fetch (tables xs ys) ∧ good s.2.2

def applyRequest (j h : Nat) (xs ys : List Word) (act : Request → α → α) (w : Word)
    (s : Gate × Phase × α) :=
  ready j h xs ys (act (ask xs ys (Fields.read j h w)) s.2.2)

private theorem ready_size (ok : Contract work bits xs ys h P T good act) (hx : good x) :
    size bits (.fetch (tables xs ys),x) ≤ allowance xs ys P := by
  have := ok.fits x hx
  simp only [size,used,store,tables,Lookup.cells,Lookup.start,List.length_nil,allowance,space]
  omega

/-- One worker per offer with reusable operand tables. The extra steps
cover both searches, the local computation, cleanup of both payloads,
three phase changes, and the gate. The final return is already charged
as one offer by the trial clock. -/
theorem service (j : Nat) (ok : Contract work bits xs ys h P T good act) :
    let a := j+(j+h)
    Service (dispatch work) (Gate.size (size bits)) a (2*a+3+allowance xs ys P)
      (3*a+3+overhead xs ys j T) (valid j h xs ys good) (applyRequest j h xs ys act) := by
  intro a
  constructor
  · rintro ⟨g,p,x⟩ ⟨rfl,rfl,hx⟩
    have le := ready_size (x := x) ok hx
    simp only [Gate.size,Gate.cells,Gate.ready,List.length_nil,a]
    omega
  · rintro w len ⟨g,p,x⟩ ⟨rfl,rfl,hx⟩
    obtain ⟨hy,n,u,time,ub,run⟩ := process ok _ (Fields.read_fit len) hx
    have call := restart (Gate.call len (ready_size (x := x) ok hx) run rfl)
    exact ⟨⟨rfl,rfl,hy⟩,_,by unfold a; omega,call⟩

variable {E R C : Type}

/-- A local semantic obligation on optional rows. A double miss still
has to save the table if the close flag is set. -/
def event (jobs : Jobs E Word Word R C) (q : Request) (s : E × C) : E × C :=
  let row := q.left.bind fun l => q.right.bind fun r => jobs.branch s.1 l r (value q.proposal)
  let table := match row with
    | some u => jobs.put u s.2
    | none => s.2
  if q.close then (jobs.save s.1 table,jobs.empty) else (s.1,table)

theorem event_eq (jobs : Jobs E Word Word R C) (s : E × C) (w : Word)
    (len : w.length = j+(j+h)) :
    event jobs (ask (jobs.left s.1) (jobs.right s.1) (Fields.read j h w)) s =
      jobs.event j h (value w) s := by
  change Fields.event jobs (Fields.read j h w) s = _
  exact Fields.event_eq jobs j h w len s

/-- The same two operand tapes serve an entire block, including all
padded addresses. Only the local event on eligible requests and the
initial decoding have to be proved by the worker implementation. -/
theorem table (j : Nat) (ok : Contract work bits xs ys h P T good act)
    (jobs : Jobs E Word Word R C) (e : E)
    (left : xs = jobs.left e) (right : ys = jobs.right e)
    (lx : xs.length ≤ 2^j) (ly : ys.length ≤ 2^j)
    (decode : α → E × C) (hx : good x) (initial : decode x = (e,jobs.empty))
    (localEvent : ∀ q, Eligible xs ys h q → ∀ z, good z →
      decode (act q z) = event jobs q (decode z)) :
    let a := j+(j+h)
    decode (((rounds a 1).foldr (applyRequest j h xs ys act) (ready j h xs ys x)).2.2) =
      (jobs.node h e,jobs.empty) := by
  intro a
  let fixed := {jobs with left := fun _ => xs, right := fun _ => ys}
  have fits : fixed.Fits j h 1 e := ⟨lx,ly,True.intro⟩
  have atRoot : fixed.eval h 1 e = jobs.node h e := by
    simp only [fixed,Jobs.eval,Jobs.node,left,right]
  rw [← atRoot]
  refine Process.tables (x := ready j h xs ys x) fixed e fits (fun s => decode s.2.2)
    initial (service j ok) ⟨rfl,rfl,hx⟩ ?_
  intro _ w _ _ len z hz _
  exact (localEvent _ (eligible xs ys (Fields.read_fit len)) z.2.2 hz.2.2).trans
    (event_eq fixed (decode z.2.2) w len)

/-- Execute one complete job with both tables supplied. The logical
accumulator is decoded after the close. The gate and both readers are
then ready again, with a bound even inside the local worker. -/
theorem node (j : Nat) (ok : Contract work bits xs ys h P T good act)
    (jobs : Jobs E Word Word R C) (e : E)
    (left : xs = jobs.left e) (right : ys = jobs.right e)
    (lx : xs.length ≤ 2^j) (ly : ys.length ≤ 2^j)
    (decode : α → E × C) (hx : good x) (initial : decode x = (e,jobs.empty))
    (localEvent : ∀ q, Eligible xs ys h q → ∀ z, good z →
      decode (act q z) = event jobs q (decode z)) :
    let a := j+(j+h)
    let startState := (Trial.start 1 a,ready j h xs ys x)
    let run := drive (dispatch work)
    ∃ n y, n ≤ cycle a + 2^a*(3*a+3+overhead xs ys j T) ∧
      Run run startState n (Trial.start 0 a,ready j h xs ys y) ∧
      good y ∧ decode y = (jobs.node h e,jobs.empty) ∧
      ∀ k s, Run run startState k s → k ≤ n ∧
        live (Gate.size (size bits)) s ≤ 1+a+2+(2*a+3+allowance xs ys P) := by
  intro a startState run
  have svc := service j ok
  have beginOk : valid j h xs ys good (ready j h xs ys x) := ⟨rfl,rfl,hx⟩
  obtain ⟨n,bound,r,peak⟩ := svc.total 1 _ beginOk
  rw [Nat.one_mul,Nat.one_mul] at bound
  have stable (ws : List Word) (widths : ∀ w ∈ ws, List.length w = j+(j+h)) :
      valid j h xs ys good (ws.foldr (applyRequest j h xs ys act) (ready j h xs ys x)) := by
    induction ws with
    | nil => exact beginOk
    | cons w ws ih =>
      have before := ih (fun u h => widths u (List.mem_cons_of_mem _ h))
      exact (svc.call w (widths w List.mem_cons_self) _ before).1
  have done := stable (rounds a 1) (by
    intro w hw
    simp only [rounds,List.nil_append] at hw
    simpa [a] using width hw)
  have decoded := table j ok jobs e left right lx ly decode hx initial localEvent
  let z := (rounds a 1).foldr (applyRequest j h xs ys act) (ready j h xs ys x)
  have eq : z = ready j h xs ys z.2.2 := by
    change valid j h xs ys good z at done
    exact Prod.ext done.1 (Prod.ext done.2.1 rfl)
  refine ⟨n,z.2.2,bound,?_,done.2.2,decoded,peak⟩
  exact eq ▸ r

end URMBitRun.Trial.Reuse

#print axioms URMBitRun.Trial.Reuse.eligible
#print axioms URMBitRun.Trial.Reuse.step
#print axioms URMBitRun.Trial.Reuse.dispatch
#print axioms URMBitRun.Trial.Reuse.service
#print axioms URMBitRun.Trial.Reuse.event_eq
#print axioms URMBitRun.Trial.Reuse.table
#print axioms URMBitRun.Trial.Reuse.node
