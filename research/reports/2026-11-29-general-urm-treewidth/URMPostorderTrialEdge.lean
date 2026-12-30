import URMPostorderTrialDispatch

/-!
Classify the two proposals of an introduce-edge job, given the row
facts and masks. The right operand of this unary job is a singleton.
The worker consumes its index and the proposal, leaving the left address
and the closing flag intact. Fetching the row, deriving the flags and
executing a requested forest scan are separate operations.
-/
namespace URMBitRun.Trial.Edge

structure Flags where
  present : Bool
  required : Bool
  allowed : Bool
  active : Bool
  free : Bool
  equal : Bool
  deriving DecidableEq, Repr

inductive Action where
  | vacant
  | pass
  | unselected
  | selected
  deriving DecidableEq, Repr

structure State where
  flags : Flags
  action : Action
  busy : Bool
  close : Bool
  deriving DecidableEq, Repr

/-- Six input flags, a two-bit result, one phase bit and a saved close bit. -/
def bits (_ : State) : Nat := 10

/-- Numerical specification. An edge forbidden for selection can still
request a scan as an unselected edge. -/
def classify (q : Flags) (p r : Nat) : Action :=
  if r ≠ 0 ∨ q.present = false then .vacant
  else if p = 0 then
    if q.required then .vacant else if q.active then .unselected else .pass
  else if p = 1 ∧ q.allowed ∧ q.active ∧ q.free ∧ q.equal then .selected
  else .vacant

def act (f : Fields) (s : State) : State :=
  ⟨s.flags,classify s.flags (value f.proposal) (value f.right),false,f.close⟩

def first (q : Flags) (b : Bool) : Action :=
  if !q.present then .vacant
  else if b then
    if q.allowed && q.active && q.free && q.equal then .selected else .vacant
  else if q.required then .vacant else if q.active then .unselected else .pass

/-- Every step inspects only the finite state and field tops. Any high
proposal bit or any dummy-row bit set to one cancels the candidate. -/
def step : Worker State := fun (f,s) =>
  if s.busy then
    match f.proposal with
    | b::p => some ({f with proposal := p},{s with action := if b then .vacant else s.action})
    | [] => match f.right with
      | b::y => some ({f with right := y},{s with action := if b then .vacant else s.action})
      | [] => some (f,{s with busy := false})
  else
    match f.proposal with
    | [] => none
    | b::p => some ({f with proposal := p},⟨s.flags,first s.flags b,true,f.close⟩)

private theorem scan_right (y x : Word) (z : Bool) (q : Flags) (a : Action) :
    Run step (⟨[],y,x,z⟩,⟨q,a,true,z⟩) (y.length+1)
      (⟨[],[],x,z⟩,⟨q,if value y = 0 then a else .vacant,false,z⟩) := by
  induction y generalizing a with
  | nil => exact .one rfl
  | cons b y ih =>
    have eq : (if value (b::y) = 0 then a else .vacant) =
        (if value y = 0 then (if b then .vacant else a) else .vacant) := by
      cases b <;> simp [value,Nat.mul_eq_zero]
    rw [eq]
    exact .next rfl (ih _)

private theorem scan_high (p y x : Word) (z : Bool) (q : Flags) (a : Action) :
    Run step (⟨p,y,x,z⟩,⟨q,a,true,z⟩) (p.length+y.length+1)
      (⟨[],[],x,z⟩,⟨q,if value p = 0 ∧ value y = 0 then a else .vacant,false,z⟩) := by
  induction p generalizing a with
  | nil => simpa [value] using scan_right y x z q a
  | cons b p ih =>
    have eq : (if value (b::p) = 0 ∧ value y = 0 then a else .vacant) =
        (if value p = 0 ∧ value y = 0 then (if b then .vacant else a) else .vacant) := by
      cases b <;> simp [value,Nat.mul_eq_zero]
    rw [eq,List.length_cons,Nat.succ_add]
    exact .next rfl (ih _)

private theorem initial (q : Flags) (b : Bool) (p y : Word) :
    classify q (value (b::p)) (value y) =
      if value p = 0 ∧ value y = 0 then first q b else .vacant := by
  by_cases right : value y = 0
  · by_cases small : value p = 0
    · cases b <;> simp [classify,first,right,value,small,Bool.and_eq_true,and_assoc]
    · have ne : value (b::p) ≠ 0 := by rw [value]; omega
      have ne' : value (b::p) ≠ 1 := by rw [value]; omega
      simp [classify,small,ne,ne']
  · simp [classify,right]

private theorem conserve (s t : Fields × State) (e : step s = some t) :
    Gate.need bits t ≤ Gate.need bits s := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [Gate.need,bits,Fields.bits, *,
    List.length_cons,List.length_nil]; omega)

private theorem bounded {n cap : Nat} {s t : Fields × State} (r : Run step s n t)
    (le : Gate.need bits s ≤ cap) : Span step (Gate.need bits) cap s n t := by
  induction r with
  | nil => exact .stop le
  | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve _ _ e) le))

/-- A positive proposal width distinguishes entry from the empty
proposal stack on return. The padded solver always supplies such a width. -/
theorem scan {j h : Nat} (pos : 0 < h) (f : Fields) (fit : f.Fits j h)
    (s : State) (idle : s.busy = false) :
    Span step (Gate.need bits) (j+(j+h)+10) (f,s) (h+j+1)
      (⟨[],[],f.left,f.close⟩,act f s) := by
  obtain ⟨p,y,x,z⟩ := f
  obtain ⟨q,a,b,c⟩ := s
  change b = false at idle
  subst b
  obtain ⟨hp,hy,hx⟩ := fit
  change p.length = h at hp
  change y.length = j at hy
  change x.length = j at hx
  apply bounded
  · cases p with
    | nil => simp only [List.length_nil] at hp; omega
    | cons u p =>
      simp only [act,initial]
      rw [← hp,← hy,List.length_cons,Nat.succ_add]
      exact .next rfl (scan_high p y x z q (first q u))
  · simp only [Gate.need,bits,Fields.bits]
    omega

theorem local_work (j h : Nat) (pos : 0 < h) :
    Gate.Local step bits j h 10 (h+j+1) (fun s => s.busy = false) act := by
  constructor
  · exact fun _ _ => Nat.le_refl _
  · intro f fit s idle
    refine ⟨rfl,h+j+1,⟨[],[],f.left,f.close⟩,Nat.le_refl _,?_,scan pos f fit s idle,rfl⟩
    simp only [Fields.bits,List.length_nil,fit.2.2]
    omega

/-- The proposal and dummy index are gone when the worker halts.
Only J bits of cleanup remain. Call counts steps before return. -/
theorem call {j h : Nat} (pos : 0 < h) (w : Word) (len : w.length = j+(j+h))
    (s : State) (idle : s.busy = false) :
    let a := j+(j+h)
    Call (Gate.dispatch step) (Gate.size bits) (a+(2*a+3+10))
      (w,Gate.ready j h,s) (3*a+4) (w,Gate.ready j h,act (Fields.read j h w) s) := by
  intro a
  have fit := Fields.read_fit len
  have r := Gate.call len (Nat.le_refl _) (scan pos _ fit s idle) rfl
  simp only [Fields.bits,List.length_nil,fit.2.2] at r
  rw [show 3*a+4 = 2*a+2+(h+j+1+1+(0+0+j)) by unfold a; omega]
  exact r

/-- Full clock service for the classifier with supplied flags. -/
theorem service (j h : Nat) (pos : 0 < h) :
    let a := j+(j+h)
    Service (Gate.dispatch step) (Gate.size bits) a (2*a+3+10) (3*a+4)
      (Gate.init j h (fun s => s.busy = false)) (Gate.applyField j h act) := by
  intro a
  constructor
  · exact (Gate.service (local_work j h pos)).fits
  · rintro w len ⟨g,s⟩ ⟨rfl,idle⟩
    exact ⟨⟨rfl,rfl⟩,_,Nat.le_refl _,call pos w len s idle⟩

end URMBitRun.Trial.Edge

#print axioms URMBitRun.Trial.Edge.step
#print axioms URMBitRun.Trial.Edge.scan
#print axioms URMBitRun.Trial.Edge.local_work
#print axioms URMBitRun.Trial.Edge.call
#print axioms URMBitRun.Trial.Edge.service
