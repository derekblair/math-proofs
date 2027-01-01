import URMPostorderTrialDispatch

/-!
Physical row lookup for the trial operands. Represent a tape symbol by two
parallel bits, a tag and a payload bit (zero on the row terminator).
Each table is a stack of reverse payloads with explicit row ends.
The query consumes its supplied address in place, leaves the remaining
counter word for cleanup and restores the entire table, including rows
beyond the hit. A hit on an empty row is distinct from a miss.
-/
namespace URMBitRun.Trial.Lookup

abbrev Tape := List (Option Bool)

def frame (x : Word) : Tape := x.reverse.map some ++ [none]

def encode (xs : List Word) : Tape := xs.flatMap frame

inductive Mode where
  | seek | borrow | rewind | scan | undo | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  addr : Word
  low : Nat
  input : Tape
  back : Tape
  row : Word
  hit : Bool
  deriving DecidableEq, Repr

def start (xs : List Word) (w : Word) : State := ⟨.seek,w,0,encode xs,[],[],false⟩

def finish (t : Tape) (v : Word) (answer : Option Word) : State :=
  ⟨.done,v,0,t,[],answer.getD [],answer.isSome⟩

/-- At each existing row, try to subtract one. Borrow off the end
identifies the target row. The height of the unary stack low counts
the zeros popped so far. The miss path stops at the end of the table
even if the address is much larger. -/
def step (s : State) : Option State :=
  match s.pc with
  | .seek => some {s with pc := if s.input.isEmpty then .undo else .borrow}
  | .borrow => match s.addr with
    | [] => some {s with pc := .rewind, hit := true}
    | false::w => some {s with addr := w, low := s.low+1}
    | true::w => some {s with pc := .rewind, addr := false::w}
  | .rewind => match s.low with
    | 0 => some {s with pc := .scan}
    | n+1 => some {s with addr := (!s.hit)::s.addr, low := n}
  | .scan => match s.input with
    | [] => none
    | none::bs => some {s with pc := if s.hit then .undo else .seek,
                               input := bs, back := none::s.back}
    | some b::bs => some {s with input := bs, back := some b::s.back,
                                 row := if s.hit then b::s.row else s.row}
  | .undo => match s.back with
    | [] => some {s with pc := .done}
    | b::bs => some {s with input := b::s.input, back := bs}
  | .done => none

def cells (s : State) :=
  s.addr.length+s.low+2*(s.input.length+s.back.length)+s.row.length+4

/-- Reserve one future result bit per symbol on the unread side. -/
def charge (s : State) :=
  cells s + match s.pc with
  | .undo | .done => 0
  | _ => s.input.length

theorem conserve (s t : State) (e : step s = some t) : charge t ≤ charge s := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [charge,cells, *, List.length_cons,List.length_nil]; omega)

/-- Storage bound for every prefix, also during table restoration. -/
theorem peak {xs : List Word} {w : Word} {n : Nat} {s : State}
    (r : Run step (start xs w) n s) :
    cells s ≤ w.length+3*(encode xs).length+4 := by
  have le := r.conserve charge conserve
  unfold charge at le
  simp only [start,cells,List.length_nil] at le
  unfold cells
  omega

private theorem rewind (w : Word) (n : Nat) (t b : Tape) (z : Bool) :
    Run step ⟨.rewind,w,n,t,b,[],z⟩ (n+1)
      ⟨.scan,List.replicate n (!z) ++ w,0,t,b,[],z⟩ := by
  induction n generalizing w with
  | zero => exact .one rfl
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem borrow (w : Word) (n : Nat) (t b : Tape) :
    ∃ v d, List.length v = w.length ∧ value v = value w - 1 ∧ d ≤ 2*w.length+2 ∧
      Run step ⟨.borrow,w,n,t,b,[],false⟩ (d+n)
        ⟨.scan,List.replicate n (!decide (value w = 0)) ++ v,0,t,b,[],decide (value w = 0)⟩ := by
  induction w generalizing n with
  | nil =>
    refine ⟨[],2,rfl,rfl,Nat.le_refl _,?_⟩
    rw [show 2+n = n+1+1 by omega]
    exact .next rfl (rewind _ _ _ _ true)
  | cons u w ih =>
    cases u with
    | true =>
      refine ⟨false::w,2,rfl,by simp [value],by omega,?_⟩
      rw [show 2+n = n+1+1 by omega]
      simp only [value,Bool.toNat_true,Nat.add_one_ne_zero,decide_false]
      exact .next rfl (rewind _ _ _ _ false)
    | false =>
      obtain ⟨v,d,len,eq,le,r⟩ := ih (n+1)
      refine ⟨(!decide (value w = 0))::v,d+2,by simp [len],?_,
        by rw [List.length_cons]; omega,?_⟩
      · by_cases zero : value w = 0 <;> simp [value,zero] <;> omega
      · have zero : decide (value (false::w) = 0) = decide (value w = 0) := by
          simp [value,Nat.mul_eq_zero]
        rw [zero,show d+2+n = d+(n+1)+1 by omega]
        rw [List.replicate_succ',List.append_assoc,List.singleton_append] at r
        exact .next rfl r

private theorem scan (xs w acc : Word) (t b : Tape) (z : Bool) :
    Run step ⟨.scan,w,0,xs.map some ++ none::t,b,acc,z⟩ (xs.length+1)
      ⟨if z then .undo else .seek,w,0,t,none::(xs.reverse.map some ++ b),
        if z then xs.reverse ++ acc else acc,z⟩ := by
  induction xs generalizing acc b with
  | nil => cases z <;> exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.map_append,List.append_assoc]
    cases z <;> simp only [List.map_singleton,List.singleton_append,List.append_assoc,
      Bool.false_eq_true,ite_false,ite_true]
    · exact .next rfl (ih _ _)
    · exact .next rfl (ih _ _)

private theorem row (x w : Word) (t b : Tape) (z : Bool) :
    Run step ⟨.scan,w,0,frame x ++ t,b,[],z⟩ (frame x).length
      ⟨if z then .undo else .seek,w,0,t,(frame x).reverse ++ b,if z then x else [],z⟩ := by
  simpa only [frame,List.length_append,List.length_map,List.length_reverse,List.length_singleton,
    List.append_assoc,List.singleton_append,List.reverse_append,List.map_reverse,
    List.reverse_reverse,List.cons_append,List.nil_append,List.reverse_singleton,List.append_nil] using
    scan x.reverse w [] t b z

private theorem undo (w x : Word) (b t : Tape) (z : Bool) :
    Run step ⟨.undo,w,0,t,b,x,z⟩ (b.length+1)
      ⟨.done,w,0,b.reverse ++ t,[],x,z⟩ := by
  induction b generalizing t with
  | nil => exact .one rfl
  | cons u b ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

def time (xs : List Word) (j : Nat) :=
  (2*j+3)*xs.length + 2*(encode xs).length + 2

private theorem search (xs : List Word) (w : Word) (b : Tape) :
    ∃ (v : Word) (n : Nat), v.length = w.length ∧ n ≤ time xs w.length + b.length ∧
      Run step ⟨.seek,w,0,encode xs,b,[],false⟩ n
        (finish (b.reverse ++ encode xs) v xs[value w]?) := by
  induction xs generalizing w b with
  | nil =>
    refine ⟨w,b.length+1+1,rfl,by simp [time,encode]; omega,?_⟩
    rw [List.getElem?_nil]
    exact .next rfl (undo w [] b [] false)
  | cons x xs ih =>
    have enc : encode (x::xs) = frame x ++ encode xs := by rw [encode,List.flatMap_cons]; rfl
    have more : (encode (x::xs)).isEmpty = false := by simp [enc,frame]
    have beginStep : Run step ⟨.seek,w,0,encode (x::xs),b,[],false⟩ 1
        ⟨.borrow,w,0,encode (x::xs),b,[],false⟩ := .one (by simp [step,more])
    obtain ⟨v,d,len,eq,le,r⟩ := borrow w 0 (encode (x::xs)) b
    simp only [List.replicate_zero,List.nil_append,Nat.add_zero] at r
    have nextRow := row x v (encode xs) b (decide (value w = 0))
    rw [← enc] at nextRow
    have body := (beginStep.append r).append nextRow
    have pay : time (x::xs) w.length =
        time xs w.length + (2*w.length+3) + 2*(frame x).length := by
      rw [time,time,enc,List.length_append,List.length_cons,Nat.mul_succ]
      omega
    cases hv : value w with
    | zero =>
      simp only [hv,decide_true,ite_true] at body
      have last := undo v x ((frame x).reverse ++ b) (encode xs) true
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc,← enc] at last
      rw [List.getElem?_cons_zero]
      refine ⟨v,_,len,?_,body.append last⟩
      rw [pay,List.length_append,List.length_reverse]
      unfold time
      omega
    | succ k =>
      simp only [hv,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,ite_false] at body
      obtain ⟨u,n,size,small,rest⟩ := ih v ((frame x).reverse ++ b)
      have vk : value v = k := by omega
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc,← enc,vk] at rest
      rw [List.getElem?_cons_succ]
      refine ⟨u,_,size.trans len,?_,body.append rest⟩
      rw [List.length_append,List.length_reverse,len] at small
      rw [pay]
      omega

/-- A padded operand access returns exactly the optional row at the
unsigned address and restores the tape. The unused address bits are
still charged at the original width for subsequent cleanup. -/
theorem fetch (xs : List Word) (w : Word) :
    ∃ (v : Word) (n : Nat), v.length = w.length ∧ n ≤ time xs w.length ∧
      Run step (start xs w) n (finish (encode xs) v xs[value w]?) ∧
      ∀ k s, Run step (start xs w) k s →
        k ≤ n ∧ cells s ≤ w.length+3*(encode xs).length+4 := by
  obtain ⟨v,n,len,le,r⟩ := search xs w []
  exact ⟨v,n,len,le,r,fun _ _ h => ⟨(r.split rfl h).1,peak h⟩⟩

/-- Direct size bound from any payload width bound, including variable
length payloads and zero-bit rows. -/
theorem encoded_bound {xs : List Word} {p : Nat} (fits : ∀ x ∈ xs, List.length x ≤ p) :
    (encode xs).length ≤ xs.length*(p+1) := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    have bound := fits x List.mem_cons_self
    have rest := ih (fun y h => fits y (List.mem_cons_of_mem _ h))
    rw [encode,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simp only [frame,List.length_append,List.length_map,List.length_reverse,List.length_singleton]
    unfold encode at rest
    omega

/-! Both operands use their own trial field as the address stack.
The saved state of each reader has an empty address slot. Reattaching
the corresponding stack changes no bits. -/
abbrev Pair := State × State

def store (s : Pair) := cells s.1 + cells s.2

def tables (xs ys : List Word) : Pair := (start xs [], start ys [])

def result (xs ys : List Word) (f : Fields) : Pair :=
  (finish (encode xs) [] xs[value f.left]?,finish (encode ys) [] ys[value f.right]?)

def space (xs ys : List Word) := 3*((encode xs).length+(encode ys).length)+8

private def pack (f : Fields) (x y : State) : Fields × Pair :=
  ({f with left := x.addr, right := y.addr},{x with addr := []},{y with addr := []})

/-- Advance the left reader while live, then the right. Both halts
are recognized by their mode. The worker never touches the proposal. -/
def route : Worker Pair := fun (f,s,t) =>
  let x := {s with addr := f.left}
  let y := {t with addr := f.right}
  match step x with
  | some u => some (pack f u y)
  | none => (step y).map (pack f x)

private theorem route_eq (f : Fields) (s t : State) :
    route (pack f s t) =
      match step s with
      | some u => some (pack f u t)
      | none => (step t).map (pack f s) := rfl

private theorem used (f : Fields) (s t : State) :
    Gate.need store (pack f s t) = f.proposal.length + cells s + cells t := by
  simp only [Gate.need,pack,Fields.bits,store,cells,List.length_nil]
  omega

private theorem bounded {s t : State} {cap n : Nat} (r : Run step s n t) (le : charge s ≤ cap) :
    Span step cells cap s n t := by
  induction r with
  | nil => unfold charge at le; exact .stop (by omega)
  | next e _ ih =>
    refine .next ?_ e (ih (Nat.le_trans (conserve _ _ e) le))
    unfold charge at le
    omega

/-- With both encoded tables supplied, read both physical fields,
leave the proposal and close bit for the next stage, and restore both
tapes. No bound on the numerical addresses is assumed. -/
theorem operands (xs ys : List Word) (f : Fields) :
    ∃ (l r : Word) (n : Nat), l.length = f.left.length ∧ r.length = f.right.length ∧
      n ≤ time xs f.left.length + time ys f.right.length ∧
      Span route (Gate.need store) (f.bits+space xs ys) (f,tables xs ys) n
        ({f with left := l, right := r},result xs ys f) ∧
      route ({f with left := l, right := r},result xs ys f) = none := by
  obtain ⟨l,k,hl,lk,a,_⟩ := fetch xs f.left
  obtain ⟨r,m,hr,lm,b,_⟩ := fetch ys f.right
  let u := finish (encode xs) l xs[value f.left]?
  let v := start ys f.right
  have cap (zs : List Word) (w : Word) :
      charge (start zs w) ≤ w.length+3*(encode zs).length+4 := by
    simp only [charge,cells,start,List.length_nil]; omega
  have left := bounded a (cap xs f.left)
  have right := bounded b (cap ys f.right)
  have lv : cells v ≤ f.right.length+3*(encode ys).length+4 := peak (.nil _)
  have lu : cells u ≤ f.left.length+3*(encode xs).length+4 := peak a
  have stop : step u = none := rfl
  have A := left.lift (g := route) (space := Gate.need store) (limit := f.bits+space xs ys)
    (fun s => pack f s v)
    (by intro s h; rw [used]; unfold Fields.bits space; omega)
    (by intro s t e; rw [route_eq,e])
  have B := right.lift (g := route) (space := Gate.need store) (limit := f.bits+space xs ys)
    (fun s => pack f u s)
    (by intro s h; rw [used]; unfold Fields.bits space; omega)
    (by intro s t e; rw [route_eq,stop,e]; rfl)
  exact ⟨l,r,k+m,hl,hr,Nat.add_le_add lk lm,A.append B,rfl⟩

def output (s : State) : Option Word := if s.hit then some s.row else none

private theorem output_eq (t : Tape) (a : Option Word) :
    output (finish t [] a) = a := by cases a <;> rfl

/-- At the worker halt, the restored tables and the two physical
outputs implement the optional row accesses of the grid. The branch
function itself remains a parameter. -/
theorem grid_access {R : Type} (j h : Nat) (xs ys : List Word) (one : Word → Word → Nat → Option R)
    (w : Word) (len : w.length = j+(j+h)) :
    let f := Fields.read j h w
    let s := result xs ys f
    ((output s.1).bind fun x => (output s.2).bind fun y => one x y (value f.proposal)) =
      grid j h xs ys one (value w) := by
  intro f s
  simp only [s,result,output_eq]
  exact Fields.lookup j h xs ys one w len

/-- Costed standalone fetch through the gate including word restoration,
cleanup and return. The returned pair still contains both result rows. -/
theorem call (j h : Nat) (xs ys : List Word) (w : Word) (len : w.length = j+(j+h)) :
    let a := j+(j+h)
    ∃ n, n ≤ 3*a+3+time xs j+time ys j ∧
      Call (Gate.dispatch route) (Gate.size store) (a+(2*a+3+space xs ys))
        (w,Gate.ready j h,tables xs ys) n
        (w,Gate.ready j h,result xs ys (Fields.read j h w)) := by
  intro a
  let f := Fields.read j h w
  have fit : Fields.Fits j h f := Fields.read_fit len
  have bw : f.bits = j+(j+h) := by unfold Fields.bits; rw [fit.1,fit.2.1,fit.2.2]; omega
  obtain ⟨l,r,k,hl,hr,le,run,done⟩ := operands xs ys f
  rw [bw] at run
  have size : store (tables xs ys) ≤ space xs ys := by
    simp only [store,tables,cells,start,List.length_nil,space]; omega
  have action := Gate.call len size run done
  rw [fit.2.2,fit.2.1] at le
  exact ⟨_,by simp only [Fields.bits,hl,hr,fit.1,fit.2.1,fit.2.2,a]; omega,action⟩

end URMBitRun.Trial.Lookup

#print axioms URMBitRun.Trial.Lookup.step
#print axioms URMBitRun.Trial.Lookup.peak
#print axioms URMBitRun.Trial.Lookup.fetch
#print axioms URMBitRun.Trial.Lookup.encoded_bound
#print axioms URMBitRun.Trial.Lookup.route
#print axioms URMBitRun.Trial.Lookup.operands
#print axioms URMBitRun.Trial.Lookup.grid_access
#print axioms URMBitRun.Trial.Lookup.call
