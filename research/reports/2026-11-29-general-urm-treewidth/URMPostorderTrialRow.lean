import URMPostorderTrialEdge

/-!
Read two slots in a fetched row, in physical order. Each has an active
bit, a covered bit and an equally wide rank. Unary distances skip the
prefix and the intervening fields. The row and all three unary inputs
are restored. Selection and skip are symmetric in the two endpoints.
-/
namespace URMBitRun.Trial.Row

inductive Mode where
  | skip | active | cover | save | turn | gap | other | taken | compare
  | rewind | first | second | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  data : Word
  back : Word
  a : Nat
  u : Nat
  b : Nat
  v : Nat
  r : Nat
  tmp : Word
  saved : Word
  active : Bool
  free : Bool
  equal : Bool
  deriving DecidableEq, Repr

def start (a b r : Nat) (xs : Word) : State :=
  ⟨.skip,xs,[],a,0,b,0,r,[],[],true,true,true⟩

def finish (a b r : Nat) (xs : Word) (x y z : Bool) : State :=
  ⟨.done,xs,[],a,0,b,0,r,[],[],x,y,z⟩

def step (s : State) : Option State :=
  match s.pc with
  | .skip => match s.a with
    | 0 => some {s with pc := .active}
    | n+1 => match s.data with
      | [] => none
      | x::xs => some {s with data := xs, back := x::s.back, a := n, u := s.u+1}
  | .active => match s.data with
    | [] => none
    | x::xs => some {s with pc := .cover, data := xs, back := x::s.back, active := x}
  | .cover => match s.data with
    | [] => none
    | x::xs => some {s with pc := .save, data := xs, back := x::s.back, free := !x}
  | .save => match s.r with
    | 0 => some {s with pc := .turn}
    | n+1 => match s.data with
      | [] => none
      | x::xs => some {s with data := xs, back := x::s.back, r := n, tmp := x::s.tmp}
  | .turn => match s.tmp with
    | [] => some {s with pc := .gap}
    | x::xs => some {s with tmp := xs, saved := x::s.saved}
  | .gap => match s.b with
    | 0 => some {s with pc := .other}
    | n+1 => match s.data with
      | [] => none
      | x::xs => some {s with data := xs, back := x::s.back, b := n, v := s.v+1}
  | .other => match s.data with
    | [] => none
    | x::xs => some {s with pc := .taken, data := xs, back := x::s.back, active := s.active && x}
  | .taken => match s.data with
    | [] => none
    | x::xs => some {s with pc := .compare, data := xs, back := x::s.back, free := s.free && !x}
  | .compare => match s.saved with
    | [] => some {s with pc := .rewind}
    | y::ys => match s.data with
      | [] => none
      | x::xs => some {s with
          data := xs, back := x::s.back, saved := ys, r := s.r+1
          equal := s.equal && decide (y = x)}
  | .rewind => match s.back with
    | [] => some {s with pc := .first}
    | x::xs => some {s with data := x::s.data, back := xs}
  | .first => match s.u with
    | 0 => some {s with pc := .second}
    | n+1 => some {s with u := n, a := s.a+1}
  | .second => match s.v with
    | 0 => some {s with pc := .done}
    | n+1 => some {s with v := n, b := s.b+1}
  | .done => none

def cells (s : State) :=
  s.data.length + s.back.length + s.a+s.u+s.b+s.v+s.r+s.tmp.length+s.saved.length+7

theorem conserve (s t : State) (e : step s = some t) : cells t = cells s := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [cells, *, List.length_cons] <;> omega)

theorem skip (xs rest back : Word) (u b r : Nat) :
    Run step ⟨.skip,xs ++ rest,back,xs.length,u,b,0,r,[],[],true,true,true⟩ (xs.length+1)
      ⟨.active,rest,xs.reverse ++ back,0,u+xs.length,b,0,r,[],[],true,true,true⟩ := by
  induction xs generalizing back u with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show u+(xs.length+1) = u+1+xs.length by omega]
    exact .next rfl (ih _ _)

theorem save (xs rest back tmp : Word) (u b : Nat) (a c : Bool) :
    Run step ⟨.save,xs ++ rest,back,0,u,b,0,xs.length,tmp,[],a,c,true⟩ (xs.length+1)
      ⟨.turn,rest,xs.reverse ++ back,0,u,b,0,0,xs.reverse ++ tmp,[],a,c,true⟩ := by
  induction xs generalizing back tmp with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,
      List.singleton_append,List.length_cons]
    exact .next rfl (ih _ _)

theorem turn (xs rest back ys : Word) (u b : Nat) (a c : Bool) :
    Run step ⟨.turn,rest,back,0,u,b,0,0,xs,ys,a,c,true⟩ (xs.length+1)
      ⟨.gap,rest,back,0,u,b,0,0,[],xs.reverse ++ ys,a,c,true⟩ := by
  induction xs generalizing ys with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

theorem gap (xs rest back saved : Word) (u v : Nat) (a c : Bool) :
    Run step ⟨.gap,xs ++ rest,back,0,u,xs.length,v,0,[],saved,a,c,true⟩ (xs.length+1)
      ⟨.other,rest,xs.reverse ++ back,0,u,0,v+xs.length,0,[],saved,a,c,true⟩ := by
  induction xs generalizing back v with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show v+(xs.length+1) = v+1+xs.length by omega]
    exact .next rfl (ih _ _)

theorem check (xs ys rest back : Word) (u v r : Nat) (a c z : Bool)
    (len : xs.length = ys.length) :
    Run step ⟨.compare,ys ++ rest,back,0,u,0,v,r,[],xs,a,c,z⟩ (xs.length+1)
      ⟨.rewind,rest,ys.reverse ++ back,0,u,0,v,r+xs.length,[],[],a,c,z && decide (xs = ys)⟩ := by
  induction xs generalizing ys back r z with
  | nil =>
    simp only [List.length_nil,eq_comm (a := 0),List.length_eq_zero_iff] at len
    subst ys
    simp only [decide_true,Bool.and_true]
    exact .one rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show r+(xs.length+1) = r+1+xs.length by omega,
        show decide (x::xs = y::ys) = (decide (x = y) && decide (xs = ys)) by
          apply Bool.eq_iff_iff.mpr; simp,← Bool.and_assoc]
      exact .next rfl (ih _ _ _ _ len)

end URMBitRun.Trial.Row

#print axioms URMBitRun.Trial.Row.step
#print axioms URMBitRun.Trial.Row.conserve
#print axioms URMBitRun.Trial.Row.check
