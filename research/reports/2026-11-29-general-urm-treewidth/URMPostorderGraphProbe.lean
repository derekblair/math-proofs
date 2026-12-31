import URMPostorderTrialService

/-!
Directed incidence on two synchronized bit stacks. A two-bit cell
denotes the tops of two separate stacks moved in lockstep. One unary
mark per row is essential even for a pair of zero-width names.
-/
namespace URMBitRun.Graph.Probe

abbrev Tape := List (Bool × Bool)

inductive Mode where
  | row | test | reset | rewind | count | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  todo : Nat
  spent : Nat
  query : Tape
  tmp : Tape
  input : Tape
  back : Tape
  same : Bool
  seen : Bool
  deriving DecidableEq, Repr

def start (m : Nat) (q xs : Tape) : State := ⟨.row,m,0,q,[],xs,[],true,false⟩
def finish (m : Nat) (q xs : Tape) (b : Bool) : State := ⟨.done,m,0,q,[],xs,[],true,b⟩

def step (s : State) : Option State :=
  match s.pc with
  | .row => match s.todo with
    | 0 => some {s with pc := .rewind}
    | n+1 => some {s with pc := .test, todo := n, spent := s.spent+1}
  | .test => match s.query with
    | [] => some {s with pc := .reset, seen := s.seen || s.same, same := true}
    | b::bs => match s.input with
      | [] => none
      | x::xs => some {s with
          query := bs, tmp := b::s.tmp, input := xs, back := x::s.back
          same := s.same && decide (x = b)}
  | .reset => match s.tmp with
    | [] => some {s with pc := .row}
    | x::xs => some {s with tmp := xs, query := x::s.query}
  | .rewind => match s.back with
    | [] => some {s with pc := .count}
    | x::xs => some {s with back := xs, input := x::s.input}
  | .count => match s.spent with
    | 0 => some {s with pc := .done}
    | n+1 => some {s with todo := s.todo+1, spent := n}
  | .done => none

def cells (s : State) :=
  s.todo+s.spent+2*(s.query.length+s.tmp.length+s.input.length+s.back.length)+5

theorem conserve (s t : State) (e : step s = some t) : cells t = cells s := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [cells, *, List.length_cons] <;> omega)

private theorem test (n m : Nat) (q row tmp rest back : Tape) (a b : Bool)
    (len : row.length = q.length) :
    Run step ⟨.test,n,m,q,tmp,row ++ rest,back,a,b⟩ (q.length+1)
      ⟨.reset,n,m,[],q.reverse ++ tmp,rest,row.reverse ++ back,true,
        b || (a && decide (row = q))⟩ := by
  induction q generalizing row tmp back a with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at len
    subst row
    simp only [decide_true,Bool.and_true]
    exact .one rfl
  | cons y q ih =>
    cases row with
    | nil => simp at len
    | cons x row =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
        List.singleton_append,List.singleton_append,List.length_cons]
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [show decide (x::row = y::q) = (decide (x = y) && decide (row = q)) by
        apply Bool.eq_iff_iff.mpr; simp,← Bool.and_assoc]
      exact .next rfl (ih _ _ _ _ len)

private theorem reset (n m : Nat) (q tmp xs back : Tape) (b : Bool) :
    Run step ⟨.reset,n,m,q,tmp,xs,back,true,b⟩ (tmp.length+1)
      ⟨.row,n,m,tmp.reverse ++ q,[],xs,back,true,b⟩ := by
  induction tmp generalizing q with
  | nil => exact .one rfl
  | cons x tmp ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

private theorem rewind (m : Nat) (q xs back : Tape) (b : Bool) :
    Run step ⟨.rewind,0,m,q,[],xs,back,true,b⟩ (back.length+1)
      ⟨.count,0,m,q,[],back.reverse ++ xs,[],true,b⟩ := by
  induction back generalizing xs with
  | nil => exact .one rfl
  | cons x back ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

private theorem count (n m : Nat) (q xs : Tape) (b : Bool) :
    Run step ⟨.count,n,m,q,[],xs,[],true,b⟩ (m+1) (finish (n+m) q xs b) := by
  induction m generalizing n with
  | zero => exact .one rfl
  | succ m ih =>
    rw [show n+(m+1) = n+1+m by omega]
    exact .next rfl (ih _)

private theorem scan (rs : List Tape) (q back : Tape) (m : Nat) (b : Bool)
    (fit : ∀ r ∈ rs, List.length r = q.length) :
    Run step ⟨.row,rs.length,m,q,[],rs.flatten,back,true,b⟩
      (rs.length*(2*q.length+3))
      ⟨.row,0,m+rs.length,q,[],[],rs.flatten.reverse ++ back,true,
        b || rs.any (fun r => decide (r = q))⟩ := by
  induction rs generalizing back m b with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,List.any_nil,Bool.or_false]
    exact .nil _
  | cons r rs ih =>
    have u := test rs.length (m+1) q r [] rs.flatten back true b (fit _ List.mem_cons_self)
    simp only [List.append_nil,Bool.true_and] at u
    have v := reset rs.length (m+1) [] q.reverse rs.flatten (r.reverse ++ back)
      (b || decide (r = q))
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at v
    rw [List.length_cons,List.flatten_cons,List.reverse_append,List.append_assoc,
      List.any_cons,← Bool.or_assoc,show m+(rs.length+1) = m+1+rs.length by omega,
      Nat.succ_mul,show rs.length*(2*q.length+3)+(2*q.length+3) =
        q.length+1+(q.length+1)+rs.length*(2*q.length+3)+1 by omega]
    exact .next rfl ((u.append v).append (ih _ _ _ (fun x h => fit x (List.mem_cons_of_mem _ h))))

def time (m p : Nat) := m*(3*p+4)+3
def space (m p : Nat) := m+2*(p+m*p)+5

theorem probe (rs : List Tape) (q : Tape) (fit : ∀ r ∈ rs, List.length r = q.length) :
    Span step cells (space rs.length q.length)
      (start rs.length q rs.flatten) (time rs.length q.length)
      (finish rs.length q rs.flatten (rs.any fun r => decide (r = q))) := by
  have len : rs.flatten.length = rs.length * q.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatten_cons,List.length_append,fit _ List.mem_cons_self,
        ih (fun x h => fit _ (List.mem_cons_of_mem _ h)),List.length_cons,Nat.succ_mul,Nat.add_comm]
  have u := scan rs q [] 0 false fit
  simp only [List.append_nil,Nat.zero_add,Bool.false_or] at u
  have v := rewind rs.length q [] rs.flatten.reverse (rs.any fun r => decide (r = q))
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,len] at v
  have a := count 0 rs.length q rs.flatten (rs.any fun r => decide (r = q))
  rw [Nat.zero_add] at a
  have r := u.append (.next rfl (v.append a))
  rw [show rs.length*(2*q.length+3) + (rs.length*q.length+1+(rs.length+1)+1) =
      time rs.length q.length by
        simp only [time,Nat.mul_add,Nat.mul_left_comm rs.length 2,Nat.mul_left_comm rs.length 3,
          Nat.mul_comm rs.length 3,Nat.mul_comm rs.length 4]
        omega] at r
  have bounded {x y : State} {n : Nat} (h : Run step x n y)
      (le : cells x ≤ space rs.length q.length) :
      Span step cells (space rs.length q.length) x n y := by
    induction h with
    | nil => exact .stop le
    | next e _ ih => exact .next le e (ih (by rw [conserve _ _ e]; exact le))
  exact bounded r (by simp [start,cells,space,len])

end URMBitRun.Graph.Probe

#print axioms URMBitRun.Graph.Probe.step
#print axioms URMBitRun.Graph.Probe.conserve
#print axioms URMBitRun.Graph.Probe.probe
