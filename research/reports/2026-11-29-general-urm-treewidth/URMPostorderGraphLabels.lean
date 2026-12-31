import URMPostorderGraphDictionary

/-!
Read the two endpoint columns newest record first, right before
left. Two reusable unary clocks supply every query, even with
zero-bit names. Rewind both columns and the record count at the end.
-/
namespace URMBitRun.Graph.Labels
open Trial

inductive Mode where
  | row | right | left | check (left : Bool) | rewind | reset | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  m : Nat
  n : Nat
  p : Nat
  q : Nat
  x : Word
  y : Word
  rx : Word
  ry : Word
  dict : Dict.State
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  let (u,r) := s.dict
  match s.pc with
  | .row => match s.m with
    | 0 => some {s with pc := .rewind}
    | m+1 => some {s with pc := .right, m := m, n := s.n+1}
  | .right => match s.p with
    | 0 => some {s with pc := .check false, dict := (.probe,r)}
    | p+1 => match s.y with
      | [] => none
      | b::ys => some {s with p := p, q := s.q+1, y := ys, ry := b::s.ry,
                              dict := (u,{r with query := Dict.copy b::r.query})}
  | .left => match s.q with
    | 0 => some {s with pc := .check true, dict := (.probe,r)}
    | q+1 => match s.x with
      | [] => none
      | b::xs => some {s with q := q, p := s.p+1, x := xs, rx := b::s.rx,
                              dict := (u,{r with query := Dict.copy b::r.query})}
  | .check left => match Dict.step s.dict with
    | some a => some {s with dict := a}
    | none => some {s with pc := if left then .row else .left}
  | .rewind => match s.rx,s.ry with
    | [],[] => some {s with pc := .reset}
    | b::xs,c::ys => some {s with rx := xs, ry := ys, x := b::s.x, y := c::s.y}
    | _,_ => none
  | .reset => match s.n with
    | 0 => some {s with pc := .done}
    | n+1 => some {s with n := n, m := s.m+1}
  | .done => none

/-- Besides the three mode bits and the dictionary credit, reserve
two query bits per unread bit, and one count mark per pending name. -/
def credit (s : State) :=
  3+s.m+s.n+s.p+s.q+(s.x.length+s.y.length)+s.rx.length+s.ry.length+
    Dict.credit s.dict+(match s.pc with
    | .rewind | .reset | .done => 0
    | _ => 2*(s.x.length+s.y.length+s.m)) + match s.pc with
    | .right => 2
    | .left | .check false => 1
    | _ => 0

theorem conserve (s t : State) (e : step s = some t) : credit t ≤ credit s := by
  obtain ⟨pc,m,n,p,q,x,y,rx,ry,u,r⟩ := s
  simp only [step] at e
  split at e
  case h_4 left =>
    split at e
    · rename_i a h
      have le := Dict.conserve _ _ h
      cases e; simp only [credit]; omega
    · cases e; cases left <;> simp [credit] <;> omega
  all_goals repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    subst_vars
    simp only [credit,Dict.credit,Probe.cells, *,List.length_cons,List.length_nil]
    first | omega | (split <;> omega)

private theorem right (m n q : Nat) (x y a b xs : Word) (r : Probe.State) :
    Run step ⟨.right,m,n,xs.length,q,x,xs ++ y,a,b,.done,r⟩ (xs.length+1)
      ⟨.check false,m,n,0,q+xs.length,x,y,a,xs.reverse ++ b,.probe,
        {r with query := xs.reverse.map Dict.copy ++ r.query}⟩ := by
  induction xs generalizing q b r with
  | nil => exact .one rfl
  | cons u xs ih =>
    rw [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc,List.append_assoc,
      show q+(xs.length+1) = q+1+xs.length by omega]
    exact .next rfl (ih _ _ _)

private theorem left (m n p : Nat) (x y a b xs : Word) (r : Probe.State) :
    Run step ⟨.left,m,n,p,xs.length,xs ++ x,y,a,b,.done,r⟩ (xs.length+1)
      ⟨.check true,m,n,p+xs.length,0,x,y,xs.reverse ++ a,b,.probe,
        {r with query := xs.reverse.map Dict.copy ++ r.query}⟩ := by
  induction xs generalizing p a r with
  | nil => exact .one rfl
  | cons u xs ih =>
    rw [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc,List.append_assoc,
      show p+(xs.length+1) = p+1+xs.length by omega]
    exact .next rfl (ih _ _ _)

variable {p w : Nat}

private theorem check (m n k h : Nat) (x y a b : Word) (l : Bool)
    (u : BitVec p) (ds : List (BitVec p)) :
    Run step ⟨.check l,m,n,k,h,x,y,a,b,.probe,
      Probe.start ds.length (Dict.entry u) (Dict.file ds)⟩ (Dict.time ds.length p+1)
      ⟨if l then .row else .left,m,n,k,h,x,y,a,b,.done,Dict.idle (Dict.insert u ds)⟩ := by
  have lift {s t : Dict.State} {i} (z : Run Dict.step s i t) :
      Run step ⟨.check l,m,n,k,h,x,y,a,b,s⟩ i ⟨.check l,m,n,k,h,x,y,a,b,t⟩ := by
    induction z with
    | nil => exact .nil _
    | next e _ ih => exact .next (by simp [step,e]) ih
  exact (lift (Dict.update u ds)).append (.one rfl)

def push (e : Row p w) (ds : List (BitVec p)) := Dict.insert e.1.1 (Dict.insert e.1.2 ds)
def cost (m p : Nat) := 2*Dict.time (2*m) p+2*p+5

theorem size (u : BitVec p) (ds : List (BitVec p)) :
    (Dict.insert u ds).length ≤ ds.length+1 := by
  unfold Dict.insert
  split <;> simp

theorem one (m n M : Nat) (x y a b : Word) (e : Row p w)
    (ds : List (BitVec p)) (le : ds.length+2 ≤ 2*M) :
    ∃ i, i ≤ cost M p ∧ Run step
      ⟨.row,m+1,n,p,0,(word e.1.1).reverse ++ x,(word e.1.2).reverse ++ y,a,b,.done,Dict.idle ds⟩ i
      ⟨.row,m,n+1,p,0,x,y,word e.1.1 ++ a,word e.1.2 ++ b,.done,Dict.idle (push e ds)⟩ := by
  let ys := Dict.insert e.1.2 ds
  let xx := (word e.1.1).reverse ++ x
  let bb := word e.1.2 ++ b
  have r := right m (n+1) 0 xx y a b (word e.1.2).reverse (Dict.idle ds)
  have c := check m (n+1) 0 p xx y a bb false e.1.2 ds
  have l := left m (n+1) 0 x y a bb (word e.1.1).reverse (Dict.idle ys)
  have d := check m (n+1) p 0 x y (word e.1.1 ++ a) bb true e.1.1 ys
  simp only [List.length_reverse,length_word,Nat.zero_add,List.reverse_reverse,Dict.idle,
    Probe.start,List.append_nil] at r l
  refine ⟨_,?_,.next rfl (((r.append c).append l).append d)⟩
  have small : ∀ k, k ≤ 2*M → Dict.time k p ≤ Dict.time (2*M) p := by
    intro k hk
    have := Nat.mul_le_mul_right (3*p+4) hk
    unfold Dict.time Probe.time; omega
  have first := small ds.length (by omega)
  have second := small ys.length (Nat.le_trans (size _ _) (by omega))
  unfold cost; omega

end URMBitRun.Graph.Labels

#print axioms URMBitRun.Graph.Labels.step
#print axioms URMBitRun.Graph.Labels.conserve
#print axioms URMBitRun.Graph.Labels.one
