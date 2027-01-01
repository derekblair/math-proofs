import URMPostorderGraphRestore

/-!
One bag against every occurrence in the restored columns. Push queries
low bit first on the same p ticks. After both membership tests, erase
the queries together, returning the ticks. The row count controls the
loop even when a name has no bits.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Mask
open URMSeparator
open Trial (Word)
variable {p w : Nat}

inductive Symbol where
  | head (fork : Bool)
  | row (hit : Bool)
  deriving DecidableEq, Repr

abbrev Tape := List Symbol

inductive Mode where
  | row | load | left | right (hit : Bool) | clear | rewind | count | done

structure State where
  pc : Mode
  m : Nat
  n : Nat
  clock : Nat
  x : Word
  y : Word
  a : Word
  b : Word
  spare : Probe.Tape
  r : Probe.State
  out : Tape

def step (s : State) : Option State :=
  let r := s.r
  match s.pc with
  | .row => match s.m with
    | 0 => some {s with pc := .rewind}
    | m+1 => some {s with pc := .load, m := m, n := s.n+1}
  | .load => match s.clock with
    | 0 => some {s with pc := .left}
    | k+1 => match s.x,s.y with
      | x::xs,y::ys => some {s with
          clock := k, x := xs, y := ys, a := x::s.a, b := y::s.b,
          spare := Dict.copy y::s.spare, r := {r with query := Dict.copy x::r.query}}
      | _,_ => none
  | .left => match Probe.step r with
    | some u => some {s with r := u}
    | none => some {s with
        pc := .right r.seen, spare := r.query,
        r := {r with pc := .row, query := s.spare, seen := false}}
  | .right h => match Probe.step r with
    | some u => some {s with r := u}
    | none => some {s with
        pc := .clear, out := .row (h && r.seen)::s.out,
        r := {r with pc := .row, seen := false}}
  | .clear => match s.spare,r.query with
    | [],[] => some {s with pc := .row}
    | _::u,_::v => some {s with clock := s.clock+1, spare := u, r := {r with query := v}}
    | _,_ => none
  | .rewind => match s.a,s.b with
    | [],[] => some {s with pc := .count}
    | x::xs,y::ys => some {s with a := xs, b := ys, x := x::s.x, y := y::s.y}
    | _,_ => none
  | .count => match s.n with
    | 0 => some {s with pc := .done}
    | n+1 => some {s with m := s.m+1,n := n}
  | .done => none

/-- Four reserved bits per clock tick pay for two duplicated query bits.
Reserve three bits per cell, including one cell per output symbol. -/
def cells (s : State) := 4+s.m+s.n+4*s.clock+s.x.length+s.y.length+s.a.length+s.b.length+
  2*s.spare.length+Probe.cells s.r+s.out.length

theorem growth (s t : State) (e : step s = some t) : cells t ≤ cells s+1 := by
  obtain ⟨pc,m,n,k,x,y,a,b,q,r,o⟩ := s
  cases pc <;> simp only [step] at e
  all_goals repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    first
    | (rename_i u h; have eq := Probe.conserve _ _ h; simp only [cells,eq]; omega)
    | (simp only [cells,Probe.cells, *,List.length_cons,List.length_nil]; omega)

def test (d : List (BitVec p)) (u : BitVec p) := decide (u.toNat ∈ Reply.ids d)

theorem member (d : List (BitVec p)) (u : BitVec p) :
    Run Probe.step (Probe.start d.length (Dict.entry u) (Dict.file d)) (Probe.time d.length p)
      (Probe.finish d.length (Dict.entry u) (Dict.file d) (test d u)) := by
  have r := Probe.probe (d.map Dict.entry) (Dict.entry u) (by
    intro q h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    rw [Dict.length_entry,Dict.length_entry])
  have eq : (d.map Dict.entry).any (fun y => decide (y = Dict.entry u)) = test d u := by
    apply Bool.eq_iff_iff.mpr
    simp [test,Reply.ids,List.mem_map,List.any_eq_true,Dict.entry_eq,BitVec.toNat_inj]
  rw [eq,List.length_map,Dict.length_entry,← List.flatMap_def] at r
  exact r.run

private theorem load (m n : Nat) (x y a b u v : Word) (q : Probe.Tape) (r : Probe.State)
    (o : Tape) (len : u.length = v.length) :
    Run step ⟨.load,m,n,u.length,u++x,v++y,a,b,q,r,o⟩ (u.length+1)
      ⟨.left,m,n,0,x,y,u.reverse++a,v.reverse++b,v.reverse.map Dict.copy++q,
        {r with query := u.reverse.map Dict.copy++r.query},o⟩ := by
  induction u generalizing v a b q r with
  | nil =>
    simp only [List.length_nil,eq_comm,List.length_eq_zero_iff] at len
    subst v; exact .one rfl
  | cons i u ih =>
    cases v with
    | nil => simp at len
    | cons j v =>
      simp only [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc]
      exact .next rfl (ih _ _ _ _ _ (Nat.succ.inj len))

private theorem clear (m n k : Nat) (x y a b : Word) (q v : Probe.Tape)
    (d : List (BitVec p)) (o : Tape) (len : q.length = v.length) :
    Run step ⟨.clear,m,n,k,x,y,a,b,q,Probe.start d.length v (Dict.file d),o⟩
      (q.length+1) ⟨.row,m,n,k+q.length,x,y,a,b,[],Dict.idle d,o⟩ := by
  induction q generalizing v k with
  | nil =>
    simp only [List.length_nil,eq_comm,List.length_eq_zero_iff] at len
    subst v; exact .one rfl
  | cons i q ih =>
    cases v with
    | nil => simp at len
    | cons j v =>
      rw [List.length_cons,show k+(q.length+1) = k+1+q.length by omega]
      exact .next rfl (ih _ _ (Nat.succ.inj len))

def cost (h p : Nat) := 2*p+2*Probe.time h p+5

theorem one (m n : Nat) (x y a b : Word) (d : List (BitVec p)) (e : Row p w) (o : Tape) :
    Run step ⟨.row,m+1,n,p,(word e.1.1).reverse++x,(word e.1.2).reverse++y,
        a,b,[],Dict.idle d,o⟩ (cost d.length p)
      ⟨.row,m,n+1,p,x,y,word e.1.1++a,word e.1.2++b,[],Dict.idle d,
        .row (Shape.here names (Reply.ids d) e)::o⟩ := by
  let X := word e.1.1 ++ a
  let Y := word e.1.2 ++ b
  let U := Dict.entry e.1.1
  let V := Dict.entry e.1.2
  let H := test d e.1.1
  have lift {u v : Probe.State} {i : Nat} (r : Run Probe.step u i v)
      (pc : Mode) (q : Probe.Tape) (h : pc = .left ∨ pc = .right H) :
      Run step ⟨pc,m,n+1,0,x,y,X,Y,q,u,o⟩ i ⟨pc,m,n+1,0,x,y,X,Y,q,v,o⟩ := by
    induction r with
    | nil => exact .nil _
    | next eq _ ih =>
      exact .next (by rcases h with rfl|rfl <;> simp only [step,eq]) ih
  have l := load m (n+1) x y a b (word e.1.1).reverse (word e.1.2).reverse []
    (Dict.idle d) o (by simp [length_word])
  simp only [List.length_reverse,length_word,List.reverse_reverse,Dict.idle,Probe.start,
    List.append_nil] at l
  have r := lift (member d e.1.1) .left V (.inl rfl)
  have s := lift (member d e.1.2) (.right H) U (.inr rfl)
  have c := clear m (n+1) 0 x y X Y U V d (.row (H && test d e.1.2)::o)
    (by simp [U,V,Dict.length_entry])
  rw [show U.length = p from Dict.length_entry _,Nat.zero_add] at c
  have eq : Shape.here names (Reply.ids d) e = (H && test d e.1.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [H,Shape.here,names,test,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩
  rw [eq,show cost d.length p =
    p+1+(Probe.time d.length p+(Probe.time d.length p+(p+1)+1)+1)+1 by unfold cost; omega]
  exact .next rfl (l.append (r.append (.next rfl (s.append (.next rfl c)))))

end URMBitRun.Graph.Mask

#print axioms URMBitRun.Graph.Mask.step
#print axioms URMBitRun.Graph.Mask.growth
#print axioms URMBitRun.Graph.Mask.member
#print axioms URMBitRun.Graph.Mask.one
