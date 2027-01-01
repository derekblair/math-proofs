import URMPostorderGraphMask

/-!
The newest occurrence is scanned first. Pushing the answers therefore
gives a forward-order coverage mask above an arbitrary older tape.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Mask
open URMSeparator
open Trial (Word)
variable {p w : Nat}

def line (es : List (Row p w)) (s : List Nat) :=
  es.map fun e => Symbol.row (Shape.here names s e)

private def col (f : Row p w → BitVec p) (es : List (Row p w)) :=
  es.flatMap fun e => (word (f e)).reverse

private theorem length (f : Row p w → BitVec p) (es : List (Row p w)) :
    (col f es).length = es.length*p := by
  induction es with
  | nil => simp [col]
  | cons e es ih =>
    unfold col at *
    rw [List.flatMap_cons,List.length_append,List.length_reverse,length_word,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

private theorem collect (d : List (BitVec p)) (es : List (Row p w)) (a b : Word)
    (n : Nat) (o : Tape) :
    Run step ⟨.row,es.length,n,p,col Labels.first es,col Labels.second es,a,b,[],Dict.idle d,o⟩
      (es.length*cost d.length p)
      ⟨.row,0,n+es.length,p,[],[],(col Labels.first es).reverse++a,
        (col Labels.second es).reverse++b,[],Dict.idle d,line es.reverse (Reply.ids d)++o⟩ := by
  induction es generalizing n a b o with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact .nil _
  | cons e es ih =>
    have h := one es.length n (col Labels.first es) (col Labels.second es) a b d e o
    have l := ih (word e.1.1++a) (word e.1.2++b) (n+1) (.row (Shape.here names (Reply.ids d) e)::o)
    have cons (f : Row p w → BitVec p) :
        col f (e::es) = (word (f e)).reverse ++ col f es := List.flatMap_cons
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (es.length*_),cons,cons,
      List.reverse_append,List.reverse_append,List.reverse_reverse,List.reverse_reverse,
      List.append_assoc,List.append_assoc,show n+(es.length+1) = n+1+es.length by omega]
    simp only [line,List.reverse_cons,List.map_append,List.append_assoc]
    exact h.append l

private theorem rewind (n k : Nat) (x y a b : Word) (r : Probe.State) (o : Tape)
    (len : a.length = b.length) :
    Run step ⟨.rewind,0,n,k,x,y,a,b,[],r,o⟩ (a.length+1)
      ⟨.count,0,n,k,a.reverse++x,b.reverse++y,[],[],[],r,o⟩ := by
  induction a generalizing x y b with
  | nil =>
    simp only [List.length_nil,eq_comm,List.length_eq_zero_iff] at len
    subst b; exact .one rfl
  | cons i a ih =>
    cases b with
    | nil => simp at len
    | cons j b =>
      rw [List.length_cons,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
      exact .next rfl (ih _ _ _ (Nat.succ.inj len))

private theorem count (m n k : Nat) (x y : Word) (r : Probe.State) (o : Tape) :
    Run step ⟨.count,m,n,k,x,y,[],[],[],r,o⟩ (n+1) ⟨.done,m+n,0,k,x,y,[],[],[],r,o⟩ := by
  induction n generalizing m with
  | zero => exact .one rfl
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega]
    exact .next rfl (ih _)

def start (m k : Nat) (x y : Word) (u : Frame.Item) (o : Tape) : State :=
  ⟨.row,m,0,k,x,y,[],[],[],Probe.start u.n [] u.data,o⟩

def time (m h p : Nat) := m*cost h p + (m*p+m+3)

theorem pass (es : List (Row p w)) (d : List (BitVec p)) (o : Tape) :
    let c := columns es
    let s := start es.length p c.x c.y (Frame.item d) o
    Run step s (time es.length d.length p) {s with pc := .done,out := line es (Reply.ids d)++o} := by
  have a := collect d es.reverse [] [] 0 o
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,Nat.zero_add] at a
  let x := col Labels.first es.reverse
  let y := col Labels.second es.reverse
  let t := line es (Reply.ids d) ++ o
  have b := rewind es.length p [] [] x.reverse y.reverse (Dict.idle d) t
    (by simp only [x,y,List.length_reverse,length])
  simp only [x,y,List.length_reverse,length,List.reverse_reverse,List.append_nil] at b
  have c := count 0 es.length p x y (Dict.idle d) t
  rw [Nat.zero_add] at c
  have layout : (columns es).x = x ∧ (columns es).y = y := Labels.layout es
  simp only [start,layout.1,layout.2]
  rw [show time es.length d.length p = es.length*cost d.length p +
    (es.length*p+1+(es.length+1)+1) by unfold time; omega]
  exact a.append (.next rfl (b.append c))

theorem monotone {h k : Nat} (m p : Nat) (l : h ≤ k) : time m h p ≤ time m k p := by
  have := Nat.mul_le_mul_right (3*p+4) l
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (show cost h p ≤ cost k p by unfold cost Probe.time; omega)) _

end URMBitRun.Graph.Mask

#print axioms URMBitRun.Graph.Mask.pass
#print axioms URMBitRun.Graph.Mask.monotone
