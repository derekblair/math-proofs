import URMPostorderGraphFringe
import URMPostorderGraphQuery

/-!
Gather a subtree's endpoint labels, in leaf order, from paired
columns. A paired symbol denotes two stacks moved together as in
Probe. The returned count distinguishes any number of zero-bit
pairs. No copies of the payload stacks are needed here.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.LabelFile
open Probe (Tape)
open Trim (File code fetch)
open URMSeparator
open Trial (Word)
variable {p w : Nat}

inductive Mode where
  | turn (last : Bool)
  | read
  | bits (skip : Bool)
  | back (skip : Bool)
  | rewind
  | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  clock : Nat
  spent : Nat
  count : Nat
  input : File
  saved : File
  src : Tape
  past : Tape
  out : Tape
  deriving DecidableEq, Repr

def step : State → Option State
  | ⟨.turn d,p,j,k,u,v,x,b::y,c⟩ => some ⟨.turn d,p,j,k,u,v,b::x,y,c⟩
  | ⟨.turn false,p,j,k,u,v,x,[],c⟩ => some ⟨.read,p,j,k,u,v,x,[],c⟩
  | ⟨.turn true,p,j,k,u,v,x,[],c⟩ => some ⟨.rewind,p,j,k,u,v,x,[],c⟩
  | ⟨.read,p,j,k,none::u,v,x,y,c⟩ => some ⟨.read,p,j,k,u,none::v,x,y,c⟩
  | ⟨.read,p,j,k,some d::u,v,x,y,c⟩ => some ⟨.bits d,p,j,k,u,some d::v,x,y,c⟩
  | ⟨.read,p,j,k,[],v,x,y,c⟩ => some ⟨.turn true,p,j,k,[],v,y,x,c⟩
  | ⟨.bits true,p+1,j,k,u,v,b::x,y,c⟩ => some ⟨.bits true,p,j+1,k,u,v,x,b::y,c⟩
  | ⟨.bits false,p+1,j,k,u,v,b::x,y,c⟩ => some ⟨.bits false,p,j+1,k,u,v,x,b::y,b::c⟩
  | ⟨.bits d,0,j,k,u,v,x,y,c⟩ => some ⟨.back d,0,j,k,u,v,x,y,c⟩
  | ⟨.back d,p,j+1,k,u,v,x,y,c⟩ => some ⟨.back d,p+1,j,k,u,v,x,y,c⟩
  | ⟨.back true,p,0,k,u,v,x,y,c⟩ => some ⟨.read,p,0,k,u,v,x,y,c⟩
  | ⟨.back false,p,0,k,u,v,x,y,c⟩ => some ⟨.turn false,p,0,k+1,u,v,x,y,c⟩
  | ⟨.rewind,p,j,k,u,b::v,x,y,c⟩ => some ⟨.rewind,p,j,k,b::u,v,x,y,c⟩
  | ⟨.rewind,p,j,k,u,[],x,y,c⟩ => some ⟨.done,p,j,k,u,[],x,y,c⟩
  | _ => none

def cells (s : State) :=
  s.clock+s.spent+s.count+4+
    2*(s.input.length+s.saved.length+s.src.length+s.past.length+s.out.length)

theorem mono (s z : State) (e : step s = some z) : cells s ≤ cells z := by
  unfold step at e
  split at e <;> cases e <;> simp only [cells,List.length_cons,List.length_nil] <;> omega

private theorem bound {s z : State} {n L : Nat} (r : Run step s n z) (h : cells z ≤ L) :
    Span step cells L s n z := by
  induction r with
  | nil => exact .stop h
  | next e _ ih =>
    have t := ih h
    exact .next (Nat.le_trans (mono _ _ e) (t.bound (.nil _) (Nat.zero_le _))) e t

private theorem turn (d : Bool) (p k : Nat) (u v : File) (x y c : Tape) :
    Run step ⟨.turn d,p,0,k,u,v,x,y,c⟩ (y.length+1)
      ⟨if d then .rewind else .read,p,0,k,u,v,y.reverse++x,[],c⟩ := by
  induction y generalizing x with
  | nil => cases d <;> exact .one rfl
  | cons b y ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem bits (d : Bool) (j k : Nat) (u v : File) (z x y c : Tape) :
    Run step ⟨.bits d,z.length,j,k,u,v,z++x,y,c⟩ (z.length+1)
      ⟨.back d,0,j+z.length,k,u,v,x,z.reverse++y,if d then c else z.reverse++c⟩ := by
  induction z generalizing j y c with
  | nil => cases d <;> exact .one rfl
  | cons b z ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show j+(z.length+1) = j+1+z.length by omega]
    cases d <;> exact .next rfl (ih _ _ _)

private theorem back (d : Bool) (p j k : Nat) (u v : File) (x y c : Tape) :
    Run step ⟨.back d,p,j,k,u,v,x,y,c⟩ (j+1)
      ⟨if d then .read else .turn false,p+j,0,if d then k else k+1,u,v,x,y,c⟩ := by
  induction j generalizing p with
  | zero => cases d <;> exact .one rfl
  | succ j ih =>
    rw [show p+(j+1) = p+1+j by omega]
    exact .next rfl (ih _)

private theorem one (d : Bool) (e : Row p w) (k : Nat) (u v : File) (x y c : Tape) :
    let b := Probe.pair e
    Run step ⟨.read,p,0,k,some d::u,v,b.reverse++x,y,c⟩ (2*p+3)
      ⟨if d then .read else .turn false,p,0,if d then k else k+1,u,some d::v,x,b++y,
        if d then c else b++c⟩ := by
  intro b
  have l : b.length = p := Probe.length_key _ _
  have r := bits d 0 k u (some d::v) b.reverse x y c
  have z := back d 0 p k u (some d::v) x (b++y) (if d then c else b++c)
  simp only [List.length_reverse,l,List.reverse_reverse,Nat.zero_add] at r z
  rw [show 2*p+3 = p+1+(p+1)+1 by omega]
  exact .next rfl (r.append z)

def bank (es : List (Row p w)) := Probe.tape (columns es)

theorem append (a b : List (Row p w)) : bank (a++b) = bank b ++ bank a := by
  unfold bank
  rw [(Probe.layout (a++b)).2,(Probe.layout b).2,(Probe.layout a).2,
    List.reverse_append,List.map_append,List.flatten_append]

theorem single (e : Row p w) : bank [e] = Probe.pair e := by
  rw [bank,(Probe.layout [e]).2]
  simp

theorem cons (e : Row p w) (es : List (Row p w)) :
    (bank (e::es)).reverse = (Probe.pair e).reverse ++ (bank es).reverse := by
  change (bank ([e]++es)).reverse = _
  rw [append,single,List.reverse_append]

theorem address (es : List (Row p w)) (i : Nat) (ok : i < es.length)
    (k : Nat) (u v : File) (y c : Tape) :
    let t := code (.edge i)
    Run step ⟨.read,p,0,k,t++u,v,(bank es).reverse,y,c⟩ ((i+1)*(3*p+3)+y.length+1)
      ⟨.read,p,0,k+1,u,t.reverse++v,y.reverse++(bank es).reverse,[],
        Probe.pair (Trim.row es i)++c⟩ := by
  induction es generalizing i v y with
  | nil => simp at ok
  | cons e es ih =>
    have l : (Probe.pair e).length = p := Probe.length_key _ _
    cases i with
    | zero =>
      have r := one false e k u v (bank es).reverse y c
      have z := turn false p (k+1) u (some false::v) (bank es).reverse (Probe.pair e++y)
        (Probe.pair e++c)
      rw [List.length_append,l,List.reverse_append,List.append_assoc] at z
      intro t
      rw [cons,show (0+1)*(3*p+3)+y.length+1 = 2*p+3+(p+y.length+1) by omega]
      exact r.append z
    | succ i =>
      have h := ih i (Nat.lt_of_succ_lt_succ ok) (some true::v) (Probe.pair e++y)
      dsimp only at h
      rw [List.length_append,l,List.reverse_append,List.append_assoc] at h
      intro t
      have eq : t = some true::code (.edge i) := rfl
      rw [cons,eq,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
        Nat.succ_mul (i+1) (3*p+3),
        show (i+1)*(3*p+3)+(3*p+3)+y.length+1 =
          2*p+3+((i+1)*(3*p+3)+(p+y.length)+1) by omega]
      exact (one true e k _ v (bank es).reverse y c).append h

def fee (p : Nat) (q : Shape Nat) :=
  (code q).length + (q.rows.sum+q.rows.length)*(3*p+2) + q.rows.length

theorem scan (es : List (Row p w)) (q : Shape Nat) (ok : ∀ i ∈ q.rows, i < es.length)
    (k : Nat) (u v : File) (c : Tape) :
    Run step ⟨.read,p,0,k,code q++u,v,(bank es).reverse,[],c⟩ (fee p q)
      ⟨.read,p,0,k+(fetch es q).rows.length,u,(code q).reverse++v,(bank es).reverse,[],
        bank (fetch es q).rows++c⟩ := by
  induction q generalizing k u v c with
  | nil =>
    simp only [fee,code,Shape.rows,List.length_nil,List.sum_nil,Nat.zero_mul,Nat.add_zero]
    exact .nil _
  | edge i =>
    have h := address es i (ok i (by simp [Shape.rows])) k u v [] c
    have l : fee p (.edge i) = (i+1)*(3*p+3)+0+1 := by
      simp only [fee,code,Shape.rows,List.length_append,List.length_replicate,List.sum_cons,
        List.sum_nil,List.length_cons,List.length_nil,Nat.add_zero,Nat.zero_add]
      rw [Nat.mul_succ (i+1) (3*p+2)]
      omega
    rw [l,fetch,Shape.rows,single]
    exact h
  | fork x y il ir =>
    rw [Shape.rows] at ok
    have a := il (fun i h => ok i (List.mem_append_left _ h)) k (code y++u) (none::v) c
    have b := ir (fun i h => ok i (List.mem_append_right _ h)) (k+(fetch es x).rows.length) u
      ((code x).reverse++none::v) (bank (fetch es x).rows++c)
    have l : fee p (.fork x y) = fee p x + fee p y + 1 := by
      simp only [fee,code,Shape.rows,List.length_append,List.length_cons,List.sum_append_nat,
        Nat.add_mul]
      omega
    simp only [l,code,List.cons_append,List.append_assoc,List.reverse_cons,List.reverse_append,
      List.singleton_append,fetch,Shape.rows,append,List.length_append,← Nat.add_assoc]
    exact .next rfl (a.append b)

private theorem rewind (p k : Nat) (u v : File) (a c : Tape) :
    Run step ⟨.rewind,p,0,k,u,v,a,[],c⟩ (v.length+1)
      ⟨.done,p,0,k,v.reverse++u,[],a,[],c⟩ := by
  induction v generalizing u with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

def start (p : Nat) (o : File) (x : Tape) : State := ⟨.turn false,p,0,0,o,[],[],x,[]⟩
def finish (p k : Nat) (o : File) (x y : Tape) : State := ⟨.done,p,0,k,o,[],x,[],y⟩
def time (m p : Nat) (q : Shape Nat) := 2*(m*p)+fee p q+(code q).length+4
def space (m p k : Nat) (o : File) := p+k+4+2*(o.length+m*p+k*p)

theorem pass (es : List (Row p w)) (q : Shape Nat) (ok : ∀ i ∈ q.rows, i < es.length) :
    let rs := (fetch es q).rows
    let s := start p (code q) (bank es)
    let z := finish p rs.length (code q) (bank es) (bank rs)
    Span step cells (space es.length p rs.length (code q)) s (time es.length p q) z ∧
      step z = none := by
  intro rs s z
  have len (a : List (Row p w)) : (bank a).length = a.length*p := Query.tape_length _
  have a := turn false p 0 (code q) [] [] (bank es) []
  rw [len,List.append_nil] at a
  have b := scan es q ok 0 [] [] []
  simp only [List.append_nil,Nat.zero_add] at b
  have c := turn true p rs.length [] (code q).reverse [] (bank es).reverse (bank rs)
  rw [List.length_reverse,len,List.reverse_reverse,List.append_nil] at c
  have d := rewind p rs.length [] (code q).reverse (bank es) (bank rs)
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at d
  refine ⟨bound ?_ ?_,rfl⟩
  · rw [show time es.length p q =
      es.length*p+1+(fee p q+(es.length*p+1+((code q).length+1)+1)) by unfold time; omega]
    exact a.append (b.append (.next rfl (c.append d)))
  · simp only [z,finish,cells,List.length_nil,len,space]
    omega

/-- Interpretation of the two packed output stacks, high bits first. -/
def decode (p : Nat) : Nat → Tape → List Nat
  | 0,_ => []
  | k+1,c =>
    let (x,y) := (c.take p).unzip
    decode p k (c.drop p) ++ [(top p x).toNat,(top p y).toNat]

theorem labels (es : List (Row p w)) (q : Shape Nat) :
    let rs := (fetch es q).rows
    decode p rs.length (bank rs) = Fringe.labels (Fringe.ends es) (code q) := by
  intro rs
  have read (x : BitVec p) : top p (word x).reverse = x := by simpa using top_word x []
  have all (xs : List (Row p w)) :
      decode p xs.length (xs.map Probe.pair).flatten =
        xs.reverse.flatMap fun e => [(names e).1,(names e).2] := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      have len : (Probe.pair e).length = p := Probe.length_key _ _
      have row : (Probe.pair e).unzip = ((word e.1.1).reverse,(word e.1.2).reverse) :=
        List.unzip_zip (by simp [length_word])
      simp only [List.length_cons,List.map_cons,List.flatten_cons,decode,List.take_left' len,
        List.drop_left' len,row,ih,List.reverse_cons,List.flatMap_append,read]
      simp [names]
  rw [Fringe.vertices,bank,(Probe.layout rs).2,← List.length_reverse,all,List.reverse_reverse]
  rfl

/-- A fuel bound from file length, needing no decoded leaf count. -/
def budget (m p l : Nat) := 2*(m*p)+l*(3*p+5)+4

theorem limit (m p : Nat) (q : Shape Nat) : time m p q ≤ budget m p (code q).length := by
  have h : q.rows.sum+q.rows.length ≤ (code q).length := by
    induction q with
    | nil => exact Nat.le_refl _
    | edge i => simp [code,Shape.rows]
    | fork a b il ir =>
      simp only [code,Shape.rows,List.sum_append_nat,List.length_append,List.length_cons]
      omega
  have := Nat.mul_le_mul_right (3*p+2) h
  unfold time fee budget
  rw [show 3*p+5 = 3*p+2+3 from rfl,Nat.mul_add (code q).length (3*p+2) 3]
  omega

def read (r : Release.State) (o : File) :=
  let s := start r.p o (Probe.tape r.data)
  let z := Slice.eval step (budget r.m r.p o.length) s
  decode z.clock z.count z.out

theorem read_spec (es : List (Row p w)) (tail : Word) (q : Shape Nat)
    (ok : ∀ i ∈ q.rows, i < es.length) :
    read (Release.start es tail) (code q) = Fringe.labels (Fringe.ends es) (code q) := by
  obtain ⟨h,stop⟩ := pass es q ok
  have e := Slice.eval_run h.run stop (limit es.length p q)
  simp only [bank] at e
  simp only [read,Release.start]
  rw [e]
  exact labels es q

/-- A list adapter for one fork, using one physical gather per child. -/
def inspect (r : Release.State) : File → Fringe.Piece
  | [] => .empty
  | none::xs =>
    let (a,b) := Slice.divide xs
    .pair a b (read r a) (read r b)
  | some b::xs =>
    let ys := read r (some b::xs)
    .leaf (ys.headD 0) (ys.tail.headD 0)

theorem inspect_eq (es : List (Row p w)) (tail : Word) (q : Shape Nat)
    (h : q.Trim) (ok : ∀ i ∈ q.rows, i < es.length) :
    inspect (Release.start es tail) (code q) = Fringe.inspect (Fringe.ends es) (code q) := by
  cases q with
  | nil => rfl
  | edge i =>
    have a := read_spec es tail _ ok
    rw [Fringe.vertices] at a
    have first : ∃ b xs, code (.edge i) = some b::xs := by
      cases i with
      | zero => exact ⟨false,[],rfl⟩
      | succ i => exact ⟨true,code (.edge i),rfl⟩
    obtain ⟨b,xs,e⟩ := first
    rw [e] at a
    rw [Fringe.leaf,e,inspect,a]
    rfl
  | fork x y =>
    rw [Shape.rows] at ok
    have a := read_spec es tail x (fun i hi => ok i (List.mem_append_left _ hi))
    have b := read_spec es tail y (fun i hi => ok i (List.mem_append_right _ hi))
    rw [Fringe.pair es x y h,code,inspect,Slice.divide_code x h.2.2.1 h.1]
    simp only [a,b,Fringe.vertices]

/-- For list code asking for just one endpoint pair. Encoding its
index and interpreting the result are outside the bit trace. -/
def lookup (r : Release.State) (i : Nat) : Nat × Nat :=
  if i < r.m then
    let xs := read r (code (.edge i))
    (xs.headD 0,xs.tail.headD 0)
  else names (default : Row r.p r.w)

theorem lookup_eq (es : List (Row p w)) (tail : Word) :
    lookup (Release.start es tail) = Fringe.ends es := by
  funext i
  by_cases h : i < es.length
  · have ok : ∀ j ∈ (Shape.edge i).rows, j < es.length := by simpa [Shape.rows] using h
    rw [lookup,if_pos (show i < (Release.start es tail).m from h),
      read_spec es tail _ ok,Fringe.vertices]
    rfl
  · rw [lookup,if_neg (show ¬i < (Release.start es tail).m from h)]
    simp only [Fringe.ends,Function.comp_apply,Trim.row,
      List.getElem?_eq_none (Nat.le_of_not_lt h),Option.getD_none]
    rfl

end URMBitRun.Graph.LabelFile

#print axioms URMBitRun.Graph.LabelFile.step
#print axioms URMBitRun.Graph.LabelFile.mono
#print axioms URMBitRun.Graph.LabelFile.append
#print axioms URMBitRun.Graph.LabelFile.single
#print axioms URMBitRun.Graph.LabelFile.cons
#print axioms URMBitRun.Graph.LabelFile.address
#print axioms URMBitRun.Graph.LabelFile.scan
#print axioms URMBitRun.Graph.LabelFile.pass
#print axioms URMBitRun.Graph.LabelFile.labels
#print axioms URMBitRun.Graph.LabelFile.limit
#print axioms URMBitRun.Graph.LabelFile.read_spec
#print axioms URMBitRun.Graph.LabelFile.inspect_eq
#print axioms URMBitRun.Graph.LabelFile.lookup_eq
