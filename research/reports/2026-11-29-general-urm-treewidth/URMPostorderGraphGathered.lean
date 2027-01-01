import URMPostorderGraphPick
import URMPostorderGraphTrimmed

/-!
Run the payload selector on the actual trimmed preorder. Keep the
endpoint stacks and unused packet fields parked. The proof permits
repeated addresses in intermediate subtrees. Only the final resource
formula uses the fact that the leaves permute the input positions.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pick
open Trim (File code)
open URMSeparator
variable {p w : Nat}

private theorem fetch_fork (es : List (Row p w)) (a b : Shape Nat) :
    Trim.fetch es (.fork a b) = .fork (Trim.fetch es a) (Trim.fetch es b) := rfl

def gather (es : List (Row p w)) (c : Fields) := es.reverse.foldr put c

theorem columns_eq (es : List (Row p w)) : take (columns es) = gather es {} := by
  unfold columns gather
  generalize es.reverse = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons,List.foldr_cons,← ih]
    rfl

theorem flipped_file (es : List (Row p w)) (a : Fields) :
    flip (gather es a) {} = flip a (file es) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    have eq : gather (e::es) a = gather es (put e a) := by
      rw [gather,gather,List.reverse_cons,List.foldr_append]
      rfl
    rw [eq,ih,flipped]
    rfl

theorem to_file (es : List (Row p w)) : flip (take (columns es)) {} = file es := by
  rw [columns_eq,flipped_file]
  rfl

theorem from_file (es : List (Row p w)) : flip (file es) {} = take (columns es) := by
  rw [← to_file]
  simp only [flip,List.append_nil,List.reverse_reverse]

theorem bits (es : List (Row p w)) : (take (columns es)).size = es.length*(w+3) := by
  rw [← from_file,← file_size]
  simp only [flip,Fields.size,List.append_nil,List.length_reverse]

def fee (w : Nat) (q : Shape Nat) :=
  (code q).length + (q.rows.sum+q.rows.length)*(3*w+6) + q.rows.length

theorem scan (es : List (Row p w)) (q : Shape Nat) (ok : ∀ i ∈ q.rows, i < es.length)
    (u v : File) (c : Fields) :
    Run step ⟨.read,w,0,code q++u,v,file es,{},c⟩ (fee w q)
      ⟨.read,w,0,u,(code q).reverse++v,file es,{},gather (Trim.fetch es q).rows c⟩ := by
  induction q generalizing u v c with
  | nil =>
    simp only [fee,code,Shape.rows,List.length_nil,List.sum_nil,Nat.zero_mul,Nat.add_zero]
    exact .nil _
  | edge i =>
    have h := address es i (ok i (by simp [Shape.rows])) u v {} c
    have l : fee w (.edge i) = (i+1)*(3*w+7)+({} : Fields).size+1 := by
      simp only [fee,code,Shape.rows,List.length_append,List.length_replicate,List.sum_cons,
        List.sum_nil,List.length_cons,List.length_nil,Fields.size,Nat.add_zero,Nat.zero_add]
      rw [Nat.mul_succ (i+1) (3*w+6)]
      omega
    rw [l]
    exact h
  | fork x y il ir =>
    have ok' : (∀ i ∈ x.rows, i < es.length) ∧ ∀ i ∈ y.rows, i < es.length := by
      rw [Shape.rows] at ok
      exact ⟨fun i h => ok i (List.mem_append_left _ h),
        fun i h => ok i (List.mem_append_right _ h)⟩
    have a := il ok'.1 (code y++u) (none::v) c
    have b := ir ok'.2 u ((code x).reverse++none::v) (gather (Trim.fetch es x).rows c)
    have l : fee w (.fork x y) = fee w x + fee w y + 1 := by
      simp only [fee,code,Shape.rows,List.length_append,List.length_cons,List.sum_append_nat,
        Nat.add_mul]
      omega
    simp only [l,code,List.cons_append,List.append_assoc,List.reverse_cons,List.reverse_append,
      Pick.fetch_fork,Shape.rows,gather,List.foldr_append]
    exact .next rfl (a.append b)

private theorem rewind (u v : File) (w : Nat) (a c : Fields) :
    Run step ⟨.rewind,w,0,u,v,a,{},c⟩ (v.length+1)
      ⟨.copy 0,w,0,v.reverse++u,[],a,{},c⟩ := by
  induction v generalizing u with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem copy (w j k : Nat) (u : File) (a c : Fields) :
    Run step ⟨.copy k,w,j,u,[],a,{},c⟩ (w+1)
      ⟨.restore (k+w),0,j+w,u,[],a,{},c⟩ := by
  induction w generalizing j k with
  | zero => exact .one rfl
  | succ w ih =>
    rw [show k+(w+1) = k+1+w by omega,show j+(w+1) = j+1+w by omega]
    exact .next rfl (ih _ _)

private theorem restore (w j k : Nat) (u : File) (a c : Fields) :
    Run step ⟨.restore k,j,w,u,[],a,{},c⟩ (w+1)
      ⟨.done k,j+w,0,u,[],a,{},c⟩ := by
  induction w generalizing j with
  | zero => exact .one rfl
  | succ w ih =>
    rw [show j+(w+1) = j+1+w by omega]
    exact .next rfl (ih _)

def start (w : Nat) (o : File) (a : Fields) : State := ⟨.turn false,w,0,o,[],{},a,{}⟩
def finish (w : Nat) (o : File) (a c : Fields) : State := ⟨.done w,w,0,o,[],a,{},c⟩

def duration (m w : Nat) (q : Shape Nat) :=
  2*(m*(w+3))+fee w q+(code q).length+2*w+6

theorem run (es : List (Row p w)) (q : Shape Nat) (ok : ∀ i ∈ q.rows, i < es.length) :
    Run step (start w (code q) (take (columns es))) (duration es.length w q)
      (finish w (code q) (take (columns es)) (take (columns (Trim.fetch es q).rows))) := by
  let z := take (columns (Trim.fetch es q).rows)
  have a := turn false w (code q) [] {} (take (columns es)) {}
  rw [bits,to_file] at a
  have b := scan es q ok [] [] {}
  rw [List.append_nil,List.append_nil,← columns_eq] at b
  have c := turn true w [] (code q).reverse {} (file es) z
  rw [file_size,from_file] at c
  have d := rewind [] (code q).reverse w (take (columns es)) z
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at d
  have e := copy w 0 0 (code q) (take (columns es)) z
  have f := restore w 0 w (code q) (take (columns es)) z
  simp only [Nat.zero_add] at e f
  rw [show duration es.length w q =
    es.length*(w+3)+1 + (fee w q + (es.length*(w+3)+1 +
      ((code q).length+1 + (w+1+(w+1))) + 1)) by unfold duration; omega]
  exact a.append (b.append (.next rfl (c.append (d.append (e.append f)))))

end URMBitRun.Graph.Pick

namespace URMBitRun.Graph.Gathered
open Trial (Word)
open Trim (File code)
open URMSeparator
variable {p w : Nat}

structure State where
  park : Release.State
  pick : Pick.State
  deriving DecidableEq, Repr

def park (r : Release.State) : Release.State :=
  {r with w := 0, data := {x := r.data.x, y := r.data.y}}

def start (r : Release.State) (o : File) : State :=
  ⟨park r,Pick.start r.w o (Pick.take r.data)⟩

def finish (r : Release.State) (o : File) (c : Columns) : State :=
  ⟨park r,Pick.finish r.w o (Pick.take r.data) (Pick.take c)⟩

def packetState (s : State) : Release.State :=
  let a := s.pick.src
  let c := {s.park.data with required := a.required, allowed := a.allowed, score := a.score}
  {s.park with w := s.pick.clock, data := c}

theorem restored (r : Release.State) (o : File) (c : Columns) :
    packetState (finish r o c) = r ∧ (finish r o c).pick.tape = o ∧
    (finish r o c).pick.out = Pick.take c ∧ (finish r o c).pick.pc = .done r.w :=
  ⟨rfl,rfl,rfl,rfl⟩

def step (s : State) : Option State := (Pick.step s.pick).map (State.mk s.park)
def cells (s : State) := Release.cells s.park+Pick.cells s.pick

def triangle (m : Nat) := m*(m+1)/2
def length (m : Nat) := m-1+triangle m
def time (m w : Nat) := 2*(m*(w+3))+2*length m+triangle m*(3*w+6)+m+2*w+6
def space (r : Release.State) := Release.cells r+2*length r.m+r.m*(r.w+3)+r.w+4

private theorem size (q : Shape Nat) (h : q.Trim) :
    (q ≠ .nil → 0 < q.rows.length) ∧
    (code q).length = q.rows.length-1+(q.rows.sum+q.rows.length) := by
  induction q with
  | nil => simp [Shape.rows,code]
  | edge i => simp [Shape.rows,code]
  | fork a b il ir =>
    obtain ⟨na,nb,ha,hb⟩ := h
    obtain ⟨la,ea⟩ := il ha
    obtain ⟨lb,eb⟩ := ir hb
    have := la na
    have := lb nb
    simp only [Shape.rows,code,List.length_cons,List.length_append,List.sum_append_nat,ea,eb]
    constructor
    · intro; omega
    · omega

theorem prices (es : List (Row p w)) :
    (Trim.output es).length = length es.length ∧
    Pick.duration es.length w (Trim.ordered es) = time es.length w := by
  obtain ⟨h,p⟩ := Trim.addresses es
  have l := p.length_eq
  rw [List.length_range] at l
  have v := Trim.total es
  rw [Trim.toll] at v
  have e : (Trim.ordered es).rows.sum+(Trim.ordered es).rows.length = triangle es.length := by
    unfold triangle; omega
  have z := (size _ h).2
  rw [e,l] at z
  change (code (Trim.ordered es)).length = length es.length at z
  refine ⟨z,?_⟩
  rw [Pick.duration,Pick.fee,z,e,l,time]
  omega

theorem fetch_length (es : List (Row p w)) :
    (Trim.fetch es (Trim.ordered es)).rows.length = es.length := by
  have len (q : Shape Nat) : (Trim.fetch es q).rows.length = q.rows.length := by
    induction q with
    | nil | edge => rfl
    | fork _ _ il ir =>
      simp only [Pick.fetch_fork,Shape.rows,List.length_append,il,ir]
  rw [len,(Trim.addresses es).2.length_eq,List.length_range]

def result (es : List (Row p w)) := columns (Trim.fetch es (Trim.ordered es)).rows

theorem pass (es : List (Row p w)) (tail : Word) :
    let r := Release.start es tail
    let o := Trim.output es
    Span step cells (space r) (start r o) (time es.length w) (finish r o (result es)) ∧
    step (finish r o (result es)) = none := by
  intro r o
  have ok (i : Nat) (h : i ∈ (Trim.ordered es).rows) : i < es.length :=
    List.mem_range.mp ((Trim.addresses es).2.mem_iff.mp h)
  have run := Pick.run es _ ok
  rw [(prices es).2] at run
  have eq (r : Release.State) :
      Release.cells (park r)+(Pick.take r.data).size+r.w = Release.cells r := by
    simp only [Release.cells,park,Columns.bits,Pick.take,Pick.Fields.size,List.length_nil]
    omega
  have last : Pick.cells (Pick.finish w o (Pick.take r.data) (Pick.take (result es))) ≤
      space r - Release.cells (park r) := by
    have a := eq r
    have zero : ({} : Pick.Fields).size = 0 := rfl
    have clock : r.w = w := rfl
    have count : r.m = es.length := rfl
    simp only [Pick.cells,Pick.finish,Pick.extra,List.length_nil,zero,o,(prices es).1,
      result,Pick.bits,fetch_length,space,count,clock]
    omega
  refine ⟨?_,rfl⟩
  exact (Pick.bound run last).lift (fun x => State.mk (park r) x)
    (by intro x hx; simp only [cells]; have := eq r; unfold space at *; omega)
    (by intro x y h; simp only [step,h,Option.map_some])

end URMBitRun.Graph.Gathered

#print axioms URMBitRun.Graph.Pick.columns_eq
#print axioms URMBitRun.Graph.Pick.flipped_file
#print axioms URMBitRun.Graph.Pick.to_file
#print axioms URMBitRun.Graph.Pick.from_file
#print axioms URMBitRun.Graph.Pick.bits
#print axioms URMBitRun.Graph.Pick.scan
#print axioms URMBitRun.Graph.Pick.run
#print axioms URMBitRun.Graph.Gathered.restored
#print axioms URMBitRun.Graph.Gathered.step
#print axioms URMBitRun.Graph.Gathered.prices
#print axioms URMBitRun.Graph.Gathered.fetch_length
#print axioms URMBitRun.Graph.Gathered.pass
