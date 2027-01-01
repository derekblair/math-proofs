import URMPostorderGraphRouted

/-!
Two depth-first passes with explicit pending jobs. At a fork both
jobs receive the junction, but the right child's additions are
delayed until the left subtree has written all of its fields.
One transition here processes one piece, including list operations.
The stack potential counts file symbols and one unit per job.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pending
open URMSeparator
open RouteFields (Stage Descriptor)
open Trim (File code)
open Write (Fields)
open Directory (Book allocate edits)
variable {p w : Nat}

structure Survey where
  parent : List Nat
  tape : File
  deriving DecidableEq, Repr

structure Task where
  book : Book
  tape : File
  add : Option (List Nat)
  deriving DecidableEq, Repr

def enter (t : Nat) (d : Book) (a : Option (List Nat)) (f : Fields) :=
  match a with
  | none => f
  | some xs => edits t false d xs f

inductive Work where
  | scan (r : Release.State) (o : File) (high : Nat) (jobs : List Survey)
  | emit (r : Release.State) (o : File) (t : Nat) (f : Fields) (jobs : List Task)

abbrev State := Stage Work

def step : State → Option State
  | .input r o => some (.work (.scan r o 0 [⟨[],o⟩]))
  | .work (.scan r o h []) =>
    some (.work (.emit r o (h-1) {} [⟨⟨[],[]⟩,o,none⟩]))
  | .work (.scan r o h (⟨parent,v⟩::jobs)) =>
    match LabelFile.inspect r v with
    | .empty => some (.work (.scan r o h jobs))
    | .leaf x y => some (.work (.scan r o (max h (Shape.distinct [x,y]).length) jobs))
    | .pair l u a b =>
      let j := Shape.junction parent a b
      some (.work (.scan r o (max h j.length) (⟨j,l⟩::⟨j,u⟩::jobs)))
  | .work (.emit r o t f []) => some (.done r o ⟨f.tags,f.slots,t+1⟩)
  | .work (.emit r o t f (⟨d,v,add⟩::jobs)) =>
    let g := enter t d add f
    match LabelFile.inspect r v with
    | .empty => some (.work (.emit r o t (Edits.pair false g) jobs))
    | .leaf x y => some (.work (.emit r o t (Fringe.single t x y d g) jobs))
    | .pair l u a b =>
      let s := allocate t d (Shape.junction d.keys a b)
      let z := Edits.pair true (edits t true s d.keys g)
      some (.work (.emit r o t z (⟨s,l,some a⟩::⟨s,u,some b⟩::jobs)))
  | .done .. => none

def load {α : Type} (tape : α → File) : List α → Nat
  | [] => 0
  | a::as => (tape a).length+1+load tape as

def pending : State → Nat
  | .input _ o => o.length+1
  | .work (.scan _ _ _ jobs) => load Survey.tape jobs
  | .work (.emit _ _ _ _ jobs) => load Task.tape jobs
  | .done .. => 0

theorem survey (es : List (Row p w)) (tail : Trial.Word) (o : File)
    (q : Shape Nat) (trim : q.Trim) (ok : ∀ i ∈ q.rows, i < es.length)
    (k : Nat) (fuel : (code q).length ≤ k) (parent : List Nat)
    (h : Nat) (jobs : List Survey) (B : Nat)
    (room : (code q).length+1+load Survey.tape jobs ≤ B) :
    let r := Release.start es tail
    Span step pending B (.work (.scan r o h (⟨parent,code q⟩::jobs))) (Slots.pieces q)
      (.work (.scan r o (max h (Fringe.measure (Fringe.ends es) (k+1) parent (code q))) jobs)) := by
  dsimp only
  induction q generalizing k parent h jobs with
  | nil =>
    refine .next room ?_ (.stop (by simp only [pending]; omega))
    simp only [step,LabelFile.inspect,Fringe.measure,code,
      Fringe.inspect,Nat.max_zero]
  | edge i =>
    refine .next room ?_ (.stop (by simp only [pending]; omega))
    simp only [step,LabelFile.inspect_eq es tail _ trim ok,Fringe.measure,Fringe.leaf]
  | fork a b il ir =>
    rw [code,List.length_cons,List.length_append] at fuel room
    cases k with
    | zero => omega
    | succ k =>
      rw [Shape.rows] at ok
      let x := (Trim.fetch es a).verts names
      let y := (Trim.fetch es b).verts names
      let j := Shape.junction parent x y
      let mid := max h j.length
      have l := il trim.2.2.1 (fun i m => ok i (List.mem_append_left _ m)) k
        (by omega) j mid (⟨j,code b⟩::jobs) (by simp only [load]; omega)
      have u := ir trim.2.2.2 (fun i m => ok i (List.mem_append_right _ m)) k
        (by omega) j (max mid (Fringe.measure (Fringe.ends es) (k+1) j (code a))) jobs (by omega)
      have run := l.append u
      rw [Slots.pieces,Fringe.measure,Fringe.pair es a b trim]
      simp only [← Nat.max_assoc]
      refine .next ?_ ?_ run
      · simp only [pending,load,code,List.length_cons,List.length_append]; exact room
      · simp only [step,LabelFile.inspect_eq es tail _ trim ok,Fringe.pair es a b trim] <;> rfl

theorem emit (es : List (Row p w)) (tail : Trial.Word) (o : File) (t : Nat)
    (q : Shape Nat) (trim : q.Trim) (ok : ∀ i ∈ q.rows, i < es.length)
    (k : Nat) (fuel : (code q).length ≤ k) (d : Book) (add : Option (List Nat))
    (f : Fields) (jobs : List Task) (B : Nat)
    (room : (code q).length+1+load Task.tape jobs ≤ B) :
    let r := Release.start es tail
    let out := Fringe.walk (Fringe.ends es) t (k+1) d (code q) (enter t d add f)
    Span step pending B (.work (.emit r o t f (⟨d,code q,add⟩::jobs))) (Slots.pieces q)
      (.work (.emit r o t out jobs)) := by
  dsimp only
  induction q generalizing k d add f jobs with
  | nil =>
    refine .next room ?_ (.stop (by simp only [pending]; omega))
    rfl
  | edge i =>
    refine .next room ?_ (.stop (by simp only [pending]; omega))
    simp only [step,LabelFile.inspect_eq es tail _ trim ok,Fringe.walk,Fringe.leaf]
  | fork a b il ir =>
    rw [code,List.length_cons,List.length_append] at fuel room
    cases k with
    | zero => omega
    | succ k =>
      rw [Shape.rows] at ok
      let x := (Trim.fetch es a).verts names
      let y := (Trim.fetch es b).verts names
      let s := allocate t d (Shape.junction d.keys x y)
      let g := Edits.pair true (edits t true s d.keys (enter t d add f))
      let z := Fringe.walk (Fringe.ends es) t (k+1) s (code a) (enter t s (some x) g)
      have l := il trim.2.2.1 (fun i m => ok i (List.mem_append_left _ m)) k
        (by omega) s (some x) g (⟨s,code b,some y⟩::jobs) (by simp only [load]; omega)
      have u := ir trim.2.2.2 (fun i m => ok i (List.mem_append_right _ m)) k
        (by omega) s (some y) z jobs (by omega)
      have run := l.append u
      rw [Slots.pieces,Fringe.walk,Fringe.pair es a b trim]
      refine .next ?_ ?_ run
      · simp only [pending,load,code,List.length_cons,List.length_append]; exact room
      · simp only [step,LabelFile.inspect_eq es tail _ trim ok,Fringe.pair es a b trim] <;> rfl

def duration (es : List (Row p w)) := 2*Slots.pieces (Trim.ordered es)+3

theorem pass (es : List (Row p w)) (tail : Trial.Word) :
    let r := Release.start es tail
    let o := Trim.output es
    Span step pending (Gathered.length es.length+1) (.input r o) (duration es)
      (.done r o (RouteFields.goal es)) := by
  intro r o
  let q := Trim.ordered es
  let h := Fringe.measure (Fringe.ends es) (o.length+1) [] o
  let f := Fringe.walk (Fringe.ends es) (h-1) (o.length+1) ⟨[],[]⟩ o {}
  obtain ⟨trim,perm⟩ := Trim.addresses es
  have ok : ∀ i ∈ q.rows, i < es.length := fun _ m => List.mem_range.mp (perm.mem_iff.mp m)
  have last : Descriptor.mk f.tags f.slots (h-1+1) = RouteFields.goal es := by
    let project := fun y : Fields × Nat => Descriptor.mk y.1.tags y.1.slots y.2
    exact congrArg project (Fringe.correct es q trim)
  have len : o.length = Gathered.length es.length := (Gathered.prices es).1
  let B := Gathered.length es.length+1
  have space : o.length+1 ≤ B := Nat.le_of_eq (congrArg (·+1) len)
  have a := survey es tail o q trim ok o.length (Nat.le_refl _) [] 0 [] B space
  have b := emit es tail o (h-1) q trim ok o.length (Nat.le_refl _)
    ⟨[],[]⟩ none {} [] B space
  have endStep : Span step pending B (.work (.emit r o (h-1) f [])) 1
      (.done r o (RouteFields.goal es)) :=
    .next (Nat.zero_le _) (by rw [← last]; rfl) (.stop (Nat.zero_le _))
  have both := a.append (.next (Nat.zero_le _) (by
    simp only [step,Nat.zero_max] <;> rfl) (b.append endStep))
  rw [show duration es = Slots.pieces q+(Slots.pieces q+1+1)+1 by unfold duration q; omega]
  exact .next space rfl both

theorem budget (es : List (Row p w)) : duration es ≤ 4*es.length+5 := by
  obtain ⟨trim,perm⟩ := Trim.addresses es
  have h := (Slots.pieces_count trim).1
  rw [perm.length_eq,List.length_range] at h
  unfold duration
  omega

end URMBitRun.Graph.Pending

#print axioms URMBitRun.Graph.Pending.step
#print axioms URMBitRun.Graph.Pending.survey
#print axioms URMBitRun.Graph.Pending.emit
#print axioms URMBitRun.Graph.Pending.pass
#print axioms URMBitRun.Graph.Pending.budget
