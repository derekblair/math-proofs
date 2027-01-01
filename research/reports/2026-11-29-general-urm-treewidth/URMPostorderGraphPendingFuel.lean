import URMPostorderGraphPending

/-!
Sum the fuel supplied to Slice.eval at each actual job. This pays
for file splitting, label reads, occupancy and the edit scans.
Charge a child's deferred entry scan when the child is pushed and
discharge it on the pop. List operations such as directory lookup,
request formation, flag construction and stack routing are separate.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pending.Fuel
open URMSeparator
open Trim (File)
open Directory (Book allocate)
variable {p w : Nat}

/-- The split retains every file symbol in one of its stacks. -/
private def mass : Slice.State → Nat
  | .read _ a b => a.length+b.length
  | .turn a b c => a.length+b.length+c.length
  | .done a b => a.length+b.length

private theorem preserve (n : Nat) (s : Slice.State) :
    mass (Slice.eval Slice.step n s) = mass s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Slice.eval]
    cases e : Slice.step s with
    | none => rfl
    | some z =>
      rw [ih]
      unfold Slice.step at e
      split at e <;> cases e <;> simp only [mass,List.length_cons,List.length_nil] <;> omega

theorem divided (v : File) :
    (Slice.divide v).1.length + (Slice.divide v).2.length ≤ v.length := by
  have h := preserve (Slice.time v) (Slice.start v)
  unfold Slice.divide
  cases e : Slice.eval Slice.step (Slice.time v) (Slice.start v) <;> rw [e] at h <;>
    simp only [mass,Slice.start,List.length_nil] at h ⊢ <;> omega

private theorem count (n : Nat) (s : LabelFile.State) :
    (Slice.eval LabelFile.step n s).count ≤ s.count+n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Slice.eval]
    cases e : LabelFile.step s with
    | none => exact Nat.le_add_right _ _
    | some z =>
      have g : z.count ≤ s.count+1 := by
        unfold LabelFile.step at e
        split at e <;> cases e <;> simp only <;> omega
      exact Nat.le_trans (ih z) (by omega)

private theorem decoded (n k : Nat) (x : Probe.Tape) :
    (LabelFile.decode n k x).length = 2*k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [LabelFile.decode,List.length_append,ih,List.length_cons,List.length_nil]
    omega

def gather (r : Release.State) (B : Nat) := LabelFile.budget r.m r.p B

theorem read (r : Release.State) (B : Nat) (v : File) (le : v.length ≤ B) :
    gather r v.length ≤ gather r B ∧ (LabelFile.read r v).length ≤ 2*gather r B := by
  have h : gather r v.length ≤ gather r B := by
    have := Nat.mul_le_mul_right (3*r.p+5) le
    unfold gather LabelFile.budget
    omega
  refine ⟨h,?_⟩
  unfold LabelFile.read
  rw [decoded]
  have c := count (gather r v.length) (LabelFile.start r.p v (Probe.tape r.data))
  simp only [LabelFile.start,Nat.zero_add] at c
  exact Nat.mul_le_mul_left _ (Nat.le_trans c h)

def probes (r : Release.State) : File → Nat
  | [] => 0
  | none::v =>
    let z := Slice.divide v
    Slice.time v+gather r z.1.length+gather r z.2.length
  | some _::v => gather r (v.length+1)

def rank (parent : List Nat) : Fringe.Piece → Nat
  | .empty => 0
  | .leaf x y => (Shape.distinct [x,y]).length
  | .pair _ _ a b => (Shape.junction parent a b).length

def inspectCap (r : Release.State) (B : Nat) := 2*B+2+2*gather r B
def namesCap (r : Release.State) (B : Nat) := 4*gather r B+2

private theorem shorter (xs : List Nat) : (Shape.distinct xs).length ≤ xs.length :=
  (Shape.distinct_nodup xs).length_le_of_subset
    (fun _ m => Shape.distinct_mem.mp m)

theorem inspect (r : Release.State) (B : Nat) (v : File) (parent : List Nat)
    (le : v.length ≤ B) :
    probes r v ≤ inspectCap r B ∧ rank parent (LabelFile.inspect r v) ≤ namesCap r B := by
  cases v with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons k v =>
    rw [List.length_cons] at le
    cases k with
    | some b =>
      have h := (read r B (some b::v) le).1
      simp only [probes,inspectCap,List.length_cons] at h ⊢
      refine ⟨by omega,?_⟩
      simp only [LabelFile.inspect,rank]
      exact Nat.le_trans (shorter _) (show 2 ≤ namesCap r B by unfold namesCap; omega)
    | none =>
      have slices := divided v
      obtain ⟨hl,sl⟩ := read r B (Slice.divide v).1 (by omega)
      obtain ⟨hr,sr⟩ := read r B (Slice.divide v).2 (by omega)
      constructor
      · simp only [probes,Slice.time,inspectCap]
        omega
      · simp only [LabelFile.inspect,rank,Shape.junction]
        refine Nat.le_trans (shorter _) (Nat.le_trans (List.length_filter_le _ _) ?_)
        rw [List.length_append]
        unfold namesCap
        omega

def edit (n t : Nat) := n*(2*t+3)+2

def entry (t : Nat) (d : Book) : Option (List Nat) → Nat
  | none => 0
  | some _ => edit d.keys.length t

def localCost (t : Nat) (d : Book) : Fringe.Piece → Nat
  | .empty => 0
  | .leaf x y =>
    let j := Shape.distinct [x,y]
    Occupy.time j.length t+2*edit (allocate t d j).keys.length t
  | .pair _ _ a b =>
    let j := Shape.junction d.keys a b
    Occupy.time j.length t+edit (allocate t d j).keys.length t

/-- Sum the evaluation limits in the invoked procedures. This is
an allowance even when a subroutine halts before consuming its fuel. -/
def bill : State → Nat
  | .work (.scan r _ _ (j::_)) => probes r j.tape
  | .work (.emit r _ t _ (j::_)) =>
    probes r j.tape+entry t j.book j.add+localCost t j.book (LabelFile.inspect r j.tape)
  | _ => 0

def credit (t : Nat) : List Task → Nat
  | [] => 0
  | j::js => entry t j.book j.add+credit t js

def saved : State → Nat
  | .work (.emit _ _ t _ jobs) => credit t jobs
  | _ => 0

def per (r : Release.State) (B : Nat) :=
  let u := namesCap r B
  inspectCap r B+Occupy.time u u+3*edit u u

def Good (r : Release.State) (B : Nat) : State → Prop
  | .input s _ => s = r
  | .work (.scan s _ h _) => s = r ∧ h ≤ namesCap r B
  | .work (.emit s _ t _ _) => s = r ∧ t ≤ namesCap r B
  | .done .. => True

private theorem limits (t u : Nat) (d : Book) (j : List Nat)
    (ht : t ≤ u) (hj : j.length ≤ u) :
    Occupy.time j.length t ≤ Occupy.time u u ∧ edit (allocate t d j).keys.length t ≤ edit u u := by
  have small : (allocate t d j).keys.length ≤ u := by
    simp only [Directory.allocate]
    split
    · exact hj
    · exact Nat.zero_le _
  have a := Nat.mul_le_mul hj (show 6*t+10 ≤ 6*u+10 by omega)
  have b := Nat.mul_le_mul small (show 2*t+3 ≤ 2*u+3 by omega)
  unfold Occupy.time edit
  omega

theorem amortized {r : Release.State} {B : Nat} {s z : State} (move : step s = some z)
    (ok : Good r B s) (room : pending s ≤ B) :
    Good r B z ∧ bill s+saved z ≤ per r B+saved s := by
  cases s with
  | done => rw [step] at move; contradiction
  | input a o =>
    rw [step] at move
    cases move
    exact ⟨⟨ok,Nat.zero_le _⟩,Nat.zero_le _⟩
  | work job =>
    cases job with
    | scan a o h jobs =>
      obtain ⟨eq,le⟩ := ok
      subst r
      cases jobs with
      | nil =>
        rw [step] at move
        cases move
        exact ⟨⟨rfl,by omega⟩,Nat.zero_le _⟩
      | cons j jobs =>
        obtain ⟨parent,v⟩ := j
        simp only [pending,load] at room
        obtain ⟨hp,hw⟩ := inspect a B v parent (by omega)
        cases e : LabelFile.inspect a v <;>
          simp only [step,e] at move <;> cases move <;>
          (refine ⟨⟨rfl,?_⟩,?_⟩ <;> simp only [e,rank,bill,saved,per] at hw ⊢ <;> omega)
    | emit a o t f jobs =>
      obtain ⟨eq,le⟩ := ok
      subst r
      cases jobs with
      | nil =>
        rw [step] at move
        cases move
        exact ⟨trivial,Nat.zero_le _⟩
      | cons j jobs =>
        obtain ⟨d,v,add⟩ := j
        simp only [pending,load] at room
        obtain ⟨hp,hw⟩ := inspect a B v d.keys (by omega)
        cases e : LabelFile.inspect a v <;> simp only [step,e] at move <;> cases move
        · refine ⟨⟨rfl,le⟩,?_⟩
          simp only [bill,saved,credit,e,localCost,per]
          omega
        · rename_i x y
          rw [e,rank] at hw
          obtain ⟨ha,he⟩ := limits _ _ d (Shape.distinct [x,y]) le hw
          refine ⟨⟨rfl,le⟩,?_⟩
          simp only [bill,saved,credit,e,localCost,per]
          omega
        · rename_i l u x y
          rw [e,rank] at hw
          obtain ⟨ha,he⟩ := limits _ _ d (Shape.junction d.keys x y) le hw
          refine ⟨⟨rfl,le⟩,?_⟩
          simp only [bill,saved,credit,entry,e,localCost,per]
          omega

def spent : Nat → State → Nat
  | 0,_ => 0
  | n+1,s => match step s with
    | some z => bill s+spent n z
    | none => 0

theorem sum {r : Release.State} {n B : Nat} {s z : State} (run : Span step pending B s n z)
    (ok : Good r B s) : spent n s+saved z ≤ n*per r B+saved s := by
  induction run with
  | stop => simp [spent]
  | next room move _ ih =>
    obtain ⟨good,le⟩ := amortized move ok room
    have h := ih good
    simp only [spent,move,Nat.succ_mul]
    omega

def allowance (m p : Nat) :=
  let b := Gathered.length m+1
  let a := LabelFile.budget m p b
  let u := 4*a+2
  (4*m+5)*(2*b+2+2*a+Occupy.time u u+3*edit u u)

theorem total (es : List (Row p w)) (tail : Trial.Word) :
    spent (duration es) (.input (Release.start es tail) (Trim.output es)) ≤ allowance es.length p := by
  let r := Release.start es tail
  let b := Gathered.length es.length+1
  have h := sum (r := r) (pass es tail) rfl
  simp only [saved,Nat.add_zero] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right (per r b) (budget es))

end URMBitRun.Graph.Pending.Fuel

#print axioms URMBitRun.Graph.Pending.Fuel.divided
#print axioms URMBitRun.Graph.Pending.Fuel.read
#print axioms URMBitRun.Graph.Pending.Fuel.inspect
#print axioms URMBitRun.Graph.Pending.Fuel.amortized
#print axioms URMBitRun.Graph.Pending.Fuel.sum
#print axioms URMBitRun.Graph.Pending.Fuel.total
