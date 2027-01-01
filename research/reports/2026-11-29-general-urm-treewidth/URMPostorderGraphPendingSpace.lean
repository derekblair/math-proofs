import URMPostorderGraphPendingGrowth

/-!
A closed allowance for the peak at all job boundaries. The job
potential pays for pending file symbols. Repeated parent directories
and child name lists are charged separately at every fork.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pending.Growth
open Fuel (namesCap bill saved per Good)
open URMSeparator
open Trim (File)
variable {p w B n : Nat} {s z : State} {r : Release.State}

def retained (B : Nat) : State → Prop
  | .input _ o | .work (.scan _ o ..) | .work (.emit _ o ..) => o.length ≤ B
  | .done .. => True

def overhead (r : Release.State) (B : Nat) :=
  let u := namesCap r B
  2*B+u+4*(u*(r.p+1))+32

abbrev cost := RouteFields.charge traversal

private theorem divide (r : Release.State) (B : Nat) (v : File) (a b : List Nat)
    (l u : File) (eq : LabelFile.inspect r v = .pair l u a b) (le : v.length ≤ B) :
    l.length+u.length ≤ v.length ∧ a.length ≤ namesCap r B ∧ b.length ≤ namesCap r B := by
  cases v with
  | nil => contradiction
  | cons c v =>
    cases c with
    | some => contradiction
    | none =>
      rw [LabelFile.inspect] at eq
      cases eq
      have h := Fuel.divided v
      rw [List.length_cons] at le ⊢
      have hl := (Fuel.read r B (Slice.divide v).1 (by omega)).2
      have hr := (Fuel.read r B (Slice.divide v).2 (by omega)).2
      unfold namesCap
      unfold Slice.divide at h hl hr
      omega

theorem grow (move : step s = some z) (ok : Good r B s) (room : pending s ≤ B)
    (file : retained B s) :
    retained B z ∧ cost z ≤ cost s+overhead r B+6*bill s := by
  cases s with
  | done => contradiction
  | input a o =>
    rw [step] at move
    cases move
    subst_vars
    refine ⟨file,?_⟩
    change o.length ≤ B at file
    simp only [cost,RouteFields.charge,traversal,bits,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,surveySize,List.length_nil,overhead]
    omega
  | work job =>
    cases job with
    | scan a o h js =>
      obtain ⟨eq,le⟩ := ok
      subst r
      change o.length ≤ B at file
      cases js with
      | nil =>
        rw [step] at move
        cases move
        refine ⟨file,?_⟩
        simp only [cost,RouteFields.charge,traversal,bits,overhead,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,taskSize,Write.Fields.size,List.length_nil,Option.getD_none,Nat.zero_add,Nat.zero_mul]
        omega
      | cons j js =>
        obtain ⟨d,v⟩ := j
        simp only [pending,load] at room
        have hw := (Fuel.inspect a B v d (by omega)).2
        cases e : LabelFile.inspect a v <;> simp only [step,e] at move <;> cases move
        · refine ⟨file,?_⟩
          simp only [cost,RouteFields.charge,traversal,bits,List.map_cons,List.sum_cons]
          omega
        · rw [e,Fuel.rank] at hw
          refine ⟨file,?_⟩
          simp only [cost,RouteFields.charge,traversal,bits,List.map_cons,List.sum_cons,overhead]
          omega
        · rw [e,Fuel.rank] at hw
          have mul := Nat.mul_le_mul_right (a.p+1) hw
          have div := (divide a B v _ _ _ _ e (by omega)).1
          refine ⟨file,?_⟩
          simp only [cost,RouteFields.charge,traversal,bits,List.map_cons,List.sum_cons,
            overhead,surveySize]
          omega
    | emit a o t f js =>
      obtain ⟨eq,le⟩ := ok
      subst r
      cases js with
      | nil =>
        rw [step] at move
        cases move
        refine ⟨trivial,?_⟩
        simp only [cost,RouteFields.charge,traversal,bits,Write.Fields.size,
          RouteFields.Descriptor.size]
        omega
      | cons j js =>
        obtain ⟨d,v,add⟩ := j
        simp only [pending,load] at room
        have hw := (Fuel.inspect a B v d.keys (by omega)).2
        have en := entry d t add f
        cases e : LabelFile.inspect a v <;> simp only [step,e] at move <;> cases move
        · refine ⟨file,?_⟩
          simp only [cost,RouteFields.charge,traversal,bits,List.map_cons,List.sum_cons,
            bill,e,Fuel.localCost,overhead,Edits.pair,Write.Fields.size,List.length_cons] at en ⊢
          omega
        · rename_i x y
          have leaf := single t x y d (enter t d add f)
          refine ⟨file,?_⟩
          simp only [cost,RouteFields.charge,traversal,bits,List.map_cons,List.sum_cons,bill,e,overhead]
          omega
        · rename_i l u x y
          rw [e,Fuel.rank] at hw
          let j := Shape.junction d.keys x y
          let b := Directory.allocate t d j
          obtain ⟨div,lx,ly⟩ := divide a B v x y l u e (by omega)
          have keys := Nat.le_trans (book d t j).1 hw
          have lmul := Nat.mul_le_mul_right (a.p+1) (Nat.add_le_add keys lx)
          have rmul := Nat.mul_le_mul_right (a.p+1) (Nat.add_le_add keys ly)
          have rev := (book d t j).2
          have ch := changeSize b t true d.keys (enter t d add f)
          have pair (g : Write.Fields) : (Edits.pair true g).size = g.size+1 := by
            simp only [Edits.pair,Write.Fields.size,List.length_cons]; omega
          refine ⟨file,?_⟩
          simp only [cost,RouteFields.charge,traversal,bits,List.map_cons,List.sum_cons,bill,e,
            Fuel.localCost,overhead,taskSize,Option.getD_some,pair]
          simp only [b,j,Nat.add_mul] at lmul rmul rev ch ⊢
          omega

def unit (r : Release.State) (B : Nat) := overhead r B+6*per r B

theorem bound (run : Span step pending B s n z) (ok : Good r B s) (file : retained B s) :
    peak n s ≤ cost s+6*saved s+n*unit r B := by
  induction run with
  | stop => rw [peak]; unfold cost; omega
  | next room move _ ih =>
    obtain ⟨good,pay⟩ := Fuel.amortized move ok room
    obtain ⟨keep,le⟩ := grow move ok room file
    have := ih good keep
    rw [peak,move,Nat.succ_mul _ (unit r B)]
    change max (cost _) _ ≤ _
    unfold unit at *
    apply Nat.max_le.mpr; constructor <;> omega

theorem storage (es : List (Row p w)) (tail : Trial.Word) :
    let a := Release.start es tail
    let B := Gathered.length es.length+1
    reserve es tail ≤ Release.cells a+2*B+2+(4*es.length+5)*unit a B := by
  intro a B
  have len := (Gathered.prices es).1
  have file : retained B (.input a (Trim.output es)) := by
    change (Trim.output es).length ≤ Gathered.length es.length+1
    omega
  have h := bound (r := a) (pass es tail) rfl file
  have mul := Nat.mul_le_mul_right (unit a B) (budget es)
  refine Nat.le_trans h (Nat.add_le_add ?_ mul)
  simp only [cost,RouteFields.charge,saved,len,B,a]
  omega

end URMBitRun.Graph.Pending.Growth

#print axioms URMBitRun.Graph.Pending.Growth.grow
#print axioms URMBitRun.Graph.Pending.Growth.bound
#print axioms URMBitRun.Graph.Pending.Growth.storage
