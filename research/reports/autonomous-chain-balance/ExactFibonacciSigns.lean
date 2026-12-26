import Std.Tactic

def cmp (p : List Nat) (i j : Nat) : Bool :=
  p[j]!.testBit i
def masks : List Nat := [0,0,0,1,2,15]
def rows : Nat → List Nat → List Nat → List (List Nat)
  | 0, done, rem => if rem.isEmpty then [done] else []
  | f+1, done, rem =>
      rem.flatMap fun x =>
        if rem.all (fun y => !cmp masks y x) then
          rows f (done ++ [x]) (rem.filter (· != x))
        else []
def parts (f : List Nat → Bool) : List Nat :=
  [fun _ => true, fun w => w.head? == some 1, fun w => w.getLast? == some 4,
    fun w => w.head? == some 1 && w.getLast? == some 4].map
    (fun g => ((rows 6 [] (List.range 6)).filter (fun w => f w && g w)).length)
theorem exact_core_totals : parts (fun _ => true) = [42,15,12,3] := by decide
theorem exact_core_pair : parts (fun w => w.idxOf 3 < w.idxOf 4) = [27,7,12,3] := by decide

def step (ab : Int × Int) : Int × Int := (ab.1+2*ab.2,2*ab.1+3*ab.2)
def defect (ab : Int × Int) : Int := ab.1*ab.1+ab.1*ab.2-ab.2*ab.2

theorem step_defect (a b : Int) : defect (step (a,b)) = -defect (a,b) := by
  simp [step, defect]
  grind

def tail : Nat → Int × Int
  | 0 => (0,1)
  | n+1 => step (tail n)

theorem unit_defect (n : Nat) : defect (tail n) = -((-1 : Int)^n) := by
  induction n with
  | zero => decide
  | succ n h =>
    rw [tail]
    calc
      defect (step (tail n)) = -defect (tail n) := by
        exact step_defect (tail n).1 (tail n).2
      _ = -((-1 : Int)^(n+1)) := by
        rw [h, Int.pow_succ]
        omega

theorem core_count_defect (a b : Int) :
    3*(27*b*b+19*a*b+3*a*a)-2*(42*b*b+27*a*b+3*a*a) = 3*defect (a,b) := by
  simp [defect]
  grind

#print axioms exact_core_totals
#print axioms exact_core_pair
#print axioms step_defect
#print axioms unit_defect
#print axioms core_count_defect
