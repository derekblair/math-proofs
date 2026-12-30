import URMPostorderTrialPass

/-!
Reading a trial address. The clock presents H proposal bits followed by
J right and J left bits, all low bit first. Natural fields in the gate
are three unary stacks. The stored word fields are individual bit stacks.
Only the specifications inspect list lengths, split lists or use arithmetic.
-/
namespace URMBitRun.Trial

structure Fields where
  proposal : Word
  right : Word
  left : Word
  close : Bool
  deriving DecidableEq, Repr

namespace Fields

def bits (f : Fields) := f.proposal.length + f.right.length + f.left.length

def Fits (j h : Nat) (f : Fields) :=
  f.proposal.length = h ∧ f.right.length = j ∧ f.left.length = j

def read (j h : Nat) (w : Word) : Fields :=
  ⟨w.take h,(w.drop h).take j,(w.drop h).drop j,decide (value w = 0)⟩

theorem read_fit {j h : Nat} {w : Word} (len : w.length = j+(j+h)) :
    Fits j h (read j h w) := by
  simp only [Fits,read,List.length_take,List.length_drop]
  omega

private theorem below (w : Word) : value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [value,List.length_cons,Nat.pow_succ,Bool.toNat_false,Bool.toNat_true]
    all_goals omega

private theorem join (xs ys : Word) :
    value (xs ++ ys) = 2^xs.length * value ys + value xs := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    rw [List.cons_append,value,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,
      Nat.mul_assoc,value]
    omega

/-- Agreement with the quotient and remainder indexing used by the grid,
including holes past either operand's end. -/
theorem lookup {A B R : Type} (j h : Nat) (xs : List A) (ys : List B)
    (one : A → B → Nat → Option R) (w : Word) (len : w.length = j+(j+h)) :
    let f := read j h w
    (xs[value f.left]?.bind fun x =>
      ys[value f.right]?.bind fun y => one x y (value f.proposal)) =
      grid j h xs ys one (value w) := by
  intro f
  have fit : Fits j h f := read_fit len
  have concat : f.proposal ++ f.right ++ f.left = w := by
    simp only [f,read,List.append_assoc,List.take_append_drop]
  have len' : (f.proposal ++ f.right).length = h+j := by
    rw [List.length_append,fit.1,fit.2.1]
  have low := below (f.proposal ++ f.right)
  have p := below f.proposal
  rw [len',Nat.pow_add,Nat.mul_comm] at low
  rw [fit.1] at p
  have eq : value w = (2^j * 2^h) * value f.left + value (f.proposal ++ f.right) := by
    rw [← concat,join,len',Nat.pow_add,Nat.mul_comm (2^h)]
  unfold grid atRow
  rw [eq,Nat.mul_add_div (Nat.zero_lt_of_lt low),Nat.div_eq_of_lt low,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt low,join,fit.1]
  simp only [Nat.mul_add_div (Nat.zero_lt_of_lt p),Nat.div_eq_of_lt p,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt p]

/-- The close bit alone decides whether to save the new table. -/
def event {E A B R C : Type} (jobs : Jobs E A B R C) (f : Fields) (s : E × C) : E × C :=
  let row := (jobs.left s.1)[value f.left]?.bind fun x =>
    (jobs.right s.1)[value f.right]?.bind fun y => jobs.branch s.1 x y (value f.proposal)
  let table := match row with
    | some r => jobs.put r s.2
    | none => s.2
  if f.close then (jobs.save s.1 table,jobs.empty) else (s.1,table)

theorem event_eq {E A B R C : Type} (jobs : Jobs E A B R C)
    (j h : Nat) (w : Word) (len : w.length = j+(j+h)) (s : E × C) :
    event jobs (read j h w) s = jobs.event j h (value w) s := by
  unfold event Jobs.event Jobs.add Jobs.proposal
  rw [lookup j h _ _ _ w len]
  simp only [read,decide_eq_true_eq]
  cases grid j h (jobs.left s.1) (jobs.right s.1) (jobs.branch s.1) (value w) <;> rfl

end Fields

/-- Four modes plus one bit for the accumulating zero test. No reading
phase runs while the local worker owns the three delivered fields. -/
inductive Gate where
  | pull (h r l : Nat) (p y x : Word) (z : Bool)
  | push (h r l : Nat) (p y x : Word) (f : Fields)
  | use (h r l : Nat) (f : Fields)
  | drain (h r l : Nat) (f : Fields)
  deriving DecidableEq, Repr

namespace Gate

def ready (j h : Nat) : Gate := .pull h j j [] [] [] true

def cells : Gate → Nat
  | .pull h r l p y x _ => h+r+l+p.length+y.length+x.length+3
  | .push h r l p y x f => h+r+l+p.length+y.length+x.length+f.bits+3
  | .use h r l f | .drain h r l f => h+r+l+f.bits+3

/-- Besides the clock itself, reserve one future copy per unseen bit
and two future cells (copy and width mark) per reversed bit. -/
def reserve : Gate → Nat
  | .pull h r l p y x _ => h+r+l+2*(p.length+y.length+x.length)
  | .push _ _ _ p y x _ => 2*(p.length+y.length+x.length)
  | _ => 0

def step : Word × Gate → Option (Word × Gate)
  | (b::w,.pull (h+1) r l p y x z) => some (w,.pull h r l (b::p) y x (z && !b))
  | (b::w,.pull 0 (r+1) l p y x z) => some (w,.pull 0 r l p (b::y) x (z && !b))
  | (b::w,.pull 0 0 (l+1) p y x z) => some (w,.pull 0 0 l p y (b::x) (z && !b))
  | (w,.pull 0 0 0 p y x z) => some (w,.push 0 0 0 p y x ⟨[],[],[],z⟩)
  | (w,.push h r l p y (b::x) f) =>
      some (b::w,.push h r (l+1) p y x {f with left := b::f.left})
  | (w,.push h r l p (b::y) [] f) =>
      some (b::w,.push h (r+1) l p y [] {f with right := b::f.right})
  | (w,.push h r l (b::p) [] [] f) =>
      some (b::w,.push (h+1) r l p [] [] {f with proposal := b::f.proposal})
  | (w,.push h r l [] [] [] f) => some (w,.use h r l f)
  | _ => none

theorem conserve (s t : Word × Gate) (e : step s = some t) :
    t.1.length + t.2.cells + t.2.reserve ≤ s.1.length + s.2.cells + s.2.reserve := by
  unfold step at e
  split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [cells,reserve,Fields.bits,
    List.length_cons,List.length_nil]; omega)

private theorem zero (b : Bool) (w : Word) :
    decide (value (b::w) = 0) = (!b && decide (value w = 0)) := by
  cases b <;> simp [value,Nat.mul_eq_zero]

private theorem pullP (p tail rev : Word) (j : Nat) (z : Bool) :
    Run step (p ++ tail,.pull p.length j j rev [] [] z) p.length
      (tail,.pull 0 j j (p.reverse ++ rev) [] [] (z && decide (value p = 0))) := by
  induction p generalizing rev z with
  | nil => simp only [value,decide_true,Bool.and_true]; exact .nil _
  | cons b p ih =>
    rw [zero,← Bool.and_assoc,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _ _)

private theorem pullR (y tail p rev : Word) (j : Nat) (z : Bool) :
    Run step (y ++ tail,.pull 0 y.length j p rev [] z) y.length
      (tail,.pull 0 0 j p (y.reverse ++ rev) [] (z && decide (value y = 0))) := by
  induction y generalizing rev z with
  | nil => simp only [value,decide_true,Bool.and_true]; exact .nil _
  | cons b y ih =>
    rw [zero,← Bool.and_assoc,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _ _)

private theorem pullL (x p y rev : Word) (z : Bool) :
    Run step (x,.pull 0 0 x.length p y rev z) x.length
      ([],.pull 0 0 0 p y (x.reverse ++ rev) (z && decide (value x = 0))) := by
  induction x generalizing rev z with
  | nil => simp only [value,decide_true,Bool.and_true]; exact .nil _
  | cons b x ih =>
    rw [zero,← Bool.and_assoc,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _ _)

private theorem pushL (x w p y acc : Word) (n : Nat) (z : Bool) :
    Run step (w,.push 0 0 n p y x ⟨[],[],acc,z⟩) x.length
      (x.reverse ++ w,.push 0 0 (n+x.length) p y [] ⟨[],[],x.reverse ++ acc,z⟩) := by
  induction x generalizing w acc n with
  | nil => exact .nil _
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_assoc,
      List.singleton_append,List.length_cons,show n+(x.length+1) = n+1+x.length by omega]
    exact .next (by rw [step]) (ih _ _ _)

private theorem pushR (y w p x acc : Word) (n j : Nat) (z : Bool) :
    Run step (w,.push 0 n j p y [] ⟨[],acc,x,z⟩) y.length
      (y.reverse ++ w,.push 0 (n+y.length) j p [] [] ⟨[],y.reverse ++ acc,x,z⟩) := by
  induction y generalizing w acc n with
  | nil => exact .nil _
  | cons b y ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_assoc,
      List.singleton_append,List.length_cons,show n+(y.length+1) = n+1+y.length by omega]
    exact .next (by rw [step]) (ih _ _ _)

private theorem pushP (p w y x acc : Word) (n j : Nat) (z : Bool) :
    Run step (w,.push n j j p [] [] ⟨acc,y,x,z⟩) p.length
      (p.reverse ++ w,.push (n+p.length) j j [] [] [] ⟨p.reverse ++ acc,y,x,z⟩) := by
  induction p generalizing w acc n with
  | nil => exact .nil _
  | cons b p ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_assoc,
      List.singleton_append,List.length_cons,show n+(p.length+1) = n+1+p.length by omega]
    exact .next (by rw [step]) (ih _ _ _)

private theorem zero_append (a b : Word) :
    decide (value (a ++ b) = 0) = (decide (value a = 0) && decide (value b = 0)) := by
  induction a with
  | nil => simp [value]
  | cons x a ih => rw [List.cons_append,zero,zero,ih,Bool.and_assoc]

private theorem assemble (p y x : Word) (same : y.length = x.length) :
    Run step (p ++ (y ++ x),ready x.length p.length) (2*(p.length+y.length+x.length)+2)
      (p ++ (y ++ x),.use p.length x.length x.length
        ⟨p,y,x,decide (value (p ++ (y ++ x)) = 0)⟩) := by
  let z := decide (value (p ++ (y ++ x)) = 0)
  have a := pullP p (y ++ x) [] x.length true
  have b := pullR y x p.reverse [] x.length (decide (value p = 0))
  have c := pullL x p.reverse y.reverse [] (decide (value p = 0) && decide (value y = 0))
  simp only [List.append_nil,Bool.true_and,same] at a b c
  have pre := (a.append b).append c
  rw [Bool.and_assoc,← zero_append,← zero_append] at pre
  have d := pushL x.reverse [] p.reverse y.reverse [] 0 z
  have e := pushR y.reverse x p.reverse x [] 0 x.length z
  have g := pushP p.reverse (y ++ x) y x [] 0 x.length z
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil,Nat.zero_add,same] at d e g
  have post := (d.append e).append g
  have turn : Run step ([],.pull 0 0 0 p.reverse y.reverse x.reverse z) 1
      ([],.push 0 0 0 p.reverse y.reverse x.reverse ⟨[],[],[],z⟩) := .one rfl
  have enter : Run step (p ++ (y ++ x),.push p.length x.length x.length [] [] [] ⟨p,y,x,z⟩)
      1 (p ++ (y ++ x),.use p.length x.length x.length ⟨p,y,x,z⟩) := .one (by rw [step])
  rw [show 2*(p.length+y.length+x.length)+2 =
    p.length+x.length+x.length+1+(x.length+x.length+p.length)+1 by omega]
  exact ((pre.append turn).append post).append enter

/-- Exact time, restored word and reusable width stacks for all inputs of
the scheduled width. This includes a zero-width word or subfield. -/
theorem issue {j h : Nat} (w : Word) (len : w.length = j+(j+h)) :
    Run step (w,ready j h) (2*(j+(j+h))+2) (w,.use h j j (Fields.read j h w)) := by
  let f := Fields.read j h w
  have fit : Fields.Fits j h f := Fields.read_fit len
  have concat : f.proposal ++ (f.right ++ f.left) = w := by
    simp only [f,Fields.read,List.take_append_drop]
  have e := assemble f.proposal f.right f.left (fit.2.1.trans fit.2.2.symm)
  rw [concat,fit.1,fit.2.1,fit.2.2,show h+j+j = j+(j+h) by omega] at e
  exact e

theorem peak {j h n : Nat} {w : Word} (len : w.length = j+(j+h)) {t : Word × Gate}
    (r : Run step (w,ready j h) n t) :
    n ≤ 2*(j+(j+h))+2 ∧ t.1.length + t.2.cells ≤ 3*(j+(j+h))+3 := by
  have time := ((issue w len).split (by cases w <;> rfl) r).1
  have space := r.conserve (fun v => v.1.length + v.2.cells + v.2.reserve) conserve
  rw [ready,cells,reserve] at space
  simp only [List.length_nil] at space
  exact ⟨time,by omega⟩

end Gate
end URMBitRun.Trial

#print axioms URMBitRun.Trial.Fields.read_fit
#print axioms URMBitRun.Trial.Fields.lookup
#print axioms URMBitRun.Trial.Fields.event_eq
#print axioms URMBitRun.Trial.Gate.step
#print axioms URMBitRun.Trial.Gate.conserve
#print axioms URMBitRun.Trial.Gate.issue
#print axioms URMBitRun.Trial.Gate.peak
