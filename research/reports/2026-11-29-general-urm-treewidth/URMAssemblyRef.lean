import URMStaticSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open URMChoice

/-- The compiler numbers results from the start. Only the conversion to
a typed operand uses the distance from the end of the current prefix. -/
inductive Source (V : Type) (m : ℕ) where
  | off
  | fixed (v : Value (Word m))
  | take (e : Sym2 V) (c : Word m)
  | reg (i : ℕ)

structure Book (V : Type) (n m : ℕ) where
  length : ℕ
  code : Code V n m length

variable {V : Type} {n m : ℕ}

def Book.start : Book V n m := ⟨0,.empty⟩

def Book.write (s : Book V n m) (op : Op V n m s.length) : Book V n m :=
  ⟨s.length+1,.push s.code op⟩

def valid (k : ℕ) : Source V m → Prop
  | .reg i => i < k
  | _ => True

def link (n k : ℕ) : Source V m → Pin V n m k
  | .off => .literal ⟨false,loadValue n (0,0)⟩
  | .fixed v => .literal ⟨true,loadValue n v⟩
  | .take e c => .edge e (encode m c)
  | .reg i =>
    if h : i < k then .reg ⟨k - (i+1),by omega⟩
    else .literal ⟨false,loadValue n (0,0)⟩

theorem link_next (n k : ℕ) (x : Source V m) (h : valid k x) :
    link n (k+1) x = shift (link n k x) := by
  cases x with
  | reg i =>
    change i < k at h
    simp only [link,dif_pos h,dif_pos (Nat.lt_succ_of_lt h),shift]
    apply congrArg Pin.reg
    apply Fin.ext
    simp only [Fin.val_succ]
    omega
  | _ => rfl

theorem link_latest (n k : ℕ) :
    link (V := V) (m := m) n (k+1) (.reg k) = .reg 0 := by
  simp only [link,dif_pos (Nat.lt_succ_self k)]
  apply congrArg Pin.reg
  exact Fin.ext (Nat.sub_self _)

/-- A bound rules out the fallback in link. The equation holds even
on arbitrary bit patterns, before any graph or score hypotheses. -/
def Holds (s : Book V n m) (x : Source V m) (z : Term V m) : Prop :=
  valid s.length x ∧ ∀ p : Ports V n,
    sample p (execute p s.code).value (link n s.length x) = run p z

def Keeps (s t : Book V n m) : Prop :=
  ∀ ⦃x z⦄, Holds s x z → Holds t x z

variable {s t u : Book V n m}

theorem Keeps.refl (s : Book V n m) : Keeps s s := fun _ _ h => h

theorem Keeps.trans (h : Keeps s t) (g : Keeps t u) : Keeps s u :=
  fun _ _ a => g (h a)

theorem write_keeps (s : Book V n m) (op : Op V n m s.length) :
    Keeps s (s.write op) := by
  intro x z h
  constructor
  · change valid (s.length+1) x
    cases x with
    | reg i => exact Nat.lt_succ_of_lt h.1
    | _ => trivial
  intro p
  rw [Book.write]
  simp only [execute,link_next n s.length x h.1,sample_shift]
  exact h.2 p

theorem write_holds (s : Book V n m) (op : Op V n m s.length) (z : Term V m)
    (eq : ∀ p : Ports V n, (issue p (execute p s.code).value op).value = run p z) :
    Holds (s.write op) (.reg s.length) z := by
  refine ⟨Nat.lt_succ_self _,fun p => ?_⟩
  simp only [Book.write,link_latest,sample,execute,Fin.cases_zero,eq]

theorem write_mul {a b : Source V m} {x y : Term V m} (h : Holds s a x) (g : Holds s b y) :
    Holds (s.write (.mul (link n s.length a) (link n s.length b)))
      (.reg s.length) (.mul x y) := by
  apply write_holds
  intro p
  simp only [issue,h.2 p,g.2 p,run]

theorem write_alt {a b : Source V m} {x y : Term V m} (h : Holds s a x) (g : Holds s b y) :
    Holds (s.write (.alt (link n s.length a) (link n s.length b)))
      (.reg s.length) (.alt x y) := by
  apply write_holds
  intro p
  simp only [issue,h.2 p,g.2 p,run]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.link_next
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.link_latest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.Keeps.refl
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.Keeps.trans
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.write_keeps
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.write_holds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.write_mul
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.write_alt
