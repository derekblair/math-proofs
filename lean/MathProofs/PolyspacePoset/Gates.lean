import MathProofs.PolyspacePoset.Returns

/-! Compile bit formulas to the indexed store. Subexpressions receive
their own result slot. The last Boolean instruction can overwrite the
first operand as both reads precede the write. -/

namespace PolyspacePoset.Store

variable {m r : Memory} {i b t s : ℕ} {p : Code} {xs : List Bool} {g : Gate}

theorem Holds.bit {x : Bool} : Holds m i [x] ↔ m i = x := by
  rw [Holds.cons]
  exact and_iff_left (fun _ h => False.elim (by simp at h))

theorem set_returns (a : g.high ≤ b+1) :
    Returns m b [g.read m] 1 1 (run (.set b g) m) := by
  refine ⟨fun j hj => (ite_eq_right (by omega : j ≠ b)).symm, Holds.bit.mpr (ite_eq_left rfl),
    le_rfl,le_rfl,max_le le_rfl a⟩

theorem Returns.replace (h : Returns m b xs t s (run p m))
    (ha : g.high ≤ b+(s+1)) :
    Returns m b [g.read (run p m).mem] (t+1) (s+1) (run (.seq p (.set b g)) m) := by
  refine ⟨fun j hj => (h.pre j hj).trans (ite_eq_right (by omega : j ≠ b)).symm,
    Holds.bit.mpr (ite_eq_left rfl),Nat.le_add_left ..,Nat.add_le_add_right h.steps _,
    max_le (h.extent.trans (by omega)) (max_le (by omega) ha)⟩

inductive Formula where
  | const (b : Bool)
  | bit (i : ℕ)
  | neg (f : Formula)
  | nand (f g : Formula)

namespace Formula

def eval (m : Memory) : Formula → Bool
  | .const v => v
  | .bit i => m i
  | .neg f => !(f.eval m)
  | .nand f g => !(f.eval m && g.eval m)

def size : Formula → ℕ
  | .const _ | .bit _ => 1
  | .neg f => f.size + 1
  | .nand f g => f.size + g.size + 1

def limit : Formula → ℕ
  | .const _ => 0
  | .bit i => i+1
  | .neg f => f.limit
  | .nand f g => max f.limit g.limit

def emit (b : ℕ) : Formula → Code
  | .const v => .set b (.lit v)
  | .bit i => .set b (.load i)
  | .neg f => .seq (f.emit b) (.set b (.nand b b))
  | .nand f g => .seq (.seq (f.emit b) (g.emit (b+1))) (.set b (.nand b (b+1)))

theorem positive (f : Formula) : 0 < f.size := by cases f <;> simp [size]

theorem agrees (f : Formula) (h : Agree b m r) (k : f.limit ≤ b) : f.eval m = f.eval r := by
  induction f with
  | const => rfl
  | bit i => exact h i k
  | neg f ih => exact congrArg Bool.not (ih k)
  | nand f g a c =>
    simp only [eval,a (max_le_iff.mp k).1,c (max_le_iff.mp k).2]

theorem emitted (f : Formula) (h : f.limit ≤ b) (m : Memory) :
    Returns m b [f.eval m] f.size f.size (run (f.emit b) m) := by
  induction f generalizing b m with
  | const v => exact set_returns (g := .lit v) (Nat.zero_le _)
  | bit i => exact set_returns (g := .load i) (Nat.le_succ_of_le h)
  | neg f ih =>
    have a := ih h m
    have k := a.replace (g := .nand b b) (by simp [Gate.high])
    simpa only [emit,Gate.read,eval,size,Holds.bit.mp a.out,Bool.and_self] using k
  | nand f g u v =>
    obtain ⟨l,r⟩ := max_le_iff.mp h
    have a := u l m
    have c := v (Nat.le_succ_of_le r) (run (f.emit b) m).mem
    have same := g.agrees a.pre r
    have both := a.pair c
    have hg := g.positive
    have hf := f.positive
    have k := both.replace (g := .nand b (b+1)) (by
      simp only [Gate.high,List.length_singleton]
      omega)
    have x := Holds.bit.mp (a.out.agree c.pre le_rfl)
    have y := Holds.bit.mp c.out
    have ev : (Gate.nand b (b+1)).read (run (.seq (f.emit b) (g.emit (b+1))) m).mem =
        (nand f g).eval m := by simp only [run,Gate.read,x,y,← same,eval]
    rw [ev,List.length_singleton] at k
    exact k.weaken le_rfl (by change max f.size (1+g.size)+1 ≤ f.size+g.size+1; omega)

def conj (a b : Formula) := neg (.nand a b)
def disj (a b : Formula) := nand (.neg a) (.neg b)

@[simp] theorem eval_conj (m : Memory) (a b : Formula) :
    (conj a b).eval m = (a.eval m && b.eval m) := by simp [conj,eval]

@[simp] theorem eval_disj (m : Memory) (a b : Formula) :
    (disj a b).eval m = (a.eval m || b.eval m) := by simp [disj,eval]

end Formula
end PolyspacePoset.Store
