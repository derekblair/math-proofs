import MathProofs.PolyspacePoset.Chosen

/-! Indexed bits. A program can read the input only at named bit addresses.
Every assignment writes one bit. The only data-dependent control transfer
tests one stored bit. The observations record the addresses actually read
as well as those written. The store outside the observed extent is irrelevant. -/

namespace PolyspacePoset.Store

abbrev Memory := ℕ → Bool

inductive Gate where
  | lit (v : Bool)
  | load (src : ℕ)
  | nand (x y : ℕ)

def Gate.high : Gate → ℕ
  | .lit _ => 0
  | .load x => x+1
  | .nand x y => max (x+1) (y+1)

def Gate.read (m : Memory) : Gate → Bool
  | .lit b => b
  | .load x => m x
  | .nand x y => !(m x && m y)

def store (m : Memory) (dst : ℕ) (b : Bool) : Memory :=
  fun i => if i = dst then b else m i

inductive Code where
  | done
  | set (dst : ℕ) (op : Gate)
  | seq (first second : Code)
  | branch (src : ℕ) (yes no : Code)

structure Report where
  mem : Memory
  ticks : ℕ
  top : ℕ

/-- An instruction takes at most two bit reads, one write and one
Boolean operation. A branch reads one bit. -/
def run : Code → Memory → Report
  | .done,m => ⟨m,0,0⟩
  | .set i g,m => ⟨store m i (g.read m),1,max (i+1) g.high⟩
  | .seq p q,m =>
    let a := run p m
    let b := run q a.mem
    ⟨b.mem,a.ticks+b.ticks,max a.top b.top⟩
  | .branch i p q,m =>
    let a := if m i then run p m else run q m
    ⟨a.mem,1+a.ticks,max (i+1) a.top⟩

def Agree (k : ℕ) (m r : Memory) := ∀ i, i < k → m i = r i

variable {k l : ℕ} {m r s : Memory}

theorem Agree.refl (k : ℕ) (m : Memory) : Agree k m m := fun _ _ => rfl

theorem Agree.less (h : Agree k m r) (a : l ≤ k) : Agree l m r :=
  fun i hi => h i (hi.trans_le a)

theorem Agree.trans (h : Agree k m r) (g : Agree k r s) : Agree k m s :=
  fun i hi => (h i hi).trans (g i hi)

theorem Agree.gate (h : Agree k m r) {g : Gate} (a : g.high ≤ k) :
    g.read m = g.read r := by
  cases g with
  | lit => rfl
  | load i => exact h i a
  | nand i j =>
    change max (i+1) (j+1) ≤ k at a
    simp only [Gate.read,h i (by omega),h j (by omega)]

/-- The suffix at and above the observed bound is unchanged. -/
theorem untouched (p : Code) (m : Memory) (i : ℕ) (hi : (run p m).top ≤ i) :
    (run p m).mem i = m i := by
  induction p generalizing m with
  | done => rfl
  | set d g =>
    change max (d+1) g.high ≤ i at hi
    exact ite_eq_right (by omega : i ≠ d)
  | seq p q u v =>
    obtain ⟨a,b⟩ := max_le_iff.mp hi
    exact (v _ b).trans (u _ a)
  | branch d p q u v =>
    cases h : m d <;> simp only [run,h,Bool.false_eq_true,ite_false,ite_true,max_le_iff] at hi ⊢
    · exact v _ hi.2
    · exact u _ hi.2

/-- Truncating to the initial k bits preserves the entire execution
including control flow, resource observations and all returned bits. -/
theorem restrict_run (p : Code) (h : Agree k m r) (a : (run p m).top ≤ k) :
    (run p m).ticks = (run p r).ticks ∧ (run p m).top = (run p r).top ∧
      Agree k (run p m).mem (run p r).mem := by
  induction p generalizing m r with
  | done => exact ⟨rfl,rfl,h⟩
  | set i g =>
    refine ⟨rfl,rfl,fun j hj => ?_⟩
    simp only [run,store,h.gate (max_le_iff.mp a).2,h j hj]
  | seq p q u v =>
    obtain ⟨b,c⟩ := max_le_iff.mp a
    obtain ⟨t,s,e⟩ := u h b
    obtain ⟨w,z,f⟩ := v e c
    exact ⟨congrArg₂ Nat.add t w,congrArg₂ max s z,f⟩
  | branch d p q u v =>
    have e := h d (max_le_iff.mp a).1
    cases b : r d <;> simp only [run,e,b,Bool.false_eq_true,ite_false,ite_true,max_le_iff] at a ⊢
    · obtain ⟨t,s,g⟩ := v h a.2
      exact ⟨congrArg (1 + ·) t,congrArg (max (d+1)) s,g⟩
    · obtain ⟨t,s,g⟩ := u h a.2
      exact ⟨congrArg (1 + ·) t,congrArg (max (d+1)) s,g⟩

def bounded (cap : ℕ) (p : Code) (m : Fin cap → Bool) : Option ((Fin cap → Bool) × ℕ) :=
  let r := run p (fun i => if h : i < cap then m ⟨i,h⟩ else false)
  if r.top ≤ cap then some (fun i => r.mem i.val,r.ticks) else none

theorem bounded_ok (p : Code) (m : Memory) (a : (run p m).top ≤ k) :
    bounded k p (fun i => m i.val) = some (fun i => (run p m).mem i.val,(run p m).ticks) := by
  let r : Memory := fun i => if i < k then m i else false
  obtain ⟨t,s,e⟩ := restrict_run p (m := m) (r := r) (k := k)
    (fun i hi => (ite_eq_left hi).symm) a
  have g : (fun i : Fin k => (run p m).mem i.val) = fun i => (run p r).mem i.val :=
    funext fun i => e _ i.isLt
  unfold bounded
  simp only [dite_eq_ite]
  rw [g,t,ite_eq_left (s ▸ a : (run p r).top ≤ k)]

end PolyspacePoset.Store
