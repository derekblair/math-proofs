import MathProofs.ATSPCore.CellMachine
import MathProofs.ATSPCore.Boolean

/-! Run a Boolean instruction list on cells. Register `t` is the cell `reg t`,
numbered in the order of evaluation, so an operand that counts back from the
newest register names a fixed cell. Each instruction is one gate and each
output copy one more, the charge of `fire`. -/
namespace ATSPCore.Cells
open Circuit

variable {A I O : Type}

/-- The cell read by an operand when `t` registers exist. -/
def pinCell (zero : A) (inp : I → A) (reg : ℕ → A) (t : ℕ) : Pin I → A
  | .low => zero
  | .input i => inp i
  | .localBit i => if i < t then reg (t-1-i) else zero

/-- One gate per instruction. The tail runs first, as in `execute`. -/
def tapeCmd (zero : A) (inp : I → A) (reg : ℕ → A) : List (Instruction I) → Cmd A
  | [] => .nop
  | i::l => .seq (tapeCmd zero inp reg l)
      (.gate i.table (pinCell zero inp reg l.length i.a) (pinCell zero inp reg l.length i.b)
        (reg l.length))

/-- Evaluate a net, then copy its outputs in the order `outs`. -/
def netCmd (zero : A) (inp : I → A) (reg : ℕ → A) (c : Net I O) (outs : List O)
    (cell : O → A) : Cmd A :=
  .seq (tapeCmd zero inp reg c.ops)
    (each outs fun o => copy (pinCell zero inp reg c.ops.length (c.read o)) (cell o))

lemma size_tape (zero : A) (inp : I → A) (reg : ℕ → A) (l : List (Instruction I)) :
    (tapeCmd zero inp reg l).size = 2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [tapeCmd,Cmd.size,ih,List.length_cons]; omega

lemma into_tape {zero : A} {inp : I → A} {reg : ℕ → A} {Q : A → Prop} (h : ∀ t, Q (reg t))
    (l : List (Instruction I)) : (tapeCmd zero inp reg l).Into Q := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨ih,h _⟩

lemma into_net {zero : A} {inp : I → A} {reg : ℕ → A} {Q : A → Prop} {c : Net I O}
    {outs : List O} {cell : O → A} (h : ∀ t, Q (reg t)) (hc : ∀ o, Q (cell o)) :
    (netCmd zero inp reg c outs cell).Into Q :=
  ⟨into_tape h _,into_each.mpr fun o _ => hc o⟩

lemma uses_pin {zero : A} {inp : I → A} {reg : ℕ → A} {Q : A → Prop} {t : ℕ} (hz : Q zero)
    (hi : ∀ i, Q (inp i)) (hr : ∀ u < t, Q (reg u)) (p : Pin I) :
    Q (pinCell zero inp reg t p) := by
  cases p with
  | low => exact hz
  | input i => exact hi i
  | localBit i =>
    by_cases h : i < t
    · simp only [pinCell,h,ite_true]
      exact hr _ (by omega)
    simpa [pinCell,h] using hz

lemma uses_tape {zero : A} {inp : I → A} {reg : ℕ → A} {Q : A → Prop} (hz : Q zero)
    (hi : ∀ i, Q (inp i)) (l : List (Instruction I)) (hr : ∀ u < l.length, Q (reg u)) :
    (tapeCmd zero inp reg l).Uses Q := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    have hr' : ∀ u < l.length, Q (reg u) := fun u hu => hr u (by simp; omega)
    exact ⟨ih hr',uses_pin hz hi hr' _,uses_pin hz hi hr' _,hr _ (by simp)⟩

lemma uses_net {zero : A} {inp : I → A} {reg : ℕ → A} {Q : A → Prop} {c : Net I O}
    {outs : List O} {cell : O → A} (hz : Q zero) (hi : ∀ i, Q (inp i))
    (hr : ∀ u < c.ops.length, Q (reg u)) (hc : ∀ o, Q (cell o)) :
    (netCmd zero inp reg c outs cell).Uses Q := by
  refine ⟨uses_tape hz hi _ hr,uses_each.mpr fun o _ => ?_⟩
  have := uses_pin hz hi hr (c.read o)
  exact ⟨this,this,hc o⟩

lemma pin_cases (zero : A) (inp : I → A) (reg : ℕ → A) (t : ℕ) (p : Pin I) :
    pinCell zero inp reg t p = zero ∨ (∃ i, pinCell zero inp reg t p = inp i) ∨
      ∃ u < t, pinCell zero inp reg t p = reg u := by
  cases p with
  | low => exact .inl rfl
  | input i => exact .inr (.inl ⟨i,rfl⟩)
  | localBit i =>
    by_cases h : i < t
    · exact .inr (.inr ⟨t-1-i,by omega,by simp [pinCell,h]⟩)
    exact .inl (by simp [pinCell,h])

variable [DecidableEq A]

/-- Registers are distinct from each other, the zero cell and the inputs. -/
structure Wiring (zero : A) (inp : I → A) (reg : ℕ → A) : Prop where
  zero : ∀ t, reg t ≠ zero
  input : ∀ t i, reg t ≠ inp i
  inj : ∀ t u, reg t = reg u → t = u

lemma mem_writes_tape {zero : A} {inp : I → A} {reg : ℕ → A} {l : List (Instruction I)} {z : A}
    (h : z ∈ (tapeCmd zero inp reg l).writes) : ∃ t < l.length, z = reg t := by
  induction l with
  | nil => simp [tapeCmd,Cmd.writes] at h
  | cons i l ih =>
    simp only [tapeCmd,Cmd.writes,Finset.mem_union,Finset.mem_singleton] at h
    rcases h with h|h
    · obtain ⟨t,ht,e⟩ := ih h
      exact ⟨t,by simp; omega,e⟩
    exact ⟨l.length,by simp,h⟩

lemma mem_writes_net {zero : A} {inp : I → A} {reg : ℕ → A} {c : Net I O} {outs : List O}
    {cell : O → A} {z : A} (h : z ∈ (netCmd zero inp reg c outs cell).writes) :
    (∃ t < c.ops.length, z = reg t) ∨ ∃ o ∈ outs, z = cell o := by
  simp only [netCmd,Cmd.writes,Finset.mem_union] at h
  rcases h with h|h
  · exact .inl (mem_writes_tape h)
  obtain ⟨o,ho,e⟩ := mem_writes_each.mp h
  exact .inr ⟨o,ho,by simpa [copy,Cmd.writes] using e⟩

theorem tape_run {zero : A} {inp : I → A} {reg : ℕ → A} (w : Wiring zero inp reg)
    (l : List (Instruction I)) (s : Store A) (h0 : s zero = false) :
    let x := fun i => s (inp i)
    ∃ s', Runs (tapeCmd zero inp reg l) s s' l.length ∧
      (∀ p : Pin I, s' (pinCell zero inp reg l.length p) = p.get x (execute x l)) ∧
      ∀ z, (∀ t < l.length, reg t ≠ z) → s' z = s z := by
  intro x
  induction l with
  | nil =>
    refine ⟨s,.nop s,?_,fun _ _ => rfl⟩
    intro p
    cases p with
    | low => exact h0
    | input i => rfl
    | localBit i => simp [pinCell,Pin.get,execute,h0]
  | cons ins l ih =>
    obtain ⟨s₁,run,get,keep⟩ := ih
    have len : (execute x l).length = l.length := registers x l
    let v := ins.table (s₁ (pinCell zero inp reg l.length ins.a))
      (s₁ (pinCell zero inp reg l.length ins.b))
    have hv : v = ins.table (ins.a.get x (execute x l)) (ins.b.get x (execute x l)) := by
      simp only [v,get]
    have z₁ : s₁ zero = false := (keep zero fun t _ => w.zero t).trans h0
    refine ⟨Function.update s₁ (reg l.length) v,run.seq (Runs.gate _ _ _ _ s₁),?_,?_⟩
    · intro p
      change _ = p.get x (ins.table (ins.a.get x (execute x l)) (ins.b.get x (execute x l)) ::
        execute x l)
      cases p with
      | low =>
        change Function.update s₁ (reg l.length) v zero = false
        rw [Function.update_of_ne (w.zero _).symm,z₁]
      | input i =>
        change Function.update s₁ (reg l.length) v (inp i) = s (inp i)
        rw [Function.update_of_ne (w.input _ i).symm,keep (inp i) fun t _ => w.input t i]
      | localBit i =>
        show Function.update s₁ (reg l.length) v
            (if i < l.length + 1 then reg (l.length + 1 - 1 - i) else zero) =
          ((ins.table (ins.a.get x (execute x l)) (ins.b.get x (execute x l)) ::
            execute x l)[i]?).getD false
        cases i with
        | zero =>
          rw [ite_eq_left (show 0 < l.length + 1 by omega),
            show l.length + 1 - 1 - 0 = l.length by omega,Function.update_self,hv,
            List.getElem?_cons_zero,Option.getD_some]
        | succ i =>
          by_cases hi : i < l.length
          · have g := get (.localBit i)
            have e₁ : pinCell zero inp reg l.length (.localBit i) = reg (l.length - 1 - i) :=
              ite_eq_left hi
            have ne : reg (l.length - 1 - i) ≠ reg l.length := fun h => by
              have := w.inj _ _ h
              omega
            calc Function.update s₁ (reg l.length) v
                  (if i + 1 < l.length + 1 then reg (l.length + 1 - 1 - (i + 1)) else zero)
                = Function.update s₁ (reg l.length) v (reg (l.length - 1 - i)) := by
                  rw [ite_eq_left (show i + 1 < l.length + 1 by omega),
                    show l.length + 1 - 1 - (i + 1) = l.length - 1 - i by omega]
              _ = s₁ (pinCell zero inp reg l.length (.localBit i)) := by
                  rw [Function.update_of_ne ne,e₁]
              _ = _ := g
          rw [ite_eq_right (show ¬ (i + 1 < l.length + 1) by omega),
            Function.update_of_ne (w.zero _).symm,z₁,List.getElem?_cons_succ,
            List.getElem?_eq_none (show (execute x l).length ≤ i by omega),Option.getD_none]
    intro z hz
    rw [Function.update_of_ne (hz l.length (by simp)).symm]
    exact keep z fun t ht => hz t (by simp; omega)

/-- The outputs are the net's values, after one gate per instruction and per output. -/
theorem net_run {zero : A} {inp : I → A} {reg : ℕ → A} (w : Wiring zero inp reg)
    (c : Net I O) (outs : List O) (cell : O → A) (nd : outs.Nodup)
    (ci : ∀ o o', cell o = cell o' → o = o') (cr : ∀ o t, cell o ≠ reg t)
    (cz : ∀ o, cell o ≠ zero) (cin : ∀ o i, cell o ≠ inp i) (s : Store A) (h0 : s zero = false) :
    let x := fun i => s (inp i)
    ∃ s', Runs (netCmd zero inp reg c outs cell) s s' (c.ops.length+outs.length) ∧
      (∀ o ∈ outs, s' (cell o) = c.run x o) ∧
      ∀ z, (∀ t < c.ops.length, reg t ≠ z) → (∀ o ∈ outs, cell o ≠ z) → s' z = s z := by
  intro x
  obtain ⟨s₁,run,get,keep⟩ := tape_run w c.ops s h0
  let pin := fun o => pinCell zero inp reg c.ops.length (c.read o)
  have off (o : O) (q : O) : cell o ≠ pin q := by
    show cell o ≠ pinCell zero inp reg c.ops.length (c.read q)
    rcases pin_cases zero inp reg c.ops.length (c.read q) with h|⟨i,h⟩|⟨u,_,h⟩ <;> rw [h]
    · exact cz o
    · exact cin o i
    exact cr o u
  obtain ⟨s',run',val,far⟩ := each_gates outs (fun _ => fun a _ => a) pin pin cell nd
    (fun o _ q _ ne => ⟨fun h => ne (ci o q h),off o q,off o q⟩) s₁
  refine ⟨s',run.seq run',?_,?_⟩
  · intro o ho
    rw [val o ho]
    exact get (c.read o)
  intro z hr ho
  rw [far z ho]
  exact keep z hr

end ATSPCore.Cells
