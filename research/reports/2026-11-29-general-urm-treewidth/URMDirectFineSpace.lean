import URMDirectFineRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
variable {α : Type} (f : Ports α)

/-- Pay in advance for the header and the next stop. The word
phase has three cells in reserve for the returning edge code. -/
def reserve : Field → ℕ
  | .single _ => 4
  | .first => 2
  | .second => 3

def held : Need → ℕ
  | .slots w => w.length
  | _ => 0

/-- Include the saved names, the partial field, the moving clock
and both sides of a clock shuttle. Client tapes are separate.
Three credits per unread bit include the bit itself. -/
def space : State α → ℕ
  | .down xs s c _ | .up xs s c _ | .done xs s c _ =>
    s.length + 3*xs.length + c.length
  | .scan h xs s c _ => s.length + 3*xs.length + c.length + reserve h
  | .word _ xs s c d _ => s.length + 3*xs.length + c.length + d.length + 3
  | .pop h xs s c d _ => s.length + 3*xs.length + c.length + d.length + held h
  | .invalid => 0

theorem step_bound (v : State α) :
    space (move f v).2 ≤ space v ∧ (move f v).1 ≤ 15 ∧
      ((move f v).1 = 0 → (move f v).2 = v) := by
  cases v with
  | invalid | done => simp [move,space]
  | down xs s c z =>
    match xs with
    | [] | [false] | [true] | [true,false] | false::false::_ | false::true::_ |
      true::false::_::_ | true::true::_ =>
      simp [move,space,reserve] <;> omega
  | up xs s c z =>
    match s with
    | [] | [false] | [true] | [true,true] | [true,true,true] | false::false::_ |
      false::true::_ | true::false::_ | true::true::false::_ | true::true::true::_::_ =>
      simp [move,space,held] <;> omega
  | scan h xs s c z =>
    match xs with
    | [] | false::_ | true::_ =>
      cases h <;> simp [move,space,nextTag,reserve] <;> omega
  | word a xs s c d z =>
    cases c <;> cases xs <;> cases a <;> simp [move,space] <;> omega
  | pop h xs s c d z =>
    match s with
    | [] | [true] | false::_ | true::_::_ =>
      cases h <;> simp [move,space,held,issue] <;> omega

def pause : ℕ → State α → State α × ℕ
  | 0, s => (s,0)
  | i+1, s =>
    let a := move f s
    let b := pause i a.2
    (b.1,a.1+b.2)

theorem pause_space (v : State α) (i : ℕ) : space (pause f i v).1 ≤ space v := by
  induction i generalizing v with
  | zero => exact le_rfl
  | succ i ih => exact (ih (move f v).2).trans (step_bound f v).1

theorem wait_done (i : ℕ) (xs s c : List Bool) (z : α) :
    pause f i (.done xs s c z) = (.done xs s c z,0) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [pause,move,ih,add_zero]

/-- The local meter at an intermediate observation never exceeds
the path's bill, even when the observation follows completion. -/
theorem prefix_charge {v u : State α} {p : ℕ} (h : Path f v p u) :
    (∀ j, pause f j u = (u,0)) → ∀ i, (pause f i v).2 ≤ p := by
  induction h with
  | refl =>
    intro stop i
    rw [stop i] <;> exact le_rfl
  | @cons v w y a b go tail ih =>
    intro stop i
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      have sub := ih stop i
      simp only [pause,go]
      omega

theorem outline_charge {t k : ℕ} (o : Linker.Producer.Outline (t+1) k)
    (xs : List Bool) (z : α) (i : ℕ) :
    let v := State.down (Linker.Producer.outlineBits o ++ xs) [false,false]
      (Sequential.Serial.Memory.Frame.marks (k+1)) z
    4 + (pause f i v).2 ≤ 19*(Linker.Producer.outlineBits o).length := by
  intro v
  have h : (pause f i v).2 ≤ charge o+6 :=
    prefix_charge f (full_path f o xs z) (fun j => wait_done f j _ _ _ _) i
  have limit := charge_le o
  omega

/-- Time is an external observation. Each nonterminal step spends
at least one unit, so observing for the entire fee suffices. -/
theorem reached {v u : State α} {p : ℕ} (h : Path f v p u) :
    (∀ j, pause f j u = (u,0)) → ∀ i, p ≤ i → pause f i v = (u,p) := by
  induction h with
  | refl => exact fun stop i _ => stop i
  | @cons v w y a b go tail ih =>
    intro stop i le
    by_cases zero : a = 0
    · have same := (step_bound f v).2.2
      rw [go] at same
      have hw : w = v := same zero
      subst w
      rw [zero,zero_add] at le ⊢
      exact ih stop i le
    · cases i with
      | zero => omega
      | succ i =>
        have h' := ih stop i (by omega)
        simp only [pause,go,h']

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.step_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.pause_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.wait_done
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.prefix_charge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.outline_charge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.reached
