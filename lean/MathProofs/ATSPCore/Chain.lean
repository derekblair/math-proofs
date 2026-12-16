import MathProofs.ATSPCore.Relocation

/-! Composition of instruction lists. In serial composition the second
list reads the first list's outputs as ports. Its instructions are
placed above the first list and its addresses are relocated, so nothing
is recomputed. Lists can also run side by side, gain one gate, and have
their ports renamed or their outputs selected. All constructions are
explicit. -/
namespace ATSPCore.Circuit
open Emit
variable {I J O P Q : Type}

/-- Address of a port of the second list for an instruction with `k`
instructions of the second list below it. -/
def movePin (r : O → Pin I) (k : ℕ) : Pin (I ⊕ O) → Pin I
  | .low => .low
  | .input (.inl i) => .input i
  | .input (.inr o) => shiftPin k (r o)
  | .localBit j => .localBit j

def relocate (r : O → Pin I) : List (Instruction (I ⊕ O)) → List (Instruction I)
  | [] => []
  | i :: l => ⟨movePin r l.length i.a,movePin r l.length i.b,i.table⟩ :: relocate r l

lemma relocate_length (r : O → Pin I) (l : List (Instruction (I ⊕ O))) :
    (relocate r l).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [relocate,ih]

lemma movePin_valid {r : O → Pin I} {m k : ℕ} (hr : ∀ o, (r o).valid m)
    {p : Pin (I ⊕ O)} (hp : p.valid k) : (movePin r k p).valid (k+m) := by
  rcases p with _|(i|o)|j
  · trivial
  · trivial
  · exact relocated (hr o)
  · exact Nat.lt_of_lt_of_le hp (Nat.le_add_right ..)

lemma movePin_get {r : O → Pin I} {p : Pin (I ⊕ O)} (x : I → Bool) (t s : List Bool)
    (hp : p.valid t.length) :
    (movePin r t.length p).get x (t++s) = p.get (Sum.elim x fun o => (r o).get x s) t := by
  rcases p with _|(i|o)|j
  · rfl
  · rfl
  · exact older (r o) x t s
  · change (t++s)[j]?.getD false = t[j]?.getD false
    rw [List.getElem?_append_left hp]

lemma relocate_ordered {r : O → Pin I} {c : List (Instruction I)} (hc : ordered c)
    (hr : ∀ o, (r o).valid c.length) {l : List (Instruction (I ⊕ O))} (hl : ordered l) :
    ordered (relocate r l ++ c) := by
  induction l with
  | nil => exact hc
  | cons i l ih =>
    obtain ⟨h,a,b⟩ := hl
    refine ⟨ih h,?_,?_⟩
    · change (movePin r l.length i.a).valid (relocate r l ++ c).length
      rw [List.length_append,relocate_length]
      exact movePin_valid hr a
    · change (movePin r l.length i.b).valid (relocate r l ++ c).length
      rw [List.length_append,relocate_length]
      exact movePin_valid hr b

theorem relocate_exec (x : I → Bool) (r : O → Pin I) (c : List (Instruction I))
    {l : List (Instruction (I ⊕ O))} (hl : ordered l) :
    execute x (relocate r l ++ c) =
      execute (Sum.elim x fun o => (r o).get x (execute x c)) l ++ execute x c := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨h,a,b⟩ := hl
    let y : I ⊕ O → Bool := Sum.elim x fun o => (r o).get x (execute x c)
    have t := registers y l
    change Instruction.run _ x (execute x (relocate r l ++ c)) =
      Instruction.run i y (execute y l) ++ execute x c
    rw [ih h]
    simp only [Instruction.run,List.cons_append]
    rw [← t,movePin_get x _ _ (t ▸ a),movePin_get x _ _ (t ▸ b)]

/-- Run `c`, then `d` on the original ports and the outputs of `c`. -/
def Net.chain (c : Net I O) (d : Net (I ⊕ O) P) : Net I P where
  ops := relocate c.read d.ops ++ c.ops
  read p := movePin c.read d.ops.length (d.read p)
  ok := relocate_ordered c.ok c.valid d.ok
  valid p := by
    rw [List.length_append,relocate_length]
    exact movePin_valid c.valid (d.valid p)

theorem Net.chain_run (c : Net I O) (d : Net (I ⊕ O) P) (x : I → Bool) (p : P) :
    (c.chain d).run x p = d.run (Sum.elim x (c.run x)) p := by
  change (movePin c.read d.ops.length (d.read p)).get x
    (execute x (relocate c.read d.ops ++ c.ops)) = _
  rw [relocate_exec x c.read c.ops d.ok,← registers (Sum.elim x (c.run x)) d.ops]
  exact movePin_get x _ _ ((registers _ d.ops).symm ▸ d.valid p)

theorem Net.chain_length (c : Net I O) (d : Net (I ⊕ O) P) :
    (c.chain d).ops.length = d.ops.length + c.ops.length := by
  simp [Net.chain,relocate_length]

def renamePin (f : I → J) : Pin I → Pin J
  | .low => .low
  | .input i => .input (f i)
  | .localBit j => .localBit j

def renameOp (f : I → J) (i : Instruction I) : Instruction J :=
  ⟨renamePin f i.a,renamePin f i.b,i.table⟩

lemma renamePin_valid (f : I → J) {k : ℕ} {p : Pin I} (h : p.valid k) :
    (renamePin f p).valid k := by
  rcases p with _|i|j
  · trivial
  · trivial
  · exact h

lemma renamePin_get (f : I → J) (x : J → Bool) (r : List Bool) (p : Pin I) :
    (renamePin f p).get x r = p.get (x ∘ f) r := by
  rcases p with _|i|j <;> rfl

lemma rename_ordered (f : I → J) {l : List (Instruction I)} (h : ordered l) :
    ordered (l.map (renameOp f)) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨h,a,b⟩ := h
    refine ⟨ih h,?_,?_⟩ <;> rw [List.length_map]
    · exact renamePin_valid f a
    · exact renamePin_valid f b

lemma rename_exec (f : I → J) (x : J → Bool) (l : List (Instruction I)) :
    execute x (l.map (renameOp f)) = execute (x ∘ f) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change Instruction.run _ x (execute x (l.map (renameOp f))) =
      Instruction.run i (x ∘ f) (execute (x ∘ f) l)
    rw [ih]
    simp only [Instruction.run,renameOp,renamePin_get]

/-- Read the ports of `c` through a renaming. -/
def Net.rename (f : I → J) (c : Net I O) : Net J O where
  ops := c.ops.map (renameOp f)
  read o := renamePin f (c.read o)
  ok := rename_ordered f c.ok
  valid o := by
    rw [List.length_map]
    exact renamePin_valid f (c.valid o)

theorem Net.rename_run (f : I → J) (c : Net I O) (x : J → Bool) :
    (c.rename f).run x = c.run (x ∘ f) := by
  funext o
  change (renamePin f (c.read o)).get x (execute x (c.ops.map (renameOp f))) = _
  rw [rename_exec,renamePin_get]
  rfl

theorem Net.rename_length (f : I → J) (c : Net I O) :
    (c.rename f).ops.length = c.ops.length := List.length_map ..

/-- Select or duplicate outputs without new instructions. -/
def Net.pick (g : P → O) (c : Net I O) : Net I P :=
  ⟨c.ops,fun p => c.read (g p),c.ok,fun p => c.valid (g p)⟩

theorem Net.pick_run (g : P → O) (c : Net I O) (x : I → Bool) :
    (c.pick g).run x = c.run x ∘ g := rfl

/-- The net without instructions. Every output reads the constant pin. -/
def Net.blank : Net I O := ⟨[],fun _ => .low,trivial,fun _ => trivial⟩

@[simp] theorem Net.blank_length : (Net.blank : Net I O).ops.length = 0 := rfl

/-- Every output reads an input port. There are no instructions. -/
def Net.pass (r : O → I) : Net I O := ⟨[],fun o => .input (r o),trivial,fun _ => trivial⟩

theorem Net.pass_run (r : O → I) (x : I → Bool) : (Net.pass r).run x = x ∘ r := rfl

/-- Run `c` and then `d` on the same ports. Neither reads the other. -/
def Net.pair (c : Net I O) (d : Net I P) : Net I (O ⊕ P) where
  ops := d.ops ++ c.ops
  read := Sum.elim (fun o => shiftPin d.ops.length (c.read o)) d.read
  ok := ordered_append d.ok c.ok
  valid := by
    rintro (o|p)
    · rw [List.length_append]
      exact relocated (c.valid o)
    rw [List.length_append]
    exact Pin.widen (d.valid p) (Nat.le_add_right ..)

theorem Net.pair_run (c : Net I O) (d : Net I P) (x : I → Bool) :
    (c.pair d).run x = Sum.elim (c.run x) (d.run x) := by
  funext q
  rcases q with o|p
  · exact Emit.keep (c.read o) x d.ops c.ops
  change (d.read p).get x (execute x (d.ops ++ c.ops)) = (d.read p).get x (execute x d.ops)
  rw [execute_append x d.ok]
  exact Pin.front x _ ((registers x d.ops).symm ▸ d.valid p)

theorem Net.pair_length (c : Net I O) (d : Net I P) :
    (c.pair d).ops.length = d.ops.length + c.ops.length := List.length_append ..

/-- Add one instruction reading two outputs of `c`. -/
def Net.gate (f : Bool → Bool → Bool) (c : Net I O) (a b : O) : Net I Unit where
  ops := ⟨c.read a,c.read b,f⟩ :: c.ops
  read _ := .localBit 0
  ok := ⟨c.ok,c.valid a,c.valid b⟩
  valid _ := Nat.zero_lt_succ _

theorem Net.gate_run (f : Bool → Bool → Bool) (c : Net I O) (a b : O) (x : I → Bool) (u : Unit) :
    (c.gate f a b).run x u = f (c.run x a) (c.run x b) := rfl

theorem Net.gate_length (f : Bool → Bool → Bool) (c : Net I O) (a b : O) :
    (c.gate f a b).ops.length = c.ops.length+1 := rfl

/-- One instruction holding a constant. -/
def Net.const (t : Bool) : Net I Unit := (Net.blank : Net I Unit).gate (fun _ _ => t) () ()

theorem Net.const_run (t : Bool) (x : I → Bool) (u : Unit) : (Net.const t).run x u = t := rfl

theorem Net.const_length (t : Bool) : (Net.const t : Net I Unit).ops.length = 1 := rfl

/-- Place a single-output list on top and route the output `o` to it. -/
def Net.extend [DecidableEq O] (c : Net I O) (o : O) (d : Net I Unit) : Net I O :=
  (c.pair d).pick fun j => if j = o then .inr () else .inl j

theorem Net.extend_run [DecidableEq O] (c : Net I O) (o : O) (d : Net I Unit) (x : I → Bool)
    (j : O) : (c.extend o d).run x j = if j = o then d.run x () else c.run x j := by
  rw [Net.extend,Net.pick_run,Net.pair_run]
  by_cases h : j = o <;> simp [h]

theorem Net.extend_length [DecidableEq O] (c : Net I O) (o : O) (d : Net I Unit) :
    (c.extend o d).ops.length = d.ops.length + c.ops.length := Net.pair_length ..

end ATSPCore.Circuit
