import MathProofs.ATSPCore.Assembler

/-! Serial composition of instruction lists. The second list reads the
first list's outputs as ports. Its instructions are placed above the
first list and its addresses are relocated, so nothing is recomputed.
Ports may also be renamed. All constructions are explicit. -/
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

/-- Pass the outputs of the first list through unchanged. -/
def Net.keep (d : Net (I ⊕ O) P) : Net (I ⊕ O) (O ⊕ P) where
  ops := d.ops
  read := Sum.elim (fun o => .input (.inr o)) d.read
  ok := d.ok
  valid := by
    rintro (o|p)
    · trivial
    exact d.valid p

theorem Net.keep_run (d : Net (I ⊕ O) P) (x : I ⊕ O → Bool) :
    d.keep.run x = Sum.elim (fun o => x (.inr o)) (d.run x) := by
  funext q
  rcases q with o|p <;> rfl

/-- Run `c` then `d`, keeping the outputs of both. -/
def Net.carry (c : Net I O) (d : Net (I ⊕ O) P) : Net I (O ⊕ P) := c.chain d.keep

theorem Net.carry_run (c : Net I O) (d : Net (I ⊕ O) P) (x : I → Bool) :
    (c.carry d).run x = Sum.elim (c.run x) (d.run (Sum.elim x (c.run x))) := by
  funext q
  rw [Net.carry,Net.chain_run,Net.keep_run]
  rcases q with o|p <;> rfl

theorem Net.carry_length (c : Net I O) (d : Net (I ⊕ O) P) :
    (c.carry d).ops.length = d.ops.length + c.ops.length :=
  Net.chain_length c d.keep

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

/-- Iterate a stage that reads the original ports and the previous outputs. -/
def Net.rounds (start : Net I O) (step : Net (I ⊕ O) O) : ℕ → Net I O
  | 0 => start
  | k+1 => (Net.rounds start step k).chain step

theorem Net.rounds_run (start : Net I O) (step : Net (I ⊕ O) O) (x : I → Bool) (k : ℕ) :
    (Net.rounds start step (k+1)).run x = step.run (Sum.elim x ((Net.rounds start step k).run x)) :=
  funext fun _ => Net.chain_run ..

theorem Net.rounds_length (start : Net I O) (step : Net (I ⊕ O) O) (k : ℕ) :
    (Net.rounds start step k).ops.length = start.ops.length + k*step.ops.length := by
  induction k with
  | zero => simp [Net.rounds]
  | succ k ih =>
    rw [Net.rounds,Net.chain_length,ih,Nat.succ_mul]
    omega

/-- The net without instructions. Every output reads the constant pin. -/
def Net.blank : Net I O := ⟨[],fun _ => .low,trivial,fun _ => trivial⟩

@[simp] theorem Net.blank_length : (Net.blank : Net I O).ops.length = 0 := rfl

/-- Fold a list of stages, each reading the original ports and the previous outputs. -/
def Net.fold {α : Type} (step : α → Net (I ⊕ O) O) (start : Net I O) (l : List α) : Net I O :=
  l.foldl (fun c v => c.chain (step v)) start

theorem Net.fold_run {α : Type} (step : α → Net (I ⊕ O) O) (start : Net I O) (l : List α)
    (x : I → Bool) :
    (Net.fold step start l).run x =
      l.foldl (fun y v => (step v).run (Sum.elim x y)) (start.run x) := by
  induction l generalizing start with
  | nil => rfl
  | cons v l ih =>
    change (Net.fold step (start.chain (step v)) l).run x = _
    rw [ih]
    simp only [List.foldl_cons]
    congr 1
    exact funext fun _ => Net.chain_run ..

theorem Net.fold_length {α : Type} {k : ℕ} (step : α → Net (I ⊕ O) O) (start : Net I O)
    (l : List α) (h : ∀ v, (step v).ops.length ≤ k) :
    (Net.fold step start l).ops.length ≤ start.ops.length + l.length*k := by
  induction l generalizing start with
  | nil => simp [Net.fold]
  | cons v l ih =>
    change (Net.fold step (start.chain (step v)) l).ops.length ≤ _
    have e := ih (start.chain (step v))
    rw [Net.chain_length] at e
    have := h v
    simp only [List.length_cons,Nat.succ_mul]
    omega

end ATSPCore.Circuit
