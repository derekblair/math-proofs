import MathProofs.ATSPCore.CellWriteTree
import MathProofs.ATSPCore.CellDecode

/-! Sharing bodies between the calls of a command. A shared command is a
command whose nodes may also be calls of one of a family of bodies. A call
names its body and, for each parameter, the cell it stands for; the body's
other cells are the command's own. The meaning of a shared command is its inlining: each call is the
body renamed by its binding (`SCmd.inline`), so every statement about the runs,
the steps and the cells of the inlined command applies unchanged. The cell
machine has no call instruction; sharing concerns the code that is stored and
written. A shared command is serialized as two commands: its main command, in
which a call is a loop with bound zero on the flag of its body whose body
copies the cell of each parameter into that parameter (`SCmd.enc`), and its
bodies. The serialization is injective (`SCmd.enc_inj`), so the images
determine the inlined command (`SLaidOut.unique`), and the assembler of
`CellWriteTree` writes each of them (`SLaidOut.assemble`). Its main command has
`(m.inline body).size + m.calls * (2 * |P| + 2) - m.bodyNodes body` nodes
(`SCmd.size_enc`): each body is stored once rather than once per call. -/
namespace ATSPCore.Cells
open Circuit

/-- A command whose calls run shared bodies under a binding of their parameters. -/
inductive SCmd (A ι P : Type)
  | nop
  | gate (f : Bool → Bool → Bool) (a b c : A)
  | seq (p q : SCmd A ι P)
  | test (a : A) (p q : SCmd A ι P)
  | loop (k : ℕ) (a : A) (p : SCmd A ι P)
  | call (i : ι) (ρ : P → A)

variable {A ι P : Type}

lemma Cmd.rename_rename {B C : Type} (f : A → B) (g : B → C) (p : Cmd A) :
    (p.rename f).rename g = p.rename (g ∘ f) := by
  induction p with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [Cmd.rename, ihp, ihq]
  | test a p q ihp ihq => simp only [Cmd.rename, ihp, ihq]; rfl
  | loop k a p ih => simp only [Cmd.rename, ih]; rfl

lemma rename_each {B α : Type} (f : A → B) (l : List α) (g : α → Cmd A) :
    (each l g).rename f = each l fun x => (g x).rename f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [each_cons, Cmd.rename, ih]

/-- `pickCmd` reads its bodies only on its range. -/
lemma pickCmd_congr (row : ℕ → A) {f g : ℕ → Cmd A} :
    ∀ k i, (∀ j, i ≤ j → j ≤ i + k → f j = g j) → pickCmd row f i k = pickCmd row g i k
  | 0, i, h => h i le_rfl (by omega)
  | k+1, i, h => by
      simp only [pickCmd]
      rw [pickCmd_congr row k (i+1) fun j h₁ h₂ => h j (by omega) (by omega), h i le_rfl (by omega)]

namespace SCmd

/-- A command without calls. -/
def ofCmd : Cmd A → SCmd A ι P
  | .nop => .nop
  | .gate f a b c => .gate f a b c
  | .seq p q => .seq (ofCmd p) (ofCmd q)
  | .test a p q => .test a (ofCmd p) (ofCmd q)
  | .loop k a p => .loop k a (ofCmd p)

/-- The binding of a call: each parameter to its cell, each cell of the
command to itself. -/
def bind (ρ : P → A) : P ⊕ A → A := Sum.elim ρ id

/-- The meaning of a shared command: every call is its body under its binding. -/
def inline (body : ι → Cmd (P ⊕ A)) : SCmd A ι P → Cmd A
  | .nop => .nop
  | .gate f a b c => .gate f a b c
  | .seq p q => .seq (p.inline body) (q.inline body)
  | .test a p q => .test a (p.inline body) (q.inline body)
  | .loop k a p => .loop k a (p.inline body)
  | .call i ρ => (body i).rename (bind ρ)

@[simp] lemma inline_ofCmd (body : ι → Cmd (P ⊕ A)) (p : Cmd A) :
    (ofCmd p : SCmd A ι P).inline body = p := by
  induction p with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [ofCmd, inline, ihp, ihq]
  | test a p q ihp ihq => simp only [ofCmd, inline, ihp, ihq]
  | loop k a p ih => simp only [ofCmd, inline, ih]

/-- The number of calls. -/
def calls : SCmd A ι P → ℕ
  | .nop => 0
  | .gate .. => 0
  | .seq p q => p.calls + q.calls
  | .test _ p q => p.calls + q.calls
  | .loop _ _ p => p.calls
  | .call _ _ => 1

/-- The nodes of the bodies of the calls, one body per call. -/
def bodyNodes (body : ι → Cmd (P ⊕ A)) : SCmd A ι P → ℕ
  | .nop => 0
  | .gate .. => 0
  | .seq p q => p.bodyNodes body + q.bodyNodes body
  | .test _ p q => p.bodyNodes body + q.bodyNodes body
  | .loop _ _ p => p.bodyNodes body
  | .call i _ => (body i).size

/-- With one body, the nodes of the bodies of the calls are its nodes once per call. -/
lemma bodyNodes_const (b : Cmd (P ⊕ A)) (m : SCmd A ι P) :
    m.bodyNodes (fun _ => b) = m.calls * b.size := by
  induction m with
  | nop => simp [bodyNodes, calls]
  | gate => simp [bodyNodes, calls]
  | seq p q ihp ihq => simp only [bodyNodes, calls, ihp, ihq, Nat.add_mul]
  | test a p q ihp ihq => simp only [bodyNodes, calls, ihp, ihq, Nat.add_mul]
  | loop k a p ih => simp only [bodyNodes, calls, ih]
  | call i ρ => simp [bodyNodes, calls]

@[simp] lemma calls_ofCmd (p : Cmd A) : (ofCmd p : SCmd A ι P).calls = 0 := by
  induction p with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [ofCmd, calls, ihp, ihq]
  | test a p q ihp ihq => simp only [ofCmd, calls, ihp, ihq]
  | loop k a p ih => simp only [ofCmd, calls, ih]

/-- The stored form of a call of body `i`: a loop with bound zero on the flag
of `i`, copying the cell of each parameter, in the order `ps`, into that
parameter. -/
def callCode (ps : List P) (i : ι) (ρ : P → A) : Cmd (A ⊕ (ι ⊕ P)) :=
  .loop 0 (.inr (.inl i)) (each ps fun x => copy (.inl (ρ x)) (.inr (.inr x)))

/-- The main command of a shared command, with each call in its stored form. -/
def enc (ps : List P) : SCmd A ι P → Cmd (A ⊕ (ι ⊕ P))
  | .nop => .nop
  | .gate f a b c => .gate f (.inl a) (.inl b) (.inl c)
  | .seq p q => .seq (enc ps p) (enc ps q)
  | .test a p q => .test (.inl a) (enc ps p) (enc ps q)
  | .loop k a p => .loop k (.inl a) (enc ps p)
  | .call i ρ => callCode ps i ρ

@[simp] lemma enc_ofCmd (ps : List P) (p : Cmd A) :
    (ofCmd p : SCmd A ι P).enc ps = p.rename Sum.inl := by
  induction p with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [ofCmd, enc, ihp, ihq, Cmd.rename]
  | test a p q ihp ihq => simp only [ofCmd, enc, ihp, ihq, Cmd.rename]
  | loop k a p ih => simp only [ofCmd, enc, ih, Cmd.rename]

lemma callCode_inj {ps : List P} {i i' : ι} {ρ ρ' : P → A}
    (h : callCode ps i ρ = callCode ps i' ρ') : i = i' ∧ ∀ x ∈ ps, ρ x = ρ' x := by
  simp only [callCode, Cmd.loop.injEq, Sum.inr.injEq, Sum.inl.injEq, true_and] at h
  refine ⟨h.1, ?_⟩
  replace h := h.2
  induction ps with
  | nil => simp
  | cons y l ih =>
      simp only [each_cons, copy, Cmd.seq.injEq, Cmd.gate.injEq, Sum.inl.injEq] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1.2.1
      · exact ih h.2 x hx

/-- The stored form determines the shared command when `ps` lists every parameter. -/
theorem enc_inj {ps : List P} (hps : ∀ x, x ∈ ps) :
    ∀ {m m' : SCmd A ι P}, m.enc ps = m'.enc ps → m = m' := by
  intro m
  induction m with
  | nop => intro m' h; cases m' <;> simp_all [enc, callCode]
  | gate f a b c => intro m' h; cases m' <;> simp_all [enc, callCode]
  | seq p q ihp ihq =>
      intro m' h
      cases m' with
      | seq p' q' =>
          simp only [enc, Cmd.seq.injEq] at h
          rw [ihp h.1, ihq h.2]
      | _ => simp_all [enc, callCode]
  | test a p q ihp ihq =>
      intro m' h
      cases m' with
      | test a' p' q' =>
          simp only [enc, Cmd.test.injEq, Sum.inl.injEq] at h
          rw [h.1, ihp h.2.1, ihq h.2.2]
      | _ => simp_all [enc, callCode]
  | loop k a p ih =>
      intro m' h
      cases m' with
      | loop k' a' p' =>
          simp only [enc, Cmd.loop.injEq, Sum.inl.injEq] at h
          rw [h.1, h.2.1, ih h.2.2]
      | _ => simp_all [enc, callCode]
  | call i ρ =>
      intro m' h
      cases m' with
      | call i' ρ' =>
          obtain ⟨rfl, e⟩ := callCode_inj h
          exact congrArg (SCmd.call i) (funext fun x => e x (hps x))
      | _ => simp_all [enc, callCode]

lemma size_callCode (ps : List P) (i : ι) (ρ : P → A) :
    (callCode ps i ρ).size = 2 * ps.length + 2 := by
  simp only [callCode, Cmd.size, copy, size_each_gate]

/-- The main command stores each call in `2 * |ps| + 2` nodes instead of the
nodes of its body. -/
theorem size_enc (ps : List P) (body : ι → Cmd (P ⊕ A)) (m : SCmd A ι P) :
    (m.enc ps).size + m.bodyNodes body = (m.inline body).size + m.calls * (2 * ps.length + 2) := by
  induction m with
  | nop => simp only [enc, inline, calls, bodyNodes, Nat.zero_mul]; rfl
  | gate => simp only [enc, inline, calls, bodyNodes, Nat.zero_mul, Cmd.size]
  | seq p q ihp ihq =>
      simp only [enc, inline, calls, bodyNodes, Cmd.size, Nat.add_mul]
      omega
  | test a p q ihp ihq =>
      simp only [enc, inline, calls, bodyNodes, Cmd.size, Nat.add_mul]
      omega
  | loop k a p ih =>
      simp only [enc, inline, calls, bodyNodes, Cmd.size]
      omega
  | call i ρ => simp only [enc, inline, calls, bodyNodes, size_callCode, size_rename]; omega

/-- The stored form adds no loop bound above one. -/
theorem top_enc (ps : List P) (body : ι → Cmd (P ⊕ A)) (m : SCmd A ι P) :
    (m.enc ps).top ≤ max 1 (m.inline body).top := by
  induction m with
  | nop => exact Nat.zero_le _
  | gate => exact Nat.zero_le _
  | seq p q ihp ihq => simp only [enc, inline, Cmd.top]; omega
  | test a p q ihp ihq => simp only [enc, inline, Cmd.top]; omega
  | loop k a p ih => simp only [enc, inline, Cmd.top]; omega
  | call i ρ =>
      have h : (each ps fun x => copy (A := A ⊕ (ι ⊕ P)) (.inl (ρ x)) (.inr (.inr x))).top = 0 :=
        Cmd.top_each_flat fun _ => rfl
      simp only [enc, callCode, Cmd.top, h]
      omega

/-- The cells a shared command names: those of its nodes and those its calls bind. -/
def Uses (Q : A → Prop) : SCmd A ι P → Prop
  | .nop => True
  | .gate _ a b c => Q a ∧ Q b ∧ Q c
  | .seq p q => p.Uses Q ∧ q.Uses Q
  | .test a p q => Q a ∧ p.Uses Q ∧ q.Uses Q
  | .loop _ a p => Q a ∧ p.Uses Q
  | .call _ ρ => ∀ x, Q (ρ x)

lemma uses_ofCmd {Q : A → Prop} {p : Cmd A} (h : p.Uses Q) : (ofCmd p : SCmd A ι P).Uses Q := by
  induction p with
  | nop => trivial
  | gate => exact h
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | test a p q ihp ihq => exact ⟨h.1, ihp h.2.1, ihq h.2.2⟩
  | loop k a p ih => exact ⟨h.1, ih h.2⟩

/-- The stored form names the cells of the shared command and the parameter cells. -/
lemma uses_enc {Q : A → Prop} (ps : List P) {m : SCmd A ι P} (h : m.Uses Q) :
    (m.enc ps).Uses (Sum.elim Q fun _ => True) := by
  induction m with
  | nop => trivial
  | gate => exact h
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | test a p q ihp ihq => exact ⟨h.1, ihp h.2.1, ihq h.2.2⟩
  | loop k a p ih => exact ⟨h.1, ih h.2⟩
  | call i ρ =>
      refine ⟨trivial, uses_each.mpr fun x _ => ?_⟩
      exact ⟨h x, h x, trivial⟩

/-- Every call binds its parameters to cells satisfying `Q`. -/
def Binds (Q : A → Prop) : SCmd A ι P → Prop
  | .nop => True
  | .gate .. => True
  | .seq p q => p.Binds Q ∧ q.Binds Q
  | .test _ p q => p.Binds Q ∧ q.Binds Q
  | .loop _ _ p => p.Binds Q
  | .call _ ρ => ∀ x, Q (ρ x)

lemma Binds.mono {Q R : A → Prop} {m : SCmd A ι P} (h : m.Binds Q) (hr : ∀ z, Q z → R z) :
    m.Binds R := by
  induction m with
  | nop => trivial
  | gate => trivial
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | test a p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | loop k a p ih => exact ih h
  | call i ρ => exact fun x => hr _ (h x)

lemma binds_of_uses {Q : A → Prop} {m : SCmd A ι P} (h : m.Uses Q) : m.Binds Q := by
  induction m with
  | nop => trivial
  | gate => trivial
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | test a p q ihp ihq => exact ⟨ihp h.2.1, ihq h.2.2⟩
  | loop k a p ih => exact ih h.2
  | call i ρ => exact h

/-- A shared command names the cells its inlining names and those its calls bind. -/
lemma uses_of_inline {Q : A → Prop} {body : ι → Cmd (P ⊕ A)} {m : SCmd A ι P}
    (h : (m.inline body).Uses Q) (hb : m.Binds Q) : m.Uses Q := by
  induction m with
  | nop => trivial
  | gate => exact h
  | seq p q ihp ihq => exact ⟨ihp h.1 hb.1, ihq h.2 hb.2⟩
  | test a p q ihp ihq => exact ⟨h.1, ihp h.2.1 hb.1, ihq h.2.2 hb.2⟩
  | loop k a p ih => exact ⟨h.1, ih h.2 hb⟩
  | call i ρ => exact hb

/-- Rename the cells of a shared command and of the bindings of its calls. -/
def rename {B : Type} (f : A → B) : SCmd A ι P → SCmd B ι P
  | .nop => .nop
  | .gate g a b c => .gate g (f a) (f b) (f c)
  | .seq p q => .seq (p.rename f) (q.rename f)
  | .test a p q => .test (f a) (p.rename f) (q.rename f)
  | .loop k a p => .loop k (f a) (p.rename f)
  | .call i ρ => .call i (f ∘ ρ)

lemma rename_ofCmd {B : Type} (f : A → B) (p : Cmd A) :
    (ofCmd p : SCmd A ι P).rename f = ofCmd (p.rename f) := by
  induction p with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [ofCmd, rename, Cmd.rename, ihp, ihq]
  | test a p q ihp ihq => simp only [ofCmd, rename, Cmd.rename, ihp, ihq]
  | loop k a p ih => simp only [ofCmd, rename, Cmd.rename, ih]

/-- Inlining commutes with renaming, the bodies renamed on their own cells. -/
theorem inline_rename {B : Type} (f : A → B) (body : ι → Cmd (P ⊕ A)) (m : SCmd A ι P) :
    (m.rename f).inline (fun i => (body i).rename (Sum.map id f)) = (m.inline body).rename f := by
  induction m with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [rename, inline, Cmd.rename, ihp, ihq]
  | test a p q ihp ihq => simp only [rename, inline, Cmd.rename, ihp, ihq]
  | loop k a p ih => simp only [rename, inline, Cmd.rename, ih]
  | call i ρ =>
      simp only [rename, inline, Cmd.rename_rename]
      congr 1
      funext x
      cases x <;> rfl

/-- The stored form of a renamed shared command is the renamed stored form. -/
theorem enc_rename {B : Type} (f : A → B) (ps : List P) (m : SCmd A ι P) :
    (m.rename f).enc ps = (m.enc ps).rename (Sum.map f id) := by
  induction m with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [rename, enc, Cmd.rename, ihp, ihq]
  | test a p q ihp ihq => simp only [rename, enc, Cmd.rename, ihp, ihq]; rfl
  | loop k a p ih => simp only [rename, enc, Cmd.rename, ih]; rfl
  | call i ρ =>
      simp only [rename, enc, callCode, Cmd.rename, rename_each, copy]
      rfl

lemma calls_rename {B : Type} (f : A → B) (m : SCmd A ι P) : (m.rename f).calls = m.calls := by
  induction m with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [rename, calls, ihp, ihq]
  | test a p q ihp ihq => simp only [rename, calls, ihp, ihq]
  | loop k a p ih => simp only [rename, calls, ih]
  | call i ρ => rfl

lemma binds_rename {B : Type} {f : A → B} {Q : B → Prop} {m : SCmd A ι P}
    (h : m.Binds fun a => Q (f a)) : (m.rename f).Binds Q := by
  induction m with
  | nop => trivial
  | gate => trivial
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | test a p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | loop k a p ih => exact ih h
  | call i ρ => exact h

lemma binds_ofCmd {Q : A → Prop} (p : Cmd A) : (ofCmd p : SCmd A ι P).Binds Q := by
  induction p with
  | nop => trivial
  | gate => trivial
  | seq p q ihp ihq => exact ⟨ihp, ihq⟩
  | test a p q ihp ihq => exact ⟨ihp, ihq⟩
  | loop k a p ih => exact ih

/-- An enumeration level of `CellEnumerate` around a shared body. -/
def levelRun {α : Type} (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : SCmd A ι P) :
    SCmd A ι P :=
  .seq (ofCmd (each l fun x => put true (L.wait x)))
    (.seq (ofCmd (put false L.seen)) (.seq (ofCmd (L.again l hit))
      (.loop k L.go (.seq (ofCmd (L.pick l)) (.seq body
        (.seq (ofCmd (L.retire l)) (ofCmd (L.again l hit))))))))

theorem inline_levelRun {α : Type} (L : Level A α) (k : ℕ) (l : List α) (hit : A)
    (body : ι → Cmd (P ⊕ A)) (m : SCmd A ι P) :
    (levelRun L k l hit m).inline body = L.run k l hit (m.inline body) := by
  simp only [levelRun, inline, inline_ofCmd, Level.run, Level.scan, Level.step]

lemma calls_levelRun {α : Type} (L : Level A α) (k : ℕ) (l : List α) (hit : A) (m : SCmd A ι P) :
    (levelRun L k l hit m).calls = m.calls := by
  simp only [levelRun, calls, calls_ofCmd]
  omega

lemma binds_levelRun {α : Type} {Q : A → Prop} (L : Level A α) (k : ℕ) (l : List α) (hit : A)
    {m : SCmd A ι P} (h : m.Binds Q) : (levelRun L k l hit m).Binds Q :=
  ⟨binds_ofCmd _, binds_ofCmd _, binds_ofCmd _, binds_ofCmd _, h, binds_ofCmd _, binds_ofCmd _⟩

/-- The stored form of a level has the level's own nodes and those of its body. -/
theorem size_enc_levelRun {α : Type} (ps : List P) (L : Level A α) (k : ℕ) (l : List α) (hit : A)
    (m : SCmd A ι P) :
    ((levelRun L k l hit m).enc ps).size = (m.enc ps).size + 12 * l.length + 23 := by
  have e := Level.run_size L k l hit .nop
  simp only [Level.run, Level.scan, Level.step, Cmd.size] at e
  simp only [levelRun, enc, enc_ofCmd, Cmd.size, size_rename]
  omega

/-- Call body `f i` wherever body `i` was called. -/
def reindex {κ : Type} (f : ι → κ) : SCmd A ι P → SCmd A κ P
  | .nop => .nop
  | .gate g a b c => .gate g a b c
  | .seq p q => .seq (p.reindex f) (q.reindex f)
  | .test a p q => .test a (p.reindex f) (q.reindex f)
  | .loop k a p => .loop k a (p.reindex f)
  | .call i ρ => .call (f i) ρ

theorem inline_reindex {κ : Type} (f : ι → κ) (body : κ → Cmd (P ⊕ A)) (m : SCmd A ι P) :
    (m.reindex f).inline body = m.inline (body ∘ f) := by
  induction m with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [reindex, inline, ihp, ihq]
  | test a p q ihp ihq => simp only [reindex, inline, ihp, ihq]
  | loop k a p ih => simp only [reindex, inline, ih]
  | call i ρ => rfl

theorem enc_reindex {κ : Type} (f : ι → κ) (ps : List P) (m : SCmd A ι P) :
    (m.reindex f).enc ps = (m.enc ps).rename (Sum.map id (Sum.map f id)) := by
  induction m with
  | nop => rfl
  | gate => rfl
  | seq p q ihp ihq => simp only [reindex, enc, Cmd.rename, ihp, ihq]
  | test a p q ihp ihq => simp only [reindex, enc, Cmd.rename, ihp, ihq]; rfl
  | loop k a p ih => simp only [reindex, enc, Cmd.rename, ih]; rfl
  | call i ρ =>
      simp only [reindex, enc, callCode, Cmd.rename, rename_each, copy]
      rfl

lemma binds_reindex {κ : Type} (f : ι → κ) {Q : A → Prop} {m : SCmd A ι P} (h : m.Binds Q) :
    (m.reindex f).Binds Q := by
  induction m with
  | nop => trivial
  | gate => trivial
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | test a p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | loop k a p ih => exact ih h
  | call i ρ => exact h

/-- Chains of tests on a row selecting a shared command, as `pickCmd`. -/
def pick (row : ℕ → A) (body : ℕ → SCmd A ι P) : ℕ → ℕ → SCmd A ι P
  | i, 0 => body i
  | i, k+1 => .test (row i) (pick row body (i+1) k) (body i)

theorem inline_pick (row : ℕ → A) (body : ℕ → SCmd A ι P) (B : ι → Cmd (P ⊕ A)) :
    ∀ k i, (pick row body i k).inline B = pickCmd row (fun j => (body j).inline B) i k
  | 0, i => rfl
  | k+1, i => by simp only [pick, pickCmd, inline, inline_pick row body B k (i+1)]

theorem enc_pick (row : ℕ → A) (body : ℕ → SCmd A ι P) (ps : List P) :
    ∀ k i, (pick row body i k).enc ps = pickCmd (fun j => .inl (row j)) (fun j => (body j).enc ps) i k
  | 0, i => rfl
  | k+1, i => by simp only [pick, pickCmd, enc, enc_pick row body ps k (i+1)]

lemma binds_pick (row : ℕ → A) (body : ℕ → SCmd A ι P) {Q : A → Prop} :
    ∀ k i, (∀ j, i ≤ j → j ≤ i + k → (body j).Binds Q) → (pick row body i k).Binds Q
  | 0, i, h => h i le_rfl (by omega)
  | k+1, i, h => ⟨binds_pick row body k (i+1) fun j h₁ h₂ => h j (by omega) (by omega),
      h i le_rfl (by omega)⟩

end SCmd

/-! ### Renaming a net -/

section Rename
variable {B I O : Type}

lemma rename_pinCell (f : A → B) (zero : A) (inp : I → A) (reg : ℕ → A) (t : ℕ) (q : Pin I) :
    f (pinCell zero inp reg t q) = pinCell (f zero) (f ∘ inp) (f ∘ reg) t q := by
  cases q with
  | low => rfl
  | input i => rfl
  | localBit i =>
      simp only [pinCell, Function.comp]
      split <;> rfl

lemma rename_tapeCmd (f : A → B) (zero : A) (inp : I → A) (reg : ℕ → A) (l : List (Instruction I)) :
    (tapeCmd zero inp reg l).rename f = tapeCmd (f zero) (f ∘ inp) (f ∘ reg) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [tapeCmd, Cmd.rename, ih, rename_pinCell]
      rfl

/-- Renaming a net's cells renames its zero, input, register and output cells. -/
theorem rename_netCmd (f : A → B) (zero : A) (inp : I → A) (reg : ℕ → A) (c : Net I O)
    (outs : List O) (cell : O → A) :
    (netCmd zero inp reg c outs cell).rename f =
      netCmd (f zero) (f ∘ inp) (f ∘ reg) c outs (f ∘ cell) := by
  simp only [netCmd, Cmd.rename, rename_tapeCmd, rename_each, copy, rename_pinCell]
  rfl

end Rename
end ATSPCore.Cells

/-! ### Layout of a shared command -/

namespace ATSPCore.Build
open ATSPCore.Cells

variable {A ι P : Type} [DecidableEq A] [DecidableEq ι] [DecidableEq P]

/-- A shared command is laid out when its main command, in stored form, is laid
out within `R`, `K`, `v` and each body within `Rb`, `Kb`, `vb`. -/
def SLaidOut (ps : List P) (m : SCmd A ι P) (body : ι → Cmd (P ⊕ A)) (R K v Rb Kb vb : ℕ) : Prop :=
  LaidOut (m.enc ps) R K v ∧ ∀ i, LaidOut (body i) Rb Kb vb

/-- A laid-out shared command is assembled: from every store, the assembler of
its main command writes the image of the main command, and that of each body
writes the image of the body, each within the sixth power of the largest of its
room bound, its node bound and its width, plus two. -/
theorem SLaidOut.assemble {ps : List P} {m : SCmd A ι P} {body : ι → Cmd (P ⊕ A)}
    {R K v Rb Kb vb : ℕ} (h : SLaidOut ps m body R K v Rb Kb vb) :
    Assembles (m.enc ps) R K v ∧ ∀ i, Assembles (body i) Rb Kb vb :=
  ⟨h.1.assembles, fun i => (h.2 i).assembles⟩

/-- The written images of the main command and of the bodies determine the
inlined command, among the shared commands and bodies of at most the node
bounds, loop bounds below the widths and cells in the rooms. -/
theorem SLaidOut.unique {ps : List P} (hps : ∀ x, x ∈ ps) {m : SCmd A ι P}
    {body : ι → Cmd (P ⊕ A)} {R K v Rb Kb vb : ℕ} (h : SLaidOut ps m body R K v Rb Kb vb) :
    ∃ S : Finset (A ⊕ (ι ⊕ P)), S.card ≤ R ∧
    ∃ Sb : ι → Finset (P ⊕ A), (∀ i, (Sb i).card ≤ Rb) ∧
      ∀ s : Store (TRoom K (Nat.clog 2 (S.card + 1)) v S.card),
        (∀ x, s (.inl x) = treeBlueprint K _ v (cellIndex S) (m.enc ps) x) →
      ∀ sb : (i : ι) → Store (TRoom Kb (Nat.clog 2 ((Sb i).card + 1)) vb (Sb i).card),
        (∀ i x, sb i (.inl x) = treeBlueprint Kb _ vb (cellIndex (Sb i)) (body i) x) →
        ∃ (s' : Store (TRoom K (Nat.clog 2 (S.card + 1)) v S.card))
          (sb' : (i : ι) → Store (TRoom Kb (Nat.clog 2 ((Sb i).card + 1)) vb (Sb i).card)),
          (∀ y, s' (.inr y) = treeImage K v (lineCell S) (m.enc ps) y) ∧
          (∀ i y, sb' i (.inr y) = treeImage Kb vb (lineCell (Sb i)) (body i) y) ∧
          ∀ (m'' : SCmd A ι P) (b'' : ι → Cmd (P ⊕ A)),
            (m''.enc ps).cells ⊆ S → (m''.enc ps).size ≤ K → (m''.enc ps).top ≤ 2 ^ v →
            (∀ i, (b'' i).cells ⊆ Sb i) → (∀ i, (b'' i).size ≤ Kb) → (∀ i, (b'' i).top ≤ 2 ^ vb) →
            treeImage K v (lineCell S) (m''.enc ps) = (fun y => s' (.inr y)) →
            (∀ i, treeImage Kb vb (lineCell (Sb i)) (b'' i) = (fun y => sb' i (.inr y))) →
            m''.inline b'' = m.inline body := by
  obtain ⟨S, hR, hS⟩ := h.1.unique
  choose Sb hRb hSb using fun i => (h.2 i).unique
  refine ⟨S, hR, Sb, hRb, fun s hs sb hsb => ?_⟩
  obtain ⟨s', val, uniq⟩ := hS s hs
  choose sb' valb uniqb using fun i => hSb i (sb i) (hsb i)
  refine ⟨s', sb', val, valb, fun m'' b'' hc hk ht hcb hkb htb hi hib => ?_⟩
  have eb : b'' = body := funext fun i => uniqb i _ (hcb i) (hkb i) (htb i) (hib i)
  rw [SCmd.enc_inj hps (uniq _ hc hk ht hi), eb]

end ATSPCore.Build
