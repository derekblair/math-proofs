import MathProofs.ATSPCore.CellWritePrograms
import MathProofs.ATSPCore.CellTree

/-! Producing a command on cells. The blueprint of a command names the cells
of its nodes by binary numbers. A node's slot is written with one gate per
bit: its opcode, table and loop bound as constants of the node, and each bit
of the number of one of its cells from the number cell of that cell and bit
(`writeTree`). A command is assembled by writing the numbers of the lines of
its room, then the blueprint of its nodes, then, by the tree emitter of
`CellTree`, its image. The assembler is fixed by the command, the node bound,
the two widths, the layout and the numbering; from every store it writes the
image within `treeBuildTime` and touches no other cell. The time is at most
the sixth power of the largest of the room's size, the node bound and the
width, plus two. -/
namespace ATSPCore.Build
open ATSPCore.Cells ATSPCore.Emit

/-- A mapped number cell is the left summand of a number cell of a line. -/
lemma exists_of_map_inl {α β γ : Type} {o : Option (α × β)} {d : (α × β) ⊕ γ}
    (h : o.map Sum.inl = some d) : ∃ p, o = some p ∧ d = Sum.inl p := by
  cases o with
  | none => simp at h
  | some p =>
      rw [Option.map_some] at h
      exact ⟨p, rfl, (Option.some.inj h).symm⟩

section Nodes
variable {A C : Type} {k q v r : ℕ}

/-- The source of one cell of the blueprint of a node: its opcode, table and
loop bound are constants of the node. A bit of the number of one of its cells
is read from the number cells of that cell and bit, which are absent for a
position that has no cell. -/
def nodeCell (num : A → Fin q → Option C) (n : Node A) : NodeCells q v → Sources C
  | .inl o => .inl (decide (n.tag = o))
  | .inr (.inl (u, w)) => .inl (n.table u w)
  | .inr (.inr (.inl (i, b))) =>
      match n.cellAt i with
      | some a => .inr (num a b).toList
      | none => .inl false
  | .inr (.inr (.inr b)) => .inl (match n with | .loopN m _ => bit b.val m | _ => false)

/-- The source of one cell of a free slot of the blueprint. -/
def freeCell : NodeCells q v → Sources C
  | .inl _ => .inl false
  | .inr (.inl _) => .inl false
  | .inr (.inr (.inl _)) => .inl false
  | .inr (.inr (.inr _)) => .inl false

/-- The source of one cell of the blueprint of a command: the slots of its
nodes in preorder; a free slot is clear. -/
def treeCell (k q v : ℕ) (num : A → Fin q → Option C) (p : Cmd A) : TBp k q v → Sources C
  | (j, x) => match (nodes p)[j.val]? with
    | some n => nodeCell num n x
    | none => freeCell x

/-- The number bit of a cell of a node reads the number cells of that cell. -/
lemma nodeCell_number (num : A → Fin q → Option C) (n : Node A) (i : Pos) (a : A) (b : Fin q)
    (h : n.cellAt i = some a) :
    nodeCell num n ((.inr (.inr (.inl (i, b))) : NodeCells q v)) = .inr (num a b).toList := by
  rw [nodeCell, h]

/-- The number bit of a position without a cell is clear. -/
lemma nodeCell_none (num : A → Fin q → Option C) (n : Node A) (i : Pos) (b : Fin q)
    (h : n.cellAt i = none) :
    nodeCell num n ((.inr (.inr (.inl (i, b))) : NodeCells q v)) = .inl false := by
  rw [nodeCell, h]

/-- Each bit of the blueprint of a node costs one gate. -/
lemma nodeCell_time (num : A → Fin q → Option C) (n : Node A) (x : NodeCells q v) :
    sourceTime (nodeCell num n x) = 1 := by
  rcases x with (o | t | ⟨i, b⟩ | b)
  · rfl
  · rfl
  · cases h : n.cellAt i with
    | some a =>
        rw [nodeCell_number num n i a b h]
        cases num a b <;> rfl
    | none => rw [nodeCell_none num n i b h]; rfl
  · cases n <;> rfl

/-- A cell the blueprint of a node reads is a number cell of one of its
cells. -/
lemma nodeCell_cells {num : A → Fin q → Option C} {n : Node A} {x : NodeCells q v} {d : C}
    (h : d ∈ sourceCells (nodeCell num n x)) :
    ∃ i a b, n.cellAt i = some a ∧ num a b = some d := by
  rcases x with (o | t | ⟨i, b⟩ | b)
  · simp [nodeCell, sourceCells] at h
  · simp [nodeCell, sourceCells] at h
  · cases hc : n.cellAt i with
    | some a =>
        rw [nodeCell_number num n i a b hc] at h
        simp only [sourceCells] at h
        cases hn : num a b with
        | some d' =>
            rw [hn, Option.toList_some] at h
            exact ⟨i, a, b, hc, by rw [hn]; exact congrArg some (List.mem_singleton.mp h).symm⟩
        | none => rw [hn] at h; exact absurd h (by simp)
    | none =>
        rw [nodeCell_none num n i b hc, sourceCells] at h
        exact absurd h (by simp)
  · simp [nodeCell, sourceCells] at h

/-- A node is written with its blueprint bits when the number cells hold the
bits of the numbers of its cells. -/
lemma nodeCell_bits (n : Node A) (q v : ℕ) (idx : A → ℕ) (num : A → Fin q → Option C) (s : Store C)
    (hnum : ∀ i a, n.cellAt i = some a → ∀ b, (num a b).map s = some (bit b.val (idx a)))
    (x : NodeCells q v) : sourceValue s (nodeCell num n x) = nodeCells q v idx n x := by
  rcases x with (o | t | ⟨i, b⟩ | b)
  · rfl
  · rfl
  · cases h : n.cellAt i with
    | some a =>
        have hb := hnum i a h b
        cases hn : num a b with
        | some d =>
            rw [hn, Option.map_some, Option.some.injEq] at hb
            rw [nodeCell_number num n i a b h, hn, Option.toList_some, nodeCells, cellNumber_some idx h]
            simpa [sourceValue] using hb
        | none => rw [hn] at hb; exact absurd hb (by simp)
    | none =>
        rw [nodeCell_none num n i b h, nodeCells, cellNumber_none idx h]
        simp [bit, sourceValue]
  · cases n <;> rfl

/-- The slot of a node of the blueprint is written from that node. -/
lemma treeCell_slot {k q v : ℕ} {num : A → Fin q → Option C} {p : Cmd A} {j : Fin k} {n : Node A}
    (e : (nodes p)[j.val]? = some n) (y : NodeCells q v) :
    treeCell k q v num p (j, y) = nodeCell num n y := by
  rw [treeCell, e]

/-- A free slot of the blueprint is clear. -/
lemma treeCell_free {k q v : ℕ} {num : A → Fin q → Option C} {p : Cmd A} {j : Fin k}
    (e : (nodes p)[j.val]? = none) (y : NodeCells q v) :
    treeCell k q v num p (j, y) = freeCell y := by
  rw [treeCell, e]

/-- Each bit of the blueprint of a command costs one gate. -/
lemma treeCell_time (k q v : ℕ) (num : A → Fin q → Option C) (p : Cmd A) (x : TBp k q v) :
    sourceTime (treeCell k q v num p x) = 1 := by
  obtain ⟨j, y⟩ := x
  cases e : (nodes p)[j.val]? with
  | some n => rw [treeCell_slot e y]; exact nodeCell_time num n y
  | none => rw [treeCell_free e y]; rcases y with (o | t | ⟨i, b⟩ | b) <;> rfl

/-- A cell the blueprint of a command reads is a number cell of one of the
cells of its nodes. -/
lemma treeCell_cells {k q v : ℕ} {num : A → Fin q → Option C} {p : Cmd A} {x : TBp k q v} {d : C}
    (h : d ∈ sourceCells (treeCell k q v num p x)) :
    ∃ n ∈ nodes p, ∃ i a b, n.cellAt i = some a ∧ num a b = some d := by
  obtain ⟨j, y⟩ := x
  cases e : (nodes p)[j.val]? with
  | some n =>
      rw [treeCell_slot e y] at h
      obtain ⟨i, a, b, hc, hd⟩ := nodeCell_cells h
      exact ⟨n, List.mem_of_getElem? e, i, a, b, hc, hd⟩
  | none =>
      rw [treeCell_free e y] at h
      rcases y with (o | t | ⟨i, b⟩ | b) <;> simp [freeCell, sourceCells] at h

/-- The blueprint of a command is written when the number cells hold the bits
of the numbers of the cells of its nodes. -/
lemma treeCell_bits (k q v : ℕ) (p : Cmd A) (idx : A → ℕ) (num : A → Fin q → Option C) (s : Store C)
    (hnum : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∀ b, (num a b).map s = some (bit b.val (idx a)))
    (x : TBp k q v) : sourceValue s (treeCell k q v num p x) = treeBlueprint k q v idx p x := by
  obtain ⟨j, y⟩ := x
  cases e : (nodes p)[j.val]? with
  | some n =>
      rw [treeCell_slot e y, nodeCell_bits n q v idx num s (hnum n (List.mem_of_getElem? e)) y,
        treeBlueprint_slot j.isLt idx e y]
  | none =>
      rw [treeCell_free e y]
      rcases y with (o | t | ⟨i, b⟩ | b) <;> rw [treeBlueprint_free j.isLt idx e] <;> rfl

/-- The cells of the blueprint: per node its opcode, four table bits, three
numbers of width `q` and the `v` bits of the loop bound. -/
lemma count_tbp (k q v : ℕ) : (Emit.Enum.items (TBp k q v)).length = k * (9 + 3 * q + v) := by
  rw [Emit.Enum.count]
  have hp : Fintype.card Pos = 3 := by decide
  simp only [TBp, NodeCells, Tag, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, hp]
  ring

/-- Write the blueprint of the command `p` on the cells `bpc`: one gate per
bit, reading the numbers of the cells of its nodes from number cells. -/
def writeTree (k q v : ℕ) (num : A → Fin q → Option C) (p : Cmd A) (bpc : TBp k q v → C) : Cmd C :=
  writeFrom (Emit.Enum.items (TBp k q v)) bpc (treeCell k q v num p)

/-- The cells the writer of a blueprint mentions: the blueprint cells and the
number cells. -/
lemma writeTree_uses [DecidableEq C] (k q v : ℕ) (num : A → Fin q → Option C) (p : Cmd A)
    (bpc : TBp k q v → C) {Q : C → Prop}
    (hb : ∀ x, Q (bpc x)) (hn : ∀ (a : A) (b : Fin q) d, num a b = some d → Q d) :
    (writeTree k q v num p bpc).Uses Q :=
  writeFrom_uses _ _ _ (fun x _ => hb x) fun x _ d hd => by
    obtain ⟨n, _, i, a, b, _, e⟩ := treeCell_cells hd
    exact hn a b d e

/-- The code of the writer of a blueprint: four times the bits of the
blueprint, plus one. -/
lemma writeTree_size [DecidableEq C] (k q v : ℕ) (num : A → Fin q → Option C) (p : Cmd A)
    (bpc : TBp k q v → C) : (writeTree k q v num p bpc).size ≤ k * (9 + 3 * q + v) * 4 + 1 := by
  have h := writeFrom_size (Emit.Enum.items (TBp k q v)) bpc (treeCell k q v num p) 1
    (fun x _ => (treeCell_time k q v num p x).le)
  rw [count_tbp] at h
  exact h.trans (by omega)

/-- The blueprint of a command is written in one gate per bit of the
blueprint, touching no other cell, when the number cells hold the bits of the
numbers of the cells of its nodes. -/
theorem writeTree_run [DecidableEq C] (k q v : ℕ) (p : Cmd A) (idx : A → ℕ)
    (num : A → Fin q → Option C) (bpc : TBp k q v → C) (inj : ∀ x y, bpc x = bpc y → x = y)
    (far : ∀ (a : A) (b : Fin q) d, num a b = some d → ∀ x, d ≠ bpc x) (s : Store C)
    (hnum : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∀ b, (num a b).map s = some (bit b.val (idx a))) :
    ∃ s' t, Runs (writeTree k q v num p bpc) s s' t ∧ t ≤ k * (9 + 3 * q + v) ∧
      (∀ x, s' (bpc x) = treeBlueprint k q v idx p x) ∧
      ∀ z, (∀ x, bpc x ≠ z) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    writeFrom_run _ bpc (treeCell k q v num p) (Emit.Enum.nodup) inj
      (fun x _ d hd y _ => by
        obtain ⟨n, _, i, a, b, _, e⟩ := treeCell_cells hd
        exact far a b d e y)
      1 (fun x _ => (treeCell_time k q v num p x).le) s
  refine ⟨s', t, run, ht.trans ?_,
    fun x => (val x (Emit.Enum.full x)).trans (treeCell_bits k q v p idx num s hnum x),
    fun z hz => keep z fun x _ => hz x⟩
  rw [count_tbp]
  simp

end Nodes

section Numbers
variable {C : Type} {k q v r : ℕ}

/-- The numbers of the `r` lines of a layout: one cell per line and bit. -/
def lineNumbersCmd (numOf : Fin r → ℕ) (nc : Fin r × Fin q → C) : Cmd C :=
  writeFrom (Emit.Enum.items (Fin r × Fin q)) nc (fun e => .inl (bit e.2.val (numOf e.1)))

/-- The number cells: one per line and bit. -/
lemma count_lineNumbers :
    (Emit.Enum.items (Fin r × Fin q)).length = r * q := by
  rw [Emit.Enum.count]
  simp

/-- The numbers of the lines are written in one gate per number cell. -/
theorem lineNumbersCmd_run [DecidableEq C] (numOf : Fin r → ℕ) (nc : Fin r × Fin q → C)
    (inj : ∀ x y, nc x = nc y → x = y) (s : Store C) :
    ∃ s' t, Runs (lineNumbersCmd numOf nc) s s' t ∧ t ≤ r * q ∧
      (∀ e b, s' (nc (e, b)) = bit b.val (numOf e)) ∧
      ∀ z, (∀ x, nc x ≠ z) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    writeFrom_run (Emit.Enum.items (Fin r × Fin q)) nc
      (fun e => .inl (bit e.2.val (numOf e.1))) (Emit.Enum.nodup) inj
      (fun x _ d hd y _ => nomatch hd) 1 (fun x _ => le_rfl) s
  refine ⟨s', t, run, ht.trans ?_, fun e b => (val (e, b) (Emit.Enum.full _)).trans rfl,
    fun z hz => keep z fun x _ => hz x⟩
  rw [count_lineNumbers]
  omega

/-- The code of the writer of the numbers of the lines: four gates per number
cell, plus one. -/
lemma lineNumbersCmd_size (numOf : Fin r → ℕ) (nc : Fin r × Fin q → C) :
    (lineNumbersCmd numOf nc).size ≤ r * q * 4 + 1 := by
  have h := writeFrom_size (Emit.Enum.items (Fin r × Fin q)) nc
    (fun e => .inl (bit e.2.val (numOf e.1))) 1 (fun x _ => le_rfl)
  rw [count_lineNumbers] at h
  exact h.trans (by omega)

end Numbers

section Assemble
variable {A C : Type} [DecidableEq A] [DecidableEq C] {k q v r : ℕ}

/-- The assembler of a command on given cells: the numbers of the lines, then
the blueprint of its nodes, then the image. -/
def treeAssembleCmd (numOf : Fin r → ℕ) (k q v : ℕ) (num : A → Fin q → Option C) (p : Cmd A)
    (nc : Fin r × Fin q → C) (bpc : TBp k q v → C) (clc : TCode k v r → C) : Cmd C :=
  .seq (lineNumbersCmd numOf nc)
    (.seq (writeTree k q v num p bpc) (treeEmitCmd q bpc clc numOf))

/-- The time of the assembly of a command: one gate per number cell and per
bit of the blueprint, and one block per bit of the image. -/
def treeBuildTime (r k q v : ℕ) : ℕ := r * q + k * (9 + 3 * q + v) + treeTime r k q v

/-- The time of assembling a command in closed form: the sixth power of the
largest of the number of lines, the node bound and the width, plus two. -/
lemma treeBuildTime_le (r k v : ℕ) :
    treeBuildTime r k (Nat.clog 2 (r + 1)) v ≤ (max r (max k (v + 1)) + 2) ^ 6 := by
  have hq : Nat.clog 2 (r + 1) ≤ r + 1 := clog_le (r + 1)
  have hemit := treeTime_le r k v
  have hlin : 6 * max r (max k (v + 1)) + 13 ≤ (max r (max k (v + 1)) + 2) ^ 5 :=
    linear_le_pow5 6 13 _ (by omega) (by omega)
  have hmul : max r (max k (v + 1)) * (6 * max r (max k (v + 1)) + 13) ≤
      max r (max k (v + 1)) * (max r (max k (v + 1)) + 2) ^ 5 :=
    Nat.mul_le_mul_left _ hlin
  have hr : r ≤ max r (max k (v + 1)) := by omega
  have hk : k ≤ max r (max k (v + 1)) := by omega
  have hv : v ≤ max r (max k (v + 1)) := by omega
  have a1 : r * Nat.clog 2 (r + 1) ≤ max r (max k (v + 1)) * (max r (max k (v + 1)) + 1) :=
    Nat.mul_le_mul hr (by omega)
  have a2 : k * (9 + 3 * Nat.clog 2 (r + 1) + v) ≤
      max r (max k (v + 1)) * (5 * max r (max k (v + 1)) + 12) :=
    Nat.mul_le_mul hk (by omega)
  have w1 : r * Nat.clog 2 (r + 1) + k * (9 + 3 * Nat.clog 2 (r + 1) + v) ≤
      max r (max k (v + 1)) * (6 * max r (max k (v + 1)) + 13) := by
    nlinarith [a1, a2]
  have hpow : (max r (max k (v + 1)) + 2) ^ 6 =
      (max r (max k (v + 1)) + 2) ^ 5 * (max r (max k (v + 1)) + 2) := Nat.pow_succ _ _
  have hlast : max r (max k (v + 1)) * (max r (max k (v + 1)) + 2) ^ 5 +
      (max r (max k (v + 1)) + 2) ^ 5 ≤
      (max r (max k (v + 1)) + 2) ^ 5 * (max r (max k (v + 1)) + 2) := by
    have := Nat.mul_le_mul_right ((max r (max k (v + 1)) + 2) ^ 5)
      (show max r (max k (v + 1)) + 1 ≤ max r (max k (v + 1)) + 2 by omega)
    nlinarith
  unfold treeBuildTime
  calc r * Nat.clog 2 (r + 1) + k * (9 + 3 * Nat.clog 2 (r + 1) + v) +
        treeTime r k (Nat.clog 2 (r + 1)) v
      ≤ max r (max k (v + 1)) * (6 * max r (max k (v + 1)) + 13) + treeTime r k (Nat.clog 2 (r + 1)) v :=
        Nat.add_le_add_right w1 _
    _ ≤ max r (max k (v + 1)) * (max r (max k (v + 1)) + 2) ^ 5 + (max r (max k (v + 1)) + 2) ^ 5 :=
        Nat.add_le_add hmul hemit
    _ ≤ (max r (max k (v + 1)) + 2) ^ 5 * (max r (max k (v + 1)) + 2) := hlast
    _ = (max r (max k (v + 1)) + 2) ^ 6 := hpow.symm

/-- From any store whose number cells are those of the lines of the layout,
the assembler writes the numbers of the lines, then the blueprint of the
command and then its image, within `treeBuildTime`, and changes no other
cell. -/
theorem treeAssembleCmd_run (p : Cmd A) (lay : Fin r → A) (idx : A → ℕ)
    (hsep : ∀ e e', idx (lay e) = idx (lay e') → lay e = lay e')
    (hpos : ∀ e, 0 < idx (lay e)) (hlt : ∀ e, idx (lay e) < 2 ^ q)
    (hat : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∃ e, lay e = a)
    (num : A → Fin q → Option C) (nc : Fin r × Fin q → C) (bpc : TBp k q v → C)
    (clc : TCode k v r → C) (hnc : ∀ x y, nc x = nc y → x = y) (hbpc : ∀ x y, bpc x = bpc y → x = y)
    (hclc : ∀ x y, clc x = clc y → x = y) (nb : ∀ e b x, nc (e, b) ≠ bpc x)
    (nl : ∀ e b y, nc (e, b) ≠ clc y) (bl : ∀ x y, bpc x ≠ clc y)
    (hnum : ∀ e a, lay e = a → ∀ b, num a b = some (nc (e, b)))
    (far : ∀ (a : A) (b : Fin q) d, num a b = some d → ∀ x, d ≠ bpc x) (s : Store C) :
    ∃ s' t, Runs (treeAssembleCmd (fun e => idx (lay e)) k q v num p nc bpc clc) s s' t ∧
      t ≤ treeBuildTime r k q v ∧
      (∀ e b, s' (nc (e, b)) = bit b.val (idx (lay e))) ∧
      (∀ x, s' (bpc x) = treeBlueprint k q v idx p x) ∧
      (∀ y, s' (clc y) = treeImage k v lay p y) ∧
      ∀ z, (∀ e, z ≠ nc e) → (∀ x, z ≠ bpc x) → (∀ y, z ≠ clc y) → s' z = s z := by
  obtain ⟨s₁, t₁, r₁, ht₁, v₁, k₁⟩ := lineNumbersCmd_run (fun e => idx (lay e)) nc hnc s
  obtain ⟨s₂, t₂, r₂, ht₂, v₂, k₂⟩ :=
    writeTree_run k q v p idx num bpc hbpc far s₁
      (fun n hn i a hc b => by
        obtain ⟨e, he⟩ := hat n hn i a hc
        rw [hnum e a he b]
        simp only [Option.map_some, v₁ e b]
        rw [he])
  obtain ⟨s₃, t₃, r₃, ht₃, v₃, k₃⟩ :=
    treeEmitCmd_run p k q v lay idx hsep hpos hlt hat bpc clc hclc bl s₂ v₂
  rw [tree_count] at ht₃
  refine ⟨s₃, t₁ + (t₂ + t₃), r₁.seq (r₂.seq r₃), ?_, fun e b => ?_, fun x => ?_, v₃,
    fun z h1 h2 h3 => ?_⟩
  · unfold treeBuildTime treeTime
    omega
  · rw [k₃ _ (fun y => nl e b y), k₂ _ fun x h => nb e b x h.symm]
    exact v₁ e b
  · rw [k₃ _ (fun y => bl x y)]
    exact v₂ x
  · rw [k₃ z h3, k₂ z fun x h => h2 x h.symm, k₁ z fun e h => h1 e h.symm]

end Assemble

section Own
variable {A : Type} [DecidableEq A] {k q v r : ℕ}

/-- The cells of the assembler of a command on its own: the numbers of the
lines, the blueprint and the code. -/
abbrev AsmTreeRoom (k q v r : ℕ) := (Fin r × Fin q) ⊕ TBp k q v ⊕ TCode k v r

/-- The equality decision of the cells of the assembler, named once. -/
instance (k q v r : ℕ) : DecidableEq (AsmTreeRoom k q v r) := by infer_instance

/-- The assembler of a command on its own cells. -/
def treeAssembler (k q v r : ℕ) (numOf : Fin r → ℕ) (num : A → Fin q → Option (Fin r × Fin q))
    (p : Cmd A) : Cmd (AsmTreeRoom k q v r) :=
  .seq (lineNumbersCmd numOf (fun e : Fin r × Fin q => Sum.inl e))
    (.seq (writeTree k q v (fun a b => (num a b).map Sum.inl) p
        (fun x : TBp k q v => Sum.inr (Sum.inl x)))
      (treeEmitCmd q (fun x : TBp k q v => Sum.inr (Sum.inl x))
        (fun y : TCode k v r => Sum.inr (Sum.inr y)) numOf))

/-- From any store, the assembler writes the numbers of the lines of the
layout, the blueprint of the command and its image within `treeBuildTime`,
and changes no other cell. -/
theorem cell_treeAssemble (p : Cmd A) (lay : Fin r → A) (idx : A → ℕ)
    (hsep : ∀ e e', idx (lay e) = idx (lay e') → lay e = lay e')
    (hpos : ∀ e, 0 < idx (lay e)) (hlt : ∀ e, idx (lay e) < 2 ^ q)
    (hat : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∃ e, lay e = a)
    (num : A → Fin q → Option (Fin r × Fin q))
    (hnum : ∀ e a, lay e = a → ∀ b, num a b = some (e, b)) (s : Store (AsmTreeRoom k q v r)) :
    ∃ s' t, Runs (treeAssembler k q v r (fun e => idx (lay e)) num p) s s' t ∧
      t ≤ treeBuildTime r k q v ∧
      (∀ e b, s' (Sum.inl (e, b)) = bit b.val (idx (lay e))) ∧
      (∀ x, s' (Sum.inr (Sum.inl x)) = treeBlueprint k q v idx p x) ∧
      (∀ y, s' (Sum.inr (Sum.inr y)) = treeImage k v lay p y) ∧
      ∀ z, (∀ e, z ≠ Sum.inl e) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
        (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z :=
  treeAssembleCmd_run (C := AsmTreeRoom k q v r) p lay idx hsep hpos hlt hat
    (fun a b => (num a b).map Sum.inl) (fun e : Fin r × Fin q => Sum.inl e)
    (fun x : TBp k q v => Sum.inr (Sum.inl x)) (fun y : TCode k v r => Sum.inr (Sum.inr y))
    (fun _ _ h => Sum.inl.inj h) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
    (fun _ _ _ h => Sum.inl_ne_inr h) (fun _ _ _ h => Sum.inl_ne_inr h)
    (fun _ _ h => Sum.inl_ne_inr (Sum.inr.inj h))
    (fun e a he b => by rw [hnum e a he b]; rfl)
    (fun a b d e x h => by
      obtain ⟨p, _, rfl⟩ := exists_of_map_inl e
      exact Sum.inl_ne_inr h) s

omit [DecidableEq A] in
/-- The assembler mentions only the number, blueprint and code cells. -/
lemma treeAssembler_cells (k q v r : ℕ) (numOf : Fin r → ℕ)
    (num : A → Fin q → Option (Fin r × Fin q)) (p : Cmd A) {Q : AsmTreeRoom k q v r → Prop}
    (hn : ∀ e : Fin r × Fin q, Q (Sum.inl e))
    (hb : ∀ x : TBp k q v, Q (Sum.inr (Sum.inl x)))
    (hc : ∀ y : TCode k v r, Q (Sum.inr (Sum.inr y))) (z : AsmTreeRoom k q v r)
    (hz : z ∈ (treeAssembler k q v r numOf num p).cells) : Q z := by
  have h1 : (lineNumbersCmd numOf (fun e : Fin r × Fin q => Sum.inl e)).Uses Q :=
    writeFrom_uses _ _ _ (fun x _ => hn x) fun x _ d hd => nomatch hd
  have h2 : (writeTree k q v (fun a b => (num a b).map Sum.inl) p
      (fun x : TBp k q v => Sum.inr (Sum.inl x))).Uses Q :=
    writeTree_uses _ _ _ _ _ _ hb fun a b d e => by
      obtain ⟨p, _, rfl⟩ := exists_of_map_inl e
      exact hn p
  have h3 : (treeEmitCmd q (fun x : TBp k q v => Sum.inr (Sum.inl x))
      (fun y : TCode k v r => Sum.inr (Sum.inr y)) numOf).Uses Q :=
    uses_each.mpr fun y _ => uses_treeAtomCmd q _ _ _ hb hc y
  have h : (treeAssembler k q v r numOf num p).Uses Q := ⟨h1, h2, h3⟩
  exact ((uses_cells _).mono (fun z hz => h.cells z hz)).cells z hz

omit [DecidableEq A] in
/-- The code of the assembler of a command: four gates per number cell and
per bit of the blueprint, one block of at most `2q + 3` gates per bit of the
image, and the sequencing. -/
lemma treeAssembler_size (k q v r : ℕ) (numOf : Fin r → ℕ)
    (num : A → Fin q → Option (Fin r × Fin q)) (p : Cmd A) :
    (treeAssembler k q v r numOf num p).size ≤
      (r * q + k * (9 + 3 * q + v)) * 4 + (treeCount r k v * (2 * q + 4) + 1) + 4 := by
  have h1 := lineNumbersCmd_size (C := AsmTreeRoom k q v r) numOf
    (fun e : Fin r × Fin q => Sum.inl e)
  have h2 := writeTree_size (C := AsmTreeRoom k q v r) k q v (fun a b => (num a b).map Sum.inl) p
    (fun x : TBp k q v => Sum.inr (Sum.inl x))
  have h3 : (treeEmitCmd (C := AsmTreeRoom k q v r) q
      (fun x : TBp k q v => (Sum.inr (Sum.inl x) : AsmTreeRoom k q v r))
      (fun y : TCode k v r => (Sum.inr (Sum.inr y) : AsmTreeRoom k q v r)) numOf).size ≤
      treeCount r k v * (2 * q + 4) + 1 := by
    unfold treeEmitCmd
    have h := size_each (Emit.Enum.items (TCode k v r))
      (treeAtomCmd q (fun x : TBp k q v => (Sum.inr (Sum.inl x) : AsmTreeRoom k q v r))
        (fun y : TCode k v r => (Sum.inr (Sum.inr y) : AsmTreeRoom k q v r)) numOf)
      (k := 2 * q + 3) fun y _ => size_treeAtomCmd q _ _ _ y
    rw [Emit.Enum.count, tree_count] at h
    exact h
  simp only [treeAssembler, Cmd.size]
  omega

end Own

section Constructed
variable [DecidableEq A]

/-- The number cells of a cell of the room `S`: those of its line. A cell
outside the room has none. -/
noncomputable def roomNumber (S : Finset A) (q : ℕ) (a : A) (b : Fin q) :
    Option (Fin S.card × Fin q) :=
  if h : a ∈ S then some ((S.equivFin ⟨a, h⟩ : Fin S.card), b) else none

/-- The number cells of the cell of a line are those of the line. -/
lemma roomNumber_line (S : Finset A) (q : ℕ) (e : Fin S.card) (b : Fin q) :
    roomNumber S q (lineCell S e) b = some (e, b) := by
  unfold roomNumber
  rw [dite_eq_left (lineCell_mem S e)]
  have h : (⟨lineCell S e, lineCell_mem S e⟩ : ↥S) = S.equivFin.symm e := Subtype.ext rfl
  rw [h, Equiv.apply_symm_apply]

/-- A command with cells in the room `S` is assembled in `S` within the node
bound `k` and the width `v` when, from every store, the assembler writes the
numbers of the lines of `S`, then the blueprint of its nodes and then its
image within `treeBuildTime` and touches no other cell. -/
def TreeAssembled (p : Cmd A) (S : Finset A) (k v : ℕ) : Prop :=
  p.cells ⊆ S ∧
    ∀ s : Store (AsmTreeRoom k (Nat.clog 2 (S.card + 1)) v S.card),
      ∃ s' t, Runs (treeAssembler k (Nat.clog 2 (S.card + 1)) v S.card
          (fun e => cellIndex S (lineCell S e)) (roomNumber S (Nat.clog 2 (S.card + 1))) p) s s' t ∧
        t ≤ treeBuildTime S.card k (Nat.clog 2 (S.card + 1)) v ∧
        (∀ e b, s' (Sum.inl (e, b)) = bit b.val (cellIndex S (lineCell S e))) ∧
        (∀ x, s' (Sum.inr (Sum.inl x)) =
          treeBlueprint k (Nat.clog 2 (S.card + 1)) v (cellIndex S) p x) ∧
        (∀ y, s' (Sum.inr (Sum.inr y)) = treeImage k v (lineCell S) p y) ∧
        ∀ z, (∀ e, z ≠ Sum.inl e) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
          (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z

/-- Every command is assembled in every room that holds its cells, within the
time of the room's size, the node bound `k` and the width `v`. -/
theorem treeAssembled_of_size (p : Cmd A) (S : Finset A) (hsub : p.cells ⊆ S) (k v : ℕ) :
    TreeAssembled p S k v := by
  refine ⟨hsub, fun s => ?_⟩
  have hcell : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∃ e, lineCell S e = a :=
    fun n hn i a ha => lineCell_surj _ (hsub (nodes_cells p n hn i a ha))
  exact cell_treeAssemble p (lineCell S) (cellIndex S)
    (fun e e' h => by
      rw [lineCell_injective _ (cellIndex_injective _ (lineCell_mem _ e) (lineCell_mem _ e') h)])
    (fun e => cellIndex_pos _ (lineCell_mem _ e)) (fun e => cellIndex_lt _ (lineCell_mem _ e)) hcell _
    (fun e a he b => by rw [← he]; exact roomNumber_line S _ e b) s

/-- The assembly time in closed form: the sixth power of the largest of the
room's size, the node bound and the width of the loop bounds, plus two. -/
theorem TreeAssembled.sixth {p : Cmd A} {S : Finset A} {k v : ℕ} (h : TreeAssembled p S k v)
    (s : Store (AsmTreeRoom k (Nat.clog 2 (S.card + 1)) v S.card)) :
    ∃ s' t, Runs (treeAssembler k (Nat.clog 2 (S.card + 1)) v S.card
        (fun e => cellIndex S (lineCell S e)) (roomNumber S (Nat.clog 2 (S.card + 1))) p) s s' t ∧
      t ≤ (max S.card (max k (v + 1)) + 2) ^ 6 ∧
      (∀ y, s' (Sum.inr (Sum.inr y)) = treeImage k v (lineCell S) p y) ∧
      ∀ z, (∀ e, z ≠ Sum.inl e) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
        (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z := by
  obtain ⟨s', t, run, ht, num, bp, img, keep⟩ := h.2 s
  exact ⟨s', t, run, ht.trans (treeBuildTime_le _ _ _), img, keep⟩

/-- An assembled command is determined by the cells the assembler writes: no
other command of at most `k` nodes, loop bounds below `2 ^ v` and cells in
the room has that image. -/
theorem TreeAssembled.unique {p : Cmd A} {S : Finset A} {k v : ℕ} (h : TreeAssembled p S k v)
    (hk : p.size ≤ k) (hv : p.top ≤ 2 ^ v)
    (s : Store (AsmTreeRoom k (Nat.clog 2 (S.card + 1)) v S.card)) :
    ∃ s' : Store (AsmTreeRoom k (Nat.clog 2 (S.card + 1)) v S.card),
      (∀ y, s' (Sum.inr (Sum.inr y)) = treeImage k v (lineCell S) p y) ∧
      ∀ p'' : Cmd A, p''.cells ⊆ S → p''.size ≤ k → p''.top ≤ 2 ^ v →
        treeImage k v (lineCell S) p'' = (fun y => s' (Sum.inr (Sum.inr y))) → p'' = p := by
  obtain ⟨s', t, run, ht, num, bp, img, keep⟩ := h.2 s
  refine ⟨s', img, fun p'' hU'' hk'' hv'' hval => ?_⟩
  refine image_unique (lay := lineCell S)
    (fun n hn i a ha => lineCell_surj _ (hU'' (nodes_cells p'' n hn i a ha)))
    (fun n hn i a ha => lineCell_surj _ (h.1 (nodes_cells p n hn i a ha))) hk'' hk hv'' hv ?_
  funext y
  exact (congrFun hval y).trans (img y)

/-- A command is assembled from rooms of at most `R` cells within the node
bound `K` and the width `v` when some such room holds its cells and, from
every store, the assembler writes its image within the sixth power of the
largest of `R`, `K` and `v + 1`, plus two, touching no other cell. -/
def Assembles (p : Cmd A) (R K v : ℕ) : Prop :=
  ∃ S : Finset A, S.card ≤ R ∧
    ∀ s : Store (AsmTreeRoom K (Nat.clog 2 (S.card + 1)) v S.card),
      ∃ s' t, Runs (treeAssembler K _ v S.card (fun e => cellIndex S (lineCell S e))
          (roomNumber S _) p) s s' t ∧
        t ≤ (max R (max K (v + 1)) + 2) ^ 6 ∧
        (∀ y, s' (Sum.inr (Sum.inr y)) = treeImage K v (lineCell S) p y) ∧
        ∀ z, (∀ e, z ≠ Sum.inl e) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
          (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z

/-- A laid-out command is assembled from its room within the sixth power of
the largest of the room bound, the node bound and the width, plus two. -/
theorem LaidOut.assemble {p : Cmd A} {R K v : ℕ} (h : LaidOut p R K v) :
    ∃ S : Finset A, S.card ≤ R ∧
      ∀ s : Store (AsmTreeRoom K (Nat.clog 2 (S.card + 1)) v S.card),
        ∃ s' t, Runs (treeAssembler K (Nat.clog 2 (S.card + 1)) v S.card
            (fun e => cellIndex S (lineCell S e)) (roomNumber S (Nat.clog 2 (S.card + 1))) p) s s' t ∧
          t ≤ (max R (max K (v + 1)) + 2) ^ 6 ∧
          (∀ y, s' (Sum.inr (Sum.inr y)) = treeImage K v (lineCell S) p y) ∧
          ∀ z, (∀ e, z ≠ Sum.inl e) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
            (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z := by
  obtain ⟨S, hR, hK, hv, hC⟩ := h
  refine ⟨S, hR, fun s => ?_⟩
  obtain ⟨s', t, run, ht, img, keep⟩ := (treeAssembled_of_size p S hC.1 K v).sixth s
  refine ⟨s', t, run, ht.trans ?_, img, keep⟩
  exact Nat.pow_le_pow_left
    (show max S.card (max K (v + 1)) + 2 ≤ max R (max K (v + 1)) + 2 by omega) 6

/-- A laid-out command is assembled from its room within the sixth power of
the largest of the room bound, the node bound and the width, plus two. -/
theorem LaidOut.assembles {p : Cmd A} {R K v : ℕ} (h : LaidOut p R K v) : Assembles p R K v :=
  LaidOut.assemble h

/-- The run of an assembled command: the statement of `Assembles`. -/
theorem Assembles.run {p : Cmd A} {R K v : ℕ} (h : Assembles p R K v) :
    ∃ S : Finset A, S.card ≤ R ∧
      ∀ s : Store (AsmTreeRoom K (Nat.clog 2 (S.card + 1)) v S.card),
        ∃ s' t, Runs (treeAssembler K _ v S.card (fun e => cellIndex S (lineCell S e))
            (roomNumber S _) p) s s' t ∧
          t ≤ (max R (max K (v + 1)) + 2) ^ 6 ∧
          (∀ y, s' (Sum.inr (Sum.inr y)) = treeImage K v (lineCell S) p y) ∧
          ∀ z, (∀ e, z ≠ Sum.inl e) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
            (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z :=
  h

end Constructed

end ATSPCore.Build
