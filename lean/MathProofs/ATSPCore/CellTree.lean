import MathProofs.ATSPCore.CellEmitPrograms

/-! Construction of a command tree on cells. A command with at most `k` nodes
is stored as its image: one slot per node in preorder, holding the opcode,
the four table bits, the dense addresses of three operand positions, one line
per cell of a layout `lay : Fin r → A` that covers the cells of the command,
and, for a loop, the bits of its bound. Its blueprint names each operand by a
positive binary index. The emitter is fixed by the node bound, the two widths
and the number of lines. From any store holding the blueprint it writes the
image into the code cells, one block per bit, each within `q + 1` steps, and
touches no other cell. The written cells determine the command among the
commands of at most `k` nodes, loop bounds below `2 ^ v` and cells on the
layout. A command is constructed on the layout of any *room*, a finite set of
cells that holds all its cells, so its construction time is bounded by the
size of the room, which the proved room bounds give in the dimensions alone
(`LaidOut`). `Cmd.top` is one above the largest loop bound of a command,
`Cmd.Flat` recognises the commands without loops, and a level around a body
has the top of its loop and of the body. -/
namespace ATSPCore.Cells
variable {A : Type}

/-- The largest loop bound of a command, plus one. -/
def Cmd.top : Cmd A → ℕ
  | .nop => 0
  | .gate _ _ _ _ => 0
  | .seq p q => max p.top q.top
  | .test _ p q => max p.top q.top
  | .loop k _ p => max (k + 1) p.top

variable {α : Type}

/-- A list of commands of top at most `t` has top at most `t`. -/
lemma Cmd.top_each {l : List α} {f : α → Cmd A} {t : ℕ} (h : ∀ x ∈ l, (f x).top ≤ t) :
    (each l f).top ≤ t := by
  induction l with
  | nil => simp [each, Cmd.top]
  | cons x l ih =>
      simp only [each_cons, Cmd.top]
      exact max_le (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A list of gates has no loop. -/
lemma Cmd.top_each_gate (l : List α) (g : α → Bool → Bool → Bool) (a b c : α → A) :
    (each l fun x => .gate (g x) (a x) (b x) (c x)).top = 0 :=
  le_antisymm (Cmd.top_each fun _ _ => le_rfl) (Nat.zero_le _)

/-- A tape has no loop. -/
lemma Cmd.top_tape (I : Type) (zero : A) (inp : I → A) (reg : ℕ → A) (l : List (Circuit.Instruction I)) :
    (tapeCmd zero inp reg l).top = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [tapeCmd, Cmd.top, ih]
      rfl

/-- A net on cells has no loop. -/
lemma Cmd.top_net (I O : Type) (zero : A) (inp : I → A) (reg : ℕ → A) (c : Circuit.Net I O) (outs : List O)
    (cell : O → A) : (netCmd zero inp reg c outs cell).top = 0 := by
  simp only [netCmd, Cmd.top, Cmd.top_tape, copy, Cmd.top, Cmd.top_each_gate]
  rfl

/-- Renaming keeps the top. -/
lemma Cmd.top_rename (B : Type) (f : A → B) (p : Cmd A) : (p.rename f).top = p.top := by
  induction p with
  | nop => rfl
  | gate g a b c => rfl
  | seq p q ihp ihq => simp only [Cmd.rename, Cmd.top, ihp, ihq]
  | test a p q ihp ihq => simp only [Cmd.rename, Cmd.top, ihp, ihq]
  | loop k a p ih => simp only [Cmd.rename, Cmd.top, ih]

/-- A conjunction of literal tests has no loop. -/
lemma Cmd.top_andLits (acc : A) (l : List α) (src : α → A) (lit : α → Bool) :
    (andLits acc l src lit).top = 0 := by
  simp only [andLits, put, Cmd.top, Cmd.top_each_gate]
  rfl

/-- A disjunction into a cell has no loop. -/
lemma Cmd.top_orInto (acc : A) (l : List α) (src : α → A) : (orInto acc l src).top = 0 := by
  simp only [orInto, put, Cmd.top, Cmd.top_each_gate]
  rfl

/-- A list of commands without loops has no loop. -/
lemma Cmd.top_each_flat {l : List α} {f : α → Cmd A} (h : ∀ x, (f x).top = 0) :
    (each l f).top = 0 :=
  le_antisymm (Cmd.top_each fun x _ => (h x).le) (Nat.zero_le _)

/-- A command without loops. -/
inductive Cmd.Flat : Cmd A → Prop
  | nop : Flat .nop
  | gate (f : Bool → Bool → Bool) (a b c : A) : Flat (.gate f a b c)
  | seq {p q : Cmd A} (hp : Flat p) (hq : Flat q) : Flat (.seq p q)
  | test (a : A) {p q : Cmd A} (hp : Flat p) (hq : Flat q) : Flat (.test a p q)

theorem Cmd.Flat.top {p : Cmd A} (h : p.Flat) : p.top = 0 := by
  induction h with
  | nop => rfl
  | gate => rfl
  | seq _ _ ihp ihq => simp only [Cmd.top, ihp, ihq, Nat.max_zero]
  | test _ _ _ ihp ihq => simp only [Cmd.top, ihp, ihq, Nat.max_zero]

theorem Cmd.Flat.put (v : Bool) (c : A) : (put v c).Flat := .gate _ _ _ _

theorem Cmd.Flat.copy (a c : A) : (copy a c).Flat := .gate _ _ _ _

theorem Cmd.Flat.each {l : List α} {f : α → Cmd A} (h : ∀ x ∈ l, (f x).Flat) : (each l f).Flat := by
  induction l with
  | nil => exact .nop
  | cons x l ih =>
      exact .seq (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Cmd.Flat.orInto (acc : A) (l : List α) (src : α → A) : (orInto acc l src).Flat :=
  .seq (.put _ _) (.each fun _ _ => .gate _ _ _ _)

theorem Cmd.Flat.andLits (acc : A) (l : List α) (src : α → A) (lit : α → Bool) :
    (andLits acc l src lit).Flat :=
  .seq (.put _ _) (.each fun _ _ => .gate _ _ _ _)

theorem Cmd.Flat.tape (I : Type) (zero : A) (inp : I → A) (reg : ℕ → A) (l : List (Circuit.Instruction I)) :
    (tapeCmd zero inp reg l).Flat := by
  induction l with
  | nil => exact .nop
  | cons i l ih => exact .seq ih (.gate _ _ _ _)

theorem Cmd.Flat.net (I O : Type) (zero : A) (inp : I → A) (reg : ℕ → A) (c : Circuit.Net I O) (outs : List O)
    (cell : O → A) : (netCmd zero inp reg c outs cell).Flat :=
  .seq (.tape I zero inp reg c.ops) (.each fun _ _ => .copy _ _)

theorem Cmd.Flat.rename {B : Type} (f : A → B) {p : Cmd A} (h : p.Flat) : (p.rename f).Flat := by
  induction h with
  | nop => exact .nop
  | gate => exact .gate _ _ _ _
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | test _ _ _ ihp ihq => exact .test _ ihp ihq

/-- The top of a level around a body: one loop of bound `k` around the body. -/
theorem Level.run_top (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : Cmd A) :
    (L.run k l hit body).top ≤ max (k + 1) body.top := by
  have h1 : (L.pick l).Flat := .seq (.put _ _) (.each fun _ _ => .seq (.gate _ _ _ _) (.gate _ _ _ _))
  have h2 : (L.retire l).Flat := .each fun _ _ => .gate _ _ _ _
  have h3 : (L.again l hit).Flat := .seq (.orInto _ _ _) (.gate _ _ _ _)
  have h4 : (each l fun x => put true (L.wait x)).Flat := .each fun x _ => .put _ _
  have h5 := (Cmd.Flat.put false L.seen).top
  simp only [Level.run, Level.scan, Level.step, Cmd.top, h1.top, h2.top, h3.top, h4.top, h5,
    Nat.zero_max, Nat.max_zero]
  exact le_rfl

end ATSPCore.Cells

namespace ATSPCore.Build
open ATSPCore.Cells ATSPCore.Emit
variable {A : Type} [DecidableEq A]

/-- The opcode of a node of a command tree. -/
abbrev Tag := Fin 5

/-- The three operand positions of a node. -/
inductive Pos where
  | first
  | second
  | third
  deriving DecidableEq

instance : Fintype Pos := ⟨{Pos.first, Pos.second, Pos.third}, by intro x; cases x <;> simp⟩

instance : Emit.Enum Pos :=
  ⟨⟨[Pos.first, Pos.second, Pos.third], by
    intro x; cases x <;> simp, by decide⟩⟩

/-- One node of a command tree: its opcode, and for a gate its table and
cells, for a test or a loop its cell and, for a loop, its bound. -/
inductive Node (A : Type)
  | nop
  | gate (f : Bool → Bool → Bool) (a b c : A)
  | seqN
  | testN (a : A)
  | loopN (n : ℕ) (a : A)

namespace Node
/-- The opcode tag of a node. -/
def tag : Node A → Tag
  | .nop => 0
  | .gate _ _ _ _ => 1
  | .seqN => 2
  | .testN _ => 3
  | .loopN _ _ => 4

/-- The table bit `(u, w)` of a node. -/
def table : Node A → Bool → Bool → Bool
  | .gate f _ _ _, u, w => f u w
  | .nop, _, _ => false
  | .seqN, _, _ => false
  | .testN _, _, _ => false
  | .loopN _ _, _, _ => false

/-- The cell in position `i` of a node, where it has one. -/
def cellAt : Node A → Pos → Option A
  | .gate _ x _ _, .first => some x
  | .gate _ _ y _, .second => some y
  | .gate _ _ _ z, .third => some z
  | .testN x, .first => some x
  | .testN _, .second => none
  | .testN _, .third => none
  | .loopN _ x, .first => some x
  | .loopN _ _, .second => none
  | .loopN _ _, .third => none
  | .nop, _ => none
  | .seqN, _ => none

omit [DecidableEq A] in
@[simp] lemma cellAt_nop (i : Pos) : Node.cellAt (A := A) .nop i = none := by cases i <;> rfl

omit [DecidableEq A] in
@[simp] lemma cellAt_seqN (i : Pos) : Node.cellAt (A := A) .seqN i = none := by cases i <;> rfl

omit [DecidableEq A] in
@[simp] lemma cellAt_gate_first (f : Bool → Bool → Bool) (x y z : A) :
    (Node.gate f x y z).cellAt .first = some x := rfl

omit [DecidableEq A] in
@[simp] lemma cellAt_gate_second (f : Bool → Bool → Bool) (x y z : A) :
    (Node.gate f x y z).cellAt .second = some y := rfl

omit [DecidableEq A] in
@[simp] lemma cellAt_gate_third (f : Bool → Bool → Bool) (x y z : A) :
    (Node.gate f x y z).cellAt .third = some z := rfl

omit [DecidableEq A] in
@[simp] lemma cellAt_testN_first (x : A) : (Node.testN x).cellAt .first = some x := rfl

omit [DecidableEq A] in
@[simp] lemma cellAt_testN_other (x : A) (i : Pos) (h : i ≠ Pos.first) :
    (Node.testN x).cellAt i = none := by
  cases i with
  | first => exact absurd rfl h
  | second => rfl
  | third => rfl

omit [DecidableEq A] in
@[simp] lemma cellAt_loopN_first (n : ℕ) (x : A) : (Node.loopN n x).cellAt .first = some x := rfl

omit [DecidableEq A] in
@[simp] lemma cellAt_loopN_other (n : ℕ) (x : A) (i : Pos) (h : i ≠ Pos.first) :
    (Node.loopN n x).cellAt i = none := by
  cases i with
  | first => exact absurd rfl h
  | second => rfl
  | third => rfl

/-- The dense address of the cell in position `i` of a node. -/
def line (n : Node A) (i : Pos) (a : A) : Bool := decide (n.cellAt i = some a)

/-- The largest loop bound of a node, plus one. -/
def top : Node A → ℕ
  | .loopN n _ => n + 1
  | _ => 0

end Node

/-- The nodes of a command in preorder. -/
def nodes : Cmd A → List (Node A)
  | .nop => [.nop]
  | .gate f a b c => [.gate f a b c]
  | .seq p q => .seqN :: (nodes p ++ nodes q)
  | .test a p q => .testN a :: (nodes p ++ nodes q)
  | .loop k a p => .loopN k a :: nodes p

omit [DecidableEq A] in
lemma nodes_length (p : Cmd A) : (nodes p).length = p.size := by
  induction p with
  | nop => rfl
  | gate f a b c => rfl
  | seq p q ihp ihq =>
    simp only [nodes, List.length_cons, List.length_append, Cmd.size, ihp, ihq]
  | test a p q ihp ihq =>
    simp only [nodes, List.length_cons, List.length_append, Cmd.size, ihp, ihq]
  | loop k a p ih => simp only [nodes, List.length_cons, Cmd.size, ih]

omit [DecidableEq A] in
lemma nodes_top (p : Cmd A) : ∀ n ∈ nodes p, n.top ≤ p.top := by
  induction p with
  | nop =>
    intro n h
    simp [nodes] at h
    subst h; exact le_rfl
  | gate f a b c =>
    intro n h
    simp [nodes] at h
    subst h; exact le_rfl
  | seq p q ihp ihq =>
    intro n h
    simp only [nodes, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst h; exact Nat.zero_le _
    · exact le_trans (ihp n h) (le_max_left _ _)
    · exact le_trans (ihq n h) (le_max_right _ _)
  | test a p q ihp ihq =>
    intro n h
    simp only [nodes, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst h; exact Nat.zero_le _
    · exact le_trans (ihp n h) (le_max_left _ _)
    · exact le_trans (ihq n h) (le_max_right _ _)
  | loop k a p ih =>
    intro n h
    simp only [nodes, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih n h) (le_max_right _ _)

lemma nodes_cells (p : Cmd A) : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → a ∈ p.cells := by
  induction p with
  | nop =>
    intro n h i a e
    simp [nodes] at h
    subst h; simp at e
  | gate f x y z =>
    intro n h i a e
    simp [nodes] at h
    subst h
    cases i <;> simp_all [Cmd.cells]
  | seq p q ihp ihq =>
    intro n h i a e
    simp only [nodes, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst h; simp at e
    · exact Finset.mem_union_left _ (ihp n h i a e)
    · exact Finset.mem_union_right _ (ihq n h i a e)
  | test x p q ihp ihq =>
    intro n h i a e
    simp only [nodes, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst h
      cases i <;> simp_all [Cmd.cells]
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihp n h i a e))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihq n h i a e))
  | loop k x p ih =>
    intro n h i a e
    simp only [nodes, List.mem_cons] at h
    rcases h with h | h
    · subst h
      cases i <;> simp_all [Cmd.cells]
    · exact Finset.mem_insert_of_mem (ih n h i a e)

omit [DecidableEq A] in
/-- The command read back from a list of nodes in preorder, and the rest of
the list, consuming at most `fuel` nodes. -/
def rebuild : (fuel : ℕ) → List (Node A) → Cmd A × List (Node A)
  | 0, _ => (.nop, [])
  | _ + 1, [] => (.nop, [])
  | _ + 1, .nop :: r => (.nop, r)
  | _ + 1, .gate f a b c :: r => (.gate f a b c, r)
  | fuel + 1, .seqN :: r =>
      match rebuild fuel r with
      | (p, r₁) => match rebuild fuel r₁ with
        | (q, r₂) => (.seq p q, r₂)
  | fuel + 1, .testN a :: r =>
      match rebuild fuel r with
      | (p, r₁) => match rebuild fuel r₁ with
        | (q, r₂) => (.test a p q, r₂)
  | fuel + 1, .loopN n a :: r =>
      match rebuild fuel r with
      | (p, r₁) => (.loop n a p, r₁)

omit [DecidableEq A] in
theorem rebuild_nodes (p : Cmd A) (fuel : ℕ) (rest : List (Node A)) (h : p.size ≤ fuel) :
    rebuild fuel (nodes p ++ rest) = (p, rest) := by
  induction p generalizing fuel rest with
  | nop => cases fuel with | zero => simp [Cmd.size] at h | succ f => rfl
  | gate f a b c => cases fuel with | zero => simp [Cmd.size] at h | succ f => rfl
  | seq p q ihp ihq =>
    cases fuel with
    | zero => simp [Cmd.size] at h
    | succ f =>
      simp only [Cmd.size] at h
      simp only [nodes, List.cons_append, List.append_assoc]
      rw [rebuild, ihp f _ (by omega)]
      simp only
      rw [ihq f _ (by omega)]
  | test a p q ihp ihq =>
    cases fuel with
    | zero => simp [Cmd.size] at h
    | succ f =>
      simp only [Cmd.size] at h
      simp only [nodes, List.cons_append, List.append_assoc]
      rw [rebuild, ihp f _ (by omega)]
      simp only
      rw [ihq f _ (by omega)]
  | loop k a p ih =>
    cases fuel with
    | zero => simp [Cmd.size] at h
    | succ f =>
      simp only [Cmd.size] at h
      simp only [nodes, List.cons_append]
      rw [rebuild, ih f _ (by omega)]

omit [DecidableEq A] in
theorem nodes_inj {p p' : Cmd A} (h : nodes p = nodes p') : p = p' := by
  have hlen := nodes_length p
  have hlen' := nodes_length p'
  have e₁ := rebuild_nodes p (nodes p).length [] (by omega)
  have e₂ := rebuild_nodes p' (nodes p').length [] (by omega)
  rw [h] at e₁
  exact congrArg Prod.fst (e₁.symm.trans e₂)


section Bits
variable {r : ℕ}

/-- The code cells of one node slot: the opcode, the four table bits, the
dense addresses of the three operand positions with one line per cell of the
layout, and the `v` bits of the loop bound. -/
abbrev NodeBits (v r : ℕ) :=
  Tag ⊕ (Bool × Bool) ⊕ (Pos × Fin r) ⊕ Fin v

/-- The cells of one node slot of the blueprint: the opcode, the four table
bits, three binary cell numbers of width `q`, and the `v` bits of the bound. -/
abbrev NodeCells (q v : ℕ) :=
  Tag ⊕ (Bool × Bool) ⊕ (Pos × Fin q) ⊕ Fin v

/-- The code cells of a command with at most `k` nodes on a layout of `r`
cells. -/
abbrev TCode (k v r : ℕ) := Fin k × NodeBits v r

/-- The blueprint cells of a command with at most `k` nodes. -/
abbrev TBp (k q v : ℕ) := Fin k × NodeCells q v

/-- The cells of the emitter on its own: the blueprint and the code. -/
abbrev TRoom (k q v r : ℕ) := TBp k q v ⊕ TCode k v r

/-- The bits of a node in the image, for the layout `at` of the `r` lines. -/
def nodeBits (v : ℕ) (lay : Fin r → A) (n : Node A) : NodeBits v r → Bool
  | .inl o => decide (n.tag = o)
  | .inr (.inl (u, w)) => n.table u w
  | .inr (.inr (.inl (i, e))) => n.line i (lay e)
  | .inr (.inr (.inr b)) => match n with
    | .loopN k _ => bit b.val k
    | _ => false

/-- The opcode bit of a node's own opcode is set. -/
lemma nodeBits_code (v : ℕ) (lay : Fin r → A) (n : Node A) :
    nodeBits v lay n (.inl n.tag) = true := by
  simp [nodeBits]

/-- A set line names its cell. -/
lemma line_set {n : Node A} {i : Pos} {a : A} (h : n.line i a = true) : n.cellAt i = some a := by
  simp only [Node.line, decide_eq_true_eq] at h
  exact h

/-- A line equal to a set line names the same cell. -/
lemma line_eq {n n' : Node A} {i : Pos} {a : A} (h : n.line i a = n'.line i a)
    (hc : n.cellAt i = some a) : n'.cellAt i = some a := by
  have e : n.line i a = true := by simp [Node.line, hc]
  exact line_set (e.symm.trans h).symm

/-- A node with a loop bound below `2 ^ v` is determined by the bits of its
lines, when the cells of both nodes are among the lines of the layout. -/
theorem nodeBits_inj {v : ℕ} {lay : Fin r → A}
    (hrange : ∀ i a, n.cellAt i = some a → ∃ e, lay e = a)
    (hrange' : ∀ i a, n'.cellAt i = some a → ∃ e, lay e = a)
    (ht : n.top ≤ 2 ^ v) (ht' : n'.top ≤ 2 ^ v) (h : nodeBits v lay n = nodeBits v lay n') :
    n = n' := by
  have hb := congrFun h (.inl n.tag)
  simp only [nodeBits] at hb
  have e : decide True = true := rfl
  rw [e] at hb
  have hc : n.tag = n'.tag := (decide_eq_true_iff.mp hb.symm).symm
  have htab : ∀ u w, n.table u w = n'.table u w := fun u w => congrFun h (.inr (.inl (u, w)))
  have hline : ∀ (i : Pos) (e : Fin r), n.line i (lay e) = n'.line i (lay e) :=
    fun i e => congrFun h (.inr (.inr (.inl (i, e))))
  have hbnd : ∀ b : Fin v, nodeBits v lay n (.inr (.inr (.inr b))) = nodeBits v lay n' (.inr (.inr (.inr b))) :=
    fun b => congrFun h _
  cases n <;> cases n' <;> simp [Node.tag] at hc
  case nop.nop => rfl
  case seqN.seqN => rfl
  case gate.gate f x y z f' x' y' z' =>
    have fe : f = f' := funext fun u => funext fun w => htab u w
    subst fe
    have hx : (Node.gate f x' y' z').cellAt .first = some x := by
      obtain ⟨e₀, he⟩ := hrange .first x rfl
      have hl := hline .first e₀
      rw [he] at hl
      exact line_eq hl rfl
    have hy : (Node.gate f x' y' z').cellAt .second = some y := by
      obtain ⟨e₀, he⟩ := hrange .second y rfl
      have hl := hline .second e₀
      rw [he] at hl
      exact line_eq hl rfl
    have hz : (Node.gate f x' y' z').cellAt .third = some z := by
      obtain ⟨e₀, he⟩ := hrange .third z rfl
      have hl := hline .third e₀
      rw [he] at hl
      exact line_eq hl rfl
    simp only [Node.cellAt, Option.some.injEq] at hx hy hz
    subst hx; subst hy; subst hz
    rfl
  case testN.testN x x' =>
    have hx : (Node.testN x').cellAt .first = some x := by
      obtain ⟨e₀, he⟩ := hrange .first x rfl
      have hl := hline .first e₀
      rw [he] at hl
      exact line_eq hl rfl
    simp only [Node.cellAt, Option.some.injEq] at hx
    subst hx
    rfl
  case loopN.loopN k x k' x' =>
    have hk : k = k' :=
      eq_of_bits (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) ht) (Nat.lt_of_lt_of_le (Nat.lt_succ_self k') ht')
        (fun b hb => hbnd ⟨b, hb⟩)
    have hx : (Node.loopN k' x').cellAt .first = some x := by
      obtain ⟨e₀, he⟩ := hrange .first x rfl
      have hl := hline .first e₀
      rw [he] at hl
      exact line_eq hl rfl
    simp only [Node.cellAt, Option.some.injEq] at hx
    subst hk; subst hx
    rfl

omit [DecidableEq A] in
/-- The image of a command on the layout `at`: the bits of its nodes in
preorder; a free slot is clear. -/
def treeImage (k v : ℕ) (lay : Fin r → A) (p : Cmd A) : TCode k v r → Bool
  | (j, x) => match (nodes p)[j.val]? with
    | some n => nodeBits v lay n x
    | none => false

omit [DecidableEq A] in
/-- The number of the cell in position `i` of a node; zero where the node has
no cell there. -/
def cellNumber (idx : A → ℕ) (n : Node A) (i : Pos) : ℕ :=
  match n.cellAt i with
  | some a => idx a
  | none => 0

omit [DecidableEq A] in
lemma cellNumber_some (idx : A → ℕ) {n : Node A} {i : Pos} {z : A} (h : n.cellAt i = some z) :
    cellNumber idx n i = idx z := by
  unfold cellNumber
  rw [h]

omit [DecidableEq A] in
lemma cellNumber_none (idx : A → ℕ) {n : Node A} {i : Pos} (h : n.cellAt i = none) :
    cellNumber idx n i = 0 := by
  unfold cellNumber
  rw [h]

omit [DecidableEq A] in
/-- The bits of a node's slot of the blueprint. -/
def nodeCells (q v : ℕ) (idx : A → ℕ) (n : Node A) : NodeCells q v → Bool
  | .inl o => decide (n.tag = o)
  | .inr (.inl (u, w)) => n.table u w
  | .inr (.inr (.inl (i, b))) => bit b.val (cellNumber idx n i)
  | .inr (.inr (.inr b)) => match n with
    | .loopN k _ => bit b.val k
    | _ => false

omit [DecidableEq A] in
/-- The blueprint of a command: one slot per node in preorder; a free slot is
clear. -/
def treeBlueprint (k q v : ℕ) (idx : A → ℕ) (p : Cmd A) : TBp k q v → Bool
  | (j, x) => match (nodes p)[j.val]? with
    | some n => nodeCells q v idx n x
    | none => false

/-- The slot of a node of the command holds the bits of that node. -/
lemma treeImage_slot {k v : ℕ} {lay : Fin r → A} {p : Cmd A} {j : ℕ} (hj : j < k)
    (e : (nodes p)[j]? = some n) (x : NodeBits v r) :
    treeImage k v lay p (⟨j, hj⟩, x) = nodeBits v lay n x := by
  simp only [treeImage, e]

omit [DecidableEq A] in
/-- The slot of a node of the blueprint holds the bits of that node. -/
lemma treeBlueprint_slot {k q v : ℕ} {p : Cmd A} {j : ℕ} (hj : j < k) (idx : A → ℕ)
    (e : (nodes p)[j]? = some n) (x : NodeCells q v) :
    treeBlueprint k q v idx p (⟨j, hj⟩, x) = nodeCells q v idx n x := by
  simp only [treeBlueprint, e]

/-- A slot of the image beyond the nodes of the command is clear. -/
lemma treeImage_free {k v : ℕ} {lay : Fin r → A} {p : Cmd A} {j : ℕ} (hj : j < k)
    (e : (nodes p)[j]? = none) (x : NodeBits v r) :
    treeImage k v lay p (⟨j, hj⟩, x) = false := by
  simp only [treeImage, e]

omit [DecidableEq A] in
/-- A slot of the blueprint beyond the nodes of the command is clear. -/
lemma treeBlueprint_free {k q v : ℕ} {p : Cmd A} {j : ℕ} (hj : j < k) (idx : A → ℕ)
    (e : (nodes p)[j]? = none) (x : NodeCells q v) :
    treeBlueprint k q v idx p (⟨j, hj⟩, x) = false := by
  simp only [treeBlueprint, e]

/-- Two commands with at most `k` nodes, loop bounds below `2 ^ v` and cells
that are lines of the same layout are equal when their images are. -/
theorem image_unique {k v : ℕ} {lay : Fin r → A}
    {p p' : Cmd A}
    (hat : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∃ e, lay e = a)
    (hat' : ∀ n ∈ nodes p', ∀ i a, n.cellAt i = some a → ∃ e, lay e = a)
    (hk : p.size ≤ k) (hk' : p'.size ≤ k) (ht : p.top ≤ 2 ^ v) (ht' : p'.top ≤ 2 ^ v)
    (h : treeImage k v lay p = treeImage k v lay p') : p = p' := by
  have key : ∀ j : ℕ, (nodes p)[j]? = (nodes p')[j]? := by
    intro j
    cases e : (nodes p)[j]? with
    | none =>
      cases e' : (nodes p')[j]? with
      | none => rfl
      | some n' =>
        exfalso
        have hj : j < k := by
          have hm := (List.getElem?_eq_some_iff.mp e').1
          rw [nodes_length] at hm
          omega
        have hx : ∀ x, treeImage k v lay p (⟨j, hj⟩, x) = false := fun x => by
          simp only [treeImage, e]
        have hb := congrFun h (⟨j, hj⟩, Sum.inl (α := Tag) n'.tag)
        rw [hx, treeImage_slot hj e', nodeBits_code] at hb
        exact Bool.noConfusion hb
    | some n =>
      cases e' : (nodes p')[j]? with
      | none =>
        exfalso
        have hj : j < k := by
          have hm := (List.getElem?_eq_some_iff.mp e).1
          rw [nodes_length] at hm
          omega
        have hx : ∀ x, treeImage k v lay p' (⟨j, hj⟩, x) = false := fun x => by
          simp only [treeImage, e']
        have hb := congrFun h (⟨j, hj⟩, Sum.inl (α := Tag) n.tag)
        rw [hx, treeImage_slot hj e, nodeBits_code] at hb
        exact Bool.noConfusion hb
      | some n' =>
        have hj : j < k := by
          have hm := (List.getElem?_eq_some_iff.mp e).1
          rw [nodes_length] at hm
          omega
        have hb : nodeBits v lay n = nodeBits v lay n' := funext fun x => by
          have hx := congrFun h (⟨j, hj⟩, x)
          rw [treeImage_slot hj e, treeImage_slot hj e'] at hx
          exact hx
        have hm := List.mem_of_getElem? e
        have hm' := List.mem_of_getElem? e'
        rw [nodeBits_inj (n := n) (n' := n') (hat n hm) (hat' n' hm')
          (le_trans (nodes_top p n hm) ht) (le_trans (nodes_top p' n' hm') ht') hb]
  exact nodes_inj (List.ext_getElem? key)

end Bits

section Instances
variable {k q v r : ℕ}

instance : DecidableEq (NodeCells q v) := by infer_instance

instance : DecidableEq (NodeBits v r) := by infer_instance

instance : DecidableEq (TCode k v r) := by infer_instance

instance : DecidableEq (TBp k q v) := by infer_instance

instance : DecidableEq (TRoom k q v r) := by infer_instance

end Instances
section Emitter
variable {C : Type} {k q v r : ℕ}

/-- The value of an address line: the `q` blueprint bits of a cell number. -/
def idxValue (pc : Fin q → C) (s : Store C) (e : ℕ) : Bool :=
  allOf (List.finRange q) (fun b : Fin q => decide (s (pc b) = bit b.val e))

omit [DecidableEq A] in
/-- The value of an address line whose bits hold a number below `2 ^ q`. -/
lemma idxValue_bits {m e : ℕ} (pc : Fin q → C) (s : Store C) (hb : ∀ b : Fin q, s (pc b) = bit b.val m)
    (hm : m < 2 ^ q) (he : e < 2 ^ q) : idxValue pc s e = decide (m = e) := by
  unfold idxValue
  rw [allOf_congr (fun b _ => by rw [hb b]), allOf_bits hm he]

omit [DecidableEq A] in
/-- The value of an address line depends only on the blueprint bits. -/
lemma idxValue_congr (pc : Fin q → C) (e : ℕ) {s t : Store C} (h : ∀ b, s (pc b) = t (pc b)) :
    idxValue pc s e = idxValue pc t e := by
  unfold idxValue
  rw [allOf_congr (fun b _ => by rw [h b])]

omit [DecidableEq A] in
/-- The block of one address line: the bits of the cell number equal those of
the line's number. -/
def idxLine (pc : Fin q → C) (cl : C) (e : ℕ) : Cmd C :=
  andLits cl (List.finRange q) pc (fun b => bit b.val e)

omit [DecidableEq A] in
theorem idxLine_run [DecidableEq C] {pc : Fin q → C} {cl : C} (e : ℕ) (far : ∀ b, pc b ≠ cl)
    (s : Store C) :
    ∃ s', Runs (idxLine pc cl e) s s' (q + 1) ∧ s' cl = idxValue pc s e ∧
      ∀ z, z ≠ cl → s' z = s z := by
  obtain ⟨s', run, val, keep⟩ :=
    run_andLits cl (List.finRange q) pc (fun b => bit b.val e) (fun b _ => far b) s
  rw [List.length_finRange] at run
  exact ⟨s', run, val, keep⟩

omit [DecidableEq A] in
/-- The block of one code bit: a copy of a blueprint bit, or one address line. -/
def treeAtomCmd (q : ℕ) (bpc : TBp k q v → C) (clc : TCode k v r → C) (num : Fin r → ℕ) :
    TCode k v r → Cmd C
  | (j, .inl o) => copy (bpc (j, .inl o)) (clc (j, .inl o))
  | (j, .inr (.inl t)) => copy (bpc (j, .inr (.inl t))) (clc (j, .inr (.inl t)))
  | (j, .inr (.inr (.inl (i, e)))) =>
      idxLine (fun b => bpc (j, .inr (.inr (.inl (i, b))))) (clc (j, .inr (.inr (.inl (i, e)))))
        (num e)
  | (j, .inr (.inr (.inr b))) => copy (bpc (j, .inr (.inr (.inr b)))) (clc (j, .inr (.inr (.inr b))))

omit [DecidableEq A] in
/-- The value of a code bit, read from the blueprint. -/
def treeAtomValue (q : ℕ) (bpc : TBp k q v → C) (num : Fin r → ℕ) (s : Store C) : TCode k v r → Bool
  | (j, .inl o) => s (bpc (j, .inl o))
  | (j, .inr (.inl t)) => s (bpc (j, .inr (.inl t)))
  | (j, .inr (.inr (.inl (i, e)))) =>
      idxValue (fun b => bpc (j, .inr (.inr (.inl (i, b))))) s (num e)
  | (j, .inr (.inr (.inr b))) => s (bpc (j, .inr (.inr (.inr b))))

omit [DecidableEq A] in
lemma treeAtomValue_congr (q : ℕ) (bpc : TBp k q v → C) (num : Fin r → ℕ) (y : TCode k v r)
    {s t : Store C} (h : ∀ x, s (bpc x) = t (bpc x)) :
    treeAtomValue q bpc num s y = treeAtomValue q bpc num t y := by
  match y with
  | (j, .inl o) => exact h _
  | (j, .inr (.inl t)) => exact h _
  | (j, .inr (.inr (.inl (i, e)))) => exact idxValue_congr _ _ fun b => h _
  | (j, .inr (.inr (.inr b))) => exact h _

omit [DecidableEq A] in
/-- One block runs from any store within `q + 1` steps, touching only its own
code cell. -/
theorem treeAtom_run [DecidableEq C] (q : ℕ) (bpc : TBp k q v → C) (clc : TCode k v r → C)
    (num : Fin r → ℕ) (far : ∀ x y, bpc x ≠ clc y) (y : TCode k v r) (s : Store C) :
    ∃ s' t, Runs (treeAtomCmd q bpc clc num y) s s' t ∧ t ≤ q + 1 ∧
      (∀ z, z ≠ clc y → s' z = s z) ∧ s' (clc y) = treeAtomValue q bpc num s y := by
  match y with
  | (j, .inl o) =>
      obtain ⟨s', t, run, ht, keep, val⟩ := copy_block _ _ s
      exact ⟨s', t, run, ht.trans (Nat.succ_pos _), keep, val⟩
  | (j, .inr (.inl t)) =>
      obtain ⟨s', t, run, ht, keep, val⟩ := copy_block _ _ s
      exact ⟨s', t, run, ht.trans (Nat.succ_pos _), keep, val⟩
  | (j, .inr (.inr (.inl (i, e)))) =>
      obtain ⟨s', run, val, keep⟩ :=
        idxLine_run (q := q) (num e) (fun b => far (j, .inr (.inr (.inl (i, b)))) _) s
      exact ⟨s', q + 1, run, le_rfl, keep, val⟩
  | (j, .inr (.inr (.inr b))) =>
      obtain ⟨s', t, run, ht, keep, val⟩ := copy_block _ _ s
      exact ⟨s', t, run, ht.trans (Nat.succ_pos _), keep, val⟩

omit [DecidableEq A] in
/-- One block in the form of a list of blocks. -/
theorem treeAtom_block [DecidableEq C] (q : ℕ) (bpc : TBp k q v → C) (clc : TCode k v r → C)
    (num : Fin r → ℕ) (far : ∀ x y, bpc x ≠ clc y) (y : TCode k v r) (s : Store C) :
    ∃ s' t, Runs (treeAtomCmd q bpc clc num y) s s' t ∧ t ≤ q + 1 ∧
      (∀ z, z ∉ ({clc y} : Finset C) → s' z = s z) ∧
      ∀ z ∈ ({clc y} : Finset C), s' z = treeAtomValue q bpc num s y := by
  obtain ⟨s', t, run, ht, keep, val⟩ := treeAtom_run q bpc clc num far y s
  refine ⟨s', t, run, ht, fun z hz => keep z fun h => hz (Finset.mem_singleton.mpr h), ?_⟩
  intro z hz
  rw [Finset.mem_singleton.mp hz]
  exact val

omit [DecidableEq A] in
lemma size_treeAtomCmd (q : ℕ) (bpc : TBp k q v → C) (clc : TCode k v r → C) (num : Fin r → ℕ)
    (y : TCode k v r) : (treeAtomCmd q bpc clc num y).size ≤ 2 * q + 3 := by
  match y with
  | (j, .inl o) => simp [treeAtomCmd, copy, Cmd.size]
  | (j, .inr (.inl t)) => simp [treeAtomCmd, copy, Cmd.size]
  | (j, .inr (.inr (.inl (i, e)))) =>
      rw [treeAtomCmd, idxLine, size_andLits, List.length_finRange]
  | (j, .inr (.inr (.inr b))) => simp [treeAtomCmd, copy, Cmd.size]

omit [DecidableEq A] in
lemma uses_treeAtomCmd (q : ℕ) (bpc : TBp k q v → C) (clc : TCode k v r → C) (num : Fin r → ℕ)
    {Q : C → Prop} (hb : ∀ x, Q (bpc x)) (hc : ∀ y, Q (clc y)) (y : TCode k v r) :
    (treeAtomCmd q bpc clc num y).Uses Q := by
  match y with
  | (j, .inl o) => simp [treeAtomCmd, copy, Cmd.Uses, hb, hc]
  | (j, .inr (.inl t)) => simp [treeAtomCmd, copy, Cmd.Uses, hb, hc]
  | (j, .inr (.inr (.inl (i, e)))) =>
      simp only [treeAtomCmd, idxLine, uses_andLits]
      exact ⟨hc _, fun b _ => hb _⟩
  | (j, .inr (.inr (.inr b))) => simp [treeAtomCmd, copy, Cmd.Uses, hb, hc]

/-- The bits of a node's blueprint slot give the bits of its image: the numbers of
the lines are positive and separate the lines. -/
lemma treeAtomValue_node {n : Node A} (idx : A → ℕ) (lay : Fin r → A) (num : Fin r → ℕ)
    (hnum : ∀ e, num e = idx (lay e)) (hsep : ∀ e e', idx (lay e) = idx (lay e') → lay e = lay e')
    (hpos : ∀ e, 0 < num e) (hlt : ∀ e, num e < 2 ^ q)
    (hcell : ∀ i a, n.cellAt i = some a → ∃ e, lay e = a) (j : Fin k) (x : NodeBits v r)
    (bpc : TBp k q v → C) (s : Store C) (hs : ∀ y, s (bpc (j, y)) = nodeCells q v idx n y) :
    treeAtomValue q bpc num s (j, x) = nodeBits v lay n x := by
  have hnum' (i : Pos) : cellNumber idx n i < 2 ^ q := by
    cases h : n.cellAt i with
    | none =>
        rw [cellNumber_none idx h]
        exact Nat.two_pow_pos _
    | some a =>
        obtain ⟨e₀, he⟩ := hcell i a h
        rw [cellNumber_some idx h, ← he, ← hnum e₀]
        exact hlt e₀
  have bits (i : Pos) (b : Fin q) :
      s (bpc (j, .inr (.inr (.inl (i, b))))) = bit b.val (cellNumber idx n i) := hs _
  match x with
  | .inl o => exact hs _
  | .inr (.inl t) => exact hs _
  | .inr (.inr (.inl (i, e))) =>
      rw [treeAtomValue, idxValue_bits _ s (bits i) (hnum' i) (hlt e)]
      simp only [nodeBits, Node.line]
      cases h : n.cellAt i with
      | none =>
          rw [cellNumber_none idx h, decide_eq_false (by
            have hp := hpos e
            exact fun eq => by omega)]
          rfl
      | some z =>
          obtain ⟨e₀, he⟩ := hcell i z h
          rw [cellNumber_some idx h, ← he, hnum e]
          exact decide_congr'
            ⟨fun eq => congrArg some (hsep e₀ e eq), fun eq => congrArg idx (Option.some.inj eq)⟩ _ _
  | .inr (.inr (.inr b)) => exact hs _

omit [DecidableEq A] in
/-- A free slot of the blueprint gives clear code bits: its cell number is
zero, which no line has. -/
lemma treeAtomValue_free (num : Fin r → ℕ) (hpos : ∀ e, 0 < num e) (hlt : ∀ e, num e < 2 ^ q)
    (j : Fin k) (x : NodeBits v r) (bpc : TBp k q v → C) (s : Store C)
    (hs : ∀ y, s (bpc (j, y)) = false) :
    treeAtomValue q bpc num s (j, x) = false := by
  have bits (i : Pos) (b : Fin q) : s (bpc (j, .inr (.inr (.inl (i, b))))) = bit b.val 0 := by
    rw [hs]; simp [bit]
  match x with
  | .inl o => exact hs _
  | .inr (.inl t) => exact hs _
  | .inr (.inr (.inl (i, e))) =>
      rw [treeAtomValue, idxValue_bits _ s (bits i) (Nat.two_pow_pos q) (hlt e),
        decide_eq_false (by
          have hp := hpos e
          exact fun eq => by omega)]
  | .inr (.inr (.inr b)) => exact hs _

end Emitter

section Run
variable {C : Type} [DecidableEq C] {k q v r : ℕ}

omit [DecidableEq A] in
/-- The emitter: one block per code cell, in the order of `Enum`. -/
def treeEmitCmd (q : ℕ) (bpc : TBp k q v → C) (clc : TCode k v r → C) (num : Fin r → ℕ) : Cmd C :=
  each (Emit.Enum.items (TCode k v r)) (treeAtomCmd q bpc clc num)

/-- The emitter writes the image of the command whose blueprint the store holds. -/
theorem treeEmitCmd_run (p : Cmd A) (k q v : ℕ) (lay : Fin r → A) (idx : A → ℕ)
    (hsep : ∀ e e', idx (lay e) = idx (lay e') → lay e = lay e')
    (hpos : ∀ e, 0 < idx (lay e)) (hlt : ∀ e, idx (lay e) < 2 ^ q)
    (hat : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∃ e, lay e = a)
    (bpc : TBp k q v → C) (clc : TCode k v r → C) (inj : ∀ x y, clc x = clc y → x = y)
    (far : ∀ x y, bpc x ≠ clc y) (s : Store C) (hs : ∀ x, s (bpc x) = treeBlueprint k q v idx p x) :
    ∃ s' t, Runs (treeEmitCmd q bpc clc (fun e => idx (lay e))) s s' t ∧
      t ≤ Fintype.card (TCode k v r) * (q + 1) ∧
      (∀ y, s' (clc y) = treeImage k v lay p y) ∧ ∀ z, (∀ y, z ≠ clc y) → s' z = s z := by
  have gc : ∀ x ∈ Emit.Enum.items (TCode k v r), ∀ s₁ t₁ : Store C,
      (∀ z, (∀ y ∈ Emit.Enum.items (TCode k v r), z ∉ ({clc y} : Finset C)) → s₁ z = t₁ z) →
      ∀ (z : C), treeAtomValue q bpc (fun e => idx (lay e)) s₁ x =
        treeAtomValue q bpc (fun e => idx (lay e)) t₁ x := by
    intro x _ s₁ t₁ h _
    have hb : ∀ b : TBp k q v, s₁ (bpc b) = t₁ (bpc b) := fun b =>
      h (bpc b) fun y _ hm => far b y (Finset.mem_singleton.mp hm)
    exact treeAtomValue_congr q bpc _ x hb
  have ap : ∀ x ∈ Emit.Enum.items (TCode k v r), ∀ y ∈ Emit.Enum.items (TCode k v r), x ≠ y →
      ∀ z ∈ ({clc x} : Finset C), z ∉ ({clc y} : Finset C) := fun x _ y _ ne z hz hz' =>
    ne (inj _ _ ((Finset.mem_singleton.mp hz).symm.trans (Finset.mem_singleton.mp hz')))
  obtain ⟨s', t, run, ht, keep, val⟩ := each_blocks (Emit.Enum.items (TCode k v r))
    (treeAtomCmd q bpc clc (fun e => idx (lay e))) (fun y => {clc y}) (q + 1)
    (fun y s' _ => treeAtomValue q bpc (fun e => idx (lay e)) s' y)
    (Emit.Enum.nodup) (fun y _ s' => treeAtom_block q bpc clc _ far y s') gc ap s
  rw [Emit.Enum.count] at ht
  refine ⟨s', t, run, ht, ?_, fun z hz => keep z fun y _ h => hz y (Finset.mem_singleton.mp h)⟩
  intro y
  obtain ⟨j, x⟩ := y
  rw [val (j, x) (Emit.Enum.full _) _ (Finset.mem_singleton_self _)]
  have hb (y' : NodeCells q v) : s (bpc (j, y')) = treeBlueprint k q v idx p (j, y') := hs _
  cases e : (nodes p)[j.val]? with
  | some n =>
      rw [treeImage_slot j.isLt e]
      refine treeAtomValue_node idx lay (fun e => idx (lay e)) (fun e => rfl) hsep hpos hlt
        (hat n (List.mem_of_getElem? e)) j x bpc s ?_
      intro y'
      exact (hb y').trans (treeBlueprint_slot j.isLt idx e y')
  | none =>
      rw [treeImage_free j.isLt e]
      refine treeAtomValue_free _ hpos hlt j x bpc s ?_
      intro y'
      exact (hb y').trans (treeBlueprint_free j.isLt idx e y')

end Run

section Own
variable [DecidableEq C] {k q v r : ℕ}

omit [DecidableEq A] in
/-- The emitter on its own cells. -/
def treeEmitter (k q v r : ℕ) (num : Fin r → ℕ) : Cmd (TRoom k q v r) :=
  treeEmitCmd q (Sum.inl : TBp k q v → TRoom k q v r) (Sum.inr : TCode k v r → TRoom k q v r) num

/-- The emitter writes the image of the command whose blueprint the store holds. -/
theorem cell_tree (p : Cmd A) (k q v : ℕ) (lay : Fin r → A) (idx : A → ℕ)
    (hsep : ∀ e e', idx (lay e) = idx (lay e') → lay e = lay e')
    (hpos : ∀ e, 0 < idx (lay e)) (hlt : ∀ e, idx (lay e) < 2 ^ q)
    (hat : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∃ e, lay e = a)
    (s : Store (TRoom k q v r)) (hs : ∀ x, s (.inl x) = treeBlueprint k q v idx p x) :
    ∃ s' t, Runs (treeEmitter k q v r (fun e => idx (lay e))) s s' t ∧
      t ≤ Fintype.card (TCode k v r) * (q + 1) ∧
      (∀ y, s' (.inr y) = treeImage k v lay p y) ∧ ∀ z, (∀ y, z ≠ Sum.inr y) → s' z = s z :=
  treeEmitCmd_run p k q v lay idx hsep hpos hlt hat Sum.inl Sum.inr (fun _ _ h => Sum.inr.inj h)
    (fun _ _ h => Sum.inl_ne_inr h) s hs

omit [DecidableEq A] in
/-- The emitter mentions only the blueprint and the code cells. -/
theorem treeEmitter_cells (k q v r : ℕ) (num : Fin r → ℕ) {Q : TRoom k q v r → Prop}
    (hb : ∀ x : TBp k q v, Q (Sum.inl x)) (hc : ∀ y : TCode k v r, Q (Sum.inr y))
    (z : TRoom k q v r) (hz : z ∈ (treeEmitter k q v r num).cells) : Q z := by
  have h : (treeEmitter k q v r num).Uses Q := by
    unfold treeEmitter treeEmitCmd
    exact uses_each.mpr fun y _ => uses_treeAtomCmd q _ _ _ hb hc y
  exact ((uses_cells (treeEmitter k q v r num)).mono (fun z hz => h.cells z hz)).cells z hz

omit [DecidableEq A] in
/-- The bits of the image of a command: per node the opcode, the four table
bits, three lines per cell of the layout and the bound. -/
def treeCount (r k v : ℕ) : ℕ := k * (5 + 4 + 3 * r + v)

omit [DecidableEq A] in
/-- The blocks of the emitter: one per bit of the image. -/
lemma tree_count (k v r : ℕ) : Fintype.card (TCode k v r) = treeCount r k v := by
  have hp : Fintype.card Pos = 3 := by decide
  simp only [TCode, NodeBits, Tag, treeCount, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, hp]
  ring

omit [DecidableEq A] in
/-- The code of the emitter: one block per bit of the image. -/
lemma treeEmitter_code (k q v r : ℕ) (num : Fin r → ℕ) :
    (treeEmitter k q v r num).size ≤ treeCount r k v * (2 * q + 4) + 1 := by
  unfold treeEmitter treeEmitCmd
  have h := size_each (Emit.Enum.items (TCode k v r))
    (treeAtomCmd q (Sum.inl : TBp k q v → TRoom k q v r) (Sum.inr : TCode k v r → TRoom k q v r) num)
    (k := 2 * q + 3) (fun y _ => size_treeAtomCmd q _ _ num y)
  rw [Emit.Enum.count, tree_count] at h
  exact h

end Own

section Constructed

omit [DecidableEq A] in
/-- The construction time of a command: one block per bit of its image, each
within `q + 1` steps. -/
def treeTime (r k q v : ℕ) : ℕ := treeCount r k v * (q + 1)

omit [DecidableEq A] in
/-- The construction time is at most the fifth power of the largest of the
cell count, the node bound and the width of the loop bounds, plus two. -/
lemma treeTime_le (r k v : ℕ) :
    treeTime r k (Nat.clog 2 (r + 1)) v ≤ (max r (max k (v + 1)) + 2) ^ 5 := by
  unfold treeTime treeCount
  have hc : Nat.clog 2 (r + 1) + 1 ≤ max r (max k (v + 1)) + 2 := by
    have := clog_le (r + 1)
    omega
  have hk : k ≤ max r (max k (v + 1)) := by omega
  have hcv : 9 + 3 * r + v ≤ 9 + 4 * max r (max k (v + 1)) := by omega
  have h1 : k * (9 + 3 * r + v) * (Nat.clog 2 (r + 1) + 1) ≤
      max r (max k (v + 1)) * (9 + 4 * max r (max k (v + 1))) * (max r (max k (v + 1)) + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hk hcv) hc
  refine h1.trans ?_
  have h2 : max r (max k (v + 1)) * (9 + 4 * max r (max k (v + 1))) * (max r (max k (v + 1)) + 2) ≤
      4 * (max r (max k (v + 1)) + 2) ^ 3 := by
    nlinarith
  have h3 : 4 * (max r (max k (v + 1)) + 2) ^ 3 ≤
      (max r (max k (v + 1)) + 2) ^ 2 * (max r (max k (v + 1)) + 2) ^ 3 :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have hpow : (max r (max k (v + 1)) + 2) ^ 2 * (max r (max k (v + 1)) + 2) ^ 3 =
      (max r (max k (v + 1)) + 2) ^ 5 := by
    rw [← Nat.pow_add]
  exact (h2.trans h3).trans hpow.le

/-- The cell of line `e` of a finite set: the cell of number `e` in the set. -/
noncomputable def lineCell (S : Finset A) (e : Fin S.card) : A := (S.equivFin.symm e : A)

omit [DecidableEq A] in
lemma lineCell_mem (S : Finset A) (e : Fin S.card) : lineCell S e ∈ S :=
  (S.equivFin.symm e).2

omit [DecidableEq A] in
lemma lineCell_surj (S : Finset A) {a : A} (h : a ∈ S) : ∃ e, lineCell S e = a :=
  ⟨S.equivFin ⟨a, h⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩

omit [DecidableEq A] in
lemma lineCell_injective (S : Finset A) : Function.Injective (lineCell S) := fun _ _ h =>
  (S.equivFin.symm.injective (Subtype.ext h))

/-- The number of a cell of a finite set in that set, plus one; zero outside the set. -/
noncomputable def cellIndex (S : Finset A) (z : A) : ℕ :=
  if h : z ∈ S then ((S.equivFin ⟨z, h⟩ : Fin S.card) : ℕ) + 1 else 0

lemma cellIndex_pos (S : Finset A) {z : A} (h : z ∈ S) : 0 < cellIndex S z := by
  unfold cellIndex
  rw [dite_eq_left h]
  exact Nat.succ_pos _

lemma cellIndex_lt (S : Finset A) {z : A} (h : z ∈ S) :
    cellIndex S z < 2 ^ Nat.clog 2 (S.card + 1) := by
  unfold cellIndex
  rw [dite_eq_left h]
  exact lt_of_lt_of_le (Nat.succ_lt_succ ((S.equivFin ⟨z, h⟩ : Fin S.card)).isLt)
    (Nat.le_pow_clog (by omega) _)

lemma cellIndex_injective (S : Finset A) {z z' : A} (h : z ∈ S) (h' : z' ∈ S)
    (e : cellIndex S z = cellIndex S z') : z = z' := by
  unfold cellIndex at e
  rw [dite_eq_left h, dite_eq_left h'] at e
  have ev : ((S.equivFin ⟨z, h⟩ : Fin S.card) : ℕ) = ((S.equivFin ⟨z', h'⟩ : Fin S.card) : ℕ) :=
    Nat.succ.inj e
  have fu : S.equivFin ⟨z, h⟩ = S.equivFin ⟨z', h'⟩ := Fin.val_injective ev
  exact congrArg Subtype.val (S.equivFin.injective fu)

/-- A command with cells in the room `S` is constructed in `S` within the node
bound `k` and the width `v` when, from every store holding the blueprint of
the command on the blueprint cells of the room, the emitter writes its image
within `treeTime` of the room and touches no other cell. -/
def TreeConstructed (p : Cmd A) (S : Finset A) (k v : ℕ) : Prop :=
  p.cells ⊆ S ∧
    ∀ s : Store (TRoom k (Nat.clog 2 (S.card + 1)) v S.card),
      (∀ x, s (.inl x) = treeBlueprint k (Nat.clog 2 (S.card + 1)) v (cellIndex S) p x) →
      ∃ s' t, Runs (treeEmitter k (Nat.clog 2 (S.card + 1)) v S.card
          (fun e => cellIndex S (lineCell S e))) s s' t ∧
        t ≤ treeTime S.card k (Nat.clog 2 (S.card + 1)) v ∧
        (∀ y, s' (.inr y) = treeImage k v (lineCell S) p y) ∧
        ∀ z, (∀ y, z ≠ Sum.inr y) → s' z = s z

/-- Every command is constructed in every room that holds its cells, within
the time of the room's size, the node bound `k` and the width `v`; the
emitter needs neither the node bound nor the width to hold, only the
uniqueness of the written image does. -/
theorem tree_constructed_of_size (p : Cmd A) (S : Finset A) (hsub : p.cells ⊆ S) (k v : ℕ) :
    TreeConstructed p S k v := by
  refine ⟨hsub, fun s hs => ?_⟩
  have hcell : ∀ n ∈ nodes p, ∀ i a, n.cellAt i = some a → ∃ e, lineCell S e = a :=
    fun n hn i a ha => lineCell_surj _ (hsub (nodes_cells p n hn i a ha))
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    cell_tree p k (Nat.clog 2 (S.card + 1)) v (lay := lineCell S) (cellIndex S)
    (fun e e' h => by
      rw [lineCell_injective _ (cellIndex_injective _ (lineCell_mem _ e) (lineCell_mem _ e') h)])
    (fun e => cellIndex_pos _ (lineCell_mem _ e)) (fun e => cellIndex_lt _ (lineCell_mem _ e)) hcell s hs
  refine ⟨s', t, run, ?_, val, keep⟩
  unfold treeTime
  rw [← tree_count]
  exact ht

/-- A constructed command is determined by the cells the emitter writes: no
other command of at most `k` nodes, loop bounds below `2 ^ v` and cells in
the room has that image. -/
theorem tree_constructed_unique {p : Cmd A} {S : Finset A} {k v : ℕ} (h : TreeConstructed p S k v)
    (hk : p.size ≤ k) (hv : p.top ≤ 2 ^ v)
    (s : Store (TRoom k (Nat.clog 2 (S.card + 1)) v S.card))
    (hs : ∀ x, s (.inl x) = treeBlueprint k _ v (cellIndex S) p x) :
    ∃ s' : Store (TRoom k (Nat.clog 2 (S.card + 1)) v S.card),
      (∀ y, s' (.inr y) = treeImage k v (lineCell S) p y) ∧
      ∀ p'' : Cmd A, p''.cells ⊆ S → p''.size ≤ k → p''.top ≤ 2 ^ v →
        treeImage k v (lineCell S) p'' = (fun y => s' (.inr y)) → p'' = p := by
  obtain ⟨s', t, _, _, val, _⟩ := h.2 s hs
  refine ⟨s', val, fun p'' hU'' hk'' hv'' hval => ?_⟩
  refine image_unique (lay := lineCell S) (fun n hn i a ha => lineCell_surj _ (hU'' (nodes_cells p'' n hn i a ha)))
    (fun n hn i a ha => lineCell_surj _ (h.1 (nodes_cells p n hn i a ha))) hk'' hk hv'' hv ?_
  funext y
  exact (congrFun hval y).trans (val y)

/-- The construction time in closed form: the fifth power of the largest of
the room's size, the node bound and the width of the loop bounds, plus two. -/
theorem TreeConstructed.fifth {p : Cmd A} {S : Finset A} {k v : ℕ} (h : TreeConstructed p S k v)
    (s : Store (TRoom k (Nat.clog 2 (S.card + 1)) v S.card))
    (hs : ∀ x, s (.inl x) = treeBlueprint k _ v (cellIndex S) p x) :
    ∃ s' t, Runs (treeEmitter k _ v S.card (fun e => cellIndex S (lineCell S e))) s s' t ∧
      t ≤ (max S.card (max k (v + 1)) + 2) ^ 5 ∧
      (∀ y, s' (.inr y) = treeImage k v (lineCell S) p y) ∧
      ∀ z, (∀ y, z ≠ Sum.inr y) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ := h.2 s hs
  exact ⟨s', t, run, ht.trans (treeTime_le _ _ _), val, keep⟩

/-! ### Rooms -/

/-- A command is laid out within the room bound `R`, the node bound `K` and
the width `v` when it lies in a room of at most `R` cells, has at most `K`
nodes, loop bounds below `2 ^ v`, and is constructed in that room from the
blueprint of its nodes; by `tree_constructed_unique` the written image then
determines it among the commands of at most `K` nodes, loop bounds below
`2 ^ v` and cells in the room. -/
def LaidOut (p : Cmd A) (R K v : ℕ) : Prop :=
  ∃ S : Finset A, S.card ≤ R ∧ p.size ≤ K ∧ p.top ≤ 2 ^ v ∧ TreeConstructed p S K v

/-- The time of a laid-out command: from every store holding the blueprint of
the command on the blueprint cells of its room, the emitter writes its image
within the fifth power of the largest of the room bound, the node bound and
the width, plus two. -/
theorem LaidOut.time {p : Cmd A} {R K v : ℕ} (h : LaidOut p R K v) :
    ∃ S : Finset A, S.card ≤ R ∧
      ∀ s : Store (TRoom K (Nat.clog 2 (S.card + 1)) v S.card),
        (∀ x, s (.inl x) = treeBlueprint K _ v (cellIndex S) p x) →
        ∃ s' t, Runs (treeEmitter K _ v S.card (fun e => cellIndex S (lineCell S e))) s s' t ∧
          t ≤ (max R (max K (v + 1)) + 2) ^ 5 ∧
          (∀ y, s' (.inr y) = treeImage K v (lineCell S) p y) ∧
          ∀ z, (∀ y, z ≠ Sum.inr y) → s' z = s z := by
  obtain ⟨S, hR, -, -, hC⟩ := h
  refine ⟨S, hR, fun s hs => ?_⟩
  obtain ⟨s', t, run, ht, val, keep⟩ := hC.fifth s hs
  refine ⟨s', t, run, ht.trans ?_, val, keep⟩
  exact Nat.pow_le_pow_left
    (show max S.card (max K (v + 1)) + 2 ≤ max R (max K (v + 1)) + 2 by omega) 5

/-- A laid-out command is determined by the cells the emitter writes, among
the commands of at most `K` nodes, loop bounds below `2 ^ v` and cells in its
room. -/
theorem LaidOut.unique {p : Cmd A} {R K v : ℕ} (h : LaidOut p R K v) :
    ∃ S : Finset A, S.card ≤ R ∧
      ∀ s : Store (TRoom K (Nat.clog 2 (S.card + 1)) v S.card),
        (∀ x, s (.inl x) = treeBlueprint K _ v (cellIndex S) p x) →
        ∃ s' : Store (TRoom K (Nat.clog 2 (S.card + 1)) v S.card),
          (∀ y, s' (.inr y) = treeImage K v (lineCell S) p y) ∧
          ∀ p'' : Cmd A, p''.cells ⊆ S → p''.size ≤ K → p''.top ≤ 2 ^ v →
            treeImage K v (lineCell S) p'' = (fun y => s' (.inr y)) → p'' = p := by
  obtain ⟨S, hR, hK, hv, hC⟩ := h
  exact ⟨S, hR, fun s hs => tree_constructed_unique hC hK hv s hs⟩

/-- A command with at most `W` cells outside a set `T` lies in the room `T ∪
`p.cells` of at most `U + W` cells when `T` has at most `U` cells. -/
lemma card_room_union (p : Cmd A) (T : Finset A) {U W : ℕ} (hT : T.card ≤ U)
    (hW : (p.cells \ T).card ≤ W) : (T ∪ p.cells).card ≤ U + W := by
  have e : T ∪ p.cells = T ∪ (p.cells \ T) := Finset.union_sdiff_self_eq_union.symm
  rw [e]
  refine le_trans (Finset.card_union_le _ _) ?_
  omega

/-- A command with at most `K` nodes, loop bounds below `2 ^ v` and at most
`W` cells outside a set `T` of at most `U` cells is laid out within the room
bound `U + W`: its room is `T` with its own cells. -/
theorem laidOut_room (p : Cmd A) (T : Finset A) (U W K v : ℕ) (hT : T.card ≤ U)
    (hW : (p.cells \ T).card ≤ W) (hK : p.size ≤ K) (hv : p.top ≤ 2 ^ v) :
    LaidOut p (U + W) K v :=
  ⟨T ∪ p.cells, card_room_union p T hT hW, hK, hv,
    tree_constructed_of_size p _ (fun _ hz => Finset.mem_union_right _ hz) K v⟩

end Constructed
end ATSPCore.Build
