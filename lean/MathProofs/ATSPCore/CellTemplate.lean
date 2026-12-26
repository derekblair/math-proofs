import MathProofs.ATSPCore.CellTree
import MathProofs.ATSPCore.CellWrite

/-! Command templates. Loop fields name binary dimensions and operands
name rows of a one-hot relocation table. The shape and gate tables are
fixed. A single dimension or operand may occur at many sites. -/
namespace ATSPCore.Build
open Cells
variable {A : Type} {k v r : ℕ} (loc : A → Fin r) (dim : ℕ → ℕ)

def instantiateCmd : Cmd A → Cmd (Fin r)
  | .nop => .nop
  | .gate f a b c => .gate f (loc a) (loc b) (loc c)
  | .seq p q => .seq (instantiateCmd p) (instantiateCmd q)
  | .test a p q => .test (loc a) (instantiateCmd p) (instantiateCmd q)
  | .loop j a p => .loop (dim j) (loc a) (instantiateCmd p)

def instantiateNode : Node A → Node (Fin r)
  | .nop => .nop
  | .gate f a b c => .gate f (loc a) (loc b) (loc c)
  | .seqN => .seqN
  | .testN a => .testN (loc a)
  | .loopN j a => .loopN (dim j) (loc a)

lemma template_nodes (p : Cmd A) :
    nodes (instantiateCmd loc dim p) = (nodes p).map (instantiateNode loc dim) := by
  induction p <;> simp_all [instantiateCmd, nodes, instantiateNode]

abbrev Param (A : Type) (v r : ℕ) := (A × Fin r) ⊕ (ℕ × Fin v)
abbrev TemplateRoom (A : Type) (k v r : ℕ) := Param A v r ⊕ TCode k v r

def paramBit : Param A v r → Bool
  | .inl (a,e) => decide (loc a = e)
  | .inr (j,b) => bit b.val (dim j)

def nodeSource (n : Node A) : NodeBits v r → Bool ⊕ Param A v r
  | .inl o => .inl (decide (n.tag = o))
  | .inr (.inl (u,w)) => .inl (n.table u w)
  | .inr (.inr (.inl (i,e))) => match n.cellAt i with
    | some a => .inr (.inl (a,e))
    | none => .inl false
  | .inr (.inr (.inr b)) => match n with
    | .loopN j _ => .inr (.inr (j,b))
    | _ => .inl false

lemma nodeSource_ok (n : Node A) (x : NodeBits v r) :
    Sum.elim id (paramBit loc dim) (nodeSource n x) =
      nodeBits v id (instantiateNode loc dim n) x := by
  rcases x with o | ⟨u,w⟩ | ⟨i,e⟩ | b
  · cases n <;> rfl
  · cases n <;> rfl
  · cases n <;> cases i <;>
      simp [instantiateNode, nodeSource, nodeBits, Node.line, Node.cellAt, paramBit]
  · cases n <;> rfl

def templateSource (p : Cmd A) (x : TCode k v r) : Bool ⊕ Param A v r :=
  match (nodes p)[x.1.val]? with
  | none => .inl false
  | some n => nodeSource n x.2

lemma templateSource_ok (p : Cmd A) (x : TCode k v r) :
    Sum.elim id (paramBit loc dim) (templateSource p x) =
      treeImage k v id (instantiateCmd loc dim p) x := by
  obtain ⟨j,b⟩ := x
  simp only [templateSource, treeImage, template_nodes, List.getElem?_map]
  cases (nodes p)[j.val]? with
  | none => rfl
  | some n => exact nodeSource_ok loc dim n b

def templateRead (p : Cmd A) (x : TCode k v r) : TemplateRoom A k v r :=
  match templateSource p x with
  | .inl _ => .inr x
  | .inr a => .inl a

def templateGate (p : Cmd A) (x : TCode k v r) (u _ : Bool) :=
  Sum.elim id (fun _ => u) (templateSource p x)

def templateGen (k v r : ℕ) (p : Cmd A) : Cmd (TemplateRoom A k v r) :=
  each (Emit.Enum.items (TCode k v r)) fun x =>
    .gate (templateGate p x) (templateRead p x) (.inr x) (.inr x)

theorem templateGen_size (p : Cmd A) (k v r : ℕ) :
    (templateGen k v r p).size = 2 * treeCount r k v + 1 := by
  rw [templateGen, size_each_gate, Emit.Enum.count, tree_count]

theorem templateGen_run [DecidableEq A] (p : Cmd A) (s : Store (TemplateRoom A k v r))
    (hs : ∀ a, s (.inl a) = paramBit loc dim a) :
    ∃ t, Runs (templateGen k v r p) s t (treeCount r k v) ∧
      (∀ x, t (.inr x) = treeImage k v id (instantiateCmd loc dim p) x) ∧
      ∀ a, t (.inl a) = s (.inl a) := by
  obtain ⟨t,run,out,keep⟩ := each_gates (Emit.Enum.items (TCode k v r))
    (templateGate p) (templateRead p) Sum.inr Sum.inr Emit.Enum.nodup (by
      intro x _ y _ ne
      simp [templateRead, ne]
      split <;> simp [ne]) s
  rw [Emit.Enum.count, tree_count] at run
  refine ⟨t,run,fun x => ?_,fun a => keep _ (fun _ _ => by simp)⟩
  rw [out x (Emit.Enum.full _), ← templateSource_ok]
  unfold templateGate templateRead
  cases templateSource p x <;> simp [hs]

lemma template_top (p : Cmd A) (h : ∀ j < p.top, dim j < 2^v) :
    (instantiateCmd loc dim p).top ≤ 2^v := by
  induction p with
  | nop | gate => exact Nat.zero_le _
  | seq a b ha hb | test _ a b ha hb =>
    simp only [Cmd.top] at h
    exact max_le (ha fun j hj => h j (by omega)) (hb fun j hj => h j (by omega))
  | loop j a p ih =>
    simp only [Cmd.top] at h
    exact max_le (h j (by omega)) (ih fun i hi => h i (by omega))

theorem template_exact [DecidableEq A] (p : Cmd A) (s : Store (TemplateRoom A k v r))
    (hs : ∀ a, s (.inl a) = paramBit loc dim a) (hk : p.size ≤ k)
    (hd : ∀ j < p.top, dim j < 2^v) :
    ∃ t, Runs (templateGen k v r p) s t (treeCount r k v) ∧
      ∀ q : Cmd (Fin r), q.size ≤ k → q.top ≤ 2^v →
        ((∀ x, t (.inr x) = treeImage k v id q x) ↔ q = instantiateCmd loc dim p) := by
  obtain ⟨t,run,out,_⟩ := templateGen_run loc dim p s hs
  refine ⟨t,run,fun q hq ht => ⟨fun e => ?_,fun h => h.symm ▸ out⟩⟩
  refine image_unique (lay := id) (fun _ _ _ a _ => ⟨a,rfl⟩)
    (fun _ _ _ a _ => ⟨a,rfl⟩) hq ?_ ht (template_top loc dim p hd)
    (funext fun x => (e x).symm.trans (out x))
  rw [← nodes_length, template_nodes, List.length_map, nodes_length]
  exact hk

end ATSPCore.Build
