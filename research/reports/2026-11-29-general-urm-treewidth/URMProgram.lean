import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import URMEdge
import URMReadout

-- Finish each declaration here before checking its dependents.
set_option Elab.async false

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMChoice
variable {b n m j k : ℕ} {R : Type} [CommRing R]

/-- A fixed width suffices. Label slots follow a vertex throughout its
connected bag subtree and may be reused once the vertex is forgotten. -/
abbrev State (b : ℕ) := Σ n : ℕ, Σ m : ℕ, Row b n m

private def dimEq (F : ℕ → Type) [∀ i, DecidableEq (F i)] :
    DecidableEq (Σ i, F i) := inferInstance

private def orderedEq {α : Type} [LinearOrder α] : DecidableEq α := inferInstance

/-- Compare the two dimensions before using the order on rows of
that shape. Collection and the root probe use the same decision. -/
instance instDecidableEqState (b : ℕ) : DecidableEq (State b) :=
  @dimEq (fun n => Σ m : ℕ, Row b n m) fun n =>
    @dimEq (Row b n) fun m => @orderedEq _ (RowOrder.order b n m)

def Good (u : State b) :=
  Clean u.2.2 ∧ u.1 ≤ 3*b ∧ u.2.1 ≤ 3*b ∧ canonical u.2.2 = u.2.2

def key (s : Row b n m) : State b := ⟨n,m,canonical s⟩

def initial (b : ℕ) : Row b 0 0 :=
  (fun _ => false,fun _ => false,Fin.elim0,Fin.elim0,fun _ => 0)

theorem initial_good (b : ℕ) : Good (key (initial b)) := by
  refine ⟨clean_canonical _ ?_,Nat.zero_le _,Nat.zero_le _,canonical_idem _⟩
  exact ⟨fun i => Fin.elim0 i,fun _ _ => ⟨rfl,fun e => Fin.elim0 e⟩⟩

section Codes
variable {E : Type} [Fintype E] (a : Fin b → Bool)
    {q : ℕ} (f : Fin q → E) (hf : Function.Surjective f)

/-- Compare codes by a deterministic array. Pad unused bag positions
only here, after the rank extensions have been enumerated. -/
def array (c : Code (Pins a E)) : Token b q → ℕ :=
  Sum.elim (fun i => if h : a i = true then (c (.inl ⟨i,h⟩)).val else 0)
    (fun j => (c (.inr (f j))).val)

include hf in
theorem array_injective : Function.Injective (array a f) := by
  intro c d eq
  funext i
  apply Fin.ext
  cases i with
  | inl i => simpa [array,i.property] using congrFun eq (.inl i.val)
  | inr e =>
    obtain ⟨j,rfl⟩ := hf e
    exact congrFun eq (.inr j)

/-- The comparison key is the same list as in RowOrder.tokens.
Lift once, directly from lists. Neither comparison nor its decision
requires an order instance on token functions. -/
def codeKey (c : Code (Pins a E)) : List ℕ :=
  List.ofFn (array a f c ∘ (finSumFinEquiv.symm : Fin (b+q) → Token b q))

include hf in
theorem codeKey_injective : Function.Injective (codeKey a f) := by
  intro c d h
  apply array_injective a f hf
  funext i
  let e : Token b q ≃ Fin (b+q) := finSumFinEquiv
  have eq : array a f c ∘ e.symm = array a f d ∘ e.symm := List.ofFn_injective h
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun eq (e i)

def codeOrder (hf : Function.Surjective f) : LinearOrder (Code (Pins a E)) :=
  LinearOrder.lift' (codeKey a f) (codeKey_injective a f hf)

/-- Resolve the relation, its decision and totality together, before
specializing to a function type with a pointwise partial order. -/
def orderedAttach {α : Type} [LinearOrder α] (S : Finset α) : List ↥S :=
  S.attach.sort (· ≤ ·)

theorem sorted_attach {α : Type} [LinearOrder α] (S : Finset α) :
    let xs := orderedAttach S
    xs.Nodup ∧ (∀ i : ↥S, i ∈ xs) ∧ xs.length = S.card := by
  dsimp only [orderedAttach]
  refine ⟨Finset.sort_nodup _ _, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_sort, Finset.mem_attach]
  · simp

/-- The executable comparison is on lists, even for a subtype of a
function space. Supply all four arguments to sort directly. -/
def keyedAttach {α : Type} (g : α → List ℕ) (hg : Function.Injective g)
    (S : Finset α) : List ↥S :=
  @Finset.sort ↥S S.attach (fun x y => g x.val ≤ g y.val)
    (fun x y => (inferInstance : LinearOrder (List ℕ)).toDecidableLE (g x.val) (g y.val))
    ⟨fun _ _ _ h k => le_trans h k⟩
    ⟨fun _ _ h k => Subtype.ext (hg (le_antisymm h k))⟩
    ⟨fun x y => le_total (g x.val) (g y.val)⟩

/-- The lifted order is needed only to reuse the abstract sort proofs.
The decision in the lift reduces to the same list comparison. -/
theorem keyedAttach_ordered {α : Type} (g : α → List ℕ) (hg : Function.Injective g)
    (S : Finset α) :
    keyedAttach g hg S = @orderedAttach α (LinearOrder.lift' g hg) S := rfl

theorem keyedAttach_spec {α : Type} (g : α → List ℕ) (hg : Function.Injective g)
    (S : Finset α) :
    let xs := keyedAttach g hg S
    xs.Pairwise (fun x y => g x.val < g y.val) ∧
      xs.Nodup ∧ (∀ i : ↥S, i ∈ xs) ∧ xs.length = S.card := by
  rw [keyedAttach_ordered]
  letI : LinearOrder α := LinearOrder.lift' g hg
  exact ⟨(Finset.sortedLT_sort S.attach).pairwise, sorted_attach S⟩

def enumerate (hf : Function.Surjective f) (S : Finset (Code (Pins a E))) : List ↥S :=
  keyedAttach (codeKey a f) (codeKey_injective a f hf) S

include hf in
theorem enumerate_ordered (S : Finset (Code (Pins a E))) :
    enumerate a f hf S = @orderedAttach _ (codeOrder a f hf) S :=
  keyedAttach_ordered (codeKey a f) (codeKey_injective a f hf) S

include hf in
theorem enumerate_strict (S : Finset (Code (Pins a E))) :
    (enumerate a f hf S).Pairwise (fun x y => codeKey a f x.val < codeKey a f y.val) :=
  (keyedAttach_spec (codeKey a f) (codeKey_injective a f hf) S).1

include hf in
theorem enumeration (S : Finset (Code (Pins a E))) :
    (enumerate a f hf S).Nodup ∧ (∀ i : ↥S, i ∈ enumerate a f hf S) ∧
    (enumerate a f hf S).length = S.card := by
  rw [enumerate_ordered]
  exact @sorted_attach _ (codeOrder a f hf) S

include hf in
theorem mem_enumerate (S : Finset (Code (Pins a E))) (i : ↥S) :
    i ∈ enumerate a f hf S :=
  (enumeration a f hf S).2.1 i

include hf in
theorem nodup_enumerate (S : Finset (Code (Pins a E))) :
    (enumerate a f hf S).Nodup :=
  (enumeration a f hf S).1

end Codes

def insertCodes (s : Row b n m) : List ↥(Introduce.cells s) :=
  enumerate s.1 (Fin.cases none some : Fin (m+1) → Option (Fin m))
    (by
      intro v
      cases v with
      | none => exact ⟨0,rfl⟩
      | some i => exact ⟨i.succ,by simp⟩) (Introduce.cells s)

def joinCodes (s : Row b n m) (t : Row b k j) : List ↥(RowJoin.orders s t) :=
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  enumerate s.1 f f.surjective (RowJoin.orders s t)

def finish (delta : ℤ) (factor : R) (e : Output.Entry b) : State b × Value R :=
  (key e.2.2.1,delta,(e.2.2.2 : R) * factor)

theorem finish_good (delta : ℤ) (factor : R) (e : Output.Entry b) (h : Output.Proper e) :
    Good (finish delta factor e).1 :=
  ⟨clean_canonical _ h.1,h.2.1,h.2.2,canonical_idem _⟩

def introduce (x : Fin b) (u : State b) : Rows (State b) R :=
  let s := u.2.2
  if s.1 x then [] else
    (u,0,1) :: (insertCodes s).map fun c => (key (Introduce.activate s x c),0,1)

def forget (x : Fin b) (u : State b) : Rows (State b) R :=
  (Forget.branch u.2.2 x).toList.map (finish 0 1)

def edge (X : R) (x y : Fin b) (required allowed : Bool) (w : ℤ) (u : State b) :
    Rows (State b) R :=
  let s := u.2.2
  (if required then [] else (Edge.branch s x y false).toList.map (finish 0 1)) ++
  (if allowed then (Edge.branch s x y true).toList.map (finish w (-X)) else [])

def join (u v : State b) : Rows (State b) R :=
  ((joinCodes u.2.2 v.2.2).filterMap (RowJoin.combine u.2.2 v.2.2)).map (finish 0 1)

/-- The slot schedule, graph and node constraints are supplied by the
caller. Masks affect selection only. Each edge instruction is used once. -/
inductive Tree (b : ℕ) where
  | empty
  | add (x : Fin b) (t : Tree b)
  | drop (x : Fin b) (t : Tree b)
  | edge (x y : Fin b) (required allowed : Bool) (w : ℤ) (t : Tree b)
  | join (l r : Tree b)

def compile (X : R) : Tree b → Plan (State b) R
  | .empty => .leaf [(key (initial b),0,1)]
  | .add x t => .unary (introduce x) (compile X t)
  | .drop x t => .unary (forget x) (compile X t)
  | .edge x y req allow w t => .unary (edge X x y req allow w) (compile X t)
  | .join l r => .join join (compile X l) (compile X r)

def solve (X : R) (t : Tree b) : Option (Value R) :=
  @URMChoice.eval (State b) R inferInstance
    (@URMChoice.probe (State b) R inferInstance (instDecidableEqState b) (key (initial b)))
    (@URMChoice.table (State b) R inferInstance (instDecidableEqState b) (compile X t))

theorem solve_eval (X : R) (t : Tree b) :
    solve X t = URMChoice.eval (K := State b) (R := R)
    (@URMChoice.probe (State b) R inferInstance (instDecidableEqState b) (key (initial b)))
    (@URMChoice.table (State b) R inferInstance (instDecidableEqState b) (compile X t)) := rfl

/-- Replacing the table by all branch histories preserves the
answer. The only plan-specific step is table_exact. -/
theorem solve_histories (X : R) (t : Tree b) :
    solve X t = URMChoice.eval
      (@URMChoice.probe (State b) R inferInstance (instDecidableEqState b) (key (initial b)))
      (histories (compile X t)) := by
  rw [solve_eval]
  exact @URMChoice.table_exact (State b) R inferInstance (instDecidableEqState b)
    (compile X t) _

/-- With X the indeterminate this returns a signed histogram at the best
weight. The reference here is all successful numbered branch histories. -/
theorem solve_spec (X : R) (t : Tree b) :
    letI : DecidableEq (State b) := instDecidableEqState b
    let xs := histories (compile X t)
    let root := key (initial b)
    (solve X t = none ↔ root ∉ xs.map Prod.fst) ∧
    ∀ v, solve X t = some v →
      (∃ x ∈ xs, x.1 = root ∧ x.2.1 = v.1) ∧
      (∀ x ∈ xs, x.1 = root → x.2.1 ≤ v.1) ∧
      v.2 = (xs.map fun x => if x.1 = root then atWeight x.2 v.1 else 0).sum := by
  dsimp only
  rw [solve_histories]
  exact @URMChoice.history_readout (State b) R inferInstance (instDecidableEqState b)
    (key (initial b)) (histories (compile X t))

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.instDecidableEqState
#print axioms URMForestLift.Reduction.Summary.Bits.Program.initial_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.array_injective
#print axioms URMForestLift.Reduction.Summary.Bits.Program.codeKey
#print axioms URMForestLift.Reduction.Summary.Bits.Program.codeKey_injective
#print axioms URMForestLift.Reduction.Summary.Bits.Program.codeOrder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.orderedAttach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sorted_attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.keyedAttach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.keyedAttach_ordered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.keyedAttach_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.enumerate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.enumerate_ordered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.enumerate_strict
#print axioms URMForestLift.Reduction.Summary.Bits.Program.enumeration
#print axioms URMForestLift.Reduction.Summary.Bits.Program.mem_enumerate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.nodup_enumerate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.insertCodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.joinCodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.finish_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.introduce
#print axioms URMForestLift.Reduction.Summary.Bits.Program.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.compile
#print axioms URMChoice.probe
#print axioms URMChoice.table
#print axioms URMChoice.histories
#print axioms URMChoice.eval
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_eval
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_histories
#print axioms URMForestLift.Reduction.Summary.Bits.Program.solve_spec

-- An information message alone need not make the module build fail.
-- Check the two definitions as well as their specifications.
run_cmd do
  for decl in #[``URMForestLift.Reduction.Summary.Bits.Program.enumerate,
                ``URMForestLift.Reduction.Summary.Bits.Program.enumeration,
                ``URMForestLift.Reduction.Summary.Bits.Program.solve,
                ``URMForestLift.Reduction.Summary.Bits.Program.solve_spec] do
    let some info := (← Lean.getEnv).toKernelEnv.find? decl
      | throwError "Missing kernel declaration {decl}"
    let deps ← Lean.collectAxioms decl
    for dep in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        -- Report every affected root and distinguish a local problem
        -- from propagation through a helper or the compiled plan.
        Lean.logError m!"Unexpected dependency {dep} in {decl}"
        for child in info.getUsedConstantsAsSet.toArray do
          if (← Lean.collectAxioms child).contains dep then
            Lean.logError m!"Dependency path {decl} → {child} → {dep}"
