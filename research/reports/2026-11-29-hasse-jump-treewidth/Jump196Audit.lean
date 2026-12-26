import Lean.Util.CollectAxioms
import JumpPreorderGlue
import JumpPairLift
import JumpCountingLift
import HasseTwoProfiles
import JumpCliqueExtrema

/-! Audit of the five Lean files of PR #196 at head 828b529b1b (research/reports/
2026-11-29-hasse-jump-treewidth). The files are copied byte for byte; this audit restates their
theorems with the definitions written out, checks the definitional identities by `Iff.rfl` and
`rfl`, runs computable checks, and then inspects every declaration of the five modules. -/

/-! ### JumpPreorderGlue: gluing rational label witnesses -/

example (x : ℚ) : -1 < JumpPreorderGlue.boundedRank x ∧ JumpPreorderGlue.boundedRank x < 1 :=
  JumpPreorderGlue.boundedRank_bounds x

example : StrictMono JumpPreorderGlue.boundedRank := JumpPreorderGlue.boundedRank_strictMono

example {Bag : Type} [Fintype Bag] (b : Bag → ℚ) : StrictMono (JumpPreorderGlue.reparam b) :=
  JumpPreorderGlue.reparam_strictMono b

example {Bag : Type} [Fintype Bag] (b : Bag → ℚ) (i : Bag) :
    JumpPreorderGlue.reparam b (b i) = 2 * (JumpPreorderGlue.below b (b i) : ℚ) :=
  JumpPreorderGlue.reparam_at_bag b i

/-- Two labelings of sets `I`, `J` that agree by weak comparison on a common finite bag, reached
through `i₀`, `j₀`, are carried by strictly increasing reparametrizations of the rational line to
labelings that coincide on the bag and preserve exactly the comparisons of each side. -/
example {I J Bag : Type} [Fintype Bag] (f : I → ℚ) (g : J → ℚ) (i₀ : Bag → I) (j₀ : Bag → J)
    (same : ∀ u v, f (i₀ u) ≤ f (i₀ v) ↔ g (j₀ u) ≤ g (j₀ v)) :
    ∃ φ ψ : ℚ → ℚ, StrictMono φ ∧ StrictMono ψ ∧
      (∀ u, φ (f (i₀ u)) = ψ (g (j₀ u))) ∧
      (∀ u v, φ (f u) ≤ φ (f v) ↔ f u ≤ f v) ∧
      (∀ u v, ψ (g u) ≤ ψ (g v) ↔ g u ≤ g v) :=
  JumpPreorderGlue.glue_two_witnesses f g i₀ j₀ same

/-- The union witness: labelings of `A` and `B` agreeing on `A ∩ B` glue to one labeling of
`A ∪ B` that restricts to increasing reparametrizations of each. -/
example {α : Type} (A B : Set α) [Fintype ↑(A ∩ B)] (f : A → ℚ) (g : B → ℚ)
    (same : ∀ u v : ↑(A ∩ B),
      f ⟨u.1,u.2.1⟩ ≤ f ⟨v.1,v.2.1⟩ ↔ g ⟨u.1,u.2.2⟩ ≤ g ⟨v.1,v.2.2⟩) :
    ∃ h : ↑(A ∪ B) → ℚ, ∃ φ ψ : ℚ → ℚ,
      StrictMono φ ∧ StrictMono ψ ∧
      (∀ u : A, h ⟨u.1,Or.inl u.2⟩ = φ (f u)) ∧
      (∀ u : B, h ⟨u.1,Or.inr u.2⟩ = ψ (g u)) :=
  JumpPreorderGlue.glue_union_witness (f := f) (g := g) (same := same)

/-! ### JumpPairLift: the two-level lift with private pairs -/
section PairLift

open JumpPairLift

example {V : Type} (P : V → V → Prop) (a b : Node V) :
    LiftRel P a b ↔ (a.2 = false ∧ b.2 = true ∧ (a.1 = b.1 ∨ P a.1 b.1)) := Iff.rfl

example {V : Type} (pos : Node V → ℕ) : Packed pos ↔ ∀ v, pos (v, false) + 1 = pos (v, true) :=
  Iff.rfl

example {V : Type} (n : ℕ) (f : V → ℕ) :
    Dense n f ↔ Function.Injective f ∧ (∀ k < n, ∃ a, f a = k) ∧ ∀ a, f a < n := Iff.rfl

example {V : Type} [Fintype V] (P : V → V → Prop) (pos : Node V → ℕ) :
    (bumpSources P pos).card ≤ Fintype.card V :=
  bumpBound P pos

example {V : Type} (P : V → V → Prop) {a b c : Node V} : ¬ (LiftRel P a b ∧ LiftRel P b c) :=
  liftHeightTwo P

example {V : Type} [Fintype V] (P : V → V → Prop) (pos : Node V → ℕ)
    (hinj : Function.Injective pos) (rank : V → ℕ) (hRank : ∀ {a b}, P a b → rank a < rank b)
    (he : (bumpSources P pos).card = Fintype.card V) : Packed pos :=
  packedOfMax P pos hinj rank hRank he

example {V : Type} [Fintype V] (P : V → V → Prop) (pos : Node V → ℕ) (h : Packed pos) :
    (bumpSources P pos).card = Fintype.card V :=
  maxOfPacked P pos h

example {V : Type} (P : V → V → Prop) (irr : ∀ x, ¬ P x x) (pos : Node V → ℕ)
    (hinj : Function.Injective pos) (hp : Packed pos) :
    (∀ a b, LiftRel P a b → pos a < pos b) ↔
      (∀ x y, P x y → pos (x,false) < pos (y,false)) :=
  packedOrderIff P irr pos hinj hp

/-- The exact bijection: dense extensions of `(V, P)` and dense maximum-bump orders of the lift. -/
example {V : Type} [Fintype V] [PartialOrder V] (n : ℕ) (P : V → V → Prop)
    (hP : ∀ {a b}, P a b → a < b) :
    Nonempty ({f : V → ℕ // Dense n f ∧ (∀ a b, P a b → f a < f b)} ≃
    {pos : Node V → ℕ // Dense (2*n) pos ∧
      (∀ a b, LiftRel P a b → pos a < pos b) ∧
      (bumpSources P pos).card = Fintype.card V}) :=
  ⟨orderEquiv n P hP⟩

example {V : Type} (f : V → ℕ) (hinj : Function.Injective f) :
    Function.Injective (expandPair f) :=
  expandPairInjective f hinj

example {V : Type} (f : V → ℕ) : Packed (expandPair f) := expandPairPacked f

example {V : Type} (n : ℕ) (f : V → ℕ) (h : Dense n f) : Dense (2*n) (expandPair f) :=
  expandDense n f h

example {V : Type} (n : ℕ) (pos : Node V → ℕ) (h : Dense (2*n) pos) (pack : Packed pos) :
    Dense n (fun v => pos (v,false)/2) :=
  collapseDense n pos h pack

/-- Computable check: the pair lift of the dense order of a three-element set is dense. -/
example : Dense 6 (expandPair (fun v : Fin 3 => (v : ℕ))) :=
  expandDense 3 (fun v : Fin 3 => (v : ℕ))
    ⟨fun a b h => Fin.ext h, fun k hk => ⟨⟨k, by omega⟩, rfl⟩,
      fun a => a.isLt⟩

end PairLift

/-! ### JumpCountingLift: the triple lift -/
section CountingLift

open JumpCountingLift

example {V : Type} (P : V → V → Prop) (a b : Node V) :
    JumpCountingLift.LiftRel P a b ↔ ((a.1 = b.1 ∧ a.2 < b.2) ∨ (P a.1 b.1 ∧ a.2 = 0 ∧ b.2 = 2)) :=
  Iff.rfl

example {V : Type} (pos : Node V → ℕ) :
    JumpCountingLift.Packed pos ↔
      ∀ v, pos (v,0)+1 = pos (v,1) ∧ pos (v,1)+1 = pos (v,2) := Iff.rfl

example {V : Type} [Fintype V] (P : V → V → Prop) (pos : Node V → ℕ) :
    (JumpCountingLift.bumpSources P pos).card ≤ 2 * Fintype.card V :=
  JumpCountingLift.bumpBound P pos

example {V : Type} [Fintype V] (P : V → V → Prop) (pos : Node V → ℕ)
    (inj : Function.Injective pos)
    (he : (JumpCountingLift.bumpSources P pos).card = 2 * Fintype.card V) :
    JumpCountingLift.Packed pos :=
  JumpCountingLift.packedOfMax P pos inj he

example {V : Type} [Fintype V] (P : V → V → Prop) (pos : Node V → ℕ)
    (h : JumpCountingLift.Packed pos) :
    (JumpCountingLift.bumpSources P pos).card = 2 * Fintype.card V :=
  JumpCountingLift.maxOfPacked P pos h

example {V : Type} (P : V → V → Prop) (irr : ∀ x, ¬ P x x)
    (pos : Node V → ℕ) (inj : Function.Injective pos)
    (pack : JumpCountingLift.Packed pos) :
    (∀ a b, JumpCountingLift.LiftRel P a b → pos a < pos b) ↔
      (∀ x y, P x y → pos (x,0) < pos (y,0)) :=
  JumpCountingLift.packedOrderIff P irr pos inj pack

end CountingLift

/-! ### HasseTwoProfiles -/

example {V : Type} [PartialOrder V] {a b c d : V} (ab : a ⋖ b) (bc : b ⋖ c) (cd : c ⋖ d) :
    ¬ (a ⋖ d ∨ d ⋖ a) :=
  HasseTwoProfiles.noShortcut ab bc cd

example {V : Type} [PartialOrder V] {S N : Set V}
    (cross : ∀ u ∈ S, ∀ v ∈ N, u ⋖ v ∨ v ⋖ u) :
    ∃ R : Set V, ∀ a ∈ S, HasseTwoProfiles.outward N a = ∅ ∨
      HasseTwoProfiles.outward N a = R :=
  HasseTwoProfiles.twoProfiles cross

example {V : Type} (p : V → ℕ) (inj : Function.Injective p) {a b x y : V}
    (adj₁ : p x = p a + 1) (adj₂ : p y = p b + 1) (cross₁ : p a < p y) (cross₂ : p b < p x) :
    a = b ∧ x = y :=
  HasseTwoProfiles.adjacencyPorts p inj adj₁ adj₂ cross₁ cross₂

/-! ### JumpCliqueExtrema -/

example {V : Type} {W : Type} [LinearOrder W] (r : V → W) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∀ x ∈ A, ∀ y ∈ B, r x < r y) ↔ JumpCliqueExtrema.high r A hA < JumpCliqueExtrema.low r B hB :=
  JumpCliqueExtrema.rectangle_iff r hA hB

example {V : Type} {W : Type} [LinearOrder W] (r : V → W) (A B : Finset V) :
    (∀ x ∈ A, ∀ y ∈ B, r x < r y) ↔
      ∀ (hA : A.Nonempty) (hB : B.Nonempty), JumpCliqueExtrema.high r A hA < JumpCliqueExtrema.low r B hB :=
  JumpCliqueExtrema.rectangle_iff_allow_empty r A B

example {V : Type} [DecidableEq V] {W : Type} [LinearOrder W] (r : V → W) {A B : Finset V}
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    (∀ x ∈ A, ∀ y ∈ B, if x = a ∧ y = b then r x = r y else r x < r y) ↔
      r a = r b ∧ (∀ x ∈ A.erase a, r x < r b) ∧ (∀ y ∈ B.erase b, r a < r y) ∧
        (∀ x ∈ A.erase a, ∀ y ∈ B.erase b, r x < r y) :=
  JumpCliqueExtrema.marked_rectangle_iff r ha hb


open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut decls := 0
  let mut thms := 0
  let mut mods := 0
  let family : List Name :=
    [`JumpPreorderGlue, `JumpPairLift, `JumpCountingLift, `HasseTwoProfiles, `JumpCliqueExtrema]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if family.contains name then
      mods := mods + 1
      let before := thms
      for n in data.constNames do
        decls := decls + 1
        if (← getConstInfo n).isTheorem then thms := thms + 1
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n}"
        for a in (← collectAxioms n) do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n}"
          unless seen.contains a do seen := seen.push a
      IO.println s!"checked {name} {data.constNames.size} {thms - before}"
  if mods != 5 || decls == 0 then throwError "Expected 5 family modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
