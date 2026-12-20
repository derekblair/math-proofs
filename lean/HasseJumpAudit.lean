import Lean.Util.CollectAxioms
import MathProofs.HasseJump

/-! Check the definitions of bumps, jumps, dense position maps, the lift, packed orders, the
minimum-jump extensions and the parameterized problem by `rfl` and `Iff.rfl`; restate the
parsimonious lift, the known optimum, the unique optimal bump set, the treedepth and height
bounds of the lift, its polynomial-time construction and the corollary with the definitions
written out; run the computable constructions on small inputs; then inspect every declaration
of the imported project modules, including private ones. -/

open HasseJump HasseTreedepth Param Finset

universe u

/-! ### Definitions -/

example {X : Type u} [DecidableEq X] (lt : X → X → Prop) [DecidableRel lt] (a b : X) (l : List X) :
    bumps lt (a :: b :: l) = (if lt a b then 1 else 0) + bumps lt (b :: l) := rfl

example {X : Type u} [DecidableEq X] (lt : X → X → Prop) [DecidableRel lt] (w : List X) :
    @jumps X lt _ w = w.length - 1 - bumps lt w := rfl

example {X : Type u} (n : ℕ) (f : X → ℕ) :
    Dense n f ↔ Function.Injective f ∧ (∀ k < n, ∃ a, f a = k) ∧ ∀ a, f a < n := Iff.rfl

example {X : Type u} [DecidableEq X] [Fintype X] {w : List X} (hw : w.Nodup) (x y : X)
    (hx : x ∈ w) (hy : y ∈ w) :
    nextOf w x = some y ↔ w.idxOf x + 1 = w.idxOf y := by
  rw [nextOf_eq_some_iff hw]
  exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩

example {V : Type u} (P : V → V → Prop) (a b : Node V) :
    LiftRel P a b ↔ (a.2 = false ∧ b.2 = true ∧ (a.1 = b.1 ∨ P a.1 b.1)) := Iff.rfl

example {V : Type u} (pos : Node V → ℕ) :
    Packed pos ↔ ∀ v, pos (v, false) + 1 = pos (v, true) := Iff.rfl

example {X : Type u} [DecidableEq X] [Fintype X] (R : X → X → Prop) [DecidableRel R]
    (pos : X → ℕ) :
    bumpSet R pos = univ.filter (fun a => ∃ b, pos a + 1 = pos b ∧ R a b) := rfl

example {X : Type u} [DecidableEq X] [Fintype X] {R : X → X → Prop} [DecidableRel R]
    (S : Finset X) :
    maxBumps (R := R) S = (exts R S).sup (bumps R) := rfl

example {X : Type u} [DecidableEq X] [Fintype X] {R : X → X → Prop} [DecidableRel R]
    (S : Finset X) :
    minJumpExts (R := R) S = (exts R S).filter (fun w => bumps R w = maxBumps (R := R) S) := rfl

example {X : Type u} [DecidableEq X] [Fintype X] {R : X → X → Prop} [DecidableRel R]
    (S : Finset X) :
    minJumpCount (R := R) S =
      ((exts R S).filter (fun w => bumps R w = maxBumps (R := R) S)).card := rfl

example (lt : X → X → Prop) (a b : X) :
    Covers lt a b ↔ (lt a b ∧ ∀ z, lt a z → ¬ lt z b) := Iff.rfl

example (P : PosetCode) : minJumpCountCode P = minJumpCount (R := P.rel) univ := rfl

example (P : PosetCode) :
    (liftCode P).N = 2 * P.N ∧
      ∀ i j : Fin (2 * P.N), (liftCode P).lt i j =
        decide (LiftRel (Covers P.rel) ((copyE P).symm i) ((copyE P).symm j)) :=
  ⟨rfl, fun _ _ => rfl⟩

example (q : {Q : Poset // Q.code.height ≤ 2}) :
    heightTwoTd.I = {Q : Poset // Q.code.height ≤ 2} ∧ heightTwoTd.param q = q.1.code.td ∧
      heightTwoTd.size q = q.1.code.N :=
  ⟨rfl, rfl, rfl⟩

example (M : CostModel) (P : Parameterized) {β : Type} [Code β] (F : P.I → β) :
    FPTComputable M P F ↔ ∃ t, M.Runs F t ∧ ∃ (f : ℕ → ℕ) (e : ℕ),
      ∀ x, t x ≤ f (P.param x) * (P.size x + 1) ^ e := Iff.rfl

example (P : PosetCode) (hP : P.IsPoset) :
    posets.param ⟨P, hP⟩ = P.td + P.height ∧ posets.size ⟨P, hP⟩ = P.N := ⟨rfl, rfl⟩

/-! ### The parsimonious lift -/

/-- **Parsimonious lift.** The minimum-jump extensions of the lift of the cover relation of a
strict order are as many as the linear extensions of the order. -/
example {V : Type u} [DecidableEq V] [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
    [Std.Irrefl lt] [IsTrans V lt] :
    minJumpCount (X := Node V) (R := LiftRel (Covers lt)) univ = extCount lt univ :=
  minJumpCount_lift

/-- The same for coded posets. -/
example (P : PosetCode) (hP : P.IsPoset) :
    minJumpCountCode (liftCode P) = P.count :=
  minJumpCountCode_lift P hP

/-- **Known optimum.** Every minimum-jump extension of the lift has `|V| - 1` jumps. -/
example {V : Type u} [DecidableEq V] [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
    [Std.Irrefl lt] [IsTrans V lt] {w : List (Node V)}
    (h : w ∈ minJumpExts (R := LiftRel (Covers lt)) univ) :
    jumps (X := Node V) (R := LiftRel (Covers lt)) w = Fintype.card V - 1 :=
  jumps_minJumpExts_lift h

/-- **Unique optimal bump set.** In every minimum-jump extension of the lift each lower copy
is followed by its own upper copy. -/
example {V : Type u} [DecidableEq V] [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
    [Std.Irrefl lt] [IsTrans V lt] {w : List (Node V)}
    (h : w ∈ minJumpExts (R := LiftRel (Covers lt)) univ) (v : V) :
    nextOf w (v, false) = some (v, true) :=
  nextOf_minJumpExts_lift h v

/-- **Height and treedepth of the lift.** -/
example {V : Type u} (R : V → V → Prop) : HeightLE (LiftRel R) 2 := heightLE_lift R

example {V : Type u} (R adj : V → V → Prop) (hR : ∀ x y, R x y → adj x y ∨ adj y x)
    (hirr : ∀ x, ¬ R x x) (h : TreedepthLE adj d) :
    TreedepthLE (HasseAdj (LiftRel R)) (2 * d) := treedepthLE_lift R hR hirr h

example (P : PosetCode) : (liftCode P).height ≤ 2 := height_liftCode P

example (P : PosetCode) (hP : P.IsPoset) : (liftCode P).td ≤ 2 * P.td := td_liftCode P hP

/-- **The lift of a code is computed in polynomial time**, in every cost model. -/
example (M : CostModel) :
    ∃ t, M.Runs (fun P : PosetCode => liftCode P) t ∧ ∃ C e, ∀ P, t P ≤ C * (csize P + 1) ^ e := by
  obtain ⟨⟨t, hrun, C, e, h⟩, -⟩ := pts_liftCode (M := M)
  exact ⟨t, hrun, C, e, h⟩

/-! ### The corollary -/

/-- **Corollary.** In every cost model, if the number of minimum-jump extensions of a height-two
poset is computable in FPT time in the treedepth of its Hasse diagram, then the number of
linear extensions of every poset is computable in FPT time in the Hasse treedepth plus the
height. -/
example (M : CostModel)
    (hmin : FPTComputable M heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    FPTComputable M posets (fun P : Poset => P.code.count) :=
  fpt_of_w1_of_minJump M hmin

/-- Hence every problem of W[1] is FPT in `M`: counting minimum-jump extensions is W[1]-hard
under FPT Turing reductions, on posets of height two, in the Hasse treedepth. -/
example (M : CostModel)
    (hmin : FPTComputable M heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    ∀ P, W1 M P → FPT M P :=
  fpt_of_w1 M (fpt_of_w1_of_minJump M hmin)

/-- The same on the tree machine. -/
example
    (hmin : FPTComputable treeModel heightTwoTd fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) :
    ∀ P, W1 treeModel P → FPT treeModel P :=
  fpt_of_w1_of_minJump_tree hmin

/-! ### Computable checks -/

-- The bump count of a list, its jumps, its successors, the built rows of a lift, and the
-- cover bits read from a matrix.
#eval show IO Unit from do
  let r : ℕ → ℕ → Prop := fun a b => a < b
  unless bumps r [1, 2, 3] = 2 do throw (IO.userError "bumps [1,2,3]")
  unless bumps r [2, 1, 3] = 1 do throw (IO.userError "bumps [2,1,3]")
  unless bumps r [3, 2, 1] = 0 do throw (IO.userError "bumps [3,2,1]")
  unless jumps (R := r) [1, 2, 3] = 0 do throw (IO.userError "jumps [1,2,3]")
  unless jumps (R := r) [2, 1, 3] = 1 do throw (IO.userError "jumps [2,1,3]")
  unless jumps (R := r) [3, 2, 1] = 2 do throw (IO.userError "jumps [3,2,1]")
  unless nextOf [3, 1, 2] 3 = some 1 do throw (IO.userError "successor of 3")
  unless nextOf [3, 1, 2] 2 = none do throw (IO.userError "successor of 2")
  unless nextOf [3, 1, 2] 1 = some 2 do throw (IO.userError "successor of 1")
  unless bumps r [1, 2, 3] ≤ ([1, 2, 3] : List ℕ).length - 1 do throw (IO.userError "bump bound")
  -- the rows of the lift of the two-element chain 0 < 1: the copies of `v` are `2v`, `2v + 1`;
  -- the set entries are the private pairs (0, 1), (2, 3) and the lifted cover (0, 3)
  let P : PosetCode := ⟨2, fun i j => decide (i.val < j.val)⟩
  let rows := liftRows P
  unless rows = [[false, true, false, true], [false, false, false, false],
      [false, false, false, true], [false, false, false, false]] do
    throw (IO.userError s!"lift rows {rows}")
  unless rows.length = 2 * P.N do throw (IO.userError "lift rows length")
  unless rows.all (fun r => r.length = 2 * P.N) do throw (IO.userError "lift rows shape")
  -- covers of the chain 0 < 1 < 2 read from its rows
  let Q : PosetCode := ⟨3, fun i j => decide (i.val < j.val)⟩
  unless isCoverB (rowsOf Q.lt) 3 0 1 = true do throw (IO.userError "cover 0<1")
  unless isCoverB (rowsOf Q.lt) 3 1 2 = true do throw (IO.userError "cover 1<2")
  unless isCoverB (rowsOf Q.lt) 3 0 2 = false do throw (IO.userError "0<2 is not a cover")
  unless isCoverB (rowsOf Q.lt) 3 1 0 = false do throw (IO.userError "1<0")
  unless (liftRows Q).length = 6 do throw (IO.userError "lift of the three-chain")
  IO.println s!"bumps [1,2,3] = {bumps r [1,2,3]}, [2,1,3] = {bumps r [2,1,3]}, [3,2,1] = {bumps r [3,2,1]}; lift rows of 0 < 1: {rows.length} rows of {rows.head?.map (·.length) |>.getD 0}; cover bits of 0 < 1 < 2: {isCoverB (rowsOf Q.lt) 3 0 1} {isCoverB (rowsOf Q.lt) 3 1 2} {isCoverB (rowsOf Q.lt) 3 0 2}"

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut decls := 0
  let mut thms := 0
  let mut mods := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs).isPrefixOf name then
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
      if (`MathProofs.HasseJump).isPrefixOf name then
        IO.println s!"checked {name} {data.constNames.size} {thms - before}"
  if mods != 51 || decls == 0 then throwError "Expected 51 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
