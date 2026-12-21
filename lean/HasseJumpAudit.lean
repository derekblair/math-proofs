import Lean.Util.CollectAxioms
import MathProofs.HasseJump

/-! Check the definitions of bumps, jumps, dense position maps, the lift, packed orders, the
minimum-jump extensions and the parameterized problem by `rfl` and `Iff.rfl`; restate the
parsimonious lift, the known optimum, the unique optimal bump set, the treedepth and height
bounds of the lift, its polynomial-time construction and the corollary with the definitions
written out; restate the objective of the preorder dynamic programme (labelable selections),
the gluing of two labelings along a bag, and the states and tables of the programme, the four steps preserving the invariant of the tables, the
invariant along a schedule of an elimination forest and the value of the programme (the greatest
number of bumps); run the computable constructions on small inputs, the programme on a small
schedule among them; then
inspect every declaration of the imported project modules, including private ones. -/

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

/-! ### The objective of the programme and the states -/

example {X : Type u} [DecidableEq X] [Fintype X] (R : X → X → Prop) [DecidableRel R] (S : Finset X) :
    maxBumps (R := R) S = (exts R S).sup (bumps R) := rfl

example {X : Type u} [DecidableEq X] [Fintype X] {cov S : X → X → Bool} {lam : X → ℕ} :
    Real cov S lam ↔ (∀ x y, S x y = true → cov x y = true) ∧ OutOk S ∧ InOk S ∧ LabelOk cov S lam :=
  Iff.rfl

example {X : Type u} [DecidableEq X] [Fintype X] (S : X → X → Bool) (B : List X) (lam : X → ℕ) :
    stateOf S B lam = ⟨codeL B lam, inBits S B, outBits S B⟩ := rfl

example {X : Type u} [DecidableEq X] [Fintype X] {cov : X → X → Bool} {B : List X} {T : Table}
    (h : Correct cov B T) :
    (∀ e ∈ T, ∃ S lam, Real cov S lam ∧ e.2 ≤ cardRel S ∧ e.1 = stateOf S B lam) ∧
      (∀ S lam, Real cov S lam → ∃ w, (stateOf S B lam, w) ∈ T ∧ cardRel S ≤ w) :=
  ⟨h.1, h.2⟩

example {X : Type u} [DecidableEq X] [Fintype X] {cov : X → X → Bool} {B : List X} {T : Table} :
    Correct cov B T → (∀ e ∈ T, ∃ S lam, Real cov S lam ∧ e.2 ≤ cardRel S ∧ e.1 = stateOf S B lam) :=
  fun h => h.1

/-- **The objective.** For the covers of a strict order, the feasible selections are exactly the
bump sets of dense position maps up to size, and the greatest size of a feasible selection is
the greatest number of bumps. -/
example {X : Type u} [DecidableEq X] [Fintype X] {lt : X → X → Prop} [DecidableRel lt]
    [IsStrictOrder X lt] {pos : X → ℕ} {n : ℕ} (hinj : Function.Injective pos)
    (hsurj : ∀ t < n, ∃ a, pos a = t) (hbnd : ∀ a, pos a < n)
    (hres : ∀ a b, lt a b → pos a < pos b) :
    Feasible (coversB lt) (selOf lt pos) :=
  selOf_feasible hinj hsurj hbnd hres

example {X : Type u} [DecidableEq X] [Fintype X] {lt : X → X → Prop} [DecidableRel lt]
    [IsStrictOrder X lt] {S : X → X → Bool} (hF : Feasible (coversB lt) S) :
    ∃ w, w ∈ exts lt univ ∧ cardRel S ≤ bumps lt w :=
  feasible_realized hF

example {X : Type u} [DecidableEq X] [Fintype X] {lt : X → X → Prop} [DecidableRel lt]
    [IsStrictOrder X lt] :
    ∃ S, Feasible (coversB lt) S ∧ cardRel S = maxBumps (R := lt) univ :=
  exists_feasible_of_maxBumps (lt := lt)

example {X : Type u} [DecidableEq X] [Fintype X] {lt : X → X → Prop} [DecidableRel lt]
    [IsStrictOrder X lt] {S : X → X → Bool} (hF : Feasible (coversB lt) S) :
    cardRel S ≤ maxBumps (R := lt) univ :=
  cardRel_le_maxBumps hF

/-- **Gluing along a bag.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (B R₁ R₂ : Finset X) (lam₁ lam₂ : X → ℕ)
    (hB1 : B ⊆ R₁) (hB2 : B ⊆ R₂) (hcap : ∀ x ∈ R₁, x ∈ R₂ → x ∈ B)
    (hcode : ∀ x ∈ B, lvl B lam₁ (lam₁ x) = lvl B lam₂ (lam₂ x)) :
    ∃ lam : X → ℕ,
      (∀ x ∈ B, ∀ y ∈ B, (lam x ≤ lam y ↔ lam₁ x ≤ lam₁ y) ∧ (lam x ≤ lam y ↔ lam₂ x ≤ lam₂ y)) ∧
      (∀ x ∈ R₁, ∀ y ∈ R₁, (lam x ≤ lam y ↔ lam₁ x ≤ lam₁ y) ∧ (lam x = lam y ↔ lam₁ x = lam₁ y)) ∧
      (∀ x ∈ R₂, ∀ y ∈ R₂, (lam x ≤ lam y ↔ lam₂ x ≤ lam₂ y) ∧ (lam x = lam y ↔ lam₂ x = lam₂ y)) :=
  exists_glue B R₁ R₂ lam₁ lam₂ hB1 hB2 hcap hcode

/-- **The states.** The code of a labeling on a bag without repetitions counts itself, so the
state of a selection with a labeling is one of the programme's states; the code orders the bag
elements as the labeling does. -/
example {X : Type u} [DecidableEq X] [Fintype X] (B : List X) (lam : X → ℕ) (hb : B.Nodup)
    {p : ℕ} (hp : p < B.length) : cnt (codeL B lam) B.length p = (codeL B lam).getD p 0 :=
  cnt_codeL B lam hb hp

example {X : Type u} [DecidableEq X] [Fintype X] (S : X → X → Bool) (B : List X) (lam : X → ℕ)
    (hb : B.Nodup) : stateOf S B lam ∈ allStates B.length := stateOf_mem_allStates S B lam hb

example {X : Type u} [DecidableEq X] [Fintype X] (B : List X) (lam : X → ℕ) (hb : B.Nodup)
    {x y : X} (hx : x ∈ B) (hy : y ∈ B) :
    ((codeL B lam).getD (B.idxOf x) 0 ≤ (codeL B lam).getD (B.idxOf y) 0 ↔ lam x ≤ lam y) ∧
      ((codeL B lam).getD (B.idxOf x) 0 = (codeL B lam).getD (B.idxOf y) 0 ↔ lam x = lam y) :=
  codeL_mono B lam hb hx hy

example {X : Type u} [DecidableEq X] [Fintype X] {l : List ℕ} (b : ℕ) : (vecs b l.length).length = b ^ l.length :=
  length_vecs b l.length

example {s s' : State} (h : compat s s' = true) : s.g = s'.g := compat_eqN h

/-! ### The steps of the programme -/

/-- **The empty table is correct for the relation with no arcs.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (B : List X) (hb : B.Nodup) {U : List State}
    (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length) :
    Correct noArcs B (init U) :=
  init_correct B hb hU

/-- **Forgetting the last position keeps the table correct.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (B : List X) (c : X) (E : X → X → Bool) {T : Table}
    (hT : Correct E (B ++ [c]) T) (hb : (B ++ [c]).Nodup) : Correct E B (forgetTab T) :=
  forgetTab_correct B c E hT hb

/-- **Introducing an arc keeps the table correct.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (B : List X) (hb : B.Nodup) (E : X → X → Bool)
    (u v : X) (pa pb : ℕ) (hpa : pa < B.length) (hpb : pb < B.length) (hu : B[pa] = u)
    (hv : B[pb] = v) (hE : E u v = false) {U : List State}
    (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length) {T : Table} (hT : Correct E B T) :
    Correct (addArc E u v) B (arcStep U pa pb T) :=
  arcStep_correct B hb E u v pa pb hpa hpb hu hv hE hU hT

/-- **The join of two tables is correct for the union of two relations of arcs that are apart
with respect to the bag.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (B : List X) (hb : B.Nodup) (E₁ E₂ : X → X → Bool)
    (hA : Apart B E₁ E₂) {U : List State} (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length)
    {T₁ T₂ : Table} (h₁ : Correct E₁ B T₁) (h₂ : Correct E₂ B T₂) :
    Correct (unionR E₁ E₂) B (join U T₁ T₂) :=
  join_correct B hb E₁ E₂ hA hU h₁ h₂

/-! ### The invariant along the schedule, and the value of the programme -/

/-- **The table at every position of a schedule of an elimination forest is correct for the
arcs introduced in its tree.** -/
example {X : Type u} [DecidableEq X] [Fintype X] {parent : X → Option X} {S : Schedule X}
    (U : ℕ → List State) (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b) (cov : X → X → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false) (hS : IsSched parent S) (v0 : X) :
    ∀ i, i < S.length → Correct (arcsTree v0 S cov i) (bagp v0 S i)
      ((store U cov v0 S).getD i []) :=
  store_correct U hU cov hasym hS

/-- **The programme computes the greatest size of a realized selection**, for a relation of arcs
with a labeling strictly increasing on all its arcs. -/
example {X : Type u} [DecidableEq X] [Fintype X] {parent : X → Option X} {S : Schedule X}
    (hS : IsSched parent S) (cov : X → X → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false)
    (hcomp : ∀ x y, cov x y = true → Anc parent x y ∨ Anc parent y x)
    (l0 : X → ℕ) (hl0 : ∀ x y, cov x y = true → l0 x < l0 y)
    (U : ℕ → List State) (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b) (v0 : X) :
    run U cov v0 S = maxSel cov :=
  run_eq_maxSel hS cov hasym hcomp l0 hl0 U hU v0

/-- **The programme computes the greatest number of bumps.** On a schedule of an elimination
forest of the covers of a strict order, the programme's value is the greatest number of bumps
of a linear extension. -/
example {X : Type u} [DecidableEq X] [Fintype X] {lt : X → X → Prop} [DecidableRel lt]
    [IsStrictOrder X lt] {parent : X → Option X} {S : Schedule X}
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S) (v0 : X) :
    run allStates (coversB lt) v0 S = maxBumps (R := lt) univ :=
  run_eq_maxBumps hcomp hS v0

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
  -- the programme on elimination-forest schedules (children before parents; every vertex
  -- with its ancestor chain from the root): the three-chain forces two bumps, the antichain
  -- none, the V and the three-star one, the four-cycle diamond two, the four-chain three
  let anti : ℕ → ℕ → Bool := fun _ _ => false
  let chainC : ℕ → ℕ → Bool := fun a b => decide (a + 1 = b)
  let vsh : ℕ → ℕ → Bool := fun a b => decide (a = 0 ∧ (b = 1 ∨ b = 2))
  let star3 : ℕ → ℕ → Bool := fun a b => decide (a = 0 ∧ 1 ≤ b ∧ b ≤ 3)
  let diam : ℕ → ℕ → Bool := fun a b =>
    decide ((a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3))
  let U : ℕ → List State := allStates
  unless run U chainC 0 [(0, [2, 1]), (1, [2]), (2, [])] = 2 do
    throw (IO.userError "programme on the three-chain")
  unless run U anti 0 [(0, [2, 1]), (1, [2]), (2, [])] = 0 do
    throw (IO.userError "programme on the antichain")
  unless run U vsh 0 [(1, [0]), (2, [0]), (0, [])] = 1 do
    throw (IO.userError "programme on the V")
  unless run U star3 0 [(1, [0]), (2, [0]), (3, [0]), (0, [])] = 1 do
    throw (IO.userError "programme on the three-star")
  unless run U diam 0 [(2, [0, 1, 3]), (3, [0, 1]), (1, [0]), (0, [])] = 2 do
    throw (IO.userError "programme on the diamond")
  unless run U chainC 0 [(3, [0, 1, 2]), (2, [0, 1]), (1, [0]), (0, [])] = 3 do
    throw (IO.userError "programme on the four-chain")
  unless (allStates 1).length = 4 do throw (IO.userError "four states on one position")
  unless (allStates 2).length = 48 do throw (IO.userError "forty-eight states on two positions")
  unless (allCodes 2).length = 3 do throw (IO.userError "three codes on two positions")
  IO.println s!"programme: three-chain {run U chainC 0 [(0, [2, 1]), (1, [2]), (2, [])]}, antichain {run U anti 0 [(0, [2, 1]), (1, [2]), (2, [])]}, V {run U vsh 0 [(1, [0]), (2, [0]), (0, [])]}, star {run U star3 0 [(1, [0]), (2, [0]), (3, [0]), (0, [])]}, diamond {run U diam 0 [(2, [0, 1, 3]), (3, [0, 1]), (1, [0]), (0, [])]}, four-chain {run U chainC 0 [(3, [0, 1, 2]), (2, [0, 1]), (1, [0]), (0, [])]}; states 1: {(allStates 1).length}, 2: {(allStates 2).length}; codes 2: {(allCodes 2).length}"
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
  if mods != 57 || decls == 0 then throwError "Expected 57 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
