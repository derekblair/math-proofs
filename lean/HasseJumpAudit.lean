import Lean.Util.CollectAxioms
import MathProofs.HasseJump

open HasseJump.Frontier in
#eval show IO Unit from do
  let xs := [0,1,2,3,4,5,6]
  let w := markList xs 1 xs [6,2]
  unless w == [0,1,2,3,6] do throw (IO.userError "mark order")
  let c := [(0,false),(1,false),(1,true)]
  unless readCut xs c == ([0],[1]) && sinkList w [2,3,6] == [(0,true),(1,true)] do
    throw (IO.userError "terminal lists")
  unless checkSplit [] 1 xs w [0] [1] && !checkSplit [] 1 xs w [0] [0] &&
      !checkSplit [[false,true]] 1 xs w [6] [1] do
    throw (IO.userError "split validation")
  unless chooseSplit [] 1 xs w [([],[]),([1],[]),([2],[])]
      (fun p => if p.1.isEmpty then [] else (0,false) :: p.1.flatMap fun x =>
        [(x,false),(x,true)]) == ([0],[1]) do throw (IO.userError "first passing trial")
  let answer := forkSplit xs [] 1 xs [6,2]
  unless checkSplit [] 1 xs w answer.1 answer.2 &&
      decodePair answer == terminalCut xs (fun _ _ => False) 1 xs.toFinset w.toFinset do
    throw (IO.userError "coded fork")
  let ps := assignments [0,1,2,3]
  unless ps.length == 81 && (ps.filter (smallSides 4)).length == 79 do
    throw (IO.userError "incorrect ternary screening")
  let g := [[false,true],[]]
  let E := network [0,1] (fun i j => HasseJump.entry g i j) 1 {0,1}
  unless E.length == 6 && E.drop 2 ==
      [((0,true),(1,false)),((1,true),(0,false)),((0,true),(1,false)),((1,true),(0,false))] do
    throw (IO.userError "incorrect adjacency copies")

#eval show IO Unit from do
  let xs := List.finRange 12
  let path := fun x y : Fin 12 => x.val + 1 = y.val
  let D := xs.toFinset
  let W := (xs.take 9).toFinset
  let q := HasseJump.Frontier.terminalTrial xs path 2 D W (xs.take 4,(xs.drop 5).take 4)
  unless HasseJump.Frontier.good path 2 D W q && q.1 == {4} do
    throw (IO.userError "invalid split of the twelve-vertex path")
  let E : HasseJump.Frontier.Residual.Network Nat :=
    [(0,2),(2,4),(1,2),(0,3),(3,5)]
  let C := HasseJump.Frontier.Residual.cut [0,1] {4,5} 3 E
  unless HasseJump.Frontier.Residual.cap E C == 2 do
    throw (IO.userError "residual cut failed")
  let arcs := E.map fun e => ((e.1,false),(e.2,false))
  let run := HasseJump.Frontier.Residual.cutList [(0,false),(1,false)] [(4,false),(5,false)]
  unless run 2 arcs == [] && (run 3 arcs).toFinset == C.image (fun x => (x,false)) &&
      run 5 arcs == run 3 arcs do throw (IO.userError "coded augmentation")
  match HasseJump.Frontier.terminalSchedule xs path 1 with
  | .fork b _ (.tip l) (.tip r) =>
    unless b.length ≤ 11 && l.length ≤ 11 && r.length ≤ 11 &&
        l.length + r.length > 12 do
      throw (IO.userError "invalid split of the twelve-vertex path")
  | _ => throw (IO.userError "expected a path split")

#eval show IO Unit from do
  let xs := List.finRange 7
  let s := HasseJump.Frontier.construct xs (fun _ _ => False) 0
  match s with
  | .fork b _ (.tip l) (.tip r) =>
    unless b.length ≤ 6 && l.length ≤ 6 && r.length ≤ 6 do
      throw (IO.userError "oversized bag on seven isolated vertices")
  | _ => throw (IO.userError "expected a split on seven isolated vertices")
  let ys := List.finRange 3
  let c := HasseJump.Frontier.construct ys (HasseTreedepth.Covers (· < ·)) 1
  unless HasseJump.Frontier.recover (· < ·) c ys (fun _ => 1) = ys do
    throw (IO.userError "constructed schedule on three-chain")

#eval show IO Unit from do
  let path := fun x y : Fin 3 => x.val + 1 = y.val
  let xs := List.finRange 3
  unless (HasseJump.Frontier.parentSearch path 0 xs).isNone &&
      (HasseJump.Frontier.parentSearch path 1 xs).isSome &&
      (HasseJump.Frontier.parentSearch (fun _ _ : Fin 0 => False) 0 []).isSome do
    throw (IO.userError "parent search mismatch")
  let g := [[false,true],[false,false,true]]
  let r := [[true],[true,true],[true,true,true]]
  unless HasseJump.Frontier.checkParentsWidth (3,1,g,[0,1,2]) &&
      !HasseJump.Frontier.checkParentsWidth (3,1,g,[2,1,2]) do
    throw (IO.userError "coded parent validation mismatch")
  unless HasseJump.Frontier.checkWidth (3,1,g,r) &&
      !HasseJump.Frontier.checkWidth (3,0,g,r) &&
      !HasseJump.Frontier.checkWidth (3,1,g,[]) &&
      !HasseJump.Frontier.checkWidth (3,2,g,[[true],[true,true],[false,true,true]]) do
    throw (IO.userError "coded width validation mismatch")
  IO.println "parent search and coded width checks passed"
  unless (HasseJump.Frontier.search path 0 xs).isNone do
    throw (IO.userError "path accepted at width zero")
  unless (HasseJump.Frontier.search path 1 xs).isSome do
    throw (IO.userError "path rejected at width one")
  unless (HasseJump.Frontier.search (fun _ _ : Fin 0 => False) 0 []).isSome do
    throw (IO.userError "empty graph rejected")
  IO.println "frontier search: empty width zero, three-vertex path width one"

/-! Check the definitions of bumps, jumps, dense position maps, the lift, packed orders, the
minimum-jump extensions and the parameterized problem by `rfl` and `Iff.rfl`; restate the
parsimonious lift, the known optimum, the unique optimal bump set, the treedepth and height
bounds of the lift, its polynomial-time construction and the corollary with the definitions
written out; restate the objective of the preorder dynamic programme (labelable selections),
the gluing of two labelings along a bag, and the states and tables of the programme, the four steps preserving the invariant of the tables, the
invariant along a schedule of an elimination forest and the value of the programme (the greatest
number of bumps), and check that its hypotheses hold on six small schedules, so that the values
the programme computes there are the greatest numbers of bumps; restate the bound `b^b 4^b` on the
number of states and on the tables, the programme on coded inputs (the greatest number of bumps),
its polynomial time on valid inputs with the universes of states as input, and its time with the
universes computed in the cost model (`C ((Q (d + 2) + 1)(s + 1))^E`, FPT in the depth of the
schedule), with an instance on the coded four-chain; run the computable constructions
on small inputs, the programme on a small schedule among them; then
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

example {X : Type u} [DecidableEq X] [Fintype X] (wt : X × X → ℕ) {cov : X → X → Bool} {B : List X} {T : Table}
    (h : Correct wt cov B T) :
    (∀ e ∈ T, ∃ S lam, Real cov S lam ∧ e.2 ≤ selectionWeight wt S ∧ e.1 = stateOf S B lam) ∧
      (∀ S lam, Real cov S lam → ∃ w, (stateOf S B lam, w) ∈ T ∧ selectionWeight wt S ≤ w) :=
  ⟨h.1, h.2⟩

example {X : Type u} [DecidableEq X] [Fintype X] (wt : X × X → ℕ) {cov : X → X → Bool} {B : List X} {T : Table} :
    Correct wt cov B T → (∀ e ∈ T, ∃ S lam, Real cov S lam ∧ e.2 ≤ selectionWeight wt S ∧ e.1 = stateOf S B lam) :=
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
example {X : Type u} [DecidableEq X] [Fintype X] (wt : X × X → ℕ) (B : List X) (hb : B.Nodup) {U : List State}
    (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length) :
    Correct wt noArcs B (init U) :=
  init_correct wt B hb hU

/-- **Forgetting the last position keeps the table correct.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (wt : X × X → ℕ) (B : List X) (c : X) (E : X → X → Bool) {T : Table}
    (hT : Correct wt E (B ++ [c]) T) (hb : (B ++ [c]).Nodup) : Correct wt E B (forgetTab T) :=
  forgetTab_correct wt B c E hT hb

/-- **Introducing an arc keeps the table correct.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (wt : X × X → ℕ) (B : List X) (hb : B.Nodup) (E : X → X → Bool)
    (u v : X) (pa pb : ℕ) (hpa : pa < B.length) (hpb : pb < B.length) (hu : B[pa] = u)
    (hv : B[pb] = v) (hE : E u v = false) {U : List State}
    (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length) {T : Table} (hT : Correct wt E B T) :
    Correct wt (addArc E u v) B (weightedArcStep (wt (u, v)) U pa pb T) :=
  arcStep_correct wt B hb E u v pa pb hpa hpb hu hv hE hU hT

/-- **The join of two tables is correct for the union of two relations of arcs that are apart
with respect to the bag.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (wt : X × X → ℕ) (B : List X) (hb : B.Nodup) (E₁ E₂ : X → X → Bool)
    (hA : Apart B E₁ E₂) {U : List State} (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length)
    {T₁ T₂ : Table} (h₁ : Correct wt E₁ B T₁) (h₂ : Correct wt E₂ B T₂) :
    Correct wt (unionR E₁ E₂) B (join U T₁ T₂) :=
  join_correct wt B hb E₁ E₂ hA hU h₁ h₂

/-! ### The invariant along the schedule, and the value of the programme -/

/-- **The table at every position of a schedule of an elimination forest is correct for the
arcs introduced in its tree.** -/
example {X : Type u} [DecidableEq X] [Fintype X] (wt : X × X → ℕ) {parent : X → Option X} {S : Schedule X}
    (U : ℕ → List State) (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b) (cov : X → X → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false) (hS : IsSched parent S) (v0 : X) :
    ∀ i, i < S.length → Correct wt (arcsTree v0 S cov i) (bagp v0 S i)
      ((weightedStore wt U cov v0 S).getD i []) :=
  store_correct wt U hU cov hasym hS

/-- **The programme computes the greatest weight of a realized selection**, for a relation of arcs
with a labeling strictly increasing on all its arcs. -/
example {X : Type u} [DecidableEq X] [Fintype X] (wt : X × X → ℕ) {parent : X → Option X} {S : Schedule X}
    (hS : IsSched parent S) (cov : X → X → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false)
    (hcomp : ∀ x y, cov x y = true → Anc parent x y ∨ Anc parent y x)
    (l0 : X → ℕ) (hl0 : ∀ x y, cov x y = true → l0 x < l0 y)
    (U : ℕ → List State) (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b) (v0 : X) :
    weightedRun wt U cov v0 S = maxSel wt cov :=
  run_eq_maxSel wt hS cov hasym hcomp l0 hl0 U hU v0

/-- **The programme computes the greatest number of bumps.** On a schedule of an elimination
forest of the covers of a strict order, the programme's value is the greatest number of bumps
of a linear extension. -/
example {X : Type u} [DecidableEq X] [Fintype X] {lt : X → X → Prop} [DecidableRel lt]
    [IsStrictOrder X lt] {parent : X → Option X} {S : Schedule X}
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S) (v0 : X) :
    run allStates (coversB lt) v0 S = maxBumps (R := lt) univ :=
  run_eq_maxBumps hcomp hS v0

/-! ### The hypotheses of the main theorem hold on the schedules of the computable checks -/

-- The computable checks below run the programme on six schedules. Each of them is a schedule
-- (`IsSched`) of a forest in which the two ends of every cover of the check's order are ancestor
-- and descendant, so the theorem applies to each: its value is the greatest number of bumps.

/-- `y` is `x` or an ancestor of `x` when `y` is the parent of `x`. -/
private theorem anc_of_parent {V : Type*} {parent : V → Option V} {x y : V} (h : parent x = some y) :
    Anc parent x y := Relation.ReflTransGen.single h

/-- The relations of arcs of the computable check, on the vertices `0`, `1`, `2`, `3`: the
three-chain, the antichain, the V, the three-star and the diamond. -/
private def chainC : ℕ → ℕ → Bool := fun a b => decide (a + 1 = b)
private def anti : ℕ → ℕ → Bool := fun _ _ => false
private def vsh : ℕ → ℕ → Bool := fun a b => decide (a = 0 ∧ (b = 1 ∨ b = 2))
private def star3 : ℕ → ℕ → Bool := fun a b => decide (a = 0 ∧ 1 ≤ b ∧ b ≤ 3)
private def diam : ℕ → ℕ → Bool := fun a b =>
  decide ((a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3))

/-- The path `0 → 1 → 2` on `Fin 3`: each vertex points to its parent, the root is `2`. -/
private def pathParent3 (v : Fin 3) : Option (Fin 3) :=
  if v = 0 then some 1 else if v = 1 then some 2 else none

/-- The schedule of the path on `Fin 3`. -/
private def pathSched3 : Schedule (Fin 3) := [(0, [2, 1]), (1, [2]), (2, [])]

/-- The schedule of the path is a schedule. -/
private theorem isSched_path3 : IsSched pathParent3 pathSched3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 1 0 [2] (by decide) (Chain.cons 2 1 [] (by decide) (Chain.root 2 (by decide)))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 2 1 [] (by decide) (Chain.root 2 (by decide))
    rcases List.mem_singleton.1 hp with rfl
    · exact Chain.root 2 (by decide)
  · decide
  · decide

private theorem covers_chain3 : ∀ x y : Fin 3, coversB (· < ·) x y = true ↔ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 2) := by
  decide

/-- The ends of every cover of `0 < 1 < 2` are ancestor and descendant in the path. -/
private theorem hcomp_chain3 : ∀ x y, coversB (· < ·) x y = true → Anc pathParent3 x y ∨ Anc pathParent3 y x := by
  intro x y hxy
  rcases (covers_chain3 x y).1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (anc_of_parent (by decide))
  · exact Or.inl (anc_of_parent (by decide))

/-- The antichain on `Fin 3`. -/
private abbrev antiLt : Fin 3 → Fin 3 → Prop := fun _ _ => False

private instance : IsStrictOrder (Fin 3) antiLt where
  irrefl := by decide
  trans := by decide

private theorem covers_anti : ∀ x y : Fin 3, coversB antiLt x y = false := by decide

private theorem hcomp_anti : ∀ x y, coversB antiLt x y = true → Anc pathParent3 x y ∨ Anc pathParent3 y x := by
  intro x y hxy
  rw [covers_anti] at hxy
  exact absurd hxy (by decide)

/-- **Instance of the main theorem: the antichain.** -/
private theorem antichain : run allStates (coversB antiLt) 0 pathSched3 = maxBumps (R := antiLt) Finset.univ :=
  run_eq_maxBumps hcomp_anti isSched_path3 0

/-- The root `0` with the leaves `1`, `2` on `Fin 3`. -/
private def rootParent3 (v : Fin 3) : Option (Fin 3) := if v = 0 then none else some 0

private def rootSched3 : Schedule (Fin 3) := [(1, [0]), (2, [0]), (0, [])]

private theorem isSched_root3 : IsSched rootParent3 rootSched3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 0 1 [] (by decide) (Chain.root 0 (by decide))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 0 2 [] (by decide) (Chain.root 0 (by decide))
    rcases List.mem_singleton.1 hp with rfl
    · exact Chain.root 0 (by decide)
  · decide
  · decide

/-- The V: `0` below `1` and `2`. -/
private abbrev vLt : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ (y = 1 ∨ y = 2)

private instance : IsStrictOrder (Fin 3) vLt where
  irrefl := by decide
  trans := by decide

private theorem covers_vLt : ∀ x y : Fin 3, coversB vLt x y = true ↔ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) := by
  decide

private theorem hcomp_vLt : ∀ x y, coversB vLt x y = true → Anc rootParent3 x y ∨ Anc rootParent3 y x := by
  intro x y hxy
  rcases (covers_vLt x y).1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (anc_of_parent (by decide))
  · exact Or.inr (anc_of_parent (by decide))

/-- **Instance of the main theorem: the V.** -/
private theorem theV : run allStates (coversB vLt) 0 rootSched3 = maxBumps (R := vLt) Finset.univ :=
  run_eq_maxBumps hcomp_vLt isSched_root3 0

/-- The root `0` with the leaves `1`, `2`, `3` on `Fin 4`. -/
private def rootParent4 (v : Fin 4) : Option (Fin 4) := if v = 0 then none else some 0

private def rootSched4 : Schedule (Fin 4) := [(1, [0]), (2, [0]), (3, [0]), (0, [])]

private theorem isSched_root4 : IsSched rootParent4 rootSched4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 0 1 [] (by decide) (Chain.root 0 (by decide))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 0 2 [] (by decide) (Chain.root 0 (by decide))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 0 3 [] (by decide) (Chain.root 0 (by decide))
    rcases List.mem_singleton.1 hp with rfl
    · exact Chain.root 0 (by decide)
  · decide
  · decide

/-- The three-star: `0` below `1`, `2`, `3`. -/
private abbrev starLt : Fin 4 → Fin 4 → Prop := fun x y => x = 0 ∧ y ≠ 0

private instance : IsStrictOrder (Fin 4) starLt where
  irrefl := by decide
  trans := by decide

private theorem covers_starLt : ∀ x y : Fin 4, coversB starLt x y = true ↔
    (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) := by decide

private theorem hcomp_starLt : ∀ x y, coversB starLt x y = true → Anc rootParent4 x y ∨ Anc rootParent4 y x := by
  intro x y hxy
  rcases (covers_starLt x y).1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (anc_of_parent (by decide))
  · exact Or.inr (anc_of_parent (by decide))
  · exact Or.inr (anc_of_parent (by decide))

/-- **Instance of the main theorem: the three-star.** -/
private theorem theStar : run allStates (coversB starLt) 0 rootSched4 = maxBumps (R := starLt) Finset.univ :=
  run_eq_maxBumps hcomp_starLt isSched_root4 0

/-- The path `2 → 3 → 1 → 0` on `Fin 4`. -/
private def diamParent (v : Fin 4) : Option (Fin 4) :=
  if v = 2 then some 3 else if v = 3 then some 1 else if v = 1 then some 0 else none

/-- The schedule of the path `2 → 3 → 1 → 0`: each vertex with its chain from the root. -/
private def diamSched : Schedule (Fin 4) := [(2, [0, 1, 3]), (3, [0, 1]), (1, [0]), (0, [])]

private theorem isSched_diam : IsSched diamParent diamSched := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 3 2 [0, 1] (by decide)
        (Chain.cons 1 3 [0] (by decide) (Chain.cons 0 1 [] (by decide) (Chain.root 0 (by decide))))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 1 3 [0] (by decide) (Chain.cons 0 1 [] (by decide) (Chain.root 0 (by decide)))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 0 1 [] (by decide) (Chain.root 0 (by decide))
    rcases List.mem_singleton.1 hp with rfl
    · exact Chain.root 0 (by decide)
  · decide
  · decide

/-- The diamond: `0` below `1` and `2`, both below `3`, and `0` below `3`. -/
private abbrev diamLt : Fin 4 → Fin 4 → Prop := fun x y =>
  (x = 0 ∧ y ≠ 0) ∨ ((x = 1 ∨ x = 2) ∧ y = 3)

private instance : IsStrictOrder (Fin 4) diamLt where
  irrefl := by decide
  trans := by decide

private theorem covers_diamLt : ∀ x y : Fin 4, coversB diamLt x y = true ↔
    (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ ((x = 1 ∨ x = 2) ∧ y = 3) := by decide

private theorem hcomp_diamLt : ∀ x y, coversB diamLt x y = true → Anc diamParent x y ∨ Anc diamParent y x := by
  intro x y hxy
  rcases (covers_diamLt x y).1 hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
  · exact Or.inr (anc_of_parent (by decide))
  · exact Or.inr (show Anc diamParent 2 0 from
      Relation.ReflTransGen.trans (anc_of_parent (show diamParent 2 = some 3 by decide))
        (Relation.ReflTransGen.trans (anc_of_parent (show diamParent 3 = some 1 by decide))
          (anc_of_parent (show diamParent 1 = some 0 by decide))))
  · exact Or.inr (anc_of_parent (by decide))
  · exact Or.inl (anc_of_parent (by decide))

/-- **Instance of the main theorem: the diamond.** -/
private theorem diamond : run allStates (coversB diamLt) 0 diamSched = maxBumps (R := diamLt) Finset.univ :=
  run_eq_maxBumps hcomp_diamLt isSched_diam 0

/-- The chain `3 → 2 → 1 → 0` on `Fin 4`: each vertex points to its parent, the root is `0`. -/
private def pathParent4 (v : Fin 4) : Option (Fin 4) := if v = 0 then none else some (v - 1)

private def pathSched4 : Schedule (Fin 4) := [(3, [0, 1, 2]), (2, [0, 1]), (1, [0]), (0, [])]

private theorem isSched_path4 : IsSched pathParent4 pathSched4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 2 3 [0, 1] (by decide)
        (Chain.cons 1 2 [0] (by decide) (Chain.cons 0 1 [] (by decide) (Chain.root 0 (by decide))))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 1 2 [0] (by decide) (Chain.cons 0 1 [] (by decide) (Chain.root 0 (by decide)))
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Chain.cons 0 1 [] (by decide) (Chain.root 0 (by decide))
    rcases List.mem_singleton.1 hp with rfl
    · exact Chain.root 0 (by decide)
  · decide
  · decide

private theorem covers_chain4 : ∀ x y : Fin 4, coversB (· < ·) x y = true ↔
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) := by decide

private theorem hcomp_chain4 : ∀ x y, coversB (· < ·) x y = true → Anc pathParent4 x y ∨ Anc pathParent4 y x := by
  intro x y hxy
  rcases (covers_chain4 x y).1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (anc_of_parent (by decide))
  · exact Or.inr (anc_of_parent (by decide))
  · exact Or.inr (anc_of_parent (by decide))

/-- **Instance of the main theorem: the four-chain.** -/
private theorem fourChain : run allStates (coversB (· < ·)) 0 pathSched4 =
    maxBumps (R := ((· < ·) : Fin 4 → Fin 4 → Prop)) Finset.univ :=
  run_eq_maxBumps hcomp_chain4 isSched_path4 0

/-- The covers of the six orders, decided from the orders, are the relations of arcs of the
computable check. -/
private theorem covers_chain3' : ∀ x y : Fin 3, coversB (· < ·) x y = chainC x.val y.val := by decide
private theorem covers_anti' : ∀ x y : Fin 3, coversB antiLt x y = anti x.val y.val := by decide
private theorem covers_v' : ∀ x y : Fin 3, coversB vLt x y = vsh x.val y.val := by decide
private theorem covers_star' : ∀ x y : Fin 4, coversB starLt x y = star3 x.val y.val := by decide
private theorem covers_diam' : ∀ x y : Fin 4, coversB diamLt x y = diam x.val y.val := by decide
private theorem covers_chain4' : ∀ x y : Fin 4, coversB (· < ·) x y = chainC x.val y.val := by decide

-- the six instances of the theorem, evaluated on their schedules: the values are the greatest
-- numbers of bumps of the three-chain, the antichain, the V, the three-star, the diamond and
-- the four-chain
#eval show IO Unit from do
  let vals : List ℕ :=
    [run allStates (coversB (· < ·)) 0 pathSched3, run allStates (coversB antiLt) 0 pathSched3,
     run allStates (coversB vLt) 0 rootSched3, run allStates (coversB starLt) 0 rootSched4,
     run allStates (coversB diamLt) 0 diamSched, run allStates (coversB (· < ·)) 0 pathSched4]
  unless vals = [2, 0, 1, 1, 2, 3] do throw (IO.userError s!"theorem on six schedules: {vals}")
  IO.println s!"theorem on six schedules (values = greatest numbers of bumps): three-chain {vals.getD 0 0}, antichain {vals.getD 1 0}, V {vals.getD 2 0}, star {vals.getD 3 0}, diamond {vals.getD 4 0}, four-chain {vals.getD 5 0}"

/-! ### The number of states and the running time (tranche 4) -/

example (b : ℕ) : (allCodes b).length ≤ b ^ b := length_allCodes_le b

example (b : ℕ) : (allStates b).length ≤ b ^ b * 4 ^ b := length_allStates_le b

example {X : Type u} [DecidableEq X] (cov : X → X → Bool) (v0 : X) (S : Schedule X) (d : ℕ)
    (hd : ∀ p ∈ S, p.2.length ≤ d) :
    ∀ T ∈ store allStates cov v0 S, T.length ≤ (d + 1) ^ (d + 1) * 4 ^ (d + 1) :=
  length_store_le cov v0 S d hd

example (b : ℕ) : Q b = (b + 4) ^ (2 * b + 4) := rfl

example (D : ℕ) : univBound D = D * (D ^ D * 4 ^ D * ((D + 4) ^ 2 + 1) + 1) + D + 1 := rfl

example (q : List (List Bool) × Schedule ℕ) : depth q = maxList (q.2.map fun p => p.2.length) := rfl

example (q : List (List Bool) × Schedule ℕ) : univOf q = (List.range (depth q + 2)).map allStates :=
  rfl

example (q : RunIn) : runIn q = run (fun b => q.1.getD b []) (entry q.2.1) 0 q.2.2 := rfl

example (x : SchedIn) : runSched x = runIn (univOf x.1, x.1.1, x.1.2) := rfl

example (q : List (List Bool) × Schedule ℕ) : ValidS q ↔
    ∃ (n : ℕ) (parent : Fin n → Option (Fin n)) (S' : Schedule (Fin n)),
      IsSched parent S' ∧ q.2 = S'.map (fun p => (p.1.val, p.2.map Fin.val)) ∧
      (∀ x y : Fin n, entry q.1 x y = true → entry q.1 y x = false) := Iff.rfl

example (x : SchedIn) : schedProblem.size x = csize x.1 ∧ schedProblem.param x = depth x.1 :=
  ⟨rfl, rfl⟩

example (M : CostModel) : PTS M fun x : ValidRunIn => runIn x.1 := pts_runIn

example (M : CostModel) :
    ∃ (t : ValidRunIn → ℕ) (C e : ℕ), M.Runs (fun x : ValidRunIn => runIn x.1) t ∧
      ∀ x : ValidRunIn, t x ≤ C * (univBound x.1.1.length + 2) ^ e * (csize x.1.2 + 1) ^ e :=
  runIn_time M

example (M : CostModel) :
    ∃ (t : SchedIn → ℕ) (C E : ℕ), M.Runs runSched t ∧
      ∀ x : SchedIn, t x ≤ C * ((Q (depth x.1 + 2) + 1) * (csize x.1 + 1)) ^ E :=
  runSched_time M

example (M : CostModel) : FPTComputable M schedProblem runSched := fpt_runSched M

example {n : ℕ} (hn : 0 < n) {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    [IsStrictOrder (Fin n) lt] {parent : Fin n → Option (Fin n)} {S' : Schedule (Fin n)}
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S') (x : SchedIn) (hSq : x.1.2 = mapS Fin.val S')
    (hR : ∀ a b : Fin n, entry x.1.1 a b = coversB lt a b) :
    runSched x = maxBumps (R := lt) Finset.univ :=
  runSched_eq_maxBumps hn hcomp hS x hSq hR

/-- The rows of the covers of the four-chain `0 < 1 < 2 < 3`. -/
private def rows4 : List (List Bool) :=
  [[false, true, false, false], [false, false, true, false], [false, false, false, true],
    [false, false, false, false]]

private theorem rows4_covers : ∀ a b : Fin 4, entry rows4 a b = coversB (· < ·) a b := by decide

/-- The four-chain as a valid coded input: its schedule read as numbers and its cover rows. -/
private def fourChainIn : SchedIn :=
  ⟨(rows4, mapS Fin.val pathSched4), 4, pathParent4, pathSched4, isSched_path4, rfl, by decide⟩

/-- **Instance of the end-to-end theorem**: the coded programme, with its universes computed,
on the four-chain is the greatest number of bumps. -/
private theorem fourChainCoded :
    runSched fourChainIn = maxBumps (R := ((· < ·) : Fin 4 → Fin 4 → Prop)) Finset.univ :=
  runSched_eq_maxBumps (by decide) hcomp_chain4 isSched_path4 fourChainIn rfl rows4_covers
example (M : CostModel) : PTS M coverRows := pts_coverRows
example (x : OrderIn) : runOrder x = maxBumps (R := x.val.1.code.rel) univ :=
  runOrder_correct x
example (M : CostModel) :
    ∃ (time : OrderIn → ℕ) (C E : ℕ), M.Runs runOrder time ∧
      ∀ x, time x ≤ C * ((Q (orderDepth x + 2) + 1) * (x.val.1.code.N + 1)) ^ E :=
  runOrder_time M

private def chainOrder : Poset :=
  ⟨⟨4, fun i j => decide (i < j)⟩, by
    show IsStrictOrder (Fin 4) (fun i j => decide (i < j) = true)
    simp only [decide_eq_true_eq]
    infer_instance⟩

open HasseJump.Frontier in
#eval show IO Unit from do
  let p : PosetCode := ⟨3, fun i j => decide (i.val = 0 ∧ j.val ≠ 0)⟩
  let r : Binary.Matrix := [[[],[true],[false,true]]]
  unless Transfer.run p 1 r == [0,2,1] && Transport.optimize p 1 r == [0,2,1] do
    throw (IO.userError "weighted branching order")
  unless Transfer.run ⟨0,fun _ _ => false⟩ 0 [] == [] do
    throw (IO.userError "empty indexed order")
  let s : Frontier.Schedule ℕ := .fork [0] [0,1] (.tip [1,0]) (.tip [0,2])
  let rows := Transfer.routed r s (coverRows p)
  unless Binary.value (Transfer.top rows) == 2 do
    throw (IO.userError "binary join with shared endpoint")
  match Transport.plan [6,1,2,0,4,3,5] [] 0 with
  | .fork _ _ (.tip _) (.tip _) => pure ()
  | _ => throw (IO.userError "indexed separator")

section TraversalChecks
open HasseJump.Frontier.Transfer.Traversal

example (M : CostModel) :
    ∃ (time : Input → ℕ) (C E : ℕ), M.Runs solve time ∧
      ∀ x, time x ≤ C * ((Q (5*(x.val.2.1+1)+1+1) + 1) *
        (x.val.1.code.N + csize x.val.2.2 + 1))^E :=
  solve_width_time M

example (x : Input) :
    let p := x.val.1.code
    ∃ v ∈ exts p.rel univ, solve x = v.map Fin.val ∧
      ∀ z ∈ exts p.rel univ, bumpWeight p.rel (Binary.scores p.N x.val.2.2) z ≤
        bumpWeight p.rel (Binary.scores p.N x.val.2.2) v :=
  solve_correct x

example (M : CostModel) :
    ∃ (time : Poset × Binary.Matrix → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × Binary.Matrix => automatic x.1 x.2) time ∧
      ∀ x, time x ≤ C * ((Q (5*(treewidth (HasseAdj x.1.code.rel)+1)+2) + 1) *
        (x.1.code.N + csize x.2 + 1))^E :=
  automatic_time M

example (p : Poset) :
    ∃ v ∈ minJumpExts (R := p.code.rel) univ, minimumJumps p = v.map Fin.val :=
  minimumJumps_correct p

example : FPTComputable treeModel jumpProblem minimumJumps := fpt_minimumJumps treeModel

#print axioms Frontier.buildWith_checked
#print axioms Frontier.accepts_of_width
#print axioms guess_spec
#print axioms automatic_fits
#print axioms automatic_correct
#print axioms selected_time
#print axioms seek_fold
#print axioms seek_time
#print axioms Probe.expand_eq
#print axioms Probe.visit
#print axioms Probe.test_cover
#print axioms Probe.prefix_size
#print axioms Probe.pts_test
#print axioms nextGuess_time
#print axioms guess_time
#print axioms recovery_poly
#print axioms width_factor
#print axioms recovery_time
#print axioms automatic_time
#print axioms fpt_automatic
#print axioms scores_units
#print axioms units_bumps
#print axioms minimumJumps_correct
#print axioms minimumJumps_time
#print axioms fpt_minimumJumps
#print axioms scanBumps_eq
#print axioms jumpResult_correct
#print axioms jumpResult_time
#print axioms jumpResult_bound
#print axioms visit_spec
#print axioms tick_spec
#print axioms prefix_size
#print axioms solve_correct
#print axioms solve_width_time
#print axioms fpt_solve
#print axioms SignedBags.glue
#print axioms SignedBags.insert_pins
#print axioms SignedBags.forget_sign
#print axioms SixCycle.height
#print axioms SixCycle.order_size
#print axioms SixCycle.chosen_dag
#print axioms SixCycle.cycle_bound
#print axioms SixCycle.upper_chosen
#print axioms SixCycle.upper
#print axioms SixCycle.lift_induced
#print axioms SixCycle.lower
#print axioms SixCycle.max_bumps
#print axioms SixCycle.jumps_optimal
#print axioms TriangleBags.extend_symm
#print axioms TriangleBags.extend_width
#print axioms SixCycle.width
#print axioms SixCycle.Instance.raw_injective
#print axioms SixCycle.Instance.arc_count
#print axioms SixCycle.Instance.arc_bound
#print axioms SixCycle.Instance.position_lt
#print axioms SixCycle.Instance.position_injective
#print axioms SixCycle.Instance.slot_lt
#print axioms SixCycle.Instance.slot_injective
#print axioms SixCycle.Instance.number_bijective
#print axioms SixCycle.Instance.target_eq
#print axioms SixCycle.Instance.scan_iff
#print axioms SixCycle.Instance.rel_number
#print axioms SixCycle.Instance.rel_target
#print axioms treewidthLE_comap
#print axioms maxBumps_equiv
#print axioms minJumpExts_equiv
#print axioms jumpNumber_lift
#print axioms knownPairs_lift
#print axioms SixCycle.Instance.target_order
#print axioms SixCycle.Instance.target_height
#print axioms SixCycle.Instance.target_size
#print axioms SixCycle.Instance.target_width
#print axioms SixCycle.Instance.target_bumps
#print axioms SixCycle.Instance.target_jump
#print axioms SixCycle.Instance.decode_jump
#print axioms SixCycle.mem_kept
#print axioms SixCycle.project_extension
#print axioms SixCycle.deletion_error
#print axioms SixCycle.project_optimal
#print axioms SixCycle.optimal_image
#print axioms SixCycle.valid_deletions
#print axioms SixCycle.Instance.read_kept
#print axioms SixCycle.Instance.recover
#print axioms SixCycle.pts_cell
#print axioms SixCycle.pts_matrix
#print axioms SixCycle.pts_raw
#print axioms SixCycle.pts_reduce
#print axioms SixCycle.pts_decode
#print axioms SixCycle.input_size
#print axioms SixCycle.output_size
#print axioms SixCycle.answer_size
#print axioms SixCycle.runs_decoded
#print axioms SixCycle.runs_feedback
#print axioms SixCycle.extract_correct
#print axioms SixCycle.pts_deletions
#print axioms SixCycle.order_size_bound
#print axioms SixCycle.runs_extract
#print axioms SixCycle.runs_feedback_of_order

set_option synthInstance.maxSize 1024 in
#eval show IO Unit from do
  let p : PosetCode := ⟨3, fun i j => decide (i.val = 0 ∧ j.val ≠ 0)⟩
  let w : Binary.Matrix := [[[],[true],[false,true]]]
  let g := coverRows p
  let complete := fun x y : Fin 7 => x ≠ y
  let ok := Frontier.accepts (List.finRange 7) complete
  unless !ok 0 && ok 1 && seek ok 7 0 == 1 do
    throw (IO.userError "failed and successful guesses on a clique")
  let clique := (List.range 7).map fun i => (List.range 7).map fun j => decide (i ≠ j)
  unless !Probe.test (List.range 7) clique 0 && Probe.test (List.range 7) clique 1 &&
      Probe.test [] [] 0 && Probe.test (List.range 7) [] 0 do
    throw (IO.userError "bounded probes on a clique, empty graph and isolated vertices")
  let partialGraph := (List.range 11).map fun i =>
    (List.range 11).map fun j => decide (4 ≤ i ∧ 4 ≤ j ∧ i ≠ j)
  let pending := Probe.advance (List.range 11) partialGraph 1 (Probe.start (List.range 11))
  unless pending.2.length == 2 && !Probe.test (List.range 11) partialGraph 0 &&
      Probe.test (List.range 11) partialGraph 1 do
    throw (IO.userError "a failed descendant must reject the guess")
  let nonmonotone := fun i : ℕ => decide (i = 2 ∨ i = 4)
  unless (List.range 6).foldl (fun t _ => nextGuess nonmonotone t) 0 == 2 &&
      minimumJumps ⟨PosetCode.empty,PosetCode.isPoset_empty⟩ == [] do
    throw (IO.userError "stable first success and empty optimal extension")
  unless guess p == 0 && guess ⟨0,fun _ _ => false⟩ == 0 do
    throw (IO.userError "small regions should accept the first guess")
  unless jumpResult ⟨PosetCode.empty,PosetCode.isPoset_empty⟩ == (0,[]) &&
      report (chainOrder,[0,1,2,3]) == (0,[0,1,2,3]) &&
      scanBumps [[false,true],[],[]] [0,1,2] == 1 do
    throw (IO.userError "jump value and returned indices")
  let out := drive 3 g 1 (Binary.tagged 3 w)
  unless out.1.isEmpty && out.2.length == 1 &&
      Frontier.Transfer.output p (out.2.getD 0 ([],[])).2 == [0,2,1] do
    throw (IO.userError "coded weighted recovery and idle padding")
  unless drive 0 [] 0 [] = ([],[answer [] (.tip []) []]) do
    throw (IO.userError "empty traversal")
  let xs := List.range 7
  let fork := tick xs [] 1 [] (beginStore 7 [])
  unless fork.1.length == 3 && fork.2.isEmpty &&
      (fork.1.getD 0 (joinCode [])).1 && (fork.1.getD 1 (joinCode [])).1 &&
      !(fork.1.getD 2 (joinCode [])).1 do
    throw (IO.userError "expected two visits and a join")
  let left := answer w (.tip [1,0]) (Frontier.Transfer.routeMatrix g [0,1] true)
  let right := answer w (.tip [0,2]) (Frontier.Transfer.routeMatrix g [0,1] false)
  let bottom : Result := ([4],[])
  let rest := [joinCode []]
  let top := answer w (.fork [0] [0,1] (.tip [1,0]) (.tip [0,2])) g
  unless tick [0,1,2] g 2 w (joinCode [0] :: rest,[right,left,bottom]) =
      (rest,[top,bottom]) do
    throw (IO.userError "routed join failed to preserve tails")
  let stuck : Store := ([joinCode [0]],[left])
  unless tick [0,1,2] g 2 w stuck = stuck do
    throw (IO.userError "join with a missing result")
  unless SignedBags.forgetFactor ⟨[2,2],[false,false],[false,false]⟩ == 1 &&
      SignedBags.forgetFactor ⟨[1,2],[false,false],[false,false]⟩ == -1 do
    throw (IO.userError "tied and singleton pin signs")

end TraversalChecks

#print axioms PrefixRank.rank_eq
#print axioms PrefixRank.read_rank
#print axioms PrefixRank.inverse
#print axioms SignedDecisions.score_le
#print axioms SignedDecisions.score_trim
#print axioms SignedDecisions.clipped_optimum
#print axioms SignedDecisions.mem_winners
#print axioms SignedDecisions.mass_eq
#print axioms SignedDecisions.count_eq
#print axioms SignedDecisions.count_scheduled
#print axioms SignedDecisions.inverse

example {V : Type} [DecidableEq V] [Fintype V] (lt : V → V → Prop)
    [DecidableRel lt] [IsStrictOrder V lt] (w : V × V → ℤ) :
    ∃ U, Feasible (coversB lt) U ∧
      SignedDecisions.score w U = (maxSel (SignedDecisions.clip w) (coversB lt) : ℤ) ∧
      ∀ T, Feasible (coversB lt) T →
        SignedDecisions.score w T ≤ (maxSel (SignedDecisions.clip w) (coversB lt) : ℤ) :=
  SignedDecisions.clipped_optimum w lt

#eval show IO Unit from do
  -- Three vectors in order, 00, 01 and 10. The prefix is stored newest first.
  let vectors := [(false,false),(false,true),(true,false)]
  let readBit := fun (e : Bool) (x : Bool × Bool) => if e then x.2 else x.1
  let count := fun p : PrefixRank.Decisions Bool =>
    (vectors.filter fun x => p.all fun q => readBit q.1 x == q.2).length
  let es := [false,true]
  unless PrefixRank.rank readBit count (true,false) es [] == 2 &&
      PrefixRank.unrank count es [] 1 == [false,true] &&
      PrefixRank.unrank count es [] 2 == [true,false] do
    throw (IO.userError "conditioned ranking and unranking")

/-! ### Tranche 51. Forest deletion under pair expansion (unverified) -/

section PairForestChecks

example {V : Type} {r : V → V → Prop} (b : Finset (Node V))
    (h : ForestAfter (HasseAdj (LiftRel (Covers r))) b) :
    ∃ a : Finset V, a.card ≤ b.card ∧ ForestAfter (HasseAdj r) a := by
  classical
  exact ⟨b.image Prod.fst,card_image_le,h.project_pairs (fun _ hx => mem_image_of_mem _ hx)⟩

#check HasseJump.PairGraph.copies_adj
#check HasseJump.PairGraph.away
#check HasseJump.PairGraph.mates
#check HasseJump.ForestAfter.lift
#check HasseJump.ForestAfter.project_pairs
#check HasseJump.forest_pairs_iff
#check HasseJump.StarDeletion.forest
#check HasseJump.forest_lift
#check HasseJump.five_lift
#check HasseJump.star_modulator_lift

#print axioms HasseJump.PairGraph.copies_adj
#print axioms HasseJump.PairGraph.away
#print axioms HasseJump.PairGraph.mates
#print axioms HasseJump.ForestAfter.lift
#print axioms HasseJump.ForestAfter.project_pairs
#print axioms HasseJump.forest_pairs_iff
#print axioms HasseJump.StarDeletion.forest
#print axioms HasseJump.forest_lift
#print axioms HasseJump.five_lift
#print axioms HasseJump.star_modulator_lift

#check HasseJump.mem_doubleList
#check HasseJump.pts_doubleList
#check HasseJump.pts_liftWithDeletion
#check HasseJump.copy_deleted
#check HasseJump.copy_adj
#check HasseJump.card_double_deletion
#check HasseJump.ForestAfter.pull
#check HasseJump.forest_relabel
#check HasseJump.surviving_walk
#check HasseJump.FiveAfter.pull
#check HasseJump.coded_forest_iff
#check HasseJump.coded_modulator
#check HasseJump.feedback_le
#check HasseJump.feedback_attained
#check HasseJump.feedback_relabel
#check HasseJump.feedback_pairs
#check HasseJump.feedback_liftCode

#print axioms HasseJump.mem_doubleList
#print axioms HasseJump.pts_doubleList
#print axioms HasseJump.pts_liftWithDeletion
#print axioms HasseJump.copy_deleted
#print axioms HasseJump.copy_adj
#print axioms HasseJump.card_double_deletion
#print axioms HasseJump.ForestAfter.pull
#print axioms HasseJump.forest_relabel
#print axioms HasseJump.surviving_walk
#print axioms HasseJump.FiveAfter.pull
#print axioms HasseJump.coded_forest_iff
#print axioms HasseJump.coded_modulator
#print axioms HasseJump.feedback_le
#print axioms HasseJump.feedback_attained
#print axioms HasseJump.feedback_relabel
#print axioms HasseJump.feedback_pairs
#print axioms HasseJump.feedback_liftCode

#check HasseJump.StarDeletion.walk_center
#check HasseJump.PairGraph.private_step
#check HasseJump.StarDeletion.Uniform.radius
#check HasseJump.StarDeletion.Uniform.four
#check HasseJump.FourAfter.pull
#check HasseJump.coded_four
#check HasseJump.StarDeletion.depth
#check HasseJump.StarDeletion.path
#check HasseJump.StarDeletion.lifted_widths

#print axioms HasseJump.StarDeletion.walk_center
#print axioms HasseJump.PairGraph.private_step
#print axioms HasseJump.StarDeletion.Uniform.radius
#print axioms HasseJump.StarDeletion.Uniform.four
#print axioms HasseJump.FourAfter.pull
#print axioms HasseJump.coded_four
#print axioms HasseJump.StarDeletion.depth
#print axioms HasseJump.StarDeletion.path
#print axioms HasseJump.StarDeletion.lifted_widths

#check HasseJump.StrictPath.path_iff
#check HasseJump.StrictPath.matrix_rel
#check HasseJump.StrictPath.pts_cell
#check HasseJump.StrictPath.pts_matrix
#check HasseJump.AnchorOrder.increasing
#check HasseJump.AnchorOrder.path_level
#check HasseJump.AnchorOrder.reach
#check HasseJump.AnchorOrder.cover_edge
#check HasseJump.AnchorOrder.leaf_cover
#check HasseJump.AnchorOrder.residual

#print axioms HasseJump.StrictPath.path_iff
#print axioms HasseJump.StrictPath.matrix_rel
#print axioms HasseJump.StrictPath.pts_cell
#print axioms HasseJump.StrictPath.pts_matrix
#print axioms HasseJump.AnchorOrder.increasing
#print axioms HasseJump.AnchorOrder.path_level
#print axioms HasseJump.AnchorOrder.reach
#print axioms HasseJump.AnchorOrder.cover_edge
#print axioms HasseJump.AnchorOrder.leaf_cover
#print axioms HasseJump.AnchorOrder.residual

#check HasseJump.AnchorOrder.mem_anchors
#check HasseJump.AnchorOrder.anchors_card
#check HasseJump.AnchorOrder.valid
#check HasseJump.AnchorOrder.uniform
#check HasseJump.AnchorOrder.pts_size
#check HasseJump.AnchorOrder.pts_arc
#check HasseJump.AnchorOrder.pts_code
#check HasseJump.AnchorOrder.pts_source
#check HasseJump.AnchorOrder.pts_query
#check HasseJump.AnchorOrder.query_count
#check HasseJump.AnchorOrder.query_spec

#print axioms HasseJump.AnchorOrder.mem_anchors
#print axioms HasseJump.AnchorOrder.anchors_card
#print axioms HasseJump.AnchorOrder.valid
#print axioms HasseJump.AnchorOrder.uniform
#print axioms HasseJump.AnchorOrder.pts_size
#print axioms HasseJump.AnchorOrder.pts_arc
#print axioms HasseJump.AnchorOrder.pts_code
#print axioms HasseJump.AnchorOrder.pts_source
#print axioms HasseJump.AnchorOrder.pts_query
#print axioms HasseJump.AnchorOrder.query_count
#print axioms HasseJump.AnchorOrder.query_spec

#check HasseJump.AnchorOrder.numberings_count
#check HasseJump.AnchorOrder.query_numberings
#check HasseJump.AnchorOrder.beta_mono
#check HasseJump.AnchorOrder.padding_eq
#check HasseJump.AnchorOrder.cutoff_expand
#check HasseJump.AnchorOrder.owner_frequency
#check HasseJump.AnchorOrder.dummy_count
#check HasseJump.AnchorOrder.private_count
#check HasseJump.AnchorOrder.pts_beta
#check HasseJump.AnchorOrder.pts_amount
#check HasseJump.AnchorOrder.pts_expand
#check HasseJump.AnchorOrder.pts_build
#check HasseJump.AnchorOrder.build_count
#check HasseJump.AnchorOrder.build_param

#print axioms HasseJump.AnchorOrder.numberings_count
#print axioms HasseJump.AnchorOrder.query_numberings
#print axioms HasseJump.AnchorOrder.beta_mono
#print axioms HasseJump.AnchorOrder.padding_eq
#print axioms HasseJump.AnchorOrder.cutoff_expand
#print axioms HasseJump.AnchorOrder.owner_frequency
#print axioms HasseJump.AnchorOrder.dummy_count
#print axioms HasseJump.AnchorOrder.private_count
#print axioms HasseJump.AnchorOrder.pts_beta
#print axioms HasseJump.AnchorOrder.pts_amount
#print axioms HasseJump.AnchorOrder.pts_expand
#print axioms HasseJump.AnchorOrder.pts_build
#print axioms HasseJump.AnchorOrder.build_count
#print axioms HasseJump.AnchorOrder.build_param

#check HasseJump.AnchorOrder.beta_le_mass
#check HasseJump.AnchorOrder.mass_split
#check HasseJump.AnchorOrder.raw_size
#check HasseJump.AnchorOrder.prefix_size
#check HasseJump.AnchorOrder.exact_size
#check HasseJump.AnchorOrder.build_size

#print axioms HasseJump.AnchorOrder.beta_le_mass
#print axioms HasseJump.AnchorOrder.mass_split
#print axioms HasseJump.AnchorOrder.raw_size
#print axioms HasseJump.AnchorOrder.prefix_size
#print axioms HasseJump.AnchorOrder.exact_size
#print axioms HasseJump.AnchorOrder.build_size

example (q : AnchorOrder.Request) :
    let t := AnchorOrder.build q
    t.val.2.1.length = 2*q.1 ∧
    FourAfter (HasseAdj t.val.1.code.rel) (deletionSet t.val.1.code.N t.val.2.1) ∧
    minJumpCountCode t.val.1.code = Nat.card (AnchorOrder.Numberings
      (AnchorOrder.edge (AnchorOrder.expand q))) := by
  obtain ⟨_,_,len,_,_,four,_⟩ := AnchorOrder.query_spec (AnchorOrder.expand q)
  exact ⟨len,four,AnchorOrder.build_count q⟩

example (M : CostModel) : PTS M AnchorOrder.build := AnchorOrder.pts_build

#eval show IO Unit from do
  let w : AnchorOrder.Request := (2,7,1,[(0,1,3),(1,2,1)])
  let q := AnchorOrder.expand w
  unless q == (2,[(0,1),(1,2)],[0,0,0,0,0,1,1,1,2,2]) && AnchorOrder.size q == 14 do
    throw (IO.userError "incorrect dummy or private multiplicity")
  unless doubleList (List.range q.1) == [0,1,2,3] do
    throw (IO.userError "bad anchor prefix")
  let p : AnchorOrder.Data := (2,[(0,1)],[2,2])
  unless rowsOf (AnchorOrder.code p).lt == [[false,true,true,false,false],[false,false,false,false,false],
      [false,true,false,false,false],[false,true,true,false,false],[false,true,true,false,false]] do
    throw (IO.userError "incorrect strict reachability")
  unless coverRows (AnchorOrder.code p) == [[false,false,true,false,false],[false,false,false,false,false],
      [false,true,false,false,false],[false,false,true,false,false],[false,false,true,false,false]] do
    throw (IO.userError "redundant anchor arc or missing private predecessor")
  unless (liftRows (AnchorOrder.code p)).length == 10 && (liftRows (AnchorOrder.code (0,[],[]))).isEmpty do
    throw (IO.userError "incorrect lift dimensions")
  IO.println "anchor padding, ownership, shortcut removal, lifted matrix and empty input"

end PairForestChecks

/-! ### Tranche 52. Label transport, prime scan and batched replies (unverified) -/

section AnchorBatchChecks
open HasseJump.AnchorOrder

#check HasseJump.AnchorOrder.Fiber
#check HasseJump.AnchorOrder.fiber_card
#check HasseJump.AnchorOrder.owner_valid
#check HasseJump.AnchorOrder.address
#check HasseJump.AnchorOrder.address_bijective
#check HasseJump.AnchorOrder.Family.Forward
#check HasseJump.AnchorOrder.Family.upper
#check HasseJump.AnchorOrder.Family.row
#check HasseJump.AnchorOrder.Family.request
#check HasseJump.AnchorOrder.Family.data
#check HasseJump.AnchorOrder.Family.cutoff_data
#check HasseJump.AnchorOrder.Family.row_at
#check HasseJump.AnchorOrder.Family.window_at
#check HasseJump.AnchorOrder.Family.exit_iff
#check HasseJump.AnchorOrder.Family.cumulative
#check HasseJump.AnchorOrder.Family.pad
#check HasseJump.AnchorOrder.Family.beta_eq
#check HasseJump.AnchorOrder.Family.padding_at
#check HasseJump.AnchorOrder.Family.index
#check HasseJump.AnchorOrder.Family.index_bijective
#check HasseJump.AnchorOrder.Family.key
#check HasseJump.AnchorOrder.Family.children
#check HasseJump.AnchorOrder.Family.Label
#check HasseJump.AnchorOrder.Family.fiber_size
#check HasseJump.AnchorOrder.Family.slots
#check HasseJump.AnchorOrder.Family.labels
#check HasseJump.AnchorOrder.Family.label_card
#check HasseJump.AnchorOrder.no_leaf_target
#check HasseJump.AnchorOrder.Family.core
#check HasseJump.AnchorOrder.Family.core_iff
#check HasseJump.AnchorOrder.Family.generator
#check HasseJump.AnchorOrder.Family.leaf_owner
#check HasseJump.AnchorOrder.Family.generator_iff
#check HasseJump.AnchorOrder.numberingsEquiv
#check HasseJump.AnchorOrder.Family.lifted
#check HasseJump.AnchorOrder.Family.lifted_param
#check HasseJump.AnchorOrder.Family.lifted_size
#check HasseJump.AnchorOrder.Family.transport
#check HasseJump.AnchorOrder.Family.lifted_count
#check HasseJump.AnchorOrder.Family.independent
#check HasseJump.AnchorOrder.scan
#check HasseJump.AnchorOrder.mem_scan
#check HasseJump.AnchorOrder.scan_nodup
#check HasseJump.AnchorOrder.scan_grows
#check HasseJump.AnchorOrder.scan_length
#check HasseJump.AnchorOrder.selected
#check HasseJump.AnchorOrder.selected_spec
#check HasseJump.AnchorOrder.pts_scan
#check HasseJump.power_within
#check HasseJump.AnchorOrder.Batch
#check HasseJump.AnchorOrder.Calls
#check HasseJump.AnchorOrder.Batch.line
#check HasseJump.AnchorOrder.Batch.emit
#check HasseJump.AnchorOrder.Batch.calls
#check HasseJump.AnchorOrder.Batch.length_calls
#check HasseJump.AnchorOrder.Batch.get_calls
#check HasseJump.AnchorOrder.Batch.pts_line
#check HasseJump.AnchorOrder.Batch.pts_emit
#check HasseJump.AnchorOrder.Batch.budget
#check HasseJump.AnchorOrder.Batch.calls_time
#check HasseJump.AnchorOrder.Batch.problem
#check HasseJump.AnchorOrder.Batch.calls_fpt
#check HasseJump.AnchorOrder.Family.packet
#check HasseJump.AnchorOrder.Family.packet_length
#check HasseJump.AnchorOrder.Family.packet_at
#check HasseJump.AnchorOrder.Family.upper_le
#check HasseJump.AnchorOrder.Family.packet_size
#check HasseJump.AnchorOrder.Four
#check HasseJump.AnchorOrder.fours
#check HasseJump.AnchorOrder.countFour
#check HasseJump.AnchorOrder.Batch.Tagged
#check HasseJump.AnchorOrder.Batch.tagged
#check HasseJump.AnchorOrder.Batch.requests
#check HasseJump.AnchorOrder.Batch.requests_time
#check HasseJump.AnchorOrder.Batch.request_param
#check HasseJump.AnchorOrder.Batch.request_size
#check HasseJump.AnchorOrder.Batch.reply
#check HasseJump.AnchorOrder.Batch.answers
#check HasseJump.AnchorOrder.Batch.answers_eq
#check HasseJump.AnchorOrder.Batch.counting
#check HasseJump.AnchorOrder.Batch.answers_fpt
#check HasseJump.Clique.Slots.Syntax.Shortcut.power_time
#check HasseJump.AnchorOrder.build_count
#check HasseJump.AnchorOrder.query_spec
#check HasseTreedepth.Param.pt_isPrimeB

#print axioms HasseJump.AnchorOrder.Fiber
#print axioms HasseJump.AnchorOrder.fiber_card
#print axioms HasseJump.AnchorOrder.owner_valid
#print axioms HasseJump.AnchorOrder.address
#print axioms HasseJump.AnchorOrder.address_bijective
#print axioms HasseJump.AnchorOrder.Family.Forward
#print axioms HasseJump.AnchorOrder.Family.upper
#print axioms HasseJump.AnchorOrder.Family.row
#print axioms HasseJump.AnchorOrder.Family.request
#print axioms HasseJump.AnchorOrder.Family.data
#print axioms HasseJump.AnchorOrder.Family.cutoff_data
#print axioms HasseJump.AnchorOrder.Family.row_at
#print axioms HasseJump.AnchorOrder.Family.window_at
#print axioms HasseJump.AnchorOrder.Family.exit_iff
#print axioms HasseJump.AnchorOrder.Family.cumulative
#print axioms HasseJump.AnchorOrder.Family.pad
#print axioms HasseJump.AnchorOrder.Family.beta_eq
#print axioms HasseJump.AnchorOrder.Family.padding_at
#print axioms HasseJump.AnchorOrder.Family.index
#print axioms HasseJump.AnchorOrder.Family.index_bijective
#print axioms HasseJump.AnchorOrder.Family.key
#print axioms HasseJump.AnchorOrder.Family.children
#print axioms HasseJump.AnchorOrder.Family.Label
#print axioms HasseJump.AnchorOrder.Family.fiber_size
#print axioms HasseJump.AnchorOrder.Family.slots
#print axioms HasseJump.AnchorOrder.Family.labels
#print axioms HasseJump.AnchorOrder.Family.label_card
#print axioms HasseJump.AnchorOrder.no_leaf_target
#print axioms HasseJump.AnchorOrder.Family.core
#print axioms HasseJump.AnchorOrder.Family.core_iff
#print axioms HasseJump.AnchorOrder.Family.generator
#print axioms HasseJump.AnchorOrder.Family.leaf_owner
#print axioms HasseJump.AnchorOrder.Family.generator_iff
#print axioms HasseJump.AnchorOrder.numberingsEquiv
#print axioms HasseJump.AnchorOrder.Family.lifted
#print axioms HasseJump.AnchorOrder.Family.lifted_param
#print axioms HasseJump.AnchorOrder.Family.lifted_size
#print axioms HasseJump.AnchorOrder.Family.transport
#print axioms HasseJump.AnchorOrder.Family.lifted_count
#print axioms HasseJump.AnchorOrder.Family.independent
#print axioms HasseJump.AnchorOrder.scan
#print axioms HasseJump.AnchorOrder.mem_scan
#print axioms HasseJump.AnchorOrder.scan_nodup
#print axioms HasseJump.AnchorOrder.scan_grows
#print axioms HasseJump.AnchorOrder.scan_length
#print axioms HasseJump.AnchorOrder.selected
#print axioms HasseJump.AnchorOrder.selected_spec
#print axioms HasseJump.AnchorOrder.pts_scan
#print axioms HasseJump.power_within
#print axioms HasseJump.AnchorOrder.Batch
#print axioms HasseJump.AnchorOrder.Calls
#print axioms HasseJump.AnchorOrder.Batch.line
#print axioms HasseJump.AnchorOrder.Batch.emit
#print axioms HasseJump.AnchorOrder.Batch.calls
#print axioms HasseJump.AnchorOrder.Batch.length_calls
#print axioms HasseJump.AnchorOrder.Batch.get_calls
#print axioms HasseJump.AnchorOrder.Batch.pts_line
#print axioms HasseJump.AnchorOrder.Batch.pts_emit
#print axioms HasseJump.AnchorOrder.Batch.budget
#print axioms HasseJump.AnchorOrder.Batch.calls_time
#print axioms HasseJump.AnchorOrder.Batch.problem
#print axioms HasseJump.AnchorOrder.Batch.calls_fpt
#print axioms HasseJump.AnchorOrder.Family.packet
#print axioms HasseJump.AnchorOrder.Family.packet_length
#print axioms HasseJump.AnchorOrder.Family.packet_at
#print axioms HasseJump.AnchorOrder.Family.upper_le
#print axioms HasseJump.AnchorOrder.Family.packet_size
#print axioms HasseJump.AnchorOrder.Four
#print axioms HasseJump.AnchorOrder.fours
#print axioms HasseJump.AnchorOrder.countFour
#print axioms HasseJump.AnchorOrder.Batch.Tagged
#print axioms HasseJump.AnchorOrder.Batch.tagged
#print axioms HasseJump.AnchorOrder.Batch.requests
#print axioms HasseJump.AnchorOrder.Batch.requests_time
#print axioms HasseJump.AnchorOrder.Batch.request_param
#print axioms HasseJump.AnchorOrder.Batch.request_size
#print axioms HasseJump.AnchorOrder.Batch.reply
#print axioms HasseJump.AnchorOrder.Batch.answers
#print axioms HasseJump.AnchorOrder.Batch.answers_eq
#print axioms HasseJump.AnchorOrder.Batch.counting
#print axioms HasseJump.AnchorOrder.Batch.answers_fpt
#print axioms HasseJump.Clique.Slots.Syntax.Shortcut.power_time
#print axioms HasseJump.AnchorOrder.build_count
#print axioms HasseJump.AnchorOrder.query_spec
#print axioms HasseTreedepth.Param.pt_isPrimeB

example {K m : ℕ} {E : Type} [Fintype E] (F : Family K E) (r : E ≃ Fin m)
    (p T : ℕ) (h : F.Forward) :
    (F.lifted r p T).val.1.code.N = 2 * Fintype.card (F.Label p T) ∧
    Modulator.countTarget (F.lifted r p T) = Nat.card (Numberings (F.generator p T)) :=
  ⟨F.lifted_size r p T,F.lifted_count r p T h⟩

example (k D : ℕ) (pos : 0 < D) :
    Function.Injective (AnchorOrder.selected k D) ∧
    ∀ i, (AnchorOrder.selected k D i).Prime :=
  ⟨(selected_spec k pos).2.1,(selected_spec k pos).1⟩

example (M : CostModel) : FPTComputable M Batch.problem Batch.calls :=
  Batch.calls_fpt

example (M : CostModel) (h : FPTComputable M fours countFour) :
    FPTComputable M Batch.counting Batch.answers := Batch.answers_fpt h

#eval show IO Unit from do
  let F : Family 2 (Fin 3) :=
    ⟨fun _ => 0,fun i => if i.val < 2 then some 1 else none,
      fun i => if i.val < 2 then 2 else 1⟩
  let w := F.request (Equiv.refl _) 5 1
  unless w == (2,5,1,[(0,1,2),(0,1,2),(0,2,1)]) do
    throw (IO.userError "item multiplicity or sink sentinel")
  unless (expand w).2.2 == [0,0,0,2,3] && AnchorOrder.size (expand w) == 10 do
    throw (IO.userError "owner fibres")
  unless AnchorOrder.scan 1 2 == [2] && AnchorOrder.scan 4 16 == [5,7,11,13] &&
      AnchorOrder.scan 5 5 == [] && selected 2 4 0 == 5 && selected 2 4 1 == 7 do
    throw (IO.userError "inclusive prime scan")
  IO.println "duplicate items, finite and sink exits, dummy and private fibres, first two primes"

end AnchorBatchChecks

/-! ### Tranche 53. Bit costs and explicit reconstruction (unverified) -/

section AnchorArithmeticChecks
open HasseJump.AnchorOrder

#check HasseJump.BitPT
#check HasseJump.BitPT.of_pts
#check HasseJump.BitPT.pre
#check HasseJump.BitPT.of_eq
#check HasseJump.BitPT.size_mul
#check HasseJump.BitPT.size_add
#check HasseJump.BitPT.mul
#check HasseJump.BitPT.div
#check HasseJump.BitPT.mod
#check HasseJump.BitPT.residue
#check HasseJump.BitPT.prod
#check HasseJump.BitPT.sum
#check HasseJump.BitPT.pow
#check HasseJump.BitPT.factorial
#check HasseJump.AnchorOrder.Arithmetic.Report
#check HasseJump.AnchorOrder.Arithmetic.Data
#check HasseJump.AnchorOrder.Arithmetic.Rows
#check HasseJump.AnchorOrder.Arithmetic.modulus
#check HasseJump.AnchorOrder.Arithmetic.unitPart
#check HasseJump.AnchorOrder.Arithmetic.decode
#check HasseJump.AnchorOrder.Arithmetic.rows
#check HasseJump.AnchorOrder.Arithmetic.mass
#check HasseJump.AnchorOrder.Arithmetic.term
#check HasseJump.AnchorOrder.Arithmetic.join
#check HasseJump.AnchorOrder.Arithmetic.reconstruct
#check HasseJump.AnchorOrder.Arithmetic.pts_decode
#check HasseJump.AnchorOrder.Arithmetic.pts_rows
#check HasseJump.AnchorOrder.Arithmetic.mass_time
#check HasseJump.AnchorOrder.Arithmetic.join_time
#check HasseJump.AnchorOrder.Arithmetic.reconstruct_time
#check HasseJump.AnchorOrder.Arithmetic.prod_indices
#check HasseJump.AnchorOrder.Arithmetic.modulus_eq
#check HasseJump.AnchorOrder.Arithmetic.mass_indices
#check HasseJump.AnchorOrder.Arithmetic.join_spec
#check HasseJump.AnchorOrder.Arithmetic.decode_eq
#check HasseJump.AnchorOrder.Batch.allowance
#check HasseJump.AnchorOrder.Batch.to_fpt
#check HasseJump.AnchorOrder.Batch.gather
#check HasseJump.AnchorOrder.Batch.report
#check HasseJump.AnchorOrder.Batch.reports
#check HasseJump.AnchorOrder.Batch.reports_eq
#check HasseJump.AnchorOrder.Batch.answer_bits
#check HasseJump.AnchorOrder.Batch.target_le
#check HasseJump.AnchorOrder.Batch.report_size
#check HasseJump.AnchorOrder.Batch.reports_time
#check HasseJump.AnchorOrder.Batch.parameters
#check HasseJump.AnchorOrder.Batch.solve
#check HasseJump.AnchorOrder.Batch.pts_parameters
#check HasseJump.AnchorOrder.Batch.solve_time
#check HasseJump.AnchorOrder.Batch.solve_fpt
#check HasseJump.AnchorOrder.Family.packet_reports
#check HasseJump.AnchorOrder.Family.packet_product

#print axioms HasseJump.BitPT
#print axioms HasseJump.BitPT.of_pts
#print axioms HasseJump.BitPT.pre
#print axioms HasseJump.BitPT.of_eq
#print axioms HasseJump.BitPT.size_mul
#print axioms HasseJump.BitPT.size_add
#print axioms HasseJump.BitPT.mul
#print axioms HasseJump.BitPT.div
#print axioms HasseJump.BitPT.mod
#print axioms HasseJump.BitPT.residue
#print axioms HasseJump.BitPT.prod
#print axioms HasseJump.BitPT.sum
#print axioms HasseJump.BitPT.pow
#print axioms HasseJump.BitPT.factorial
#print axioms HasseJump.AnchorOrder.Arithmetic.Report
#print axioms HasseJump.AnchorOrder.Arithmetic.Data
#print axioms HasseJump.AnchorOrder.Arithmetic.Rows
#print axioms HasseJump.AnchorOrder.Arithmetic.modulus
#print axioms HasseJump.AnchorOrder.Arithmetic.unitPart
#print axioms HasseJump.AnchorOrder.Arithmetic.decode
#print axioms HasseJump.AnchorOrder.Arithmetic.rows
#print axioms HasseJump.AnchorOrder.Arithmetic.mass
#print axioms HasseJump.AnchorOrder.Arithmetic.term
#print axioms HasseJump.AnchorOrder.Arithmetic.join
#print axioms HasseJump.AnchorOrder.Arithmetic.reconstruct
#print axioms HasseJump.AnchorOrder.Arithmetic.pts_decode
#print axioms HasseJump.AnchorOrder.Arithmetic.pts_rows
#print axioms HasseJump.AnchorOrder.Arithmetic.mass_time
#print axioms HasseJump.AnchorOrder.Arithmetic.join_time
#print axioms HasseJump.AnchorOrder.Arithmetic.reconstruct_time
#print axioms HasseJump.AnchorOrder.Arithmetic.prod_indices
#print axioms HasseJump.AnchorOrder.Arithmetic.modulus_eq
#print axioms HasseJump.AnchorOrder.Arithmetic.mass_indices
#print axioms HasseJump.AnchorOrder.Arithmetic.join_spec
#print axioms HasseJump.AnchorOrder.Arithmetic.decode_eq
#print axioms HasseJump.AnchorOrder.Batch.allowance
#print axioms HasseJump.AnchorOrder.Batch.to_fpt
#print axioms HasseJump.AnchorOrder.Batch.gather
#print axioms HasseJump.AnchorOrder.Batch.report
#print axioms HasseJump.AnchorOrder.Batch.reports
#print axioms HasseJump.AnchorOrder.Batch.reports_eq
#print axioms HasseJump.AnchorOrder.Batch.answer_bits
#print axioms HasseJump.AnchorOrder.Batch.target_le
#print axioms HasseJump.AnchorOrder.Batch.report_size
#print axioms HasseJump.AnchorOrder.Batch.reports_time
#print axioms HasseJump.AnchorOrder.Batch.parameters
#print axioms HasseJump.AnchorOrder.Batch.solve
#print axioms HasseJump.AnchorOrder.Batch.pts_parameters
#print axioms HasseJump.AnchorOrder.Batch.solve_time
#print axioms HasseJump.AnchorOrder.Batch.solve_fpt
#print axioms HasseJump.AnchorOrder.Family.packet_reports
#print axioms HasseJump.AnchorOrder.Family.packet_product

example (M : CostModel) : BitPT M Arithmetic.reconstruct :=
  Arithmetic.reconstruct_time

example (M : CostModel) (h : FPTComputable M fours countFour) :
    FPTComputable M Batch.counting Batch.solve := Batch.solve_fpt h

example {k : ℕ} (p r : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) :
    let z := Arithmetic.join ((List.finRange k).map fun i => (p i,r i))
    z < ∏ i, p i ∧ ∀ i, z % p i = r i % p i := Arithmetic.join_spec p r hp inj

#eval show IO Unit from do
  let d : Arithmetic.Data := (2,1,[1,1])
  let zs : List Arithmetic.Report := [(5,6,12 % 5),(7,8,240 % 7)]
  unless Arithmetic.rows d zs == [(5,2),(7,2)] && Arithmetic.reconstruct (d,zs) == 1 do
    throw (IO.userError "reduction before decoding or final factorial division")
  unless Arithmetic.join [] == 0 && Arithmetic.join [(2,1),(3,2),(5,3),(7,2)] == 23 &&
      Arithmetic.decode (2,1,[]) (2,2,1) == 1 do
    throw (IO.userError "empty list, prime two or nontrivial recombination")
  IO.println "reduced replies, signed units, prime two, direct CRT and exact quotient"

end AnchorArithmeticChecks

section AnchorWindowChecks
open HasseJump.AnchorOrder

#check HasseTreedepth.exists_prime_not_dvd
#check ceiling
#check ceiling_pow
#check ceiling_length
#check selected_ceiling
#check selected_le_ceiling
#check Batch.limit
#check Batch.calls_window
#check Batch.pts_limit
#check Batch.pts_calls
#check Batch.pts_requests
#check Batch.anchorCounting
#check Batch.anchor_bound
#check Batch.answers_by_anchors
#check Batch.solve_by_anchors
#print axioms HasseTreedepth.exists_prime_not_dvd
#print axioms ceiling
#print axioms ceiling_pow
#print axioms ceiling_length
#print axioms selected_ceiling
#print axioms selected_le_ceiling
#print axioms Batch.limit
#print axioms Batch.calls_window
#print axioms Batch.pts_limit
#print axioms Batch.pts_calls
#print axioms Batch.pts_requests
#print axioms Batch.anchorCounting
#print axioms Batch.anchor_bound
#print axioms Batch.answers_by_anchors
#print axioms Batch.solve_by_anchors

example (M : CostModel) : PTS M Batch.requests := Batch.pts_requests
example (k D : ℕ) : k ≤ (scan D ((32 * (D + 24*k + 1))^4)).length :=
  ceiling_length k D

example (M : CostModel) (h : FPTComputable M fours countFour) :
    FPTComputable M (Batch.counting.withParam fun x => x.2.2.1) Batch.answers :=
  Batch.answers_by_anchors h

example (M : CostModel) (h : FPTComputable M fours countFour) :
    FPTComputable M (Batch.counting.withParam fun x => x.2.2.1) Batch.solve :=
  Batch.solve_by_anchors h

end AnchorWindowChecks

section AnchorDivisibilityChecks
open HasseJump.AnchorOrder

#check PrimeQuery
#check divFour
#check divFour_size
#check emptyTest
#check emptyTest_no
#check emptyTest_param
#check Batch.primeAt
#check Batch.primeList
#check Batch.primeList_length
#check Batch.primeList_val
#check Batch.primeList_code
#check Batch.primeList_param
#check divFour_fpt
#print axioms PrimeQuery
#print axioms divFour
#print axioms divFour_size
#print axioms emptyTest
#print axioms emptyTest_no
#print axioms emptyTest_param
#print axioms Batch.primeAt
#print axioms Batch.primeList
#print axioms Batch.primeList_length
#print axioms Batch.primeList_val
#print axioms Batch.primeList_code
#print axioms Batch.primeList_param
#print axioms divFour_fpt

example (M : CostModel) (h : FPTComputable M fours countFour) :
    FPT M divFour := divFour_fpt h
example : ¬ divFour.Yes emptyTest ∧ divFour.param emptyTest = 0 :=
  ⟨emptyTest_no,emptyTest_param⟩

#eval show IO Unit from do
  unless Batch.limit (5,0,0,0,[]) == 0 && Batch.limit (3,2,0,0,[]) == (32*75)^4 do
    throw (IO.userError "zero threshold or polynomial window")
  unless !combineAnyFalse [] && !combineAnyFalse [true,true] &&
      combineAnyFalse [true,false,true] do
    throw (IO.userError "divisibility answers")

end AnchorDivisibilityChecks

section AnchorTranscriptChecks
open HasseJump.AnchorOrder

#check Batch.answered
#check Batch.reduceLine
#check Batch.reduceLine_time
#check Batch.report_list_size
#check Batch.Transcript
#check Batch.reduce_map
#check Batch.reduce_time
#check Batch.finish
#check Batch.finish_time
#print axioms Batch.answered
#print axioms Batch.reduceLine
#print axioms Batch.reduceLine_time
#print axioms Batch.report_list_size
#print axioms Batch.Transcript
#print axioms Batch.reduce_map
#print axioms Batch.reduce_time
#print axioms Batch.finish
#print axioms Batch.finish_time

example (M : CostModel) : ∃ t, M.Runs (Batch.finish Batch.parameters) t ∧
    PolyIn (fun x => t (x,(Batch.requests x).map Batch.answered)) csize :=
  Batch.finish_time Batch.pts_parameters (Batch.pts_requests (M := M)).2

end AnchorTranscriptChecks

section WeightedCountingChecks
open HasseJump.WeightedCNF

#check HasseJump.WeightedCNF.Problem
#check HasseJump.WeightedCNF.Problem.positive
#check HasseJump.WeightedCNF.Parsimonious
#check HasseJump.WeightedCNF.Parsimonious.trans
#check HasseJump.WeightedCNF.Parsimonious.ofMap
#check HasseJump.WeightedCNF.pull_time
#check HasseJump.WeightedCNF.sum_time
#check HasseJump.WeightedCNF.pull_count
#check HasseJump.WeightedCNF.Rows
#check HasseJump.WeightedCNF.Data
#check HasseJump.WeightedCNF.WellFormed
#check HasseJump.WeightedCNF.Input
#check HasseJump.WeightedCNF.bit
#check HasseJump.WeightedCNF.bit_val
#check HasseJump.WeightedCNF.Satisfies
#check HasseJump.WeightedCNF.Models
#check HasseJump.WeightedCNF.weighted
#check HasseJump.WeightedCNF.SharpW1
#check HasseJump.WeightedCNF.Cliques
#check HasseJump.WeightedCNF.cliques
#print axioms HasseJump.WeightedCNF.Problem
#print axioms HasseJump.WeightedCNF.Problem.positive
#print axioms HasseJump.WeightedCNF.Parsimonious
#print axioms HasseJump.WeightedCNF.Parsimonious.trans
#print axioms HasseJump.WeightedCNF.Parsimonious.ofMap
#print axioms HasseJump.WeightedCNF.pull_time
#print axioms HasseJump.WeightedCNF.sum_time
#print axioms HasseJump.WeightedCNF.pull_count
#print axioms HasseJump.WeightedCNF.Rows
#print axioms HasseJump.WeightedCNF.Data
#print axioms HasseJump.WeightedCNF.WellFormed
#print axioms HasseJump.WeightedCNF.Input
#print axioms HasseJump.WeightedCNF.bit
#print axioms HasseJump.WeightedCNF.bit_val
#print axioms HasseJump.WeightedCNF.Satisfies
#print axioms HasseJump.WeightedCNF.Models
#print axioms HasseJump.WeightedCNF.weighted
#print axioms HasseJump.WeightedCNF.SharpW1
#print axioms HasseJump.WeightedCNF.Cliques
#print axioms HasseJump.WeightedCNF.cliques

#check HasseJump.WeightedCNF.forbidPair
#check HasseJump.WeightedCNF.missing
#check HasseJump.WeightedCNF.clauses
#check HasseJump.WeightedCNF.mem_clauses
#check HasseJump.WeightedCNF.clauses_valid
#check HasseJump.WeightedCNF.clauses_iff
#check HasseJump.WeightedCNF.toFormula
#check HasseJump.WeightedCNF.toFormula_count
#check HasseJump.WeightedCNF.pts_toFormula
#check HasseJump.WeightedCNF.membership
#check HasseJump.WeightedCNF.cliques_mem
#print axioms HasseJump.WeightedCNF.forbidPair
#print axioms HasseJump.WeightedCNF.missing
#print axioms HasseJump.WeightedCNF.clauses
#print axioms HasseJump.WeightedCNF.mem_clauses
#print axioms HasseJump.WeightedCNF.clauses_valid
#print axioms HasseJump.WeightedCNF.clauses_iff
#print axioms HasseJump.WeightedCNF.toFormula
#print axioms HasseJump.WeightedCNF.toFormula_count
#print axioms HasseJump.WeightedCNF.pts_toFormula
#print axioms HasseJump.WeightedCNF.membership
#print axioms HasseJump.WeightedCNF.cliques_mem

#check HasseJump.WeightedCNF.digit_ext
#check HasseJump.WeightedCNF.padOK
#check HasseJump.WeightedCNF.checkPad
#check HasseJump.WeightedCNF.clean
#check HasseJump.WeightedCNF.Pattern
#check HasseJump.WeightedCNF.Record
#check HasseJump.WeightedCNF.padded
#check HasseJump.WeightedCNF.padded_iff
#check HasseJump.WeightedCNF.pack
#check HasseJump.WeightedCNF.pack_padded
#check HasseJump.WeightedCNF.Matches
#check HasseJump.WeightedCNF.pack_unique
#print axioms HasseJump.WeightedCNF.digit_ext
#print axioms HasseJump.WeightedCNF.padOK
#print axioms HasseJump.WeightedCNF.checkPad
#print axioms HasseJump.WeightedCNF.clean
#print axioms HasseJump.WeightedCNF.Pattern
#print axioms HasseJump.WeightedCNF.Record
#print axioms HasseJump.WeightedCNF.padded
#print axioms HasseJump.WeightedCNF.padded_iff
#print axioms HasseJump.WeightedCNF.pack
#print axioms HasseJump.WeightedCNF.pack_padded
#print axioms HasseJump.WeightedCNF.Matches
#print axioms HasseJump.WeightedCNF.pack_unique

#check HasseJump.WeightedCNF.singleGate
#check HasseJump.WeightedCNF.Valid
#check HasseJump.WeightedCNF.support
#check HasseJump.WeightedCNF.support_bit
#check HasseJump.WeightedCNF.ordered_unique
#check HasseJump.WeightedCNF.can_select
#check HasseJump.WeightedCNF.pack_valid
#check HasseJump.WeightedCNF.Witness
#check HasseJump.WeightedCNF.false_place
#check HasseJump.WeightedCNF.models_of_packs
#print axioms HasseJump.WeightedCNF.singleGate
#print axioms HasseJump.WeightedCNF.Valid
#print axioms HasseJump.WeightedCNF.support
#print axioms HasseJump.WeightedCNF.support_bit
#print axioms HasseJump.WeightedCNF.ordered_unique
#print axioms HasseJump.WeightedCNF.can_select
#print axioms HasseJump.WeightedCNF.pack_valid
#print axioms HasseJump.WeightedCNF.Witness
#print axioms HasseJump.WeightedCNF.false_place
#print axioms HasseJump.WeightedCNF.models_of_packs

#check HasseJump.WeightedCNF.Vertex
#check HasseJump.WeightedCNF.Level
#check HasseJump.WeightedCNF.graph
#check HasseJump.WeightedCNF.Ordered
#check HasseJump.WeightedCNF.forgetOrder
#check HasseJump.WeightedCNF.forget_bijective
#check HasseJump.WeightedCNF.selection
#check HasseJump.WeightedCNF.vertex
#check HasseJump.WeightedCNF.level_vertex
#check HasseJump.WeightedCNF.vertex_clean
#check HasseJump.WeightedCNF.vertex_adj
#check HasseJump.WeightedCNF.Full
#check HasseJump.WeightedCNF.assemble
#print axioms HasseJump.WeightedCNF.Vertex
#print axioms HasseJump.WeightedCNF.Level
#print axioms HasseJump.WeightedCNF.graph
#print axioms HasseJump.WeightedCNF.Ordered
#print axioms HasseJump.WeightedCNF.forgetOrder
#print axioms HasseJump.WeightedCNF.forget_bijective
#print axioms HasseJump.WeightedCNF.selection
#print axioms HasseJump.WeightedCNF.vertex
#print axioms HasseJump.WeightedCNF.level_vertex
#print axioms HasseJump.WeightedCNF.vertex_clean
#print axioms HasseJump.WeightedCNF.vertex_adj
#print axioms HasseJump.WeightedCNF.Full
#print axioms HasseJump.WeightedCNF.assemble

#check HasseJump.WeightedCNF.Complete
#check HasseJump.WeightedCNF.increasing
#check HasseJump.WeightedCNF.read_cert
#check HasseJump.WeightedCNF.read_all
#check HasseJump.WeightedCNF.assemble_bijective
#check HasseJump.WeightedCNF.model_count
#print axioms HasseJump.WeightedCNF.Complete
#print axioms HasseJump.WeightedCNF.increasing
#print axioms HasseJump.WeightedCNF.read_cert
#print axioms HasseJump.WeightedCNF.read_all
#print axioms HasseJump.WeightedCNF.assemble_bijective
#print axioms HasseJump.WeightedCNF.model_count

#check HasseJump.WeightedCNF.edge
#check HasseJump.WeightedCNF.matrix
#check HasseJump.WeightedCNF.matrix_data
#check HasseJump.WeightedCNF.Columns
#check HasseJump.WeightedCNF.pts_checkPad
#check HasseJump.WeightedCNF.Endpoint
#check HasseJump.WeightedCNF.pts_clean
#check HasseJump.WeightedCNF.pts_edge
#check HasseJump.WeightedCNF.pts_singleGate
#check HasseJump.WeightedCNF.environment
#check HasseJump.WeightedCNF.pts_matrix
#check HasseJump.WeightedCNF.toClique
#check HasseJump.WeightedCNF.pts_toClique
#print axioms HasseJump.WeightedCNF.edge
#print axioms HasseJump.WeightedCNF.matrix
#print axioms HasseJump.WeightedCNF.matrix_data
#print axioms HasseJump.WeightedCNF.Columns
#print axioms HasseJump.WeightedCNF.pts_checkPad
#print axioms HasseJump.WeightedCNF.Endpoint
#print axioms HasseJump.WeightedCNF.pts_clean
#print axioms HasseJump.WeightedCNF.pts_edge
#print axioms HasseJump.WeightedCNF.pts_singleGate
#print axioms HasseJump.WeightedCNF.environment
#print axioms HasseJump.WeightedCNF.pts_matrix
#print axioms HasseJump.WeightedCNF.toClique
#print axioms HasseJump.WeightedCNF.pts_toClique

#check HasseJump.WeightedCNF.number_count
#check HasseJump.WeightedCNF.toClique_count
#check HasseJump.WeightedCNF.clique_size
#check HasseJump.WeightedCNF.hardness
#check HasseJump.WeightedCNF.cliques_hard
#check HasseJump.WeightedCNF.cliques_complete
#print axioms HasseJump.WeightedCNF.number_count
#print axioms HasseJump.WeightedCNF.toClique_count
#print axioms HasseJump.WeightedCNF.clique_size
#print axioms HasseJump.WeightedCNF.hardness
#print axioms HasseJump.WeightedCNF.cliques_hard
#print axioms HasseJump.WeightedCNF.cliques_complete

#check HasseJump.WeightedCNF.JumpReduction
#check HasseJump.WeightedCNF.JumpReduction.precompose
#print axioms HasseJump.WeightedCNF.JumpReduction
#print axioms HasseJump.WeightedCNF.JumpReduction.precompose

example (M : CostModel) :
    SharpW1 M cliques ∧ ∀ P, SharpW1 M P → Nonempty (Parsimonious M P cliques) :=
  cliques_complete M

example {w : ℕ} (hw : 1 ≤ w) (x : WeightedCNF.Input w) :
    (weighted w).value x = cliques.value (toClique x) := toClique_count hw x

example (M : CostModel) (P Q : WeightedCNF.Problem)
    (g : JumpReduction M Q) (f : Parsimonious M P Q) :
    JumpReduction M P := g.precompose f

#eval show IO Unit from do
  let g := WeightedCNF.matrix 0 1 1 []
  let a := rowsOf g.adj
  unless g.m == 3 && a == [[false,true,false],[true,false,false],[false,false,false]] do
    throw (IO.userError "unused value in the only gap")
  unless (WeightedCNF.matrix 0 0 1 [[]]).m == 0 && (WeightedCNF.matrix 1 1 1 []).m == 18 do
    throw (IO.userError "empty clause or free coordinates")
  unless padOK 1 0 1 0 0 && !padOK 1 0 1 0 1 && !padOK 1 1 1 0 0 do
    throw (IO.userError "slot and gap padding")
  IO.println "single gate, unused digits and weight zero"

end WeightedCountingChecks

section ThinSourceChecks
open HasseJump.Thin

#check HasseJump.Thin.Palette.Tests
#check HasseJump.Thin.Palette.Accepts
#check HasseJump.Thin.Palette.decode
#check HasseJump.Thin.Palette.decode_eq
#check HasseJump.Thin.Palette.cell
#check HasseJump.Thin.Palette.query
#check HasseJump.Thin.Palette.hits_iff
#print axioms HasseJump.Thin.Palette.Tests
#print axioms HasseJump.Thin.Palette.Accepts
#print axioms HasseJump.Thin.Palette.decode
#print axioms HasseJump.Thin.Palette.decode_eq
#print axioms HasseJump.Thin.Palette.cell
#print axioms HasseJump.Thin.Palette.query
#print axioms HasseJump.Thin.Palette.hits_iff

#check HasseJump.Thin.Palette.shade
#check HasseJump.Thin.Palette.shade_le
#check HasseJump.Thin.Palette.encode_sorted
#check HasseJump.Thin.Palette.Possible
#check HasseJump.Thin.Palette.job
#check HasseJump.Thin.Palette.possible_iff
#print axioms HasseJump.Thin.Palette.shade
#print axioms HasseJump.Thin.Palette.shade_le
#print axioms HasseJump.Thin.Palette.encode_sorted
#print axioms HasseJump.Thin.Palette.Possible
#print axioms HasseJump.Thin.Palette.job
#print axioms HasseJump.Thin.Palette.possible_iff

#check HasseJump.Thin.Palette.row
#check HasseJump.Thin.Palette.lookup
#check HasseJump.Thin.Palette.route
#check HasseJump.Thin.Palette.link
#check HasseJump.Thin.Palette.copies
#check HasseJump.Thin.Palette.col
#check HasseJump.Thin.Palette.assign
#check HasseJump.Thin.Palette.assign_col
#check HasseJump.Thin.Palette.copies_ok
#check HasseJump.Thin.Palette.copies_agree
#print axioms HasseJump.Thin.Palette.row
#print axioms HasseJump.Thin.Palette.lookup
#print axioms HasseJump.Thin.Palette.route
#print axioms HasseJump.Thin.Palette.link
#print axioms HasseJump.Thin.Palette.copies
#print axioms HasseJump.Thin.Palette.col
#print axioms HasseJump.Thin.Palette.assign
#print axioms HasseJump.Thin.Palette.assign_col
#print axioms HasseJump.Thin.Palette.copies_ok
#print axioms HasseJump.Thin.Palette.copies_agree

#check HasseJump.Thin.SAT.Clause
#check HasseJump.Thin.SAT.Formula
#check HasseJump.Thin.SAT.literal
#check HasseJump.Thin.SAT.Satisfiable
#check HasseJump.Thin.SAT.answer
#check HasseJump.Thin.SAT.answer_true
#check HasseJump.Thin.SAT.request
#check HasseJump.Thin.SAT.tests
#check HasseJump.Thin.SAT.alphabet
#check HasseJump.Thin.SAT.emit
#check HasseJump.Thin.SAT.recover
#check HasseJump.Thin.SAT.reduce
#print axioms HasseJump.Thin.SAT.Clause
#print axioms HasseJump.Thin.SAT.Formula
#print axioms HasseJump.Thin.SAT.literal
#print axioms HasseJump.Thin.SAT.Satisfiable
#print axioms HasseJump.Thin.SAT.answer
#print axioms HasseJump.Thin.SAT.answer_true
#print axioms HasseJump.Thin.SAT.request
#print axioms HasseJump.Thin.SAT.tests
#print axioms HasseJump.Thin.SAT.alphabet
#print axioms HasseJump.Thin.SAT.emit
#print axioms HasseJump.Thin.SAT.recover
#print axioms HasseJump.Thin.SAT.reduce

#check HasseJump.Thin.SAT.capacity
#check HasseJump.Thin.SAT.capacity_mono
#check HasseJump.Thin.SAT.le_capacity
#check HasseJump.Thin.SAT.bits
#check HasseJump.Thin.SAT.bits_spec
#check HasseJump.Thin.SAT.bits_pos
#check HasseJump.Thin.SAT.bits_large
#check HasseJump.Thin.SAT.capacity_bound
#check HasseJump.Thin.SAT.groups
#check HasseJump.Thin.SAT.groups_bound
#check HasseJump.Thin.SAT.width
#check HasseJump.Thin.SAT.letters
#check HasseJump.Thin.SAT.matrix
#check HasseJump.Thin.SAT.calls
#check HasseJump.Thin.SAT.batch
#check HasseJump.Thin.SAT.batch_correct
#print axioms HasseJump.Thin.SAT.capacity
#print axioms HasseJump.Thin.SAT.capacity_mono
#print axioms HasseJump.Thin.SAT.le_capacity
#print axioms HasseJump.Thin.SAT.bits
#print axioms HasseJump.Thin.SAT.bits_spec
#print axioms HasseJump.Thin.SAT.bits_pos
#print axioms HasseJump.Thin.SAT.bits_large
#print axioms HasseJump.Thin.SAT.capacity_bound
#print axioms HasseJump.Thin.SAT.groups
#print axioms HasseJump.Thin.SAT.groups_bound
#print axioms HasseJump.Thin.SAT.width
#print axioms HasseJump.Thin.SAT.letters
#print axioms HasseJump.Thin.SAT.matrix
#print axioms HasseJump.Thin.SAT.calls
#print axioms HasseJump.Thin.SAT.batch
#print axioms HasseJump.Thin.SAT.batch_correct

#check HasseJump.Thin.SAT.pts_shift
#check HasseJump.Thin.SAT.pts_place
#check HasseJump.Thin.SAT.pts_bits
#check HasseJump.Thin.SAT.pts_blockPower
#check HasseJump.Thin.SAT.pts_groups
#check HasseJump.Thin.SAT.pts_width
#check HasseJump.Thin.SAT.pts_letters
#print axioms HasseJump.Thin.SAT.pts_shift
#print axioms HasseJump.Thin.SAT.pts_place
#print axioms HasseJump.Thin.SAT.pts_bits
#print axioms HasseJump.Thin.SAT.pts_blockPower
#print axioms HasseJump.Thin.SAT.pts_groups
#print axioms HasseJump.Thin.SAT.pts_width
#print axioms HasseJump.Thin.SAT.pts_letters

#check HasseJump.Thin.SAT.pts_copies
#check HasseJump.Thin.SAT.pts_request
#check HasseJump.Thin.SAT.pts_matrix
#check HasseJump.Thin.SAT.matrix_size
#print axioms HasseJump.Thin.SAT.pts_copies
#print axioms HasseJump.Thin.SAT.pts_request
#print axioms HasseJump.Thin.SAT.pts_matrix
#print axioms HasseJump.Thin.SAT.matrix_size

#check HasseJump.Thin.Palette.clamp
#check HasseJump.Thin.Palette.clamp_eq
#check HasseJump.Thin.Palette.table
#check HasseJump.Thin.Palette.table_eq
#check HasseJump.Thin.Palette.pts_shade
#check HasseJump.Thin.Palette.pts_job
#print axioms HasseJump.Thin.Palette.clamp
#print axioms HasseJump.Thin.Palette.clamp_eq
#print axioms HasseJump.Thin.Palette.table
#print axioms HasseJump.Thin.Palette.table_eq
#print axioms HasseJump.Thin.Palette.pts_shade
#print axioms HasseJump.Thin.Palette.pts_job

#check HasseJump.Thin.SAT.budget
#check HasseJump.Thin.SAT.volume
#check HasseJump.Thin.SAT.batch_length
#check HasseJump.Thin.SAT.dimensions
#check HasseJump.Thin.SAT.volume_size
#check HasseJump.Thin.SAT.calls_time
#check HasseJump.Thin.SAT.batch_time
#print axioms HasseJump.Thin.SAT.budget
#print axioms HasseJump.Thin.SAT.volume
#print axioms HasseJump.Thin.SAT.batch_length
#print axioms HasseJump.Thin.SAT.dimensions
#print axioms HasseJump.Thin.SAT.volume_size
#print axioms HasseJump.Thin.SAT.calls_time
#print axioms HasseJump.Thin.SAT.batch_time

#check HasseJump.Thin.SAT.run_batch
#print axioms HasseJump.Thin.SAT.run_batch

#check HasseJump.Thin.SAT.Sublinear
#check HasseJump.Thin.SAT.Sublinear.add_mul
#check HasseJump.Thin.SAT.bits_lt_power
#check HasseJump.Thin.SAT.bits_le_width
#check HasseJump.Thin.SAT.base_bound
#check HasseJump.Thin.SAT.scale_bound
#check HasseJump.Thin.SAT.solver_sublinear
#check HasseJump.Thin.SAT.profileBits
#check HasseJump.Thin.SAT.calls_bound
#check HasseJump.Thin.SAT.profile_sublinear
#print axioms HasseJump.Thin.SAT.Sublinear
#print axioms HasseJump.Thin.SAT.Sublinear.add_mul
#print axioms HasseJump.Thin.SAT.bits_lt_power
#print axioms HasseJump.Thin.SAT.bits_le_width
#print axioms HasseJump.Thin.SAT.base_bound
#print axioms HasseJump.Thin.SAT.scale_bound
#print axioms HasseJump.Thin.SAT.solver_sublinear
#print axioms HasseJump.Thin.SAT.profileBits
#print axioms HasseJump.Thin.SAT.calls_bound
#print axioms HasseJump.Thin.SAT.profile_sublinear

#check HasseJump.Thin.SAT.Subexponential
#check HasseJump.Thin.SAT.ETH
#check HasseJump.Thin.SAT.budget_bound
#check HasseJump.Thin.SAT.sat_of_thin
#check HasseJump.Thin.SAT.thin_lower
#check HasseJump.Thin.SAT.width_lower
#check HasseJump.Thin.SAT.supplied_width_lower
#print axioms HasseJump.Thin.SAT.Subexponential
#print axioms HasseJump.Thin.SAT.ETH
#print axioms HasseJump.Thin.SAT.budget_bound
#print axioms HasseJump.Thin.SAT.sat_of_thin
#print axioms HasseJump.Thin.SAT.thin_lower
#print axioms HasseJump.Thin.SAT.width_lower
#print axioms HasseJump.Thin.SAT.supplied_width_lower

#check HasseJump.Thin.ThreeSAT.Legal
#check HasseJump.Thin.ThreeSAT.Input
#check HasseJump.Thin.ThreeSAT.Models
#check HasseJump.Thin.ThreeSAT.models_iff
#check HasseJump.Thin.ThreeSAT.answer
#check HasseJump.Thin.ThreeSAT.answer_eq
#check HasseJump.Thin.ThreeSAT.size
#check HasseJump.Thin.ThreeSAT.code_bound
#print axioms HasseJump.Thin.ThreeSAT.Legal
#print axioms HasseJump.Thin.ThreeSAT.Input
#print axioms HasseJump.Thin.ThreeSAT.Models
#print axioms HasseJump.Thin.ThreeSAT.models_iff
#print axioms HasseJump.Thin.ThreeSAT.answer
#print axioms HasseJump.Thin.ThreeSAT.answer_eq
#print axioms HasseJump.Thin.ThreeSAT.size
#print axioms HasseJump.Thin.ThreeSAT.code_bound

#check HasseJump.Thin.ThreeSAT.ETH
#check HasseJump.Thin.ThreeSAT.machine_eth
#check HasseJump.Thin.ThreeSAT.thin_lower
#check HasseJump.Thin.ThreeSAT.lower
#print axioms HasseJump.Thin.ThreeSAT.ETH
#print axioms HasseJump.Thin.ThreeSAT.machine_eth
#print axioms HasseJump.Thin.ThreeSAT.thin_lower
#print axioms HasseJump.Thin.ThreeSAT.lower

example (x : ThreeSAT.Input) :
    ((SAT.batch x.val).map Grid.answer).any id = ThreeSAT.answer x :=
  (SAT.batch_correct x.val).trans (ThreeSAT.answer_eq x).symm

example (M : CostModel) (h : ThreeSAT.ETH M) :
    ¬ SixCycle.BinaryTime M Grid.answer Grid.size Grid.q :=
  ThreeSAT.thin_lower h

example (h : ThreeSAT.ETH treeModel) :
    WidthExcluded treeModel id vertexCount treeParam :=
  (ThreeSAT.lower h).2.2.1

#eval show IO Unit from do
  let ts := [[1,0],[0,1],[3,2]]
  let raw := (Palette.job 2 1 ts 1).raw
  unless raw == (2,5,[[1,1],[2,2],[1,0],[0,1],[0,2]]) && Palette.table 2 1 ts 1 == raw do
    throw (IO.userError "cuts, compulsory columns or clamping")
  unless SAT.bits 0 == 1 && SAT.bits 3 == 1 && SAT.bits 4 == 2 && SAT.bits 32 == 3 &&
      SAT.calls 1 == 371293 do throw (IO.userError "first sufficient capacity")
  unless SAT.request 1 1 [(0,1)] 3 == 1 && SAT.request 1 1 [(0,1)] 4 == 0 &&
      SAT.request 1 1 [(0,1),(0,0)] 1 == 2 && Palette.link 0 1 1 3 == 0 &&
      Palette.link 0 1 1 1 == 0 && Palette.link 0 1 1 4 == 2 do
    throw (IO.userError "same block at different positions")
  IO.println "thin profiles, block boundaries, signed literals and copy consistency"

end ThinSourceChecks

section AnnotationChecks
open HasseJump.Clique.Verifier

#check HasseJump.Clique.Verifier.Graph
#check HasseJump.Clique.Verifier.Graph.join
#check HasseJump.Clique.Verifier.Graph.rewrite
#check HasseJump.Clique.Verifier.Graph.mark
#check HasseJump.Clique.Verifier.Base
#check HasseJump.Clique.Verifier.base
#check HasseJump.Clique.Verifier.mergeBase
#check HasseJump.Clique.Verifier.rewriteBase
#check HasseJump.Clique.Verifier.base_join
#check HasseJump.Clique.Verifier.base_rewrite
#print axioms HasseJump.Clique.Verifier.Graph
#print axioms HasseJump.Clique.Verifier.Graph.join
#print axioms HasseJump.Clique.Verifier.Graph.rewrite
#print axioms HasseJump.Clique.Verifier.Graph.mark
#print axioms HasseJump.Clique.Verifier.Base
#print axioms HasseJump.Clique.Verifier.base
#print axioms HasseJump.Clique.Verifier.mergeBase
#print axioms HasseJump.Clique.Verifier.rewriteBase
#print axioms HasseJump.Clique.Verifier.base_join
#print axioms HasseJump.Clique.Verifier.base_rewrite

#check HasseJump.Clique.Verifier.Transitions
#check HasseJump.Clique.Verifier.tests
#check HasseJump.Clique.Verifier.Layer
#check HasseJump.Clique.Verifier.extensions
#check HasseJump.Clique.Verifier.mergeLayer
#check HasseJump.Clique.Verifier.updateLayer
#check HasseJump.Clique.Verifier.extensions_join
#check HasseJump.Clique.Verifier.extensions_rewrite
#check HasseJump.Clique.Verifier.Transitions.layer
#check HasseJump.Clique.Verifier.State
#check HasseJump.Clique.Verifier.machine
#check HasseJump.Clique.Verifier.finite_prop
#check HasseJump.Clique.Verifier.finite_state
#print axioms HasseJump.Clique.Verifier.Transitions
#print axioms HasseJump.Clique.Verifier.tests
#print axioms HasseJump.Clique.Verifier.Layer
#print axioms HasseJump.Clique.Verifier.extensions
#print axioms HasseJump.Clique.Verifier.mergeLayer
#print axioms HasseJump.Clique.Verifier.updateLayer
#print axioms HasseJump.Clique.Verifier.extensions_join
#print axioms HasseJump.Clique.Verifier.extensions_rewrite
#print axioms HasseJump.Clique.Verifier.Transitions.layer
#print axioms HasseJump.Clique.Verifier.State
#print axioms HasseJump.Clique.Verifier.machine
#print axioms HasseJump.Clique.Verifier.finite_prop
#print axioms HasseJump.Clique.Verifier.finite_state

#check HasseJump.Clique.Verifier.CutPath
#check HasseJump.Clique.Verifier.StrictPath
#check HasseJump.Clique.Verifier.Sound
#check HasseJump.Clique.Verifier.cutPath_iff
#check HasseJump.Clique.Verifier.strictPath_eq
#check HasseJump.Clique.Verifier.sound_iff
#print axioms HasseJump.Clique.Verifier.CutPath
#print axioms HasseJump.Clique.Verifier.StrictPath
#print axioms HasseJump.Clique.Verifier.Sound
#print axioms HasseJump.Clique.Verifier.cutPath_iff
#print axioms HasseJump.Clique.Verifier.strictPath_eq
#print axioms HasseJump.Clique.Verifier.sound_iff

#check HasseJump.Clique.Verifier.point
#check HasseJump.Clique.Verifier.single
#check HasseJump.Clique.Verifier.single_iff
#check HasseJump.Clique.Verifier.allPoints
#check HasseJump.Clique.Verifier.allPoints_iff
#check HasseJump.Clique.Verifier.oneCut
#check HasseJump.Clique.Verifier.oneCut_view
#check HasseJump.Clique.Verifier.same
#check HasseJump.Clique.Verifier.here
#check HasseJump.Clique.Verifier.across
#check HasseJump.Clique.Verifier.reaches
#check HasseJump.Clique.Verifier.precedes
#check HasseJump.Clique.Verifier.Names
#check HasseJump.Clique.Verifier.same_iff
#check HasseJump.Clique.Verifier.edge_iff
#check HasseJump.Clique.Verifier.here_iff
#print axioms HasseJump.Clique.Verifier.point
#print axioms HasseJump.Clique.Verifier.single
#print axioms HasseJump.Clique.Verifier.single_iff
#print axioms HasseJump.Clique.Verifier.allPoints
#print axioms HasseJump.Clique.Verifier.allPoints_iff
#print axioms HasseJump.Clique.Verifier.oneCut
#print axioms HasseJump.Clique.Verifier.oneCut_view
#print axioms HasseJump.Clique.Verifier.same
#print axioms HasseJump.Clique.Verifier.here
#print axioms HasseJump.Clique.Verifier.across
#print axioms HasseJump.Clique.Verifier.reaches
#print axioms HasseJump.Clique.Verifier.precedes
#print axioms HasseJump.Clique.Verifier.Names
#print axioms HasseJump.Clique.Verifier.same_iff
#print axioms HasseJump.Clique.Verifier.edge_iff
#print axioms HasseJump.Clique.Verifier.here_iff

#check HasseJump.Clique.Verifier.reaches_iff
#check HasseJump.Clique.Verifier.reverse_iff
#check HasseJump.Clique.Verifier.precedes_iff
#print axioms HasseJump.Clique.Verifier.reaches_iff
#print axioms HasseJump.Clique.Verifier.reverse_iff
#print axioms HasseJump.Clique.Verifier.precedes_iff

#check HasseJump.Clique.Verifier.coverAt
#check HasseJump.Clique.Verifier.degrees
#check HasseJump.Clique.Verifier.Names.keep
#check HasseJump.Clique.Verifier.newest
#check HasseJump.Clique.Verifier.coverAt_iff
#check HasseJump.Clique.Verifier.degrees_iff
#check HasseJump.Clique.Verifier.checkPair
#check HasseJump.Clique.Verifier.PairRule
#check HasseJump.Clique.Verifier.checkPair_iff
#print axioms HasseJump.Clique.Verifier.coverAt
#print axioms HasseJump.Clique.Verifier.degrees
#print axioms HasseJump.Clique.Verifier.Names.keep
#print axioms HasseJump.Clique.Verifier.newest
#print axioms HasseJump.Clique.Verifier.coverAt_iff
#print axioms HasseJump.Clique.Verifier.degrees_iff
#print axioms HasseJump.Clique.Verifier.checkPair
#print axioms HasseJump.Clique.Verifier.PairRule
#print axioms HasseJump.Clique.Verifier.checkPair_iff

#check HasseJump.Clique.Verifier.Accept
#check HasseJump.Clique.Verifier.accept_pairs
#check HasseJump.Clique.Verifier.Acyclic
#check HasseJump.Clique.Verifier.acyclic_iff
#check HasseJump.Clique.Verifier.accept_sound
#check HasseJump.Clique.Verifier.accept_iff
#print axioms HasseJump.Clique.Verifier.Accept
#print axioms HasseJump.Clique.Verifier.accept_pairs
#print axioms HasseJump.Clique.Verifier.Acyclic
#print axioms HasseJump.Clique.Verifier.acyclic_iff
#print axioms HasseJump.Clique.Verifier.accept_sound
#print axioms HasseJump.Clique.Verifier.accept_iff

#check HasseJump.Clique.Verifier.Ports
#check HasseJump.Clique.Verifier.slot
#check HasseJump.Clique.Verifier.Capacity
#check HasseJump.Clique.Verifier.Closed
#check HasseJump.Clique.Verifier.capacity_iff
#check HasseJump.Clique.Verifier.closed_iff
#check HasseJump.Clique.Verifier.pairing
#check HasseJump.Clique.Verifier.consume
#check HasseJump.Clique.Verifier.consume_iff
#check HasseJump.Clique.Verifier.Graph.tagged
#check HasseJump.Clique.Verifier.Graph.splice
#check HasseJump.Clique.Verifier.splice
#check HasseJump.Clique.Verifier.splice_ok
#check HasseJump.Clique.Verifier.splice_right
#check HasseJump.Clique.Verifier.splice_left
#check HasseJump.Clique.Verifier.Supported
#check HasseJump.Clique.Verifier.Guard
#check HasseJump.Clique.Verifier.Fills
#check HasseJump.Clique.Verifier.guard_iff
#check HasseJump.Clique.Verifier.guard_unique
#print axioms HasseJump.Clique.Verifier.Ports
#print axioms HasseJump.Clique.Verifier.slot
#print axioms HasseJump.Clique.Verifier.Capacity
#print axioms HasseJump.Clique.Verifier.Closed
#print axioms HasseJump.Clique.Verifier.capacity_iff
#print axioms HasseJump.Clique.Verifier.closed_iff
#print axioms HasseJump.Clique.Verifier.pairing
#print axioms HasseJump.Clique.Verifier.consume
#print axioms HasseJump.Clique.Verifier.consume_iff
#print axioms HasseJump.Clique.Verifier.Graph.tagged
#print axioms HasseJump.Clique.Verifier.Graph.splice
#print axioms HasseJump.Clique.Verifier.splice
#print axioms HasseJump.Clique.Verifier.splice_ok
#print axioms HasseJump.Clique.Verifier.splice_right
#print axioms HasseJump.Clique.Verifier.splice_left
#print axioms HasseJump.Clique.Verifier.Supported
#print axioms HasseJump.Clique.Verifier.Guard
#print axioms HasseJump.Clique.Verifier.Fills
#print axioms HasseJump.Clique.Verifier.guard_iff
#print axioms HasseJump.Clique.Verifier.guard_unique

#check HasseJump.Clique.Verifier.Script
#check HasseJump.Clique.Verifier.Script.blank
#check HasseJump.Clique.Verifier.Script.atom
#check HasseJump.Clique.Verifier.Script.rename
#check HasseJump.Clique.Verifier.Script.add
#check HasseJump.Clique.Verifier.Script.graph
#check HasseJump.Clique.Verifier.Script.Room
#check HasseJump.Clique.Verifier.Script.Recorded
#check HasseJump.Clique.Verifier.Script.Legal
#check HasseJump.Clique.Verifier.Script.Report
#check HasseJump.Clique.Verifier.Script.finite_report
#check HasseJump.Clique.Verifier.Script.step
#check HasseJump.Clique.Verifier.Script.combine
#check HasseJump.Clique.Verifier.Script.run
#check HasseJump.Clique.Verifier.Script.run_spec
#check HasseJump.Clique.Verifier.Script.Pass
#check HasseJump.Clique.Verifier.Script.pass_iff
#print axioms HasseJump.Clique.Verifier.Script
#print axioms HasseJump.Clique.Verifier.Script.blank
#print axioms HasseJump.Clique.Verifier.Script.atom
#print axioms HasseJump.Clique.Verifier.Script.rename
#print axioms HasseJump.Clique.Verifier.Script.add
#print axioms HasseJump.Clique.Verifier.Script.graph
#print axioms HasseJump.Clique.Verifier.Script.Room
#print axioms HasseJump.Clique.Verifier.Script.Recorded
#print axioms HasseJump.Clique.Verifier.Script.Legal
#print axioms HasseJump.Clique.Verifier.Script.Report
#print axioms HasseJump.Clique.Verifier.Script.finite_report
#print axioms HasseJump.Clique.Verifier.Script.step
#print axioms HasseJump.Clique.Verifier.Script.combine
#print axioms HasseJump.Clique.Verifier.Script.run
#print axioms HasseJump.Clique.Verifier.Script.run_spec
#print axioms HasseJump.Clique.Verifier.Script.Pass
#print axioms HasseJump.Clique.Verifier.Script.pass_iff

#check HasseJump.Clique.Verifier.Realized
#check HasseJump.Clique.Verifier.accept_realized
#check HasseJump.Clique.Verifier.Script.pass_realized
#print axioms HasseJump.Clique.Verifier.Realized
#print axioms HasseJump.Clique.Verifier.accept_realized
#print axioms HasseJump.Clique.Verifier.Script.pass_realized

example {V K : Type} [Fintype V] (t : Script K V) (h : Script.Pass (Script.run t)) :
    HasseJump.Clique.Verifier.Realized (Script.graph t) :=
  ((Script.pass_realized t).mp h).2.2

example (k : ℕ) : Finite (Script.Report (Fin k)) :=
  Script.finite_report _

example {V K : Type} (t : Script K V) :
    (Script.run t).1 = machine.view (Script.graph t) :=
  (Script.run_spec t).1

example {V K : Type} [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
    [IsStrictOrder V lt] (t : Script K V) (S : V → V → Bool)
    (sel : ∀ x y, (Script.graph t).edge true x y ↔ S x y = true)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen ((Script.graph t).edge false) x y)
    (pass : Script.Pass (Script.run t)) : Feasible (coversB lt) S :=
  ((Script.pass_iff t sel reach).mp pass).2.2

#check HasseJump.Clique.Verifier.Panel
#check HasseJump.Clique.Verifier.request
#check HasseJump.Clique.Verifier.cells
#check HasseJump.Clique.Verifier.Spells
#check HasseJump.Clique.Verifier.Named
#check HasseJump.Clique.Verifier.Named.fork
#check HasseJump.Clique.Verifier.Spells.named
#print axioms HasseJump.Clique.Verifier.Panel
#print axioms HasseJump.Clique.Verifier.request
#print axioms HasseJump.Clique.Verifier.cells
#print axioms HasseJump.Clique.Verifier.Spells
#print axioms HasseJump.Clique.Verifier.Named
#print axioms HasseJump.Clique.Verifier.Named.fork
#print axioms HasseJump.Clique.Verifier.Spells.named

#check HasseJump.Clique.Verifier.view_equiv
#check HasseJump.Clique.Verifier.accept_named
#print axioms HasseJump.Clique.Verifier.view_equiv
#print axioms HasseJump.Clique.Verifier.accept_named

#check HasseJump.Clique.Verifier.baseSize
#check HasseJump.Clique.Verifier.tableSize
#check HasseJump.Clique.Verifier.card_base
#check HasseJump.Clique.Verifier.card_layer
#check HasseJump.Clique.Verifier.card_state
#check HasseJump.Clique.Verifier.Script.card_report
#check HasseJump.Clique.Verifier.card_tagged
#print axioms HasseJump.Clique.Verifier.baseSize
#print axioms HasseJump.Clique.Verifier.tableSize
#print axioms HasseJump.Clique.Verifier.card_base
#print axioms HasseJump.Clique.Verifier.card_layer
#print axioms HasseJump.Clique.Verifier.card_state
#print axioms HasseJump.Clique.Verifier.Script.card_report
#print axioms HasseJump.Clique.Verifier.card_tagged

#check HasseJump.Clique.Verifier.Inside
#check HasseJump.Clique.Verifier.Boundary
#check HasseJump.Clique.Verifier.ports_split
#check HasseJump.Clique.Verifier.boundary_step
#check HasseJump.Clique.Verifier.Boundary.room
#check HasseJump.Clique.Verifier.unary_inside
#print axioms HasseJump.Clique.Verifier.Inside
#print axioms HasseJump.Clique.Verifier.Boundary
#print axioms HasseJump.Clique.Verifier.ports_split
#print axioms HasseJump.Clique.Verifier.boundary_step
#print axioms HasseJump.Clique.Verifier.Boundary.room
#print axioms HasseJump.Clique.Verifier.unary_inside

#check HasseJump.Clique.Verifier.touches
#check HasseJump.Clique.Verifier.clear_left
#check HasseJump.Clique.Verifier.clear_right
#check HasseJump.Clique.Verifier.boundary_fork
#print axioms HasseJump.Clique.Verifier.touches
#print axioms HasseJump.Clique.Verifier.clear_left
#print axioms HasseJump.Clique.Verifier.clear_right
#print axioms HasseJump.Clique.Verifier.boundary_fork

#check HasseJump.Clique.Verifier.panel
#check HasseJump.Clique.Verifier.recorded_iff
#check HasseJump.Clique.Verifier.inside_fork
#check HasseJump.Clique.Verifier.join_inside
#print axioms HasseJump.Clique.Verifier.panel
#print axioms HasseJump.Clique.Verifier.recorded_iff
#print axioms HasseJump.Clique.Verifier.inside_fork
#print axioms HasseJump.Clique.Verifier.join_inside

#check HasseJump.Clique.Verifier.answers
#check HasseJump.Clique.Verifier.answers_fork
#check HasseJump.Clique.Verifier.Spells.read
#print axioms HasseJump.Clique.Verifier.answers
#print axioms HasseJump.Clique.Verifier.answers_fork
#print axioms HasseJump.Clique.Verifier.Spells.read

#check HasseJump.Clique.Verifier.write
#print axioms HasseJump.Clique.Verifier.write

#check HasseJump.Clique.Verifier.Accepted
#check HasseJump.Clique.Verifier.Spells.bijective
#check HasseJump.Clique.Verifier.Spells.selection
#check HasseJump.Clique.Verifier.Spells.pass_named
#check HasseJump.Clique.Verifier.covers_arc
#check HasseJump.Clique.Verifier.accepted_iff
#check HasseJump.Clique.Verifier.same_bits
#check HasseJump.Clique.Verifier.answers_inj
#check HasseJump.Clique.Verifier.accepted_unique
#print axioms HasseJump.Clique.Verifier.Accepted
#print axioms HasseJump.Clique.Verifier.Spells.bijective
#print axioms HasseJump.Clique.Verifier.Spells.selection
#print axioms HasseJump.Clique.Verifier.Spells.pass_named
#print axioms HasseJump.Clique.Verifier.covers_arc
#print axioms HasseJump.Clique.Verifier.accepted_iff
#print axioms HasseJump.Clique.Verifier.same_bits
#print axioms HasseJump.Clique.Verifier.answers_inj
#print axioms HasseJump.Clique.Verifier.accepted_unique

#check HasseJump.Clique.Verifier.Script.tails
#check HasseJump.Clique.Verifier.Spells.tails_le
#check HasseJump.Clique.Verifier.Spells.tails_inside
#check HasseJump.Clique.Verifier.Spells.tails_eq
#print axioms HasseJump.Clique.Verifier.Script.tails
#print axioms HasseJump.Clique.Verifier.Spells.tails_le
#print axioms HasseJump.Clique.Verifier.Spells.tails_inside
#print axioms HasseJump.Clique.Verifier.Spells.tails_eq

#check HasseJump.Clique.Verifier.Bins
#check HasseJump.Clique.Verifier.Bins.eval
#check HasseJump.Clique.Verifier.Bins.unit
#check HasseJump.Clique.Verifier.Bins.push
#check HasseJump.Clique.Verifier.Bins.times
#check HasseJump.Clique.Verifier.Bins.eval_unit
#check HasseJump.Clique.Verifier.Bins.eval_push
#check HasseJump.Clique.Verifier.Bins.eval_times
#print axioms HasseJump.Clique.Verifier.Bins
#print axioms HasseJump.Clique.Verifier.Bins.eval
#print axioms HasseJump.Clique.Verifier.Bins.unit
#print axioms HasseJump.Clique.Verifier.Bins.push
#print axioms HasseJump.Clique.Verifier.Bins.times
#print axioms HasseJump.Clique.Verifier.Bins.eval_unit
#print axioms HasseJump.Clique.Verifier.Bins.eval_push
#print axioms HasseJump.Clique.Verifier.Bins.eval_times

#check HasseJump.Clique.Verifier.agrees
#check HasseJump.Clique.Verifier.agrees_append
#check HasseJump.Clique.Verifier.agrees_prefix
#check HasseJump.Clique.Verifier.Sheet
#check HasseJump.Clique.Verifier.Block
#check HasseJump.Clique.Verifier.Block.Correct
#check HasseJump.Clique.Verifier.Block.literal
#check HasseJump.Clique.Verifier.Block.literal_correct
#check HasseJump.Clique.Verifier.Block.map
#check HasseJump.Clique.Verifier.Block.relabel
#check HasseJump.Clique.Verifier.Block.Correct.map
#check HasseJump.Clique.Verifier.Block.prod
#check HasseJump.Clique.Verifier.Block.pack
#check HasseJump.Clique.Verifier.Block.concat
#check HasseJump.Clique.Verifier.Block.Correct.prod
#print axioms HasseJump.Clique.Verifier.agrees
#print axioms HasseJump.Clique.Verifier.agrees_append
#print axioms HasseJump.Clique.Verifier.agrees_prefix
#print axioms HasseJump.Clique.Verifier.Sheet
#print axioms HasseJump.Clique.Verifier.Block
#print axioms HasseJump.Clique.Verifier.Block.Correct
#print axioms HasseJump.Clique.Verifier.Block.literal
#print axioms HasseJump.Clique.Verifier.Block.literal_correct
#print axioms HasseJump.Clique.Verifier.Block.map
#print axioms HasseJump.Clique.Verifier.Block.relabel
#print axioms HasseJump.Clique.Verifier.Block.Correct.map
#print axioms HasseJump.Clique.Verifier.Block.prod
#print axioms HasseJump.Clique.Verifier.Block.pack
#print axioms HasseJump.Clique.Verifier.Block.concat
#print axioms HasseJump.Clique.Verifier.Block.Correct.prod

#check HasseJump.Clique.Verifier.Counter.Row
#check HasseJump.Clique.Verifier.Counter.choices
#check HasseJump.Clique.Verifier.Counter.choices_correct
#check HasseJump.Clique.Verifier.Counter.nilRows
#check HasseJump.Clique.Verifier.Counter.nil_correct
#check HasseJump.Clique.Verifier.Counter.leafBits
#check HasseJump.Clique.Verifier.Counter.leafRows
#check HasseJump.Clique.Verifier.Counter.leaf_correct
#check HasseJump.Clique.Verifier.Counter.cells_injective
#check HasseJump.Clique.Verifier.Counter.panels
#check HasseJump.Clique.Verifier.Counter.matrixBlock
#check HasseJump.Clique.Verifier.Counter.matrix_correct
#print axioms HasseJump.Clique.Verifier.Counter.Row
#print axioms HasseJump.Clique.Verifier.Counter.choices
#print axioms HasseJump.Clique.Verifier.Counter.choices_correct
#print axioms HasseJump.Clique.Verifier.Counter.nilRows
#print axioms HasseJump.Clique.Verifier.Counter.nil_correct
#print axioms HasseJump.Clique.Verifier.Counter.leafBits
#print axioms HasseJump.Clique.Verifier.Counter.leafRows
#print axioms HasseJump.Clique.Verifier.Counter.leaf_correct
#print axioms HasseJump.Clique.Verifier.Counter.cells_injective
#print axioms HasseJump.Clique.Verifier.Counter.panels
#print axioms HasseJump.Clique.Verifier.Counter.matrixBlock
#print axioms HasseJump.Clique.Verifier.Counter.matrix_correct

#check HasseJump.Clique.Verifier.Counter.advance
#check HasseJump.Clique.Verifier.Counter.combine
#check HasseJump.Clique.Verifier.Counter.table
#check HasseJump.Clique.Verifier.Counter.rows
#check HasseJump.Clique.Verifier.Counter.table_correct
#check HasseJump.Clique.Verifier.Counter.entry
#check HasseJump.Clique.Verifier.Counter.entry_mem
#check HasseJump.Clique.Verifier.Counter.mem_entry
#print axioms HasseJump.Clique.Verifier.Counter.advance
#print axioms HasseJump.Clique.Verifier.Counter.combine
#print axioms HasseJump.Clique.Verifier.Counter.table
#print axioms HasseJump.Clique.Verifier.Counter.rows
#print axioms HasseJump.Clique.Verifier.Counter.table_correct
#print axioms HasseJump.Clique.Verifier.Counter.entry
#print axioms HasseJump.Clique.Verifier.Counter.entry_mem
#print axioms HasseJump.Clique.Verifier.Counter.mem_entry

#check HasseJump.Clique.Verifier.Counter.count
#check HasseJump.Clique.Verifier.Counter.hits
#check HasseJump.Clique.Verifier.Counter.count_words
#check HasseJump.Clique.Verifier.Counter.family
#check HasseJump.Clique.Verifier.Counter.hit_image
#check HasseJump.Clique.Verifier.Counter.count_eq
#print axioms HasseJump.Clique.Verifier.Counter.count
#print axioms HasseJump.Clique.Verifier.Counter.hits
#print axioms HasseJump.Clique.Verifier.Counter.count_words
#print axioms HasseJump.Clique.Verifier.Counter.family
#print axioms HasseJump.Clique.Verifier.Counter.hit_image
#print axioms HasseJump.Clique.Verifier.Counter.count_eq

#check HasseJump.Clique.Verifier.Counter.keys_bound
#check HasseJump.Clique.Verifier.Counter.count_bound
#print axioms HasseJump.Clique.Verifier.Counter.keys_bound
#print axioms HasseJump.Clique.Verifier.Counter.count_bound

#check HasseJump.Clique.Verifier.Counter.reply
#check HasseJump.Clique.Verifier.Counter.reply_length
#check HasseJump.Clique.Verifier.Counter.walk
#check HasseJump.Clique.Verifier.Counter.width_eq
#check HasseJump.Clique.Verifier.Counter.reply_correct
#check HasseJump.Clique.Verifier.Counter.inverse
#print axioms HasseJump.Clique.Verifier.Counter.reply
#print axioms HasseJump.Clique.Verifier.Counter.reply_length
#print axioms HasseJump.Clique.Verifier.Counter.walk
#print axioms HasseJump.Clique.Verifier.Counter.width_eq
#print axioms HasseJump.Clique.Verifier.Counter.reply_correct
#print axioms HasseJump.Clique.Verifier.Counter.inverse

#check HasseJump.Clique.Verifier.Block.Correct.mass
#check HasseJump.Clique.Verifier.Counter.multiplicity
#check HasseJump.Clique.Verifier.Counter.best
#check HasseJump.Clique.Verifier.Counter.positive
#check HasseJump.Clique.Verifier.Counter.best_eq
#print axioms HasseJump.Clique.Verifier.Block.Correct.mass
#print axioms HasseJump.Clique.Verifier.Counter.multiplicity
#print axioms HasseJump.Clique.Verifier.Counter.best
#print axioms HasseJump.Clique.Verifier.Counter.positive
#print axioms HasseJump.Clique.Verifier.Counter.best_eq

#check HasseJump.Clique.Slots.Machine.value_digits
#print axioms HasseJump.Clique.Slots.Machine.value_digits

example {K : Type} [Finite K] :
    Nat.card (Script.Report K) = 2 * tableSize 4 (4 * Nat.card K) :=
  Script.card_report K

example {K : Type} [DecidableEq K] (ks : List K) (i : K) :
    Spells (V := Empty) ks (.empty i) [] Empty Empty.elim .empty :=
  .empty i

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]
  {t : HasseJump.Clique.Term V K} {ks : List K}
  {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt] {D : V → V → Prop}
  (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
  (all : ∀ i, i ∈ ks)

include term reach all in
example (w : List Bool) (h : Accepted ks t w) :
    ∃! S, Feasible (coversB lt) S ∧ answers ks t S = w :=
  (accepted_unique term reach all).mp h

variable [Fintype K]

include term reach all in
example (p : List Bool) (j : ℕ) :
    Counter.count ks t p j = (Counter.family ks t lt p j).card :=
  Counter.count_eq term reach all p j

include term reach all in
example (i : Binary.Word) (j : ℕ) (hi : Binary.value i < Counter.count ks t [] j) :
    ∃ S ∈ Counter.family ks t lt [] j, (Counter.walk ks t j true i).1 = answers ks t S := by
  obtain ⟨S,mem,_,bits⟩ := (Counter.inverse term reach all j).2 i hi
  exact ⟨S,mem,bits⟩

include term reach all in
example : Counter.best ks t = maxBumps (R := lt) univ :=
  Counter.best_eq term reach all

#check HasseJump.Clique.Verifier.Sparse.Raw
#check HasseJump.Clique.Verifier.Sparse.Raw.edges
#check HasseJump.Clique.Verifier.Sparse.Raw.hit
#check HasseJump.Clique.Verifier.Sparse.Raw.read
#check HasseJump.Clique.Verifier.Sparse.Raw.start
#check HasseJump.Clique.Verifier.Sparse.Raw.mix
#check HasseJump.Clique.Verifier.Sparse.Raw.read_mix
#check HasseJump.Clique.Verifier.Sparse.Raw.relabel
#check HasseJump.Clique.Verifier.Sparse.Raw.insertArcs
#check HasseJump.Clique.Verifier.Sparse.Raw.remap
#check HasseJump.Clique.Verifier.Sparse.Raw.read_remap
#print axioms HasseJump.Clique.Verifier.Sparse.Raw
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.edges
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.hit
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.read
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.start
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.mix
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.read_mix
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.relabel
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.insertArcs
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.remap
#print axioms HasseJump.Clique.Verifier.Sparse.Raw.read_remap

#check HasseJump.Clique.Verifier.Sparse.Next
#check HasseJump.Clique.Verifier.Sparse.Store
#check HasseJump.Clique.Verifier.Sparse.Ops
#check HasseJump.Clique.Verifier.Sparse.ground
#check HasseJump.Clique.Verifier.Sparse.Ops.lift
#check HasseJump.Clique.Verifier.Sparse.engine
#check HasseJump.Clique.Verifier.Sparse.Reader
#check HasseJump.Clique.Verifier.Sparse.markKey
#check HasseJump.Clique.Verifier.Sparse.extend
#check HasseJump.Clique.Verifier.Sparse.decode
#check HasseJump.Clique.Verifier.Sparse.emptyGraph
#check HasseJump.Clique.Verifier.Sparse.oneGraph
#check HasseJump.Clique.Verifier.Sparse.Correct
#check HasseJump.Clique.Verifier.Sparse.ground_correct
#print axioms HasseJump.Clique.Verifier.Sparse.Next
#print axioms HasseJump.Clique.Verifier.Sparse.Store
#print axioms HasseJump.Clique.Verifier.Sparse.Ops
#print axioms HasseJump.Clique.Verifier.Sparse.ground
#print axioms HasseJump.Clique.Verifier.Sparse.Ops.lift
#print axioms HasseJump.Clique.Verifier.Sparse.engine
#print axioms HasseJump.Clique.Verifier.Sparse.Reader
#print axioms HasseJump.Clique.Verifier.Sparse.markKey
#print axioms HasseJump.Clique.Verifier.Sparse.extend
#print axioms HasseJump.Clique.Verifier.Sparse.decode
#print axioms HasseJump.Clique.Verifier.Sparse.emptyGraph
#print axioms HasseJump.Clique.Verifier.Sparse.oneGraph
#print axioms HasseJump.Clique.Verifier.Sparse.Correct
#print axioms HasseJump.Clique.Verifier.Sparse.ground_correct

#check HasseJump.Clique.Verifier.Sparse.Correct.lift
#check HasseJump.Clique.Verifier.Sparse.engine_correct
#print axioms HasseJump.Clique.Verifier.Sparse.Correct.lift
#print axioms HasseJump.Clique.Verifier.Sparse.engine_correct

#check HasseJump.Clique.Verifier.Sparse.Reads
#check HasseJump.Clique.Verifier.Sparse.Reads.keep
#check HasseJump.Clique.Verifier.Sparse.lastBit
#check HasseJump.Clique.Verifier.Sparse.Reads.both
#check HasseJump.Clique.Verifier.Sparse.Reads.neg
#check HasseJump.Clique.Verifier.Sparse.occupied
#check HasseJump.Clique.Verifier.Sparse.incident
#check HasseJump.Clique.Verifier.Sparse.occupied_iff
#check HasseJump.Clique.Verifier.Sparse.incident_iff
#check HasseJump.Clique.Verifier.Sparse.edge_read
#check HasseJump.Clique.Verifier.Sparse.singletonBit
#check HasseJump.Clique.Verifier.Sparse.singletonBit_iff
#check HasseJump.Clique.Verifier.Sparse.points
#check HasseJump.Clique.Verifier.Sparse.points_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Reads
#print axioms HasseJump.Clique.Verifier.Sparse.Reads.keep
#print axioms HasseJump.Clique.Verifier.Sparse.lastBit
#print axioms HasseJump.Clique.Verifier.Sparse.Reads.both
#print axioms HasseJump.Clique.Verifier.Sparse.Reads.neg
#print axioms HasseJump.Clique.Verifier.Sparse.occupied
#print axioms HasseJump.Clique.Verifier.Sparse.incident
#print axioms HasseJump.Clique.Verifier.Sparse.occupied_iff
#print axioms HasseJump.Clique.Verifier.Sparse.incident_iff
#print axioms HasseJump.Clique.Verifier.Sparse.edge_read
#print axioms HasseJump.Clique.Verifier.Sparse.singletonBit
#print axioms HasseJump.Clique.Verifier.Sparse.singletonBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.points
#print axioms HasseJump.Clique.Verifier.Sparse.points_iff

#check HasseJump.Clique.Verifier.Sparse.overlap
#check HasseJump.Clique.Verifier.Sparse.overlap_iff
#check HasseJump.Clique.Verifier.Sparse.insideCut
#check HasseJump.Clique.Verifier.Sparse.insideCut_iff
#check HasseJump.Clique.Verifier.Sparse.escapeBit
#check HasseJump.Clique.Verifier.Sparse.escapeBit_iff
#check HasseJump.Clique.Verifier.Sparse.path
#check HasseJump.Clique.Verifier.Sparse.path_iff
#check HasseJump.Clique.Verifier.Sparse.beforeBit
#check HasseJump.Clique.Verifier.Sparse.beforeBit_iff
#check HasseJump.Clique.Verifier.Sparse.cut
#check HasseJump.Clique.Verifier.Sparse.read_cut
#print axioms HasseJump.Clique.Verifier.Sparse.overlap
#print axioms HasseJump.Clique.Verifier.Sparse.overlap_iff
#print axioms HasseJump.Clique.Verifier.Sparse.insideCut
#print axioms HasseJump.Clique.Verifier.Sparse.insideCut_iff
#print axioms HasseJump.Clique.Verifier.Sparse.escapeBit
#print axioms HasseJump.Clique.Verifier.Sparse.escapeBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.path
#print axioms HasseJump.Clique.Verifier.Sparse.path_iff
#print axioms HasseJump.Clique.Verifier.Sparse.beforeBit
#print axioms HasseJump.Clique.Verifier.Sparse.beforeBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.cut
#print axioms HasseJump.Clique.Verifier.Sparse.read_cut

#check HasseJump.Clique.Verifier.Sparse.degreeBit
#check HasseJump.Clique.Verifier.Sparse.degreeBit_iff
#check HasseJump.Clique.Verifier.Sparse.coverBit
#check HasseJump.Clique.Verifier.Sparse.coverBit_iff
#check HasseJump.Clique.Verifier.Sparse.pairBit
#check HasseJump.Clique.Verifier.Sparse.pairBit_iff
#check HasseJump.Clique.Verifier.Sparse.acceptBit
#check HasseJump.Clique.Verifier.Sparse.acceptBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.degreeBit
#print axioms HasseJump.Clique.Verifier.Sparse.degreeBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.coverBit
#print axioms HasseJump.Clique.Verifier.Sparse.coverBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.pairBit
#print axioms HasseJump.Clique.Verifier.Sparse.pairBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.acceptBit
#print axioms HasseJump.Clique.Verifier.Sparse.acceptBit_iff

#check HasseJump.Clique.Verifier.Sparse.shut
#check HasseJump.Clique.Verifier.Sparse.shut_iff
#check HasseJump.Clique.Verifier.Sparse.flagAt
#check HasseJump.Clique.Verifier.Sparse.flagAt_spec
#check HasseJump.Clique.Verifier.Sparse.room
#check HasseJump.Clique.Verifier.Sparse.room_iff
#check HasseJump.Clique.Verifier.Sparse.backed
#check HasseJump.Clique.Verifier.Sparse.backed_iff
#check HasseJump.Clique.Verifier.Sparse.guardBit
#check HasseJump.Clique.Verifier.Sparse.guardBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.shut
#print axioms HasseJump.Clique.Verifier.Sparse.shut_iff
#print axioms HasseJump.Clique.Verifier.Sparse.flagAt
#print axioms HasseJump.Clique.Verifier.Sparse.flagAt_spec
#print axioms HasseJump.Clique.Verifier.Sparse.room
#print axioms HasseJump.Clique.Verifier.Sparse.room_iff
#print axioms HasseJump.Clique.Verifier.Sparse.backed
#print axioms HasseJump.Clique.Verifier.Sparse.backed_iff
#print axioms HasseJump.Clique.Verifier.Sparse.guardBit
#print axioms HasseJump.Clique.Verifier.Sparse.guardBit_iff

#check HasseJump.Clique.Verifier.Sparse.crossBit
#check HasseJump.Clique.Verifier.Sparse.crossBit_iff
#check HasseJump.Clique.Verifier.Sparse.remaining
#check HasseJump.Clique.Verifier.Sparse.remaining_eq
#check HasseJump.Clique.Verifier.Sparse.tag
#check HasseJump.Clique.Verifier.Sparse.read_tag
#check HasseJump.Clique.Verifier.Sparse.connect
#check HasseJump.Clique.Verifier.Sparse.read_connect
#print axioms HasseJump.Clique.Verifier.Sparse.crossBit
#print axioms HasseJump.Clique.Verifier.Sparse.crossBit_iff
#print axioms HasseJump.Clique.Verifier.Sparse.remaining
#print axioms HasseJump.Clique.Verifier.Sparse.remaining_eq
#print axioms HasseJump.Clique.Verifier.Sparse.tag
#print axioms HasseJump.Clique.Verifier.Sparse.read_tag
#print axioms HasseJump.Clique.Verifier.Sparse.connect
#print axioms HasseJump.Clique.Verifier.Sparse.read_connect

#check HasseJump.Clique.Verifier.Sparse.Report
#check HasseJump.Clique.Verifier.Sparse.read
#check HasseJump.Clique.Verifier.Sparse.pass
#check HasseJump.Clique.Verifier.Sparse.pass_iff
#check HasseJump.Clique.Verifier.Sparse.blank
#check HasseJump.Clique.Verifier.Sparse.read_blank
#check HasseJump.Clique.Verifier.Sparse.atom
#check HasseJump.Clique.Verifier.Sparse.read_atom
#check HasseJump.Clique.Verifier.Sparse.step
#check HasseJump.Clique.Verifier.Sparse.read_step
#check HasseJump.Clique.Verifier.Sparse.combine
#check HasseJump.Clique.Verifier.Sparse.read_combine
#print axioms HasseJump.Clique.Verifier.Sparse.Report
#print axioms HasseJump.Clique.Verifier.Sparse.read
#print axioms HasseJump.Clique.Verifier.Sparse.pass
#print axioms HasseJump.Clique.Verifier.Sparse.pass_iff
#print axioms HasseJump.Clique.Verifier.Sparse.blank
#print axioms HasseJump.Clique.Verifier.Sparse.read_blank
#print axioms HasseJump.Clique.Verifier.Sparse.atom
#print axioms HasseJump.Clique.Verifier.Sparse.read_atom
#print axioms HasseJump.Clique.Verifier.Sparse.step
#print axioms HasseJump.Clique.Verifier.Sparse.read_step
#print axioms HasseJump.Clique.Verifier.Sparse.combine
#print axioms HasseJump.Clique.Verifier.Sparse.read_combine

#check HasseJump.Clique.Verifier.Sparse.Input
#check HasseJump.Clique.Verifier.Sparse.Input.script
#check HasseJump.Clique.Verifier.Sparse.Input.run
#check HasseJump.Clique.Verifier.Sparse.Input.read_run
#check HasseJump.Clique.Verifier.Sparse.Input.check
#check HasseJump.Clique.Verifier.Sparse.Input.check_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Input
#print axioms HasseJump.Clique.Verifier.Sparse.Input.script
#print axioms HasseJump.Clique.Verifier.Sparse.Input.run
#print axioms HasseJump.Clique.Verifier.Sparse.Input.read_run
#print axioms HasseJump.Clique.Verifier.Sparse.Input.check
#print axioms HasseJump.Clique.Verifier.Sparse.Input.check_iff

#check HasseJump.Clique.Verifier.Sparse.Ledger
#check HasseJump.Clique.Verifier.Sparse.Ledger.eval
#check HasseJump.Clique.Verifier.Sparse.Ledger.fits
#check HasseJump.Clique.Verifier.Sparse.Ledger.fits_iff
#check HasseJump.Clique.Verifier.Sparse.Ledger.literal
#check HasseJump.Clique.Verifier.Sparse.Ledger.map
#check HasseJump.Clique.Verifier.Sparse.Ledger.prod
#check HasseJump.Clique.Verifier.Sparse.Ledger.eval_literal
#check HasseJump.Clique.Verifier.Sparse.Ledger.eval_map
#check HasseJump.Clique.Verifier.Sparse.Ledger.eval_prod
#check HasseJump.Clique.Verifier.Sparse.Ledger.card_literal
#check HasseJump.Clique.Verifier.Sparse.Ledger.card_prod
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.eval
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.fits
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.fits_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.literal
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.map
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.prod
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.eval_literal
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.eval_map
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.eval_prod
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.card_literal
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.card_prod

#check HasseJump.Clique.Verifier.Sparse.Ledger.Matches
#check HasseJump.Clique.Verifier.Sparse.Ledger.literal_matches
#check HasseJump.Clique.Verifier.Sparse.Ledger.nil_matches
#check HasseJump.Clique.Verifier.Sparse.Ledger.Matches.map
#check HasseJump.Clique.Verifier.Sparse.Ledger.Matches.prod
#check HasseJump.Clique.Verifier.Sparse.Ledger.Matches.stored
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.Matches
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.literal_matches
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.nil_matches
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.Matches.map
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.Matches.prod
#print axioms HasseJump.Clique.Verifier.Sparse.Ledger.Matches.stored

#check HasseJump.Clique.Verifier.Sparse.Row
#check HasseJump.Clique.Verifier.Sparse.readRow
#check HasseJump.Clique.Verifier.Sparse.leaf
#check HasseJump.Clique.Verifier.Sparse.advance
#check HasseJump.Clique.Verifier.Sparse.joinRows
#check HasseJump.Clique.Verifier.Sparse.panel
#check HasseJump.Clique.Verifier.Sparse.table
#check HasseJump.Clique.Verifier.Sparse.table_matches
#print axioms HasseJump.Clique.Verifier.Sparse.Row
#print axioms HasseJump.Clique.Verifier.Sparse.readRow
#print axioms HasseJump.Clique.Verifier.Sparse.leaf
#print axioms HasseJump.Clique.Verifier.Sparse.advance
#print axioms HasseJump.Clique.Verifier.Sparse.joinRows
#print axioms HasseJump.Clique.Verifier.Sparse.panel
#print axioms HasseJump.Clique.Verifier.Sparse.table
#print axioms HasseJump.Clique.Verifier.Sparse.table_matches

#check HasseJump.Clique.Verifier.Sparse.count
#check HasseJump.Clique.Verifier.Sparse.count_spec
#check HasseJump.Clique.Verifier.Sparse.mass
#check HasseJump.Clique.Verifier.Sparse.multiplicity
#check HasseJump.Clique.Verifier.Sparse.count_eq
#print axioms HasseJump.Clique.Verifier.Sparse.count
#print axioms HasseJump.Clique.Verifier.Sparse.count_spec
#print axioms HasseJump.Clique.Verifier.Sparse.mass
#print axioms HasseJump.Clique.Verifier.Sparse.multiplicity
#print axioms HasseJump.Clique.Verifier.Sparse.count_eq

#check HasseJump.Clique.Verifier.Sparse.bucket
#check HasseJump.Clique.Verifier.Sparse.histogram
#check HasseJump.Clique.Verifier.Sparse.column
#check HasseJump.Clique.Verifier.Sparse.column_eq
#check HasseJump.Clique.Verifier.Sparse.histogram_unique
#check HasseJump.Clique.Verifier.Sparse.histogram_positive
#check HasseJump.Clique.Verifier.Sparse.histogram_mass
#check HasseJump.Clique.Verifier.Sparse.column_overlong
#check HasseJump.Clique.Verifier.Sparse.histogram_eq
#print axioms HasseJump.Clique.Verifier.Sparse.bucket
#print axioms HasseJump.Clique.Verifier.Sparse.histogram
#print axioms HasseJump.Clique.Verifier.Sparse.column
#print axioms HasseJump.Clique.Verifier.Sparse.column_eq
#print axioms HasseJump.Clique.Verifier.Sparse.histogram_unique
#print axioms HasseJump.Clique.Verifier.Sparse.histogram_positive
#print axioms HasseJump.Clique.Verifier.Sparse.histogram_mass
#print axioms HasseJump.Clique.Verifier.Sparse.column_overlong
#print axioms HasseJump.Clique.Verifier.Sparse.histogram_eq

#check HasseJump.Clique.Verifier.Sparse.best
#check HasseJump.Clique.Verifier.Sparse.reply
#check HasseJump.Clique.Verifier.Sparse.walk
#check HasseJump.Clique.Verifier.Sparse.walk_spec
#check HasseJump.Clique.Verifier.Sparse.best_eq
#check HasseJump.Clique.Verifier.Sparse.inverse
#print axioms HasseJump.Clique.Verifier.Sparse.best
#print axioms HasseJump.Clique.Verifier.Sparse.reply
#print axioms HasseJump.Clique.Verifier.Sparse.walk
#print axioms HasseJump.Clique.Verifier.Sparse.walk_spec
#print axioms HasseJump.Clique.Verifier.Sparse.best_eq
#print axioms HasseJump.Clique.Verifier.Sparse.inverse

#check HasseJump.Clique.Verifier.Sparse.rawSize
#check HasseJump.Clique.Verifier.Sparse.size
#check HasseJump.Clique.Verifier.Sparse.reportSize
#check HasseJump.Clique.Verifier.Sparse.card_store
#check HasseJump.Clique.Verifier.Sparse.card_report
#check HasseJump.Clique.Verifier.Sparse.stored_size
#check HasseJump.Clique.Verifier.Sparse.keys_bound
#print axioms HasseJump.Clique.Verifier.Sparse.rawSize
#print axioms HasseJump.Clique.Verifier.Sparse.size
#print axioms HasseJump.Clique.Verifier.Sparse.reportSize
#print axioms HasseJump.Clique.Verifier.Sparse.card_store
#print axioms HasseJump.Clique.Verifier.Sparse.card_report
#print axioms HasseJump.Clique.Verifier.Sparse.stored_size
#print axioms HasseJump.Clique.Verifier.Sparse.keys_bound

#check HasseJump.Clique.Verifier.Sparse.panel_bound
#check HasseJump.Clique.Verifier.Sparse.panels_bound
#check HasseJump.Clique.Verifier.Sparse.fork_bound
#check HasseJump.Clique.Verifier.Sparse.width_bound
#print axioms HasseJump.Clique.Verifier.Sparse.panel_bound
#print axioms HasseJump.Clique.Verifier.Sparse.panels_bound
#print axioms HasseJump.Clique.Verifier.Sparse.fork_bound
#print axioms HasseJump.Clique.Verifier.Sparse.width_bound

#check HasseJump.Clique.Verifier.Sparse.factor
#check HasseJump.Clique.Verifier.Sparse.trials
#check HasseJump.Clique.Verifier.Sparse.trials_bound
#print axioms HasseJump.Clique.Verifier.Sparse.factor
#print axioms HasseJump.Clique.Verifier.Sparse.trials
#print axioms HasseJump.Clique.Verifier.Sparse.trials_bound

example {A X : Type} [DecidableEq A] [Fintype A] [Fintype X] (u : Sparse.Input A X) :
    u.check = true ↔ u.script.Legal ∧
      (∀ b x, slot b (u.script.graph.color x) = false) ∧ Realized u.script.graph :=
  Sparse.Input.check_iff u

include term reach all in
example (p : List Bool) (j : ℕ) :
    Sparse.count ks t p j = (Counter.family ks t lt p j).card :=
  Sparse.count_eq term reach all p j

include term reach all in
example (p : List Bool) (j : ℕ) :
    Sparse.column (Sparse.histogram ks t p) j = (Counter.family ks t lt p j).card :=
  Sparse.histogram_eq term reach all p j

include term reach all in
example : Sparse.best ks t = maxBumps (R := lt) univ :=
  Sparse.best_eq term reach all

include term reach all in
example (j : ℕ) (i : Binary.Word) (hi : Binary.value i < Sparse.count ks t [] j) :
    ∃ S ∈ Counter.family ks t lt [] j, (Sparse.walk ks t j true i).1 = answers ks t S := by
  obtain ⟨S,mem,_,bits⟩ := (Sparse.inverse term reach all j).2 i hi
  exact ⟨S,mem,bits⟩

#eval show IO Unit from do
  let leaf : Sparse.Input Bool Unit := .leaf (false,false,false)
  let loop := Sparse.Input.unary id (fun _ _ => true) leaf
  unless leaf.check && !loop.check do throw (IO.userError "singleton or self-loop")
  let solo : HasseJump.Clique.Term Unit Bool := .leaf () false
  let ks := [false,true]
  let h := Sparse.histogram ks solo []
  unless Sparse.column h 0 == 1 && Sparse.column h 1 == 0 &&
      Sparse.count ks solo [false,false,false] 0 == 0 &&
      Sparse.best ks solo == 0 && (Sparse.walk ks solo 0 true []).1 == [false,false] do
    throw (IO.userError "singleton histogram, overlong prefix or index zero")
  let t : HasseJump.Clique.Term Bool Bool := .link false true
    (.fork (.leaf false false) (.leaf true true))
  let panels := [false,true,false,false,false,false,false,false]
  let good := [false,true,true,false] ++ panels
  let missing := [false,false,true,false] ++ panels
  unless Sparse.count ks t good 1 == 1 && Sparse.count ks t missing 1 == 0 do
    throw (IO.userError "selected pair before a link or missing tail")
  IO.println "sparse annotation tests passed"

end AnnotationChecks

section ModulatorChecks
open HasseJump.Modulator

example (x : Source) :
    let y := query x
    y.val.2.1.length = 2 * x.val.2.length ∧
      jumpNumber y.val.1 = x.val.1.code.N - 1 ∧ KnownPairs y.val.1.code ∧
      minJumpCountCode y.val.1.code = x.val.1.code.count :=
  ⟨query_param x,jumpNumber_lift x.val.1,knownPairs_lift _ x.val.1.isPoset,query_count x⟩

example (M : CostModel) (h : FPTComputable M forests fun y : Target =>
    minJumpCountCode y.val.1.code) : FPTComputable M stars fun x : Source => x.val.1.code.count :=
  extensions_of_minJump h

#print axioms Modulator.length_double
#print axioms Modulator.bounds_double
#print axioms Modulator.query_count
#print axioms Modulator.query_param
#print axioms Modulator.query_size
#print axioms Modulator.pts_query
#print axioms Modulator.source_size
#print axioms Modulator.extensions_of_minJump

end ModulatorChecks

section SixCycleChecks
open HasseJump.SixCycle

example {V : Type} [DecidableEq V] (D : URMTreewidth.Digraph V) :
    DecidableRel (SixCycle.cross D) := inferInstance

example {V : Type} [DecidableEq V] [Fintype V] (D : URMTreewidth.Digraph V)
    (S : SixCycle.Vertex D → SixCycle.Vertex D → Bool)
    (h : Feasible (coversB (SixCycle.rel D)) S) (e : ↥D.arcs) :
    ((cycleEdges D e).filter fun p => S p.1 p.2).length ≤ 2 :=
  cycle_bound D S h e

example (x : Instance) :
    treewidth (HasseAdj x.reduce.val.code.rel) ≤
      2 * treewidth x.graph.underlying.Adj + 1 :=
  x.target_width

example (x : Instance) :
    jumpNumber x.reduce.val - (x.n + 2*x.edges.length - 1) = URMTreewidth.dfvs x.graph := by
  simpa only [decode,Instance.raw,List.length_map] using x.decode_jump

example (x : Instance) (l : List (Fin x.target.N))
    (hl : l ∈ minJumpExts (R := x.target.rel) univ) :
    let d := deletions x.n (l.map Fin.val)
    Modulator.ValidList x.n d ∧
      URMTreewidth.IsInducedDAG x.graph (univ \ deletionSet x.n d) ∧
      d.length = URMTreewidth.dfvs x.graph :=
  ⟨valid_deletions _ _,x.recover hl⟩

example (M : CostModel) : PTS M Instance.reduce := pts_reduce

example (M : CostModel) (h : ¬ FastFeedback M) :
    ¬ Fast M (fun p : ShortOrder => jumpNumber p.val) (fun p => p.val.code.N)
      (fun p => treewidth (HasseAdj p.val.code.rel)) :=
  jump_lower h

example : FastJump treeModel → FastFeedback treeModel := feedback_of_jump
example : FastOrder treeModel → FastFeedback treeModel := feedback_of_order

example (M : CostModel) (solve : ShortOrder → List ℕ) (ok : ReturnsOptimal solve)
    (t : ShortOrder → ℕ) (run : M.Runs solve t) :
    ∃ p, PolyIn p Instance.n ∧
      M.Runs (fun x : Instance => deletions x.n (solve x.reduce)) (fun x => p x + t x.reduce) :=
  runs_extract ok run

#print axioms le_peak
#print axioms SmallFactor.peak
#print axioms SmallFactor.affine
#print axioms feedback_of_jump
#print axioms feedback_of_order
#print axioms jump_lower
#print axioms order_lower
#print axioms SmallFactor.eventual
#print axioms SmallFactor.bits
#print axioms SmallExponent.factor
#print axioms fast_iff_binary
#print axioms binary_lower

example (e : ℕ → ℕ) :
    SmallExponent e ↔ ∀ d : ℕ, ∃ n : ℕ, ∀ w ≥ n, e w * d ≤ Nat.log 2 (w+2) * (w+1) :=
  Iff.rfl

example (M : CostModel) (h : ¬ BinaryTime M feedback Instance.n Instance.sourceWidth)
    (solve : ShortOrder → List ℕ) (ok : ReturnsOptimal solve) :
    ¬ BinaryTime M solve (fun q => q.val.code.N) (fun q => treewidth (HasseAdj q.val.code.rel)) :=
  (binary_lower h).2 solve ok

#eval show IO Unit from do
  unless deletions 0 [] == [] && deletions 2 [0,8,9,10,11,2,3,4,5,6,7,1] == [0] &&
      deletions 2 [2,4,5,6,7,0,1,8,9,10,3,11] == [1] &&
      deletions 2 [2,3,4,5,6,7,0,1] == [] do
    throw (IO.userError "six-cycle diagonal positions")
  let one : Raw := (2,[(1,0)])
  let p := matrix one
  let rows := rowsOf p.lt
  let arcs := ((List.range p.N).product (List.range p.N)).filter fun ij =>
    entry rows ij.1 ij.2
  unless p.N == 8 && arcs == [(0,1),(2,1),(2,3),(2,5),(4,5),(4,7),(6,1),(6,7)] do
    throw (IO.userError "six-cycle matrix for one decreasing arc")
  let both : Raw := (2,[(1,0),(0,1)])
  unless (matrix both).N == 12 && cell both 0 9 && cell both 10 3 &&
      !cell both 2 9 && !cell both 10 1 && decode both 6 == 1 && decode one 3 == 0 do
    throw (IO.userError "opposite arcs or jump offset")
  unless (matrix (0,[])).N == 0 && decode (0,[]) 0 == 0 do
    throw (IO.userError "empty digraph")

end SixCycleChecks

section CliqueChecks
open HasseJump.Clique

example {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt]
    (t : Term V (Fin k)) (h : t.Presents false (HasseAdj lt)) :
    Fintype.card (Hue (Fin k)) = 4*k ∧
    (orient lt t).Presents true (Covers lt) ∧
    (orient lt t).nodes ≤ t.nodes * (4*k+1)^2 := by
  have result := orient_correct (lt := lt) h
  exact ⟨palette_card k,result.1,result.2.2⟩

example {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt]
    (t : Term V (Fin k)) (h : t.Presents false (HasseAdj lt))
    (s : Finset (V → V → Bool)) (ok : ∀ S ∈ s, Feasible (coversB lt) S) :
    Separates (questions (palette k) (orient lt t)) s :=
  questions_separate (lt := lt) (D := Covers lt) palette_all (fun _ _ e => e) (fun _ _ e => e.1)
    (orient_correct (lt := lt) h).1 s ok

#print axioms Clique.Term.edgeBit_iff
#print axioms Clique.Term.Presents.context
#print axioms Clique.Term.Context.paint
#print axioms Clique.Term.Context.link
#print axioms Clique.Term.Context.child
#print axioms Clique.Term.Context.left
#print axioms Clique.Term.Context.right
#print axioms Clique.Term.nodes_links
#print axioms Clique.Term.nodes_paints
#print axioms Clique.Term.paints_spec
#print axioms Clique.Term.links_spec
#print axioms Clique.shortcut
#print axioms Clique.sends_iff
#print axioms Clique.profile
#print axioms Clique.Tracks.twins
#print axioms Clique.fork_ready
#print axioms Clique.lower_idem
#print axioms Clique.cross_ne
#print axioms Clique.Ready.cross
#print axioms Clique.Ready.bit
#print axioms Clique.Ready.finish
#print axioms Clique.finish_nodes
#print axioms Clique.palette_all
#print axioms Clique.palette_length
#print axioms Clique.palette_card
#print axioms Clique.change_idem
#print axioms Clique.convert_tracks
#print axioms Clique.convert_nodes
#print axioms Clique.orient_correct
#print axioms Clique.Below.context
#print axioms Clique.port_unique
#print axioms Clique.port_bound
#print axioms Clique.dag_ports
#print axioms Clique.oriented_ports
#print axioms Clique.read_cross
#print axioms Clique.questions_agree
#print axioms Clique.questions_separate
#print axioms Clique.cuts_links
#print axioms Clique.cuts_paints
#print axioms Clique.convert_cuts
#print axioms Clique.slots_le
#print axioms Clique.questions_slots
#print axioms Clique.questions_length
#print axioms Clique.orient_length
#print axioms Clique.annotationCount_eq
#print axioms Clique.annotation_inverse

-- The bottom and top share one undirected label. Both directions are needed
-- across the root cut. The final recolouring forgets the original split.
#eval show IO Unit from do
  let t : Term (Fin 4) (Fin 2) := .paint 1 0 (.link 0 1
    (.fork (.fork (.leaf 0 0) (.leaf 3 0)) (.fork (.leaf 1 1) (.leaf 2 1))))
  let lt := fun x y : Fin 4 => (x = 0 ∧ y ≠ 0) ∨ (x ≠ 3 ∧ y = 3)
  let u := orient lt t
  let xs := List.finRange 4
  let arcs := (xs.product xs).filter fun e => u.edgeBit true e.1 e.2
  unless arcs == [(0,1),(0,2),(1,3),(2,3)] &&
      xs.all (fun x => u.color x == (0,false,false)) && decide (u.nodes ≤ t.nodes * 81) do
    throw (IO.userError "incorrect orientation of a two-label diamond")
  let S := fun x y : Fin 4 => decide ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 3))
  let qs := questions (palette 2) u
  unless qs.length == 392 && (qs.filter (fun q => q S)).length == 6 do
    throw (IO.userError "diamond path must set four flags and two pairings")
  let zero : Term (Fin 0) (Fin 1) := .empty 0
  let emptyTerm := orient (fun _ _ : Fin 0 => False) zero
  unless emptyTerm.nodes == 1 && (questions (palette 1) emptyTerm).isEmpty do
    throw (IO.userError "empty expression")

end CliqueChecks

section ThinChecks
open HasseJump.Thin

example {q m : ℕ} (I : Input q m) :
    Hits I ↔ ∃ f : Fin q → Fin q, ∀ c : Fin m, ∃ r, I c r = some (f r) := Iff.rfl

example {q m : ℕ} (I : Input q m) :
    (Hits I ↔ URMTreewidth.maxInducedDAG (graph I) = 2*q + 1 + 2*m) ∧
    TreewidthLE (HasseAdj (SixCycle.rel (graph I))) (8*q+1) ∧
    PathwidthLE (HasseAdj (SixCycle.rel (graph I))) (8*q+5) :=
  ⟨hits_iff_max I,target_tree I,target_path I⟩

example {q m : ℕ} (I : Input q m) (w : List (SixCycle.Vertex (graph I)))
    (h : w ∈ minJumpExts (R := SixCycle.rel (graph I)) univ) :
    Hits I ↔ jumps (R := SixCycle.rel (graph I)) w + 1 + (2*q+1+2*m) =
      2 * (2*q+1+m*(q*2)) + 2 * (graph I).arcs.card := by
  rw [← card_point]
  exact hits_iff_jumps h

example {q m : ℕ} (I : Input q m) :
    Fintype.card (Palette q) = 8*q+7 ∧
    ∃ t : Clique.Term (SixCycle.Vertex (graph I)) (Palette q),
      Clique.Linear t ∧ t.nodes ≤ (Fintype.card (SixCycle.Vertex (graph I))+1)^2 ∧
      t.Presents true (Covers (SixCycle.rel (graph I))) ∧
      t.Presents false (HasseAdj (SixCycle.rel (graph I))) :=
  ⟨card_palette q,(reduction I).2.2.2.2⟩

#print axioms Thin.arc
#print axioms Thin.card_slot
#print axioms Thin.card_point
#print axioms Thin.dag_iff
#print axioms Thin.compatible
#print axioms Thin.slot_inj
#print axioms Thin.dag_bound
#print axioms Thin.full
#print axioms Thin.dag_of_hits
#print axioms Thin.read_gaps
#print axioms Thin.assign_hits
#print axioms Thin.hits_of_dag
#print axioms Thin.max_le
#print axioms Thin.hits_iff_max
#print axioms Thin.hits_iff_bumps
#print axioms Thin.hits_iff_jumps
#print axioms Thin.hits_iff_kept
#print axioms Thin.hits_iff_assignment
#print axioms Intervals.meet_self
#print axioms Intervals.swap
#print axioms Intervals.path
#print axioms SixCycle.card_keys
#print axioms SixCycle.stamp_inj
#print axioms SixCycle.layout_rel
#print axioms SixCycle.layout_hasse
#print axioms Thin.card_names
#print axioms Thin.source_step
#print axioms Thin.source_graph
#print axioms Thin.source_path
#print axioms Thin.target_tree
#print axioms Thin.target_path
#print axioms Clique.Linear.batch
#print axioms Clique.symmetric_read
#print axioms Clique.Sweep.introduce_pins
#print axioms Clique.Sweep.contacts_length
#print axioms Clique.Sweep.mem_contacts
#print axioms Clique.Sweep.contacts_ne
#print axioms Clique.Sweep.linked
#print axioms Clique.Sweep.linear
#print axioms Clique.Sweep.length_bound
#print axioms Clique.Sweep.compile_correct
#print axioms Clique.Sweep.emit_spec
#print axioms Thin.card_palette
#print axioms Thin.expression_spec
#print axioms Thin.reduction
#print axioms Thin.vertex_bound
#print axioms Thin.query_bound
#print axioms Thin.factor_bound
#print axioms Thin.one_call

private def sweepPath : Intervals (Fin 4) ℕ where
  lo := Fin.val
  hi i := i.val+1
  key i := i.val % 2
  nonempty i := Nat.le_succ i.val
  separate := by
    intro i j a b h
    apply Fin.ext
    change i.val ≤ j.val+1 at a
    change j.val ≤ i.val+1 at b
    change i.val % 2 = j.val % 2 at h
    omega

#eval show IO Unit from do
  let I : Thin.Input 2 2 := fun _ r => if r = 0 then some 1 else none
  let U : Finset (Thin.Point 2 2) :=
    {.inr (0,0,false),.inr (0,0,true),.inr (1,0,false),.inr (1,0,true)}
  unless Thin.assign I U 0 == 1 && Thin.assign I U 1 == 1 && Thin.assign I ∅ 0 == 0 do
    throw (IO.userError "repeated column and free row")
  let t := Clique.Sweep.emit sweepPath (fun i j => i.val+1 = j.val) [2,0,3,1]
  unless t.nodes == 16 do throw (IO.userError "linear path length")
  for i in List.finRange 4 do
    for j in List.finRange 4 do
      unless t.edgeBit true i j == decide (i.val+1 = j.val) &&
          t.edgeBit false i j == decide (i.val+1 = j.val ∨ j.val+1 = i.val) do
        throw (IO.userError "linear path after reusing a colour")

end ThinChecks

section SignedTableAudit
open scoped Classical

/-! ### Tranche 29. Signed separator tables (unverified) -/

#check Sheets.statistics
#check Sheets.attach_model
#check Sheets.attach_peak
#check Sheets.selected_size
#check Sheets.optimal_entry
#check Sheets.indices

example (P : Poset) (p : PrefixRank.Decisions (Fin P.code.N × Fin P.code.N)) (j : ℕ) :
    Sheets.query P (fun _ => 1) p (Sheets.sizes P.code.N) j =
      ((univ.filter fun T : Sheets.Arcs (Fin P.code.N) =>
        Feasible (coversB P.code.rel) T ∧ cardRel T = j ∧
          PrefixRank.accepts SignedDecisions.bit p T).card : ℤ) := by
  classical
  exact Sheets.histogram P p j

example (P : Poset) (w : Sheets.Weight (Fin P.code.N))
    (p : PrefixRank.Decisions (Fin P.code.N × Fin P.code.N)) :
    Sheets.counter P w p =
      (PrefixRank.fiber SignedDecisions.bit (SignedDecisions.winners w P.code.rel) p).card :=
  Sheets.counter_eq P w p

example (P : Poset) (w : Sheets.Weight (Fin P.code.N)) (p : Sheets.Rule (Fin P.code.N)) :
    let s := Sheets.selected P
    let b := s.root.length
    (Sheets.optimal p w s (coversB P.code.rel)).length ≤ b^b * 4^b :=
  Sheets.optimal_bound p w _ _

#print axioms Sheets.Same.symm
#print axioms Sheets.Same.trans
#print axioms Sheets.Same.sub
#print axioms Sheets.Same.eq
#print axioms Sheets.Same.lt
#print axioms Sheets.Same.code
#print axioms Sheets.same_of_code
#print axioms Sheets.compressed
#print axioms Sheets.image_rank
#print axioms Sheets.lower_card
#print axioms Sheets.Same.card
#print axioms Sheets.unique
#print axioms Sheets.compress_eq
#print axioms Sheets.levels
#print axioms Sheets.splitSum
#print axioms Sheets.gluing
#print axioms Sheets.polarity_add
#print axioms Sheets.polarity_sq
#print axioms Sheets.pair_charge
#print axioms Sheets.slice
#print axioms Sheets.integrate_union
#print axioms Sheets.pin
#print axioms Sheets.first_iff
#print axioms Sheets.pin_charge
#print axioms Sheets.source_slice
#print axioms Sheets.peel
#print axioms Sheets.source_factor
#print axioms Sheets.integral_empty
#print axioms Sheets.block_integral
#print axioms Sheets.respects_iff
#print axioms Sheets.blocks_add_arcs
#print axioms Sheets.tied_eq
#print axioms Sheets.indicator
#print axioms Sheets.observe_sum
#print axioms Sheets.statistics
#print axioms Sheets.legal_iff
#print axioms Sheets.tied_union
#print axioms Sheets.tied_local
#print axioms Sheets.legal_local
#print axioms Sheets.slots_of_union
#print axioms Sheets.tied_disjoint
#print axioms Sheets.legal_union
#print axioms Sheets.score_add
#print axioms Sheets.cell_local
#print axioms Sheets.pass_cell
#print axioms Sheets.pair_cell
#print axioms Sheets.cell_integral
#print axioms Sheets.attach_model
#print axioms Sheets.store_length
#print axioms Sheets.read_store
#print axioms Sheets.sizes_bound
#print axioms Sheets.unit_score
#print axioms Sheets.sizes_span
#print axioms Sheets.window_span
#print axioms Sheets.cell_expansion
#print axioms Sheets.read_model
#print axioms Sheets.model_peak
#print axioms Sheets.prune_length
#print axioms Sheets.read_prune
#print axioms Sheets.target_test
#print axioms Sheets.target_expansion
#print axioms Sheets.prune_peak
#print axioms Sheets.transfer_test
#print axioms Sheets.model_zero
#print axioms Sheets.attach_peak
#print axioms Sheets.rows_bound
#print axioms Sheets.local_bound
#print axioms Sheets.optimal_bound
#print axioms Sheets.sound_leaf
#print axioms Sheets.make_seam
#print axioms Sheets.sound_fork
#print axioms Sheets.build_sound
#print axioms Sheets.accepted_sound
#print axioms Sheets.selected_sound
#print axioms Sheets.selected_size
#print axioms Sheets.split_prefix
#print axioms Sheets.output_cell
#print axioms Sheets.root_count
#print axioms Sheets.query_eq
#print axioms Sheets.histogram
#print axioms Sheets.baseline_eq
#print axioms Sheets.optimumMass_eq
#print axioms Sheets.counter_eq
#print axioms Sheets.indices
#print axioms Sheets.order_bound
#print axioms Sheets.coefficient
#print axioms Sheets.single_max
#print axioms Sheets.single_local
#print axioms Sheets.single_eval
#print axioms Sheets.top_point
#print axioms Sheets.prune_row
#print axioms Sheets.optimal_entry

end SignedTableAudit

section ExtremaAudit
open HasseJump.Clique
open scoped Classical

/-! ### Tranche 30. Two extrema per colour (unverified) -/

#check Extrema.named_bridge
#check Extrema.fork_total
#check Extrema.connect_total
#check Extrema.shadow_fill
#check Extrema.table_total
#check Extrema.candidate_bound
#check Extrema.undirected

example (P : Poset) {k : ℕ} (t : Term (Fin P.code.N) (Fin k))
    (h : t.Presents true (Covers P.code.rel)) :
    Extrema.jumps t = jumpNumber P :=
  Extrema.jump_eq (P := P) h

example {V : Type} [DecidableEq V] [Fintype V] (lt : V → V → Prop)
    [DecidableRel lt] [IsStrictOrder V lt] {k : ℕ} (t : Term V (Fin k))
    (h : t.Presents false (und (Covers lt))) (j : ℕ) :
    Extrema.histogram (orient lt t) j =
      ((univ.filter fun S : Sheets.Arcs V => Feasible (coversB lt) S ∧ cardRel S = j).card : ℤ) :=
  (Extrema.undirected h).2 j

example {V K : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    [DecidableEq K] [Fintype K] [Nonempty K] (t : Term V K) (F : Extrema.Later K) (b : Bool) :
    (Extrema.table t F b).length ≤ Extrema.capacity (Fintype.card V) (Fintype.card K) :=
  Extrema.table_length t F b

#print axioms Extrema.bridge
#print axioms Extrema.same_image
#print axioms Extrema.descend
#print axioms Extrema.named_bridge
#print axioms Extrema.weave_congr
#print axioms Extrema.weave_pair
#print axioms Extrema.weave_integral
#print axioms Extrema.chain
#print axioms Extrema.coincide
#print axioms Extrema.Best.eq
#print axioms Extrema.Best.of_eq
#print axioms Extrema.best_same
#print axioms Extrema.ready_same
#print axioms Extrema.attained
#print axioms Extrema.picked
#print axioms Extrema.best_group
#print axioms Extrema.ready_group
#print axioms Extrema.norm_eq
#print axioms Extrema.present
#print axioms Extrema.within
#print axioms Extrema.witness_best
#print axioms Extrema.witness_mem
#print axioms Extrema.view_order
#print axioms Extrema.view_slot
#print axioms Extrema.view_order_of
#print axioms Extrema.view_eq
#print axioms Extrema.group_cover
#print axioms Extrema.group_separate
#print axioms Extrema.paint_view
#print axioms Extrema.good_iff
#print axioms Extrema.tie
#print axioms Extrema.good_sub
#print axioms Extrema.filled
#print axioms Extrema.old
#print axioms Extrema.strict_fill
#print axioms Extrema.clear_of_fill
#print axioms Extrema.clear_fill
#print axioms Extrema.added_card
#print axioms Extrema.close_view
#print axioms Extrema.active_link
#print axioms Extrema.connect_total
#print axioms Extrema.paint_total
#print axioms Extrema.pins_eq
#print axioms Extrema.total_eq
#print axioms Extrema.pins_union
#print axioms Extrema.Separate.swap
#print axioms Extrema.Separate.group_eq
#print axioms Extrema.apart_nil
#print axioms Extrema.good_union
#print axioms Extrema.vacant_union
#print axioms Extrema.slot_side
#print axioms Extrema.fuse_view
#print axioms Extrema.pair_move
#print axioms Extrema.fork_total
#print axioms Extrema.view_mem
#print axioms Extrema.row_bound
#print axioms Extrema.read_record
#print axioms Extrema.expand_entry
#print axioms Extrema.read_total
#print axioms Extrema.magnitude
#print axioms Extrema.active_iff
#print axioms Extrema.active_ends
#print axioms Extrema.active_paint
#print axioms Extrema.shadow_skip
#print axioms Extrema.ink_group
#print axioms Extrema.shadow_fresh
#print axioms Extrema.shadow_fill
#print axioms Extrema.active_fork
#print axioms Extrema.banks_left
#print axioms Extrema.banks_right
#print axioms Extrema.banks_sep
#print axioms Extrema.banks_color
#print axioms Extrema.paint_color
#print axioms Extrema.combine_total
#print axioms Extrema.expose_total
#print axioms Extrema.build_total
#print axioms Extrema.table_total
#print axioms Extrema.pins_bound
#print axioms Extrema.table_length
#print axioms Extrema.entry_bound
#print axioms Extrema.active_root
#print axioms Extrema.root_entry
#print axioms Extrema.histogram_eq
#print axioms Extrema.positive
#print axioms Extrema.best_eq
#print axioms Extrema.jump_eq
#print axioms Extrema.undirected
#print axioms Extrema.merged_pins
#print axioms Extrema.merged_orders
#print axioms Extrema.candidate_bound
#print axioms Extrema.product_bound

end ExtremaAudit

section DagAudit
open HasseJump.Clique
open scoped Classical

/-! ### Tranche 31. General directed presentations and slot indices (unverified) -/

#check Dag.outside
#check Dag.assemble_linear
#check Dag.fromTerm_correct
#check Dag.fromTerm_size
#check Dag.answers
#check Slots.product_value
#check Slots.conditioned
#check Slots.query_eq
#check Slots.indices
#check Slots.dag_witness

example (P : Poset) {K : Type} [DecidableEq K] (t : Term (Fin P.code.N) K)
    (valid : t.Valid) (full : ∀ x, x ∈ t.verts)
    (reach : ∀ x y, P.code.rel x y ↔ Relation.TransGen (t.edge true) x y) :
    Extrema.jumps (Dag.fromTerm (List.finRange P.code.N) t) = jumpNumber P :=
  Dag.coded (P := P) valid full reach

example {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
    (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt]
    (t : Term V K) (h : t.Presents true (Covers lt)) (xs : List V)
    (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    Slots.listAt xs lt t 0 ∈ minJumpExts (R := lt) univ :=
  (Slots.listAt_correct nd all h (Slots.nonempty_top h)).1

example {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
    (t : Term V K) (C : V → V → Bool) (h : t.Presents true (fun x y => C x y = true))
    (f : V → ℕ) (inc : ∀ x y, C x y = true → f x < f y) (j : ℕ) (p : Slots.Request V) :
    Slots.query t j p = (PrefixRank.fiber Slots.bit (Slots.atSize C j) p).card :=
  Slots.query_eq h f inc j p

#eval show IO Unit from do
  let t : Term (Fin 3) Bool := .link false true
    (.fork (.paint true false (.link false true (.fork (.leaf 0 false) (.leaf 1 true))))
      (.leaf 2 true))
  let xs := List.finRange 3
  let u := Dag.fromTerm xs t
  unless t.edgeBit true 0 2 && u.edgeBit true 0 1 && u.edgeBit true 1 2 &&
      !u.edgeBit true 0 2 && !Dag.path xs t 0 0 do
    throw (IO.userError "transitive triangle")
  let c := u.edgeBit true
  let b := [false,true,true,true,true,false]
  let s := Slots.recover c xs b
  unless s 0 1 && s 1 2 && !s 0 2 do throw (IO.userError "slot decoding")
  let grid : Slots.Samples := fun a b i =>
    Slots.monomial 0 1 1 a b i + Slots.monomial 1 1 0 a b i
  unless Slots.extract 2 1 1 1 grid == 1 && Slots.extract 2 1 1 0 grid == 0 do
    throw (IO.userError "slot coefficient extraction")

#print axioms Clique.Term.paint_scan
#print axioms Extrema.histogram_ranked
#print axioms Dag.fromTerm_correct
#print axioms Dag.fromTerm_size
#print axioms Dag.answers
#print axioms Dag.coded
#print axioms Dag.rows
#print axioms Dag.mem_used
#print axioms Dag.used_length
#print axioms Dag.pass_nodes
#print axioms Dag.route_nodes
#print axioms Dag.route_cuts
#print axioms Dag.lookup_eq
#print axioms Dag.pass_spec
#print axioms Dag.route_spec
#print axioms Dag.route_color
#print axioms Dag.assemble_spec
#print axioms Dag.assemble_cuts
#print axioms Dag.assemble_linear
#print axioms Dag.assemble_nodes
#print axioms Dag.reduce_correct
#print axioms Dag.split_fork
#print axioms Dag.rectangles_ne
#print axioms Dag.rectangles_length
#print axioms Dag.Split.cross
#print axioms Dag.Split.join
#print axioms Dag.profile_eq
#print axioms Dag.outside
#print axioms Dag.path_iff
#print axioms Dag.strict
#print axioms Dag.label_card
#print axioms Dag.stable
#print axioms Dag.Pending.assign_spec
#print axioms Dag.Compiled.paint_pending
#print axioms Slots.card_leafCopies
#print axioms Slots.card_leafCopies_le
#print axioms Slots.multiplicity_copyOwner
#print axioms Slots.free_iff_bit
#print axioms Slots.copies_product
#print axioms Slots.expansion_sample
#print axioms Slots.point_injective
#print axioms Slots.copies_injective
#print axioms Slots.extract_one
#print axioms Slots.extract_sum
#print axioms Slots.mem_marks
#print axioms Slots.vacant_iff
#print axioms Slots.conditioned
#print axioms Slots.Grid.power
#print axioms Slots.Grid.factor
#print axioms Slots.Grid.distribute
#print axioms Slots.questions_length
#print axioms Slots.questions_mem
#print axioms Slots.bit_out
#print axioms Slots.bit_in
#print axioms Slots.decode_eq
#print axioms Slots.eq_of_bits
#print axioms Slots.questions_separate
#print axioms Slots.recover_eq
#print axioms Slots.count_eq
#print axioms Slots.inverse
#print axioms Slots.extend_label
#print axioms Slots.feasible_attach
#print axioms Slots.old_attach
#print axioms Slots.chosen_attach
#print axioms Slots.reassemble
#print axioms Slots.representation
#print axioms Slots.card_attach
#print axioms Slots.product_value
#print axioms Slots.star_nodes
#print axioms Slots.add_verts
#print axioms Slots.star_center
#print axioms Slots.star_leaf
#print axioms Slots.star_valid
#print axioms Slots.star_color
#print axioms Slots.star_edges
#print axioms Slots.degree_le
#print axioms Slots.evaluate_eq
#print axioms Slots.probe_value
#print axioms Slots.query_eq
#print axioms Slots.decorate_nodes
#print axioms Slots.Decorated.fork_spec
#print axioms Slots.Decorated.paint_spec
#print axioms Slots.Decorated.link_spec
#print axioms Slots.decorate_spec
#print axioms Slots.decorate_correct
#print axioms Slots.indices
#print axioms Slots.nonempty_top
#print axioms Slots.listAt_correct
#print axioms Slots.dag_witness

end DagAudit

/-! ### Tranche 32. Coded slot decoding (unverified) -/
section SlotMachineAudit
open HasseJump.Clique.Slots

#check Machine.run_eq
#check Machine.realize_flags
#check Machine.vertices_index
#check Machine.vertices_time

#print axioms Binary.product_cell
#print axioms PrefixRank.unrank_length
#print axioms Machine.square_length
#print axioms Machine.prefix_length
#print axioms Machine.prefix_size
#print axioms Machine.pts_seed
#print axioms Machine.pts_advance
#print axioms Machine.pts_run
#print axioms Machine.pts_vertices
#print axioms Machine.vertices_time
#print axioms Machine.relation_square
#print axioms Machine.relation_advance
#print axioms Machine.question_index
#print axioms Machine.run_eq
#print axioms Machine.run_flags
#print axioms Machine.vertices_eq
#print axioms Machine.realize_flags
#print axioms Machine.word_length
#print axioms Machine.query_bound
#print axioms Machine.run_index
#print axioms Machine.vertices_index

example (M : CostModel) : PTS M (fun q : PosetCode × List Bool => Machine.run q) := Machine.pts_run
example (M : CostModel) : PTS M (fun q : PosetCode × List Bool => Machine.vertices q) := Machine.pts_vertices

example (p : PosetCode) (S : Fin p.N → Fin p.N → Bool) (h : Feasible (coversB p.rel) S)
    (x y : Fin p.N) :
    (Machine.run (p,(questions (List.finRange p.N)).map fun q => bit q S)).getD
      (x.val * p.N + y.val) false = S x y :=
  congrFun (congrFun (Machine.run_flags p h) x) y

#eval show IO Unit from do
  let p : PosetCode := ⟨4, fun i j => decide (i.val < 2 ∧ 2 ≤ j.val ∧ i.val + 2 ≤ j.val)⟩
  let q := (p,[false,true,false,true,true,false,true,false])
  let a := Machine.run q
  unless a == [false,false,true,false, false,false,false,true,
      false,false,false,false, false,false,false,false] do
    throw (IO.userError "row-major reservation")
  unless Machine.vertices q == [0,2,1,3] do throw (IO.userError "slot realization")
  unless Machine.vertices (PosetCode.empty,[]) == [] do throw (IO.userError "empty slot word")

end SlotMachineAudit

/-! ### Tranche 33. Binary prefix indexing (unverified) -/
section BinaryIndexAudit
open HasseJump.Clique.Slots

#check BinaryIndex.seek_eq
#check BinaryIndex.rank_eq
#check BinaryIndex.run_time
#check Machine.rank_roundtrip
#check Machine.indexed_optimal
#check Machine.service_time
#check Machine.indexed_time
#print axioms BinaryIndex.leBits_iff
#print axioms BinaryIndex.seek_eq
#print axioms BinaryIndex.rank_eq
#print axioms BinaryIndex.prefix_length
#print axioms BinaryIndex.run_length
#print axioms BinaryIndex.lower_length
#print axioms BinaryIndex.cursor_size
#print axioms BinaryIndex.run_time
#print axioms Machine.reply_length
#print axioms Machine.reply_correct
#print axioms Machine.seek_word
#print axioms Machine.rank_word
#print axioms Machine.rank_roundtrip
#print axioms Machine.indexed_optimal
#print axioms Machine.service_time
#print axioms Machine.indexed_time

example (m : ℕ) (ask : Binary.Word → Binary.Word) (i : Binary.Word) :
    (BinaryIndex.run ask m true i).1.length = m :=
  BinaryIndex.run_length ask m true i

example (p : Poset) {K : Type} [DecidableEq K] (t : Clique.Term (Fin p.code.N) K)
    (h : t.Presents true (Covers p.code.rel)) :
    ∃ w ∈ minJumpExts (R := p.code.rel) univ,
      Machine.indexedVertices p.code t (Extrema.best t) [] = w.map Fin.val := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨w,hw,eq,_⟩ := Machine.indexed_optimal (i := []) h (nonempty_top h)
  exact ⟨w,hw,eq⟩

#eval show IO Unit from do
  let ask := fun p : List Bool => if p.length = 1 then [false,true] else [true]
  let w := BinaryIndex.run ask 2 true [false,true,false]
  unless w.1 == [true,false] && Binary.value w.2 == 2 do
    throw (IO.userError "binary index on the boundary")
  unless Binary.value (BinaryIndex.run ask 2 false w.1).2 == 2 do
    throw (IO.userError "binary rank")
  unless (BinaryIndex.run (fun _ => []) 3 true []).1 == [true,true,true] do
    throw (IO.userError "empty zero branches")
  unless BinaryIndex.run ask 0 true [] == ([],[]) do
    throw (IO.userError "empty key list")

end BinaryIndexAudit

/-! ### Tranche 34. Signed counting arithmetic (unverified) -/
section CountAudit

#check CountWord.exact_value
#check CountWord.pts_times
#print axioms CountWord.exact_value
#print axioms CountWord.reduce
#print axioms CountWord.plus_length
#print axioms CountWord.plus_spec
#print axioms CountWord.minusOne_spec
#print axioms CountWord.digit_bound
#print axioms CountWord.times_spec
#print axioms CountWord.pts_plus
#print axioms CountWord.pts_minusOne
#print axioms CountWord.pts_fold
#print axioms CountWord.pts_fold_pair
#print axioms CountWord.pts_times
#check CountProgram.run_exact
#check CountProgram.pts_run
#print axioms CountProgram.line_length
#print axioms CountProgram.line_spec
#print axioms CountProgram.memory_spec
#print axioms CountProgram.run_exact
#print axioms CountProgram.memory_size
#print axioms CountProgram.pts_line
#print axioms CountProgram.pts_memory
#print axioms CountProgram.pts_run
#check CountProgram.pts_finish
#check CountProgram.separator
#check CountProgram.expression
#print axioms Clique.Slots.family_bound
#print axioms CountProgram.finish_length
#print axioms CountProgram.pts_finish
#print axioms CountProgram.sign_address
#print axioms CountProgram.output_eq
#print axioms CountProgram.finish_eq
#print axioms CountProgram.separator
#print axioms CountProgram.expression
#check CountProgram.pairs_length
#check CountProgram.answers
#check CountProgram.inverse
#check CountProgram.walk_time
#print axioms CountProgram.pts_reply
#print axioms CountProgram.pairs_length
#print axioms CountProgram.answers
#print axioms CountProgram.inverse
#print axioms CountProgram.walk_time

example (M : CostModel) :
    PTS M fun q : ℕ × CountProgram.Plan × CountProgram.Flags =>
      CountProgram.finish q.1 q.2.1 q.2.2 :=
  CountProgram.pts_finish

example (n : ℕ) (p : CountProgram.Plan) (f : CountProgram.Flags) :
    (CountProgram.finish n p f).length = 2*n+1 :=
  CountProgram.finish_length n p f

#eval show IO Unit from do
  let m := CountWord.minusOne 4
  unless Binary.value (CountWord.times 4 m [true,true]) == 13 do
    throw (IO.userError "negative times three")
  unless Binary.value (CountWord.plus 4 m [true]) == 0 do
    throw (IO.userError "discard final carry")
  unless CountWord.times 0 m m == [] do throw (IO.userError "zero width")
  let p : CountProgram.Plan := [[(0,0),(1,1)],[(0,0)],[(0,0)]]
  -- The integer memory is now [16,4,2,1,-1]. At width three the
  -- leading cell has wrapped to zero. Add its negation and cancel 16.
  let q := p ++ [[(0,4)]]
  -- In q the cell for 1 has moved to address 4. Read 16 - 16 + 4 + 0.
  let ans := CountProgram.run 3 q [(1,4),(0,4),(2,4),(50,0)]
  unless ans == [false,false,true] do throw (IO.userError "wrapped table products")
  unless CountProgram.run 3 p [] == [false,false,false] do
    throw (IO.userError "empty signed sum")
  unless CountProgram.finish 1 [] [(0,false),(1,true)] == [true,false,false] do
    throw (IO.userError "odd root sign")
  unless CountProgram.finish 0 [] [(0,true)] == [true] do
    throw (IO.userError "empty order count")
  let one : CountProgram.Job := (1,[],[(1,true)])
  unless CountProgram.reply one == [true,false] do
    throw (IO.userError "one matrix question")
  unless (CountProgram.walk 1 (fun _ => one) true []).1 == [false] do
    throw (IO.userError "one-vertex matrix index")

end CountAudit

/-! ### Tranche 35. Compiling the selected separator schedule (unverified) -/
section BuilderAudit
open CountProgram.Builder

#check CountProgram.Builder.batch_spec
#check CountProgram.Builder.fork_spec
#check CountProgram.Builder.assemble_spec
#check CountProgram.Builder.job_reads
#check CountProgram.Builder.job_count
#check CountProgram.Builder.supplies
#check CountProgram.Builder.indices
#check CountProgram.Builder.assemble_bounds
#check CountProgram.Builder.job_size
#check CountProgram.Builder.reply_time
#check CountProgram.Builder.index_time
#print axioms CountProgram.Builder.Keeps.refl
#print axioms CountProgram.Builder.Keeps.trans
#print axioms CountProgram.Builder.Signed.keep
#print axioms CountProgram.Builder.zero
#print axioms CountProgram.Builder.Denotes.add
#print axioms CountProgram.Builder.product
#print axioms CountProgram.Builder.term_spec
#print axioms CountProgram.Builder.collect
#print axioms CountProgram.Builder.write_length
#print axioms CountProgram.Builder.keep_write
#print axioms CountProgram.Builder.new_cell
#print axioms CountProgram.Builder.keep_save
#print axioms CountProgram.Builder.saved
#print axioms CountProgram.Builder.keep_batch
#print axioms CountProgram.Builder.batch_spec
#print axioms CountProgram.Builder.seed_spec
#print axioms CountProgram.Builder.tip_spec
#print axioms CountProgram.Builder.fork_spec
#print axioms CountProgram.Builder.as_rows
#print axioms CountProgram.Builder.assemble_spec
#print axioms CountProgram.Builder.job_reads
#print axioms CountProgram.Builder.job_count
#print axioms CountProgram.Builder.supplies
#print axioms CountProgram.Builder.indices
#print axioms CountProgram.Builder.Bounded.write_line
#print axioms CountProgram.Builder.batch_length
#print axioms CountProgram.Builder.Bounded.batch_rows
#print axioms CountProgram.Builder.root_size
#print axioms CountProgram.Builder.orders_length
#print axioms CountProgram.Builder.layout_length
#print axioms CountProgram.Builder.tip_length
#print axioms CountProgram.Builder.fork_length
#print axioms CountProgram.Builder.assemble_bounds
#print axioms CountProgram.Builder.Bounded.size
#print axioms CountProgram.Builder.flag_size
#print axioms CountProgram.Builder.job_size
#print axioms CountProgram.Builder.reply_time
#print axioms CountProgram.Builder.index_time

example (P : Poset) (v : Sheets.Weight (Fin P.code.N)) :
    CountProgram.Supplies P v (CountProgram.Builder.make P v) :=
  CountProgram.Builder.supplies P v

example (P : Poset) (v : Sheets.Weight (Fin P.code.N))
    (d : PrefixRank.Decisions (Fin P.code.N × Fin P.code.N)) :
    csize (job P v d) ≤ jobBudget P :=
  job_size P v d

#eval show IO Unit from do
  -- The tail row is zero. The head row is two, with both signs saved.
  let b := batch [] (fun i : ℕ => if i = 0 then [(1,1),(0,0)] else []) [0,1]
  unless b.1.length == 4 && b.2 0 == (4,5) && b.2 1 == (2,3) do
    throw (IO.userError "creation indices")
  unless CountProgram.integers b.1 == [-2,2,0,0,1,-1] do
    throw (IO.userError "signed row pair")
  let p := save b.1 (term (b.2 0) (b.2 0) (-1))
  unless CountProgram.integers p == [4,-4,-2,2,0,0,1,-1] do
    throw (IO.userError "negative product")
  unless CountProgram.finish 2 p [(addr p 7,true),(addr p 4,false)] ==
      [false,false,true,false,false] do
    throw (IO.userError "flagged address")

end BuilderAudit

/-! ### Tranche 36. Reusing one program for binary prefixes (unverified) -/
section TemplateAudit
open CountProgram.Guarded

#check CountProgram.Guarded.allows_local
#check CountProgram.Guarded.read_build
#check CountProgram.Guarded.specialize_prepare
#check CountProgram.Guarded.count_eq
#check CountProgram.Guarded.index_spec
#check CountProgram.Guarded.template_size
#check CountProgram.Guarded.pts_specialize
#check CountProgram.Guarded.pts_count
#check CountProgram.Guarded.pts_index
#check CountProgram.Guarded.index_time
#check CountProgram.Guarded.prepared_time
#check CountProgram.Guarded.width_time
#print axioms CountProgram.Guarded.allows_empty
#print axioms CountProgram.Guarded.allows_mask
#print axioms CountProgram.Guarded.allows_root
#print axioms CountProgram.Guarded.allows_local
#print axioms CountProgram.Guarded.pts_allows
#print axioms CountProgram.Guarded.resolve_mark
#print axioms CountProgram.Guarded.resolve_flat
#print axioms CountProgram.Guarded.resolve_shift
#print axioms CountProgram.Guarded.strip_store
#print axioms CountProgram.Guarded.read_emit
#print axioms CountProgram.Guarded.resolve_tip
#print axioms CountProgram.Guarded.read_build
#print axioms CountProgram.Guarded.specialize_prepare
#print axioms CountProgram.Guarded.supplies_template
#print axioms CountProgram.Guarded.count_eq
#print axioms CountProgram.Guarded.index_spec
#print axioms CountProgram.Guarded.short_mark
#print axioms CountProgram.Guarded.narrow_emit
#print axioms CountProgram.Guarded.short_tip
#print axioms CountProgram.Guarded.narrow_build
#print axioms CountProgram.Guarded.resolve_nil
#print axioms CountProgram.Guarded.mask_size
#print axioms CountProgram.Guarded.program_size
#print axioms CountProgram.Guarded.template_size
#print axioms BinaryIndex.pts_run
#print axioms CountProgram.Guarded.pts_resolve
#print axioms CountProgram.Guarded.pts_strip
#print axioms CountProgram.Guarded.pts_specialize
#print axioms CountProgram.Guarded.pts_count
#print axioms CountProgram.Guarded.pts_index
#print axioms CountProgram.Guarded.index_time
#print axioms CountProgram.Guarded.capacity_le
#print axioms CountProgram.Guarded.prepared_time
#print axioms CountProgram.Guarded.width_time

example (P : Poset) (v : Sheets.Weight (Fin P.code.N)) (w : Binary.Word) :
    instantiate (prepare P v) w = CountProgram.Builder.make P v w :=
  specialize_prepare P v w

example (M : CostModel) :
    PTS M fun q : CountProgram.Guarded.Request => CountProgram.Guarded.index q.1 q.2.1 q.2.2 :=
  pts_index

#eval show IO Unit from do
  -- Two independent rows for the two choices at the only cover of a two-chain.
  let off : Mask := [(true,true),(true,false)]
  let on : Mask := [(true,true),(false,true)]
  let root : Mask := [(true,false),(true,true),(true,false),(true,false)]
  let t : Template := (2,root,[[(off,0,0)],[(on,1,1)]],[(1,true),(0,true)])
  unless (instantiate t [false,true]).2.1 == [[],[(1,1)]] do
    throw (IO.userError "filtering must preserve empty lines")
  unless Binary.value (CountProgram.Guarded.count t []) == 2 &&
      Binary.value (CountProgram.Guarded.count t [false,false]) == 1 &&
      Binary.value (CountProgram.Guarded.count t [false,true]) == 1 &&
      Binary.value (CountProgram.Guarded.count t [true]) == 0 do
    throw (IO.userError "local masks and root mask")
  let word := [false,true,false,false]
  let i := (CountProgram.Guarded.index t false word).2
  unless Binary.value i == 1 && (CountProgram.Guarded.index t true i).1 == word do
    throw (IO.userError "template rank and recovery")
  let empty : Template := (0,[],[],[(0,true)])
  unless CountProgram.Guarded.count empty [] == [true] &&
      CountProgram.Guarded.index empty true [] == ([],[]) do
    throw (IO.userError "template on the empty order")

end TemplateAudit

section TargetAudit
open CountProgram.Targets

#check Frontier.Transfer.Traversal.journal_eq
#check Frontier.Transfer.Traversal.pts_journal
#check CountProgram.Targets.numericEq_iff
#check CountProgram.Targets.unique_spec
#check CountProgram.Targets.value_best_unique
#check CountProgram.Targets.clipped_eq
#check CountProgram.Targets.postorder_layouts
#check CountProgram.Targets.generate_layouts
#check CountProgram.Targets.generate_length
#check CountProgram.Guarded.build_address
#check CountProgram.Targets.root_spec
#check CountProgram.Targets.generate_root
#check CountProgram.Targets.complete_eq
#check CountProgram.Targets.generate_time
#check CountProgram.Guarded.tip_single
#check CountProgram.Guarded.fork_single
#check CountProgram.Guarded.tip_one
#check CountProgram.Guarded.fork_pairs
#print axioms CountProgram.Builder.select_length
#print axioms CountProgram.Builder.visit_length
#print axioms CountProgram.Guarded.readOrder_eq
#print axioms CountProgram.Guarded.tip_single
#print axioms CountProgram.Guarded.tip_one
#print axioms CountProgram.Guarded.fork_single
#print axioms CountProgram.Guarded.fork_pairs
#print axioms Sheets.mem_targetList
#print axioms Sheets.targetList_nodup
#print axioms Frontier.Transfer.Traversal.pts_beginStore
#print axioms Frontier.Transfer.Traversal.accepted_poly
#print axioms Frontier.Transfer.Traversal.postorder_length
#print axioms Frontier.Transfer.Traversal.observations_plan
#print axioms Frontier.Transfer.Traversal.journal_eq
#print axioms Frontier.Transfer.Traversal.pts_capture
#print axioms Frontier.Transfer.Traversal.pts_journal
#print axioms CountProgram.Targets.numericEq_iff
#print axioms CountProgram.Targets.pts_numericEq
#print axioms CountProgram.Targets.unique_spec
#print axioms CountProgram.Targets.value_best_unique
#print axioms CountProgram.Targets.pts_unique
#print axioms CountProgram.Targets.clipped_eq
#print axioms CountProgram.Targets.pts_clipped
#print axioms CountProgram.Targets.pts_arcBits
#print axioms CountProgram.Targets.pts_flags
#print axioms CountProgram.Targets.pts_collectRows
#print axioms CountProgram.Targets.arcBits_eq
#print axioms CountProgram.Targets.permissions_eq
#print axioms CountProgram.Targets.postorder_layouts
#print axioms CountProgram.Targets.generate_layouts
#print axioms CountProgram.Targets.generate_length
#print axioms CountProgram.Targets.root_spec
#print axioms CountProgram.Guarded.emit_address
#print axioms CountProgram.Guarded.build_address
#print axioms CountProgram.Targets.generate_root
#print axioms CountProgram.Targets.complete_eq
#print axioms CountProgram.Targets.pts_accepted
#print axioms CountProgram.Targets.accepted_time
#print axioms CountProgram.Targets.generate_time

example (M : CostModel) : PTS M uniqueRows := pts_unique

example (P : Poset) (w : Weights) (bits : Binary.Word) :
    let v := signed P.code.N w
    let prog := (CountProgram.Guarded.prepare P v).2.2.1
    CountProgram.Guarded.instantiate (complete P.code.N (generate P w) prog) bits =
      CountProgram.Builder.make P v bits := by
  dsimp only
  rw [show complete P.code.N (generate P w)
    (CountProgram.Guarded.prepare P (signed P.code.N w)).2.2.1 =
      CountProgram.Guarded.prepare P (signed P.code.N w) from complete_eq P w]
  exact CountProgram.Guarded.specialize_prepare _ _ _

#eval show IO Unit from do
  let s : State := ⟨[],[],[]⟩
  let t : Binary.Rows := [(s,[true]),(s,[]),(s,[true,false])]
  let rows := uniqueRows t
  unless rows.map Prod.snd == [[],[true,false]] &&
      CountProgram.Targets.flags rows == [(1,false),(3,true)] do
    throw (IO.userError "padded duplicate, row order and relative addresses")
  let weights : Weights := ([[true]],[[[true],[true,false]]])
  unless clipped 2 weights == [[[],[true,false]],[[],[]]] &&
      permissions 2 [[false,true]] == [(true,false),(true,true),(true,false),(true,false)] do
    throw (IO.userError "clipping, missing entries and cover permissions")
  let p : Poset := ⟨PosetCode.empty, PosetCode.isPoset_empty⟩
  let out := generate p ([],[])
  unless out.1 == [] && out.2.1 == [(1,true)] &&
      out.2.2.map Prod.fst == [true] && (rootRows out.2.2).map Prod.snd == [[]] do
    throw (IO.userError "empty order has one completed tip and one zero score")

end TargetAudit

section EmissionAudit
open CountProgram.Targets

#check CountProgram.Targets.exact_target
#check CountProgram.Targets.unclipped_iff
#check CountProgram.Targets.leafLine_eq
#check CountProgram.Targets.joinLine_eq
#check CountProgram.Targets.writes_eq
#check CountProgram.Targets.emitAll_eq
#check CountProgram.Targets.template_eq
#check CountProgram.Targets.count_template
#check CountProgram.Targets.indexed_spec
#check CountProgram.Targets.pts_compile
#check CountProgram.Targets.template_time
#check CountProgram.Targets.prefix_time
#check CountProgram.Targets.indexed_time
#print axioms Frontier.Transfer.Traversal.guess_budget
#print axioms CountProgram.Targets.input_size
#print axioms CountProgram.Targets.classCount_eq
#print axioms CountProgram.Targets.pts_classCount
#print axioms CountProgram.Targets.productTerm_eq
#print axioms CountProgram.Targets.pts_productTerm
#print axioms CountProgram.Targets.exact_target
#print axioms CountProgram.Targets.seed_code
#print axioms CountProgram.Targets.unclipped_iff
#print axioms CountProgram.Targets.leafLine_eq
#print axioms CountProgram.Targets.pts_mark
#print axioms CountProgram.Targets.pts_leafLine
#print axioms CountProgram.Targets.joinLine_eq
#print axioms CountProgram.Targets.pts_joinLine
#print axioms CountProgram.Targets.writes_eq
#print axioms CountProgram.Targets.pts_labelRows
#print axioms CountProgram.Targets.pts_writes
#print axioms CountProgram.Targets.emitAll_eq
#print axioms CountProgram.Targets.template_eq
#print axioms CountProgram.Targets.count_template
#print axioms CountProgram.Targets.pts_log
#print axioms CountProgram.Targets.pts_compile
#print axioms CountProgram.Targets.template_time
#print axioms CountProgram.Targets.prefix_time
#print axioms CountProgram.Targets.indexed_time
#print axioms CountProgram.Targets.indexed_spec

example (M : CostModel) : PTS M fun q : CompileInput => compile q.1 q.2.1 q.2.2 :=
  pts_compile

example (P : Poset) (w : Weights) :
    Binary.value (prefixCount (P,w) []) =
      (SignedDecisions.winners (signed P.code.N w) P.code.rel).card := by
  change Binary.value (CountProgram.Guarded.count (template P w) []) = _
  rw [count_template P w [] (Nat.zero_le _)]
  simp [PrefixRank.fiber_nil]

#eval show IO Unit from do
  let s : State := ⟨[2,2],[false,true],[true,false]⟩
  let bits := [false,true,false,false]
  let empty : State := ⟨[],[],[]⟩
  let w : Weights := ([[false,true]],[[[],[true,false]]])
  let z : Weights := ([[false,true]],[[[],[false,false]]])
  unless leafLine 2 w bits [0,1] (s,[]) == [] &&
      leafLine 2 z bits [0,1] (s,[false]) ==
        [([(true,true),(false,true),(true,true),(true,true)],1,1)] do
    throw (IO.userError "negative edge and padded negative zero")
  let x : CountProgram.Targets.Key := (empty,[])
  let leaf : Sheet := (true,[],[],[x])
  let join : Sheet := (false,[],[],[x])
  let prog := emitAll 0 ([],[]) [leaf,leaf,join]
  unless prog == [[([],0,0)],[([],2,0)],[([],2,2)],[([],4,0)],[([],3,1)],[([],6,0)]] do
    throw (IO.userError "equal siblings, reversed stack and paired addresses")
  unless joinLine [] [] [] [((empty,[true]),(2,3))] [((empty,[true,false]),(4,5))]
      (empty,[false,true,false]) == [([],2,4)] do
    throw (IO.userError "padded binary fork sum")
  let p : Poset := ⟨PosetCode.empty, PosetCode.isPoset_empty⟩
  unless prefixCount (p,([],[])) [] == [true] &&
      CountProgram.Targets.indexed (p,([],[])) (true,[]) == ([],[]) do
    throw (IO.userError "end-to-end empty query and recovery")

end EmissionAudit

/-! ### Tranche 39. Shared full-window programs (unverified) -/
section WindowAudit
open CountProgram.Window

#check CountProgram.Window.emitTree_eq
#check CountProgram.Window.compile_eq
#check CountProgram.Window.compiled_counts
#check CountProgram.Window.compiled_index
#check CountProgram.Window.bySize_eq
#check CountProgram.Window.byScore_eq
#check CountProgram.Window.bySparse_eq
#check CountProgram.Window.sparse_le
#check CountProgram.Window.plan_bound
#check CountProgram.Window.compile_size
#check CountProgram.Window.pts_histogram
#check CountProgram.Window.pts_indexed
#check CountProgram.Window.histogram_time
#check CountProgram.Window.indexed_time
#print axioms Sheets.keyList_set
#print axioms Sheets.keyList_nodup
#print axioms Sheets.keyList_length
#print axioms CountProgram.pts_output
#print axioms CountProgram.reply_eq
#print axioms CountProgram.inverse_family
#check CountProgram.Builder.assembleFor_spec
#print axioms CountProgram.Builder.assembleFor_spec
#print axioms CountProgram.Builder.assembleFor_bounds
#print axioms CountProgram.Guarded.read_buildRows
#print axioms CountProgram.Guarded.narrow_buildRows
#print axioms CountProgram.Guarded.pts_screen
#print axioms CountProgram.Window.expansion
#print axioms CountProgram.Window.reads
#print axioms CountProgram.Window.exact_bin
#print axioms CountProgram.Window.count_bin
#print axioms CountProgram.Window.index_bin
#print axioms CountProgram.Window.lengths
#print axioms CountProgram.Window.column_eq
#print axioms CountProgram.Window.histogram_eq
#print axioms CountProgram.Window.cardinalities
#print axioms CountProgram.Window.interval_eq
#print axioms CountProgram.Window.all_scores
#print axioms CountProgram.Window.pts_outputs
#print axioms CountProgram.Window.pts_histogram
#print axioms CountProgram.Window.pts_column
#print axioms CountProgram.Window.pts_indexed
#print axioms CountProgram.Window.row_limit
#print axioms CountProgram.Window.plan_bound
#print axioms CountProgram.Window.packet_size
#print axioms CountProgram.Window.prepared_time
#print axioms CountProgram.Window.histogram_time
#print axioms CountProgram.Window.indexed_time
#print axioms CountProgram.Window.leaf_eq
#print axioms CountProgram.Window.joinTerms_eq
#print axioms CountProgram.Window.emitTree_eq
#print axioms CountProgram.Window.compile_eq
#print axioms CountProgram.Window.compile_size
#print axioms CountProgram.Window.compiled_counts
#print axioms CountProgram.Window.compiled_index
#print axioms CountProgram.Window.bySize_eq
#print axioms CountProgram.Window.byScore_eq
#print axioms CountProgram.Window.mem_sparse
#print axioms CountProgram.Window.sparse_span
#print axioms CountProgram.Window.sparse_le
#print axioms CountProgram.Window.bySparse_eq

example (M : CostModel) : PTS M fun q : Packet × Binary.Word =>
    histogram q.1 q.2 := pts_histogram

example (P : Poset) (v : Sheets.Weight (Fin P.code.N)) (zs : List ℤ) :
    (histogram (compile (Sheets.window v) P v zs) []).map Binary.value =
      zs.map fun z => (family P v z).card := by
  rw [compiled_counts _ _ _ (Sheets.window_span v)]
  simp [decisions,PrefixRank.fiber_nil]

private def twoChainWindow : Poset :=
  ⟨⟨2, fun i j => decide (i < j)⟩, by
    show IsStrictOrder (Fin 2) (fun i j => decide (i < j) = true)
    simp only [decide_eq_true_eq]
    infer_instance⟩

#eval show IO Unit from do
  let p : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  unless bySize p [] == [[true]] do throw (IO.userError "empty size histogram")
  unless (bySize twoChainWindow []).map Binary.value == [1,1,0] do
    throw (IO.userError "two-chain size histogram")
  let w : CountProgram.Targets.Weights := ([[false,true]],[[[],[false,true,false]]])
  unless (byScore twoChainWindow w []).map Binary.value == [1,0,1,0,0] do
    throw (IO.userError "negative score and empty bins")
  let big : CountProgram.Targets.Weights :=
    ([[false,true]],[[[],List.replicate 101 false ++ [true]]])
  let z := -((2 : ℤ)^101)
  unless (bySparse twoChainWindow big [0,z,z+1,z] []).map Binary.value == [1,1,0,1] do
    throw (IO.userError "sparse signed scores")
  let t := compile {0} twoChainWindow (fun _ => 0) [1,0,0]
  unless (histogram t []).map Binary.value == [0,2,2] &&
      (histogram t [false,true]).map Binary.value == [0,1,1] &&
      (histogram t [true]).map Binary.value == [0,0,0] do
    throw (IO.userError "repeated columns, missing bin and forbidden noncover")
  let bits := [false,true,false,false]
  unless Binary.value (indexed t 1 false bits).2 == 1 &&
      (indexed t 2 true [true,false]).1 == bits do
    throw (IO.userError "exact-score binary indices")

/-! ### Binary generation of the cover window and the full row lists -/

#check CountProgram.Window.Scores.generate_eq
#check CountProgram.Window.Scores.generate_length
#check CountProgram.Window.Scores.partial_size
#check CountProgram.Window.Scores.generate_time
#check CountProgram.Window.mem_onArcs
#check CountProgram.Window.onArcs_le
#check CountProgram.Window.trimmed_counts
#check CountProgram.Window.trimmed_index
#check CountProgram.Window.Scores.measure_eq
#check CountProgram.Window.Scores.ordered_cost
#check CountProgram.Window.Catalog.generate_eq
#check CountProgram.Window.Catalog.outputs_eq
#check CountProgram.Window.Catalog.complete_eq
#check CountProgram.Window.Catalog.prepare_time
#check CountProgram.Window.Catalog.query_time
#print axioms Refinement.pts_refine
#print axioms CountProgram.Targets.scan_iff
#print axioms CountProgram.Targets.padded_size
#print axioms CountProgram.Distinct.subset
#print axioms CountProgram.Distinct.decode
#print axioms CountProgram.Distinct.pts_keep
#print axioms CountProgram.Window.Scores.decode_plus
#print axioms CountProgram.Window.Scores.equal_iff
#print axioms CountProgram.Window.Scores.decode_read
#print axioms CountProgram.Window.Scores.short_read
#print axioms CountProgram.Window.Scores.short_plus
#print axioms CountProgram.Window.Scores.short_size
#print axioms CountProgram.Window.Scores.pts_plus
#print axioms CountProgram.Window.Scores.pts_equal
#print axioms CountProgram.Window.Scores.pts_read
#print axioms CountProgram.Window.Scores.mem_support
#print axioms CountProgram.Window.Scores.scan_nodup
#print axioms CountProgram.Window.Scores.mem_advance
#print axioms CountProgram.Window.Scores.advance_extends
#print axioms CountProgram.Window.Scores.options_eq
#print axioms CountProgram.Window.Scores.scan_eq
#print axioms CountProgram.Window.Scores.generate_eq
#print axioms CountProgram.Window.Scores.generate_length
#print axioms CountProgram.Window.Scores.partial_length
#print axioms CountProgram.Window.Scores.partial_size
#print axioms CountProgram.Window.Scores.generate_size
#print axioms CountProgram.Window.Scores.pts_options
#print axioms CountProgram.Window.Scores.pts_advance
#print axioms CountProgram.Window.Scores.size_poly
#print axioms CountProgram.Window.Scores.generate_time
#print axioms CountProgram.Window.score_inside
#print axioms CountProgram.Window.mem_onArcs
#print axioms CountProgram.Window.onArcs_le
#print axioms CountProgram.Window.onArcs_subset
#print axioms CountProgram.Window.family_effective
#print axioms CountProgram.Window.trimmed_counts
#print axioms CountProgram.Window.trimmed_index
#print axioms CountProgram.Window.Scores.erase_eq
#print axioms CountProgram.Window.Scores.covered_eq
#print axioms CountProgram.Window.Scores.pts_input
#print axioms CountProgram.Window.Scores.measure_eq
#print axioms CountProgram.Window.Scores.input_poly
#print axioms CountProgram.Window.Scores.covered_cost
#print axioms CountProgram.Window.Scores.below_iff
#print axioms CountProgram.Window.Scores.arrange_eq
#print axioms CountProgram.Window.Scores.pts_arrange
#print axioms CountProgram.Window.Scores.ordered_eq
#print axioms CountProgram.Window.Scores.ordered_cost
#print axioms CountProgram.Window.Catalog.same_iff
#print axioms CountProgram.Window.Catalog.keys_eq
#print axioms CountProgram.Window.Catalog.generate_eq
#print axioms CountProgram.Window.Catalog.generate_length
#print axioms CountProgram.Window.Catalog.root_eq
#print axioms CountProgram.Window.Catalog.outputs_eq
#print axioms CountProgram.Window.Catalog.complete_eq
#print axioms CountProgram.Window.Catalog.pts_keys
#print axioms CountProgram.Window.Catalog.pts_expand
#print axioms CountProgram.Window.Catalog.generate_cost
#print axioms CountProgram.Window.Catalog.pts_test
#print axioms CountProgram.Window.Catalog.pts_finish
#print axioms CountProgram.Window.Catalog.request_size
#print axioms CountProgram.Window.Catalog.prepare_time
#print axioms CountProgram.Window.Catalog.query_time

example (s : CountProgram.Targets.Source) :
    (Scores.ordered s).map Scores.decode = (Catalog.windowOf s).sort (· ≤ ·) :=
  Scores.ordered_eq s

example (P : Poset) (v : Sheets.Weight (Fin P.code.N)) (zs : List ℤ) :
    (histogram (trimmed P v zs) []).map Binary.value =
      zs.map fun z => (family P v z).card := by
  rw [trimmed_counts]
  simp [decisions,PrefixRank.fiber_nil]

#eval show IO Unit from do
  unless (Scores.generate (0,[],[])).map Scores.decode == [0] do
    throw (IO.userError "empty signed window")
  unless Scores.equal ([true],[true,false]) ([],[]) do
    throw (IO.userError "padded cancellation")
  let w : CountProgram.Targets.Weights :=
    ([[false,true]],[[[true],[false,true,false]],[[],[false,true,true]]])
  let s : CountProgram.Targets.Source := (twoChainWindow,w)
  let zs : List Scores.Pair := [([],[false,true]),([],[]),([true],[true,true]),([true],[])]
  unless (Scores.ordered s).map Scores.decode == [(-2 : ℤ),0] do
    throw (IO.userError "noncover entries in the signed window")
  let d := Catalog.prepare (s,zs)
  unless d.2.2.length == 1 && (Catalog.root d.2.2).length == 96 do
    throw (IO.userError "two scores per state on the two-chain")
  unless (d.2.1.map fun f => (f.filter Prod.snd).length) == [48,48,48,0] do
    throw (IO.userError "repeated and absent binary scores")
  let p := trimmed twoChainWindow (CountProgram.Targets.signed 2 w) (zs.map Scores.decode)
  unless (histogram p []).map Binary.value == [1,1,1,0] do
    throw (IO.userError "two-chain cover histogram")

/-! ### Tranche 41. Full signed emission and raw binary queries (unverified) -/

#check Extrema.total_eq
#check CountProgram.Distinct.pts_keep
#check CountProgram.Postorder.emitAll_eq
#check CountProgram.Postorder.pts_emitAll
#check CountProgram.Window.Catalog.leafLine_eq
#check CountProgram.Window.Catalog.joinLine_eq
#check CountProgram.Window.Catalog.validRows
#check CountProgram.Window.Catalog.emitProgram_eq
#check CountProgram.Window.Catalog.pts_emitProgram
#check CountProgram.Window.Catalog.buildPacket_eq
#check CountProgram.Window.Catalog.counts_eq
#check CountProgram.Window.Catalog.cursor_spec
#check CountProgram.Window.Catalog.buildPacket_time
#check CountProgram.Window.Catalog.counts_time
#check CountProgram.Window.Catalog.cursor_time
#check CountProgram.Window.Catalog.spectrum_eq
#check CountProgram.Window.Catalog.spectrum_covers
#check CountProgram.Window.Catalog.spectrum_time
#check CountProgram.Window.Catalog.sizeWindow
#check CountProgram.Window.Catalog.sizeCounts_eq
#check CountProgram.Window.Catalog.sizeCursor_spec
#check CountProgram.Window.Catalog.sizeCounts_time
#check CountProgram.Window.Catalog.sizeCursor_time
#print axioms Binary.sum_words
#print axioms CountProgram.Targets.probes_eq
#print axioms CountProgram.Targets.pts_probes
#print axioms CountProgram.Postorder.writes_eq
#print axioms CountProgram.Postorder.pts_labelRows
#print axioms CountProgram.Postorder.pts_writes
#print axioms CountProgram.Postorder.emitAll_eq
#print axioms CountProgram.Postorder.pts_log
#print axioms CountProgram.Postorder.pts_emitAll
#print axioms CountProgram.Window.Catalog.Tip.totalWeight_eq
#print axioms CountProgram.Window.Catalog.Tip.matching_iff
#print axioms CountProgram.Window.Catalog.leafLine_eq
#print axioms CountProgram.Window.Catalog.pts_leafLine
#print axioms CountProgram.Window.Catalog.joinLine_eq
#print axioms CountProgram.Window.Catalog.pts_joinLine
#print axioms CountProgram.Window.Catalog.raw_cost
#print axioms CountProgram.Window.Catalog.fromRaw_eq
#print axioms CountProgram.Window.Catalog.rawPipeline
#print axioms CountProgram.Window.Catalog.pts_attach
#print axioms CountProgram.Window.Catalog.attach_time
#print axioms CountProgram.Window.Catalog.assemble
#print axioms CountProgram.Window.Catalog.row_code
#print axioms CountProgram.Window.Catalog.validRows
#print axioms CountProgram.Window.Catalog.emitProgram_eq
#print axioms CountProgram.Window.Catalog.pts_emitProgram
#print axioms CountProgram.Window.Catalog.buildPacket_eq
#print axioms CountProgram.Window.Catalog.counts_eq
#print axioms CountProgram.Window.Catalog.cursor_spec
#print axioms CountProgram.Window.Catalog.extent_eq
#print axioms CountProgram.Window.Catalog.buildPacket_time
#print axioms CountProgram.Window.Catalog.run_time
#print axioms CountProgram.Window.Catalog.counts_time
#print axioms CountProgram.Window.Catalog.cursor_time
#print axioms CountProgram.Window.Catalog.spectrum_eq
#print axioms CountProgram.Window.Catalog.spectrum_covers
#print axioms CountProgram.Window.Catalog.spectrum_time
#print axioms CountProgram.Window.Catalog.unitWeights_eq
#print axioms CountProgram.Window.Catalog.sizeLabel_eq
#print axioms CountProgram.Window.Catalog.pts_sizeRequest
#print axioms CountProgram.Window.Catalog.sizeWindow
#print axioms CountProgram.Window.Catalog.sizeCounts_eq
#print axioms CountProgram.Window.Catalog.sizeCursor_spec
#print axioms CountProgram.Window.Catalog.sizeCounts_time
#print axioms CountProgram.Window.Catalog.sizeCursor_time

example (M : CostModel) : PTS M Catalog.emitProgram ∧ Catalog.CorrectEmitter Catalog.emitProgram :=
  ⟨Catalog.pts_emitProgram,Catalog.emitProgram_eq⟩

example (q : Catalog.Request) :
    (Catalog.counts q []).map Binary.value =
      q.2.map fun z => (family q.1.1 (CountProgram.Targets.signed q.1.1.code.N q.1.2)
        (Scores.decode z)).card := by
  rw [Catalog.counts_eq]
  simp [decisions,PrefixRank.fiber_nil]

#eval show IO Unit from do
  let w : CountProgram.Targets.Weights :=
    ([[false,true]],[[[true],[false,true,false]],[[],[true]]])
  let s : CountProgram.Targets.Source := (twoChainWindow,w)
  let z : List Scores.Pair := [([],[false,true]),([],[]),([true],[true,true]),([true],[])]
  let q : Catalog.Request := (s,z)
  let p := Catalog.buildPacket q
  let reference := trimmed twoChainWindow (CountProgram.Targets.signed 2 w) (z.map Scores.decode)
  unless p == reference && p.2.2.1.length == 192 do
    throw (IO.userError "full packet differs from the recursive compiler")
  unless (Catalog.counts q [false,true]).map Binary.value == [1,0,1,0] &&
      (Catalog.counts q [true]).map Binary.value == [0,0,0,0] do
    throw (IO.userError "requested bins under a required cover or forbidden diagonal")
  let bits := [false,true,false,false]
  unless Binary.value (Catalog.cursor q (0,false,bits)).2 == 0 &&
      (Catalog.cursor q (2,true,[false,false])).1 == bits do
    throw (IO.userError "ranking and recovery in equal negative columns")
  unless Catalog.sizeCounts twoChainWindow [] == bySize twoChainWindow [] &&
      (Catalog.sizeCounts twoChainWindow [false,true]).map Binary.value == [0,1,0] &&
      (Catalog.sizeCursor twoChainWindow (1,true,[])).1 == bits do
    throw (IO.userError "size histogram and recovery with generated unit weights")
  let out := Catalog.spectrum (s,[])
  unless out.1.map Scores.decode == [(-2 : ℤ),0] && out.2.map Binary.value == [1,1] do
    throw (IO.userError "automatic signed spectrum")

#eval show IO Unit from do
  let empty : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  let s : CountProgram.Targets.Source := (empty,[],[])
  unless Catalog.sizeCounts empty [] == [[true]] do
    throw (IO.userError "empty order must have one subset of size zero")
  let out := Catalog.spectrum (s,[])
  unless out.1.map Scores.decode == [0] && out.2.map Binary.value == [1] do
    throw (IO.userError "empty spectrum")
  let state : State := ⟨[],[],[]⟩
  let key : Catalog.Key := (state,[],[])
  let child : Catalog.Sheet := (true,[],[],[key])
  let fork := Catalog.emitProgram (s,[child,child,(false,[],[],[key])])
  unless fork.length == 6 && fork.getD 4 [] == [([],3,1)] do
    throw (IO.userError "identical children must retain distinct addresses")
  let mag := List.replicate 101 false ++ [true]
  let x : Catalog.Named := ((state,mag,[]),2,3)
  let y : Catalog.Named := ((state,[],mag),4,5)
  unless Catalog.joinLine [] [] [] [x] [y] key == [([],2,4)] &&
      Catalog.joinLine [] [] [] [x] [x] key == [] do
    throw (IO.userError "signed fork cancellation")

end WindowAudit

section ExpressionProgramAudit
open HasseJump.Clique
open scoped Classical

/-! ### Tranche 42. Compiled extrema tables and private leaves (unverified) -/

#check Extrema.banks_sep
#check Slots.probe_ranked
#check Extrema.Program.orderLine_spec
#check Extrema.Program.unaryLine_spec
#check Extrema.Program.jointLine_spec
#check Extrema.Program.initial_spec
#check Extrema.Program.assemble_spec
#check Extrema.Program.assemble_bounds
#check Extrema.Program.bins_shape
#check Extrema.Program.full_reads
#check Extrema.Program.bin_ranked
#check Extrema.Program.bins_covers
#check Extrema.Program.report_correct
#check Extrema.Program.prepare_size
#check Extrema.Program.report_time
#check Slots.Packets.polynomial_eq
#check Slots.Packets.read_eq
#check Slots.Packets.queryGrid_eq
#check Slots.Packets.grid_size
#check Slots.Packets.grid_time

#print axioms Slots.probe_ranked
#print axioms Extrema.Program.IsSign.scale
#print axioms Extrema.Program.signedPair_spec
#print axioms Extrema.Program.orderLine_spec
#print axioms Extrema.Program.test_unit
#print axioms Extrema.Program.constant
#print axioms Extrema.Program.unaryLine_spec
#print axioms Extrema.Program.connect_unit
#print axioms Extrema.Program.joint_sign
#print axioms Extrema.Program.jointLine_spec
#print axioms Extrema.Program.paint_unit
#print axioms Extrema.Program.link_unit
#print axioms Extrema.Program.initial_spec
#print axioms Extrema.Program.table_rows
#print axioms Extrema.Program.assemble_spec
#print axioms Extrema.Program.layout_bound
#print axioms Extrema.Program.assemble_bounds
#print axioms Extrema.Program.bins_eq
#print axioms Extrema.Program.bins_shape
#print axioms Extrema.Program.pts_flags
#print axioms Extrema.Program.pts_bins
#print axioms Extrema.Program.full_reads
#print axioms Extrema.Program.prepare_card
#print axioms Extrema.Program.bin_ranked
#print axioms Extrema.Program.bins_ranked
#print axioms Extrema.Program.bins_covers
#print axioms Extrema.Program.positiveWord_iff
#print axioms Extrema.Program.pts_top
#print axioms Extrema.Program.pts_report
#print axioms Extrema.Program.top_ranked
#print axioms Extrema.Program.report_correct
#print axioms Extrema.Program.prepare_size
#print axioms Extrema.Program.poly_budget
#print axioms Extrema.Program.report_time
#print axioms Slots.Packets.pts_run
#print axioms Slots.Packets.polynomial_eq
#print axioms Slots.Packets.read_eq
#print axioms Slots.Packets.queryGrid_eq
#print axioms Slots.Packets.grid_size
#print axioms Slots.Packets.grid_time

example (P : Poset) {k : ℕ} (t : Term (Fin P.code.N) (Fin k))
    (h : t.Presents false (und (Covers P.code.rel))) :
    (Extrema.Program.report (Extrema.Program.prepare (orient P.code.rel t))).2 =
      jumpNumber P := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  exact (Extrema.Program.report_correct (P := P) (orient_correct h).1).2

example (M : CostModel) : PTS M Extrema.Program.report ∧ PTS M Slots.Packets.run :=
  ⟨Extrema.Program.pts_report,Slots.Packets.pts_run⟩

-- Evaluate numeric packets directly. The finite expression compiler uses
-- classical enumeration and is checked by its theorem statements above.
#eval show IO Unit from do
  let empty : Extrema.Program.Packet := (0,[],[(0,0)])
  let single : Extrema.Program.Packet := (1,[[(1,0)],[(2,0)]],[(1,0)])
  let chain : Extrema.Program.Packet := (3,[],[(1,0),(1,1),(1,1),(1,2)])
  let apart : Extrema.Program.Packet := (3,[],[(1,0)])
  let cancellation : Extrema.Program.Packet := (2,[[(0,0),(1,0)]],[(1,0),(0,1)])
  let check := fun q =>
    let out := Extrema.Program.report q
    (out.1.map Binary.value,out.2)
  unless check empty == ([1],0) && check single == ([1,0],0) &&
      check chain == ([1,2,1,0],0) && check apart == ([1,0,0,0],2) &&
      check cancellation == ([1,0,0],1) do
    throw (IO.userError "extrema packet degrees, polarity or highest occupied degree")
  unless Extrema.Program.top [[],[true,false],[false,false]] == 1 do
    throw (IO.userError "padded zero marked positive")

#eval show IO Unit from do
  let edge : Extrema.Program.Packet := (2,[],[(0,0),(0,1)])
  let star : Extrema.Program.Packet := (3,[],[(1,0),(1,1),(1,1)])
  let grid := Slots.Packets.run [[edge],[star]]
  unless Slots.extract 2 1 0 0 (Slots.Packets.read grid) == 1 &&
      Slots.extract 2 1 0 1 (Slots.Packets.read grid) == 0 do
    throw (IO.userError "private sink at a slot required empty")
  let other := Slots.Packets.run [[edge,star]]
  unless Slots.extract 2 0 1 0 (Slots.Packets.read other) == 0 &&
      Slots.extract 2 0 1 1 (Slots.Packets.read other) == 1 do
    throw (IO.userError "private source at a slot required occupied")

end ExpressionProgramAudit

section PackedAudit
open HasseJump.Clique

/-! ### Tranche 43. Binary extraction from prepared grids (unverified) -/

#check CountProgram.output_eq
#check Slots.Machine.relation_square
#check Slots.Machine.relation_advance
#check Slots.Machine.run_eq
#check CountWord.quotient_eq
#check CountWord.block_eq
#check Slots.Grid.endpoint_delta
#check Slots.Packed.denom_le
#check Slots.Packed.project_eq
#check Slots.Packed.weightWord_spec
#check Slots.Packed.numerator_spec
#check Slots.Packed.extractWord_eq
#check Slots.Packed.packed_eq
#check Slots.Packed.histogram_eq
#check Slots.Packed.prepare_size
#check Slots.Packed.histogram_time
#check Slots.Packed.readColumn_eq
#check Slots.Packed.column_time
#check Slots.Packed.reply_time
#check Slots.Packed.walk_time
#check Slots.Packed.optimal_time

#print axioms Slots.Machine.reply_value
#print axioms CountWord.Lift.raw
#print axioms CountWord.Lift.one
#print axioms CountWord.Lift.add
#print axioms CountWord.Lift.mul
#print axioms CountWord.Lift.neg
#print axioms CountWord.Lift.exact_value
#print axioms CountWord.Lift.total
#print axioms CountWord.Lift.product
#print axioms CountWord.total_length
#print axioms CountWord.product_length
#print axioms CountWord.pts_total
#print axioms CountWord.pts_product
#print axioms CountWord.block_length
#print axioms CountWord.pts_block
#print axioms CountWord.packed_lt
#print axioms CountWord.block_eq
#print axioms CountWord.quotient_length
#print axioms CountWord.quotient_eq
#print axioms CountWord.pts_quotient
#print axioms Slots.Grid.endpoint_delta
#print axioms Slots.Packed.nodes_injective
#print axioms Slots.Packed.squareRow_eq
#print axioms Slots.Packed.denom_pos
#print axioms Slots.Packed.denom_le
#print axioms Slots.Packed.baseWord_spec
#print axioms Slots.Packed.divisor_spec
#print axioms Slots.Packed.weightWord_spec
#print axioms Slots.Packed.pts_baseWord
#print axioms Slots.Packed.pts_divisor
#print axioms Slots.Packed.pts_weightWord
#print axioms Slots.Packed.count_small
#print axioms Slots.Packed.project_eq
#print axioms Slots.Packed.atBase_spec
#print axioms Slots.Packed.numerator_spec
#print axioms Slots.Packed.denominator_le
#print axioms Slots.Packed.extractWord_eq
#print axioms Slots.Packed.field_length
#print axioms Slots.Packed.prepare_card
#print axioms Slots.Packed.packed_eq
#print axioms Slots.Packed.field_eq
#print axioms Slots.Packed.histogram_eq
#print axioms Slots.Packed.pts_atBase
#print axioms Slots.Packed.pts_numerator
#print axioms Slots.Packed.pts_extractWord
#print axioms Slots.Packed.pts_packed
#print axioms Slots.Packed.pts_histogram
#print axioms Slots.Packed.prepare_size
#print axioms Slots.Packed.histogram_time
#print axioms Slots.Packed.pts_readColumn
#print axioms Slots.Packed.readColumn_eq
#print axioms Slots.Packed.column_time
#print axioms Slots.Packed.reply_time
#print axioms Slots.Packed.walk_time
#print axioms Slots.Packed.optimal_time

example (M : CostModel) :
    PTS M Slots.Packed.histogram ∧ PTS M Slots.Packed.readColumn :=
  ⟨Slots.Packed.pts_histogram,Slots.Packed.pts_readColumn⟩

example (P : Poset) {K : Type} [DecidableEq K] (t : Term (Fin P.code.N) K)
    (h : t.Presents true (Covers P.code.rel)) {j : ℕ} (hj : j ≤ P.code.N) (w : Binary.Word) :
    Binary.value (Slots.Packed.readColumn (Slots.Packed.column t j w)) =
      Slots.query t j ((Slots.questions (List.finRange P.code.N)).zip w).reverse := by
  rw [Slots.Packed.readColumn_eq h hj,Slots.Machine.reply_value h]

#eval show IO Unit from do
  let q := CountWord.quotient 6 [true,true,false] [true,true,true,true,false,false]
  unless q == [true,false,true,false,false,false] &&
      CountWord.quotient 0 [true] [] == [] &&
      CountWord.quotient 4 [true,false] [] == [false,false,false,false] do
    throw (IO.userError "quotient, zero numerator or zero length")
  let fields := Slots.Packed.fields 1 [true,false,true,true]
  unless fields.map Binary.value == [5,1] && fields.map List.length == [3,3] do
    throw (IO.userError "field boundary or high zero padding")

#eval show IO Unit from do
  let empty : Extrema.Program.Packet := (0,[],[(0,0)])
  let vertex : Extrema.Program.Packet := (1,[],[(1,0)])
  let edge : Extrema.Program.Packet := (2,[],[(0,0),(0,1)])
  let read := fun q => (Slots.Packed.histogram q).map Binary.value
  unless read (0,0,0,[[empty]]) == [1] && read (1,0,0,[]) == [0,0] do
    throw (IO.userError "empty carrier or conflict")
  unless read (1,1,0,[[vertex],[edge]]) == [1,0] &&
      read (1,0,1,[[vertex,edge]]) == [0,0] do
    throw (IO.userError "leading or constant endpoint with a private leaf")

end PackedAudit

section SyntaxAudit
open HasseJump.Clique

/-! ### Tranche 44. Generating the expressions and removing repeated links (unverified) -/

#check Slots.Syntax.prefix_disjoint
#check Slots.Syntax.dimension_eq
#check Slots.Syntax.star_code
#check Slots.Syntax.expand_eq
#check Slots.Syntax.expand_length
#check Slots.Syntax.requests_shape
#check Slots.Syntax.pts_requests
#check Slots.Syntax.clean_spec
#check Slots.Syntax.clean_correct
#check Slots.Syntax.Shadows.scan_term
#check Slots.Syntax.Shadows.normalize_eq
#check Slots.Syntax.Shadows.scan_size
#check Slots.Syntax.Shadows.pts_normalize
#check Slots.Syntax.responses_eq
#check Slots.Syntax.corner_best
#check Slots.Syntax.counts_eq
#check Slots.Syntax.reply_eq
#check Slots.Syntax.roundtrip
#check Slots.Syntax.optimal_correct
#check Slots.Syntax.counts_time
#check Slots.Syntax.walk_time
#check Slots.Syntax.optimal_time
#check Slots.Syntax.reduced_correct
#check Slots.Syntax.index_bounds

#print axioms Slots.Machine.pts_square
#print axioms Slots.Machine.pts_cell
#print axioms Slots.Packed.same_word
#print axioms Slots.probeLeaves_perm
#print axioms Slots.Syntax.encode_length
#print axioms Slots.Syntax.palette_lt
#print axioms Slots.Syntax.palette_injective
#print axioms Slots.Syntax.copiesCode_length
#print axioms Slots.Syntax.star_code
#print axioms Slots.probe_nodes
#print axioms Slots.Syntax.hit_iff
#print axioms Slots.Syntax.prefix_disjoint
#print axioms Slots.Syntax.dimension_eq
#print axioms Slots.Syntax.pts_hit
#print axioms Slots.Syntax.pts_dimension
#print axioms Slots.Syntax.amount_eq
#print axioms Slots.Syntax.expand_eq
#print axioms Slots.Syntax.expand_length
#print axioms Slots.Syntax.requests_shape
#print axioms Slots.Syntax.pts_copiesCode
#print axioms Slots.Syntax.pts_amount
#print axioms Slots.Syntax.pts_replace
#print axioms Slots.Syntax.pts_expand
#print axioms Slots.Syntax.pts_axis
#print axioms Slots.Syntax.pts_requests
#print axioms Slots.Syntax.responses_eq
#print axioms Slots.Syntax.expand_zero
#print axioms Slots.Syntax.corner_eq
#print axioms Slots.Syntax.corner_best
#print axioms Slots.Syntax.extract_eq
#print axioms Slots.Syntax.counts_eq
#print axioms Slots.Syntax.reply_length
#print axioms Slots.Syntax.reply_eq
#print axioms Slots.Syntax.walk_eq
#print axioms Slots.Syntax.roundtrip
#print axioms Slots.Syntax.optimal_correct
#print axioms Slots.Syntax.Within.of_pts
#print axioms Slots.Syntax.Within.pair
#print axioms Slots.Syntax.Within.comp
#print axioms Slots.Syntax.Within.post
#print axioms Slots.Syntax.Within.pre
#print axioms Slots.Syntax.Within.map
#print axioms Slots.Syntax.pts_corner
#print axioms Slots.Syntax.pts_extract
#print axioms Slots.Syntax.pts_read
#print axioms Slots.Syntax.responses_time
#print axioms Slots.Syntax.results_time
#print axioms Slots.Syntax.counts_time
#print axioms Slots.Syntax.reply_time
#print axioms Slots.Syntax.walk_size
#print axioms Slots.Syntax.walk_time
#print axioms Slots.Syntax.optimal_time
#print axioms Slots.Syntax.clean_nodes
#print axioms Slots.Syntax.clean_verts
#print axioms Slots.Syntax.clean_color
#print axioms Slots.Syntax.clean_valid
#print axioms Slots.Syntax.clean_spec
#print axioms Slots.Syntax.clean_correct
#print axioms Slots.Syntax.Shadows.Represents.repaint_eq
#print axioms Slots.Syntax.Shadows.Represents.insert_eq
#print axioms Slots.Syntax.Shadows.scan_term
#print axioms Slots.Syntax.Shadows.normalize_eq
#print axioms Slots.Syntax.Shadows.scan_size
#print axioms Slots.Syntax.Shadows.pts_repaint
#print axioms Slots.Syntax.Shadows.pts_insertPair
#print axioms Slots.Syntax.Shadows.pts_step
#print axioms Slots.Syntax.Shadows.pts_normalize
#print axioms Slots.Syntax.bins_unique
#print axioms Slots.Syntax.reduced_correct
#print axioms Slots.Syntax.reduced_time
#print axioms Slots.Syntax.index_bounds

example (M : CostModel) :
    PTS M Slots.Syntax.requests ∧ PTS M Slots.Syntax.Shadows.normalize :=
  ⟨Slots.Syntax.pts_requests,Slots.Syntax.Shadows.pts_normalize⟩

example {emit : Slots.Syntax.Emitter} (ok : Slots.Syntax.Compiles emit)
    (P : Poset) {k : ℕ} (t : Term (Fin P.code.N) (Fin k))
    (h : t.Presents true (Covers P.code.rel)) (arg w : Binary.Word) :
    Slots.Syntax.reply (Slots.Syntax.reduced emit) ((Slots.Syntax.source t,(true,0),true,arg),w) =
      Slots.Machine.reply t (Extrema.best t) w :=
  Slots.Syntax.reply_eq (Slots.Syntax.reduced_correct ok) h (true,0) (Nat.zero_le _) true arg w

#eval show IO Unit from do
  let s : Slots.Syntax.Source := (1,1,[(1,0,0)])
  let q := Slots.Syntax.requests (s,[true,false,true])
  let both : Slots.Syntax.Tape :=
    [(1,0,0),(1,1,0),(2,0,0),(4,0,1),(3,1,2),(1,1,0),(2,0,0),(4,1,0),(3,1,2)]
  unless q.1 == 3 && q.2.map List.length == [2,2] &&
      (q.2.getD 1 []).getD 1 [] == both do
    throw (IO.userError "slot directions, dimensions or excess prefix")
  let single : Extrema.Program.Packet := (1,[],[(1,0)])
  let edge : Extrema.Program.Packet := (2,[],[(0,0),(0,1)])
  let solve : Slots.Syntax.Solver := fun x =>
    Extrema.Program.bins (if x.2.length == 1 then single else edge)
  let get := fun w => (Slots.Syntax.counts solve (s,w)).map Binary.value
  unless get [] == [1,0] && get [false] == [1,0] && get [true] == [0,0] do
    throw (IO.userError "a free or occupied incoming slot at an isolated vertex")
  let empty : Slots.Syntax.Source := (1,0,[(0,0,0)])
  unless (Slots.Syntax.requests (empty,[true])).2 == [[[(0,0,0)]]] &&
      Slots.Syntax.walk solve (empty,(true,0),true,[]) == ([],[]) do
    throw (IO.userError "zero carrier")

#eval show IO Unit from do
  let pair : Slots.Syntax.Tape := [(1,0,0),(1,1,0),(2,0,0)]
  let old := pair ++ [(4,0,1)]
  let later : Slots.Syntax.Tape := [(3,0,2),(4,2,1)]
  let code := old ++ later ++ old ++ [(2,0,0)]
  let expected := pair ++ later ++ old ++ [(2,0,0)]
  unless Slots.Syntax.Shadows.normalize (3,code) == (3,expected) &&
      Slots.Syntax.Shadows.normalize (3,expected) == (3,expected) do
    throw (IO.userError "shadow pullback or leakage between siblings")
  unless Slots.Syntax.Shadows.normalize (0,[]) == (0,[]) do
    throw (IO.userError "empty instruction stream")

end SyntaxAudit

section CompilerAudit
open HasseJump.Clique

/-! ### Tranche 45. Numerical blocks and the postorder compiler (unverified) -/

#check Slots.Syntax.Compiler.number_presents
#check Slots.Syntax.Compiler.number_fresh
#check Slots.Syntax.Compiler.annotate_eq
#check Slots.Syntax.Compiler.pts_annotate
#check Slots.Syntax.Compiler.pinId_injective
#check Slots.Syntax.Compiler.rowCode_injective
#check Slots.Syntax.Compiler.sortedLine_spec
#check Slots.Syntax.Compiler.append_block
#check Slots.Syntax.Compiler.block_tags
#check Slots.Syntax.Compiler.atom_spec
#check Slots.Syntax.Compiler.finish_node
#check Slots.Syntax.Compiler.link_row
#check Slots.Syntax.Compiler.fork_row
#check Slots.Syntax.Compiler.run_term
#check Slots.Syntax.Compiler.read_labels
#check Slots.Syntax.Compiler.read_bin
#check Slots.Syntax.Compiler.bins_eq_prepare
#check Slots.Syntax.Compiler.compiles
#check Slots.Syntax.Compiler.correct
#check Slots.Syntax.Compiler.rules_bound
#check Slots.Syntax.Compiler.scan_limits
#check Slots.Syntax.Compiler.scan_size
#check Slots.Syntax.Compiler.run_size
#check Slots.Syntax.Compiler.emitter_size
#check Slots.Syntax.Compiler.step_time
#check Slots.Syntax.Compiler.scan_time
#check Slots.Syntax.Compiler.compiler_time
#check Slots.Syntax.Compiler.index_time

#print axioms Extrema.Program.single_bound
#print axioms Extrema.Program.pair_bound
#print axioms Extrema.Program.jointLine_bound
#print axioms Extrema.Program.size_of_bounds
#print axioms Slots.Syntax.Compiler.number_code
#print axioms Slots.Syntax.Compiler.number_verts
#print axioms Slots.Syntax.Compiler.number_color
#print axioms Slots.Syntax.Compiler.number_edge
#print axioms Slots.Syntax.Compiler.number_valid
#print axioms Slots.Syntax.Compiler.number_fresh
#print axioms Slots.Syntax.Compiler.number_presents
#print axioms Slots.Syntax.Compiler.mark_term
#print axioms Slots.Syntax.Compiler.annotate_eq
#print axioms Slots.Syntax.Compiler.listing_set
#print axioms Slots.Syntax.Compiler.listing_length
#print axioms Slots.Syntax.Compiler.pinId_injective
#print axioms Slots.Syntax.Compiler.rowCode_injective
#print axioms Slots.Syntax.Compiler.order_perm
#print axioms Slots.Syntax.Compiler.sortedLine_perm
#print axioms Slots.Syntax.Compiler.sortedLine_spec
#print axioms Slots.Syntax.Compiler.locate_eq
#print axioms Slots.Syntax.Compiler.append_block
#print axioms Slots.Syntax.Compiler.block_tags
#print axioms Slots.Syntax.Compiler.atom_spec
#print axioms Slots.Syntax.Compiler.ports_used
#print axioms Slots.Syntax.Compiler.used_union
#print axioms Slots.Syntax.Compiler.numbered_bound
#print axioms Slots.Syntax.Compiler.used_bound
#print axioms Slots.Syntax.Compiler.read_content
#print axioms Slots.Syntax.Compiler.finish_node
#print axioms Slots.Syntax.Compiler.Done.before
#print axioms Slots.Syntax.Compiler.atomic_row
#print axioms Slots.Syntax.Compiler.paint_row
#print axioms Slots.Syntax.Compiler.link_row
#print axioms Slots.Syntax.Compiler.fork_row
#print axioms Slots.Syntax.Compiler.run_term
#print axioms Slots.Syntax.Compiler.read_labels
#print axioms Slots.Syntax.Compiler.read_bin
#print axioms Slots.Syntax.Compiler.bins_eq_prepare
#print axioms Slots.Syntax.Compiler.compiles
#print axioms Slots.Syntax.Compiler.correct
#print axioms Slots.Syntax.Compiler.ports_bound
#print axioms Slots.Syntax.Compiler.order_bound
#print axioms Slots.Syntax.Compiler.joint_bound
#print axioms Slots.Syntax.Compiler.instructions_bound
#print axioms Slots.Syntax.Compiler.rules_bound
#print axioms Slots.Syntax.Compiler.StackFits.pop
#print axioms Slots.Syntax.Compiler.StackFits.atIndex
#print axioms Slots.Syntax.Compiler.limits_step
#print axioms Slots.Syntax.Compiler.scan_limits
#print axioms Slots.Syntax.Compiler.scan_size
#print axioms Slots.Syntax.Compiler.run_size
#print axioms Slots.Syntax.Compiler.pts_mark
#print axioms Slots.Syntax.Compiler.marking_size
#print axioms Slots.Syntax.Compiler.pts_annotate
#print axioms Slots.Syntax.Compiler.poly_workspace
#print axioms Slots.Syntax.Compiler.process_size
#print axioms Slots.Syntax.Compiler.pts_input
#print axioms Slots.Syntax.Compiler.emitter_size
#print axioms Slots.Syntax.Compiler.pts_request
#print axioms Slots.Syntax.Compiler.pts_commit
#print axioms Slots.Syntax.Compiler.step_time
#print axioms Slots.Syntax.Compiler.work_bound
#print axioms Slots.Syntax.Compiler.scan_time
#print axioms Slots.Syntax.Compiler.process_time
#print axioms Slots.Syntax.Compiler.compiler_time
#print axioms Slots.Syntax.Compiler.index_time

example : Slots.Syntax.Compiles Slots.Syntax.Compiler.emitter :=
  Slots.Syntax.Compiler.compiles

example (P : Poset) {k : ℕ} (t : Term (Fin P.code.N) (Fin k))
    (h : t.Presents true (Covers P.code.rel)) (arg w : Binary.Word) :
    Slots.Syntax.reply (Slots.Syntax.reduced Slots.Syntax.Compiler.emitter)
      ((Slots.Syntax.source t,(true,0),true,arg),w) = Slots.Machine.reply t (Extrema.best t) w :=
  Slots.Syntax.reply_eq Slots.Syntax.Compiler.correct h (true,0) (Nat.zero_le _) true arg w

#eval show IO Unit from do
  let nested : Slots.Syntax.Tape :=
    [(0,0,0),(1,0,0),(1,1,0),(2,0,0),(4,0,1),(3,0,1),(2,0,0)]
  unless Slots.Syntax.Compiler.annotate nested ==
      (2,[(false,0,0,0),(false,1,0,0),(true,1,1,0),(true,2,0,0),
          (true,4,0,1),(true,3,0,1),(false,2,0,0)]) do
    throw (IO.userError "bank propagation through unary nodes and an empty sibling")

-- A test fixture for one edge. This exercises the numerical driver
-- independently of the classical enumeration in Compiler.rules.
#eval show IO Unit from do
  let fixture : Slots.Syntax.Compiler.Rules := fun q =>
    let (n,m,(bank,op,i,_),l,r) := q.2
    if n != 2 then ([],[],[]) else
    if op == 1 && bank == (i == 1) then
      ([i],[[(m+1,m)],[(m+2,0)]],[(1,0)])
    else if op == 2 && l == (0,[0]) && r == (2,[1]) && m == 4 then
      ([0,1],[[(3,1)],[(6,0)]],[(1,0)])
    else if op == 4 && l == (4,[0,1]) && m == 6 then
      ([0,1],[[(1,6)],[(8,0)],[(3,8)],[(10,0)]],[(1,0),(3,1)])
    else ([],[],[])
  let edge := Slots.Syntax.Compiler.compile fixture (2,[(1,0,0),(1,1,0),(2,0,0),(4,0,1)])
  let empty := Slots.Syntax.Compiler.compile fixture (1,[(0,0,0)])
  unless edge.2.1.length == 10 && (Extrema.Program.bins edge).map Binary.value == [1,1,0] &&
      (Extrema.Program.bins empty).map Binary.value == [1] do
    throw (IO.userError "numerical offsets, root degrees or empty readout")

end CompilerAudit

section LocalRuleAudit
open HasseJump.Clique

/-! ### Tranche 46. Numerical enumeration and its cost (unverified) -/

#check Slots.Syntax.Compiler.catalogue_mem
#check Slots.Syntax.Compiler.rows_nd
#check Slots.Syntax.Compiler.dense_lookup
#check Slots.Syntax.Compiler.encode_mem
#check Slots.Syntax.Compiler.decode_mem
#check Slots.Syntax.Compiler.order_codes
#check Slots.Syntax.Compiler.order_perm
#check Slots.Syntax.Compiler.decode_code
#check Slots.Syntax.Compiler.jointWords_perm
#check Slots.Syntax.Compiler.fromWords_eq
#check Slots.Syntax.Compiler.sortedLine_congr
#check Slots.Syntax.Compiler.pts_sortedLine
#check Slots.Syntax.Compiler.supports_small
#check Slots.Syntax.Compiler.labelled_eq
#check Slots.Syntax.Compiler.assemble_eq
#check Slots.Syntax.Compiler.pts_assemble
#check Slots.Syntax.Compiler.power_allowance
#check Slots.Syntax.Compiler.pts_orders
#check Slots.Syntax.Compiler.pts_rows
#check Slots.Syntax.Compiler.LevelCost.compressRank
#check Slots.Syntax.Compiler.check_view
#check Slots.Syntax.Compiler.read_paint
#check Slots.Syntax.Compiler.pts_link
#check Slots.Syntax.Compiler.pts_contribution
#check Slots.Syntax.Compiler.pairScan_eq
#check Slots.Syntax.Compiler.pts_pairScan
#check Slots.Syntax.Compiler.dispatch_eq
#check Slots.Syntax.Compiler.pts_dispatch
#check Slots.Syntax.Compiler.generate_eq
#check Slots.Syntax.Compiler.pts_padded
#check Slots.Syntax.Compiler.rules_time
#check Slots.Syntax.Compiler.emission_time
#check Slots.Syntax.Compiler.indexing_time
#check Slots.Syntax.Compiler.evaluate_time
#check Slots.Syntax.Compiler.evaluate_covers
#check Slots.Syntax.Compiler.expression_fpt

#print axioms Slots.Syntax.Compiler.catalogue_nd
#print axioms Slots.Syntax.Compiler.rows_nd
#print axioms Slots.Syntax.Compiler.catalogue_mem
#print axioms Slots.Syntax.Compiler.rows_mem
#print axioms Slots.Syntax.Compiler.lower_map
#print axioms Slots.Syntax.Compiler.lower_rank
#print axioms Slots.Syntax.Compiler.dense_rank
#print axioms Slots.Syntax.Compiler.rank_lt_size
#print axioms Slots.Syntax.Compiler.lookup_map
#print axioms Slots.Syntax.Compiler.map_lookup
#print axioms Slots.Syntax.Compiler.dense_lookup
#print axioms Slots.Syntax.Compiler.token_mem
#print axioms Slots.Syntax.Compiler.token_set
#print axioms Slots.Syntax.Compiler.token_nd
#print axioms Slots.Syntax.Compiler.token_length
#print axioms Slots.Syntax.Compiler.digit_half
#print axioms Slots.Syntax.Compiler.digit_free
#print axioms Slots.Syntax.Compiler.encode_mem
#print axioms Slots.Syntax.Compiler.decode_mem
#print axioms Slots.Syntax.Compiler.order_codes
#print axioms Slots.Syntax.Compiler.decode_code
#print axioms Slots.Syntax.Compiler.pts_listing
#print axioms Slots.Syntax.Compiler.pts_pinId
#print axioms Slots.Syntax.Compiler.pts_tokens
#print axioms Slots.Syntax.Compiler.sortedLine_congr
#print axioms Slots.Syntax.Compiler.pts_sortedLine
#print axioms Slots.Syntax.Compiler.pts_support
#print axioms Slots.Syntax.Compiler.pts_palette
#print axioms Slots.Syntax.Compiler.pts_leftPins
#print axioms Slots.Syntax.Compiler.pts_rightPins
#print axioms Slots.Syntax.Compiler.pts_targetPins
#print axioms Slots.Syntax.Compiler.pts_union
#print axioms Slots.Syntax.Compiler.supports_small
#print axioms Slots.Syntax.Compiler.jointWords_codes
#print axioms Slots.Syntax.Compiler.jointWords_perm
#print axioms Slots.Syntax.Compiler.fromWords_eq
#print axioms Slots.Syntax.Compiler.labelled_eq
#print axioms Slots.Syntax.Compiler.assemble_eq
#print axioms Slots.Syntax.Compiler.pts_labelled
#print axioms Slots.Syntax.Compiler.pts_assemble
#print axioms Slots.Syntax.Compiler.power_allowance
#print axioms Slots.Syntax.Compiler.pts_orders
#print axioms Slots.Syntax.Compiler.pts_rows
#print axioms Slots.Syntax.Compiler.Check.run
#print axioms Slots.Syntax.Compiler.Check.branch
#print axioms Slots.Syntax.Compiler.Check.pull
#print axioms Slots.Syntax.Compiler.Check.equiv
#print axioms Slots.Syntax.Compiler.Check.both
#print axioms Slots.Syntax.Compiler.Check.either
#print axioms Slots.Syntax.Compiler.Check.neg
#print axioms Slots.Syntax.Compiler.Check.implies
#print axioms Slots.Syntax.Compiler.Check.iffTest
#print axioms Slots.Syntax.Compiler.Check.natEq
#print axioms Slots.Syntax.Compiler.Check.leq
#print axioms Slots.Syntax.Compiler.Check.pinEq
#print axioms Slots.Syntax.Compiler.Check.every
#print axioms Slots.Syntax.Compiler.Check.mem
#print axioms Slots.Syntax.Compiler.pts_lookup
#print axioms Slots.Syntax.Compiler.LevelCost.read
#print axioms Slots.Syntax.Compiler.LevelCost.pull
#print axioms Slots.Syntax.Compiler.LevelCost.values
#print axioms Slots.Syntax.Compiler.LevelCost.classes
#print axioms Slots.Syntax.Compiler.LevelCost.compressRank
#print axioms Slots.Syntax.Compiler.Readable.pull
#print axioms Slots.Syntax.Compiler.Readable.flag
#print axioms Slots.Syntax.Compiler.read_norm
#print axioms Slots.Syntax.Compiler.field_lookup
#print axioms Slots.Syntax.Compiler.read_row
#print axioms Slots.Syntax.Compiler.norm_supported
#print axioms Slots.Syntax.Compiler.check_view
#print axioms Slots.Syntax.Compiler.check_best
#print axioms Slots.Syntax.Compiler.check_ready
#print axioms Slots.Syntax.Compiler.pts_extreme
#print axioms Slots.Syntax.Compiler.pts_sources
#print axioms Slots.Syntax.Compiler.read_paint
#print axioms Slots.Syntax.Compiler.pts_atom
#print axioms Slots.Syntax.Compiler.pts_link
#print axioms Slots.Syntax.Compiler.check_same
#print axioms Slots.Syntax.Compiler.pts_recolour
#print axioms Slots.Syntax.Compiler.pts_contribution
#print axioms Slots.Syntax.Compiler.eachRow_eq
#print axioms Slots.Syntax.Compiler.pairScan_eq
#print axioms Slots.Syntax.Compiler.pts_card
#print axioms Slots.Syntax.Compiler.pts_eachRow
#print axioms Slots.Syntax.Compiler.pts_cross
#print axioms Slots.Syntax.Compiler.pts_pairScan
#print axioms Slots.Syntax.Compiler.dispatch_eq
#print axioms Slots.Syntax.Compiler.pts_dispatch
#print axioms Slots.Syntax.Compiler.generate_eq
#print axioms Slots.Syntax.Compiler.pts_padded
#print axioms HasseJump.Frontier.unpadPower
#print axioms Slots.Syntax.Compiler.rules_time
#print axioms Slots.Syntax.Compiler.emission_time
#print axioms Slots.Syntax.Compiler.indexing_time
#print axioms Slots.Syntax.Compiler.evaluate_time
#print axioms Slots.Syntax.Compiler.evaluate_eq
#print axioms Slots.Syntax.Compiler.evaluate_covers
#print axioms Slots.Syntax.Compiler.fpt_of_charge
#print axioms Slots.Syntax.Compiler.expression_fpt

example (M : CostModel) :
    Slots.Syntax.Within M (Slots.Syntax.charge Slots.Syntax.Compiler.allowance)
      Slots.Syntax.Compiler.rules :=
  Slots.Syntax.Compiler.rules_time

example : FPTComputable HasseTreedepth.Param.treeModel
    (Slots.Syntax.Compiler.byPalette fun q : Slots.Syntax.Query => q.1.1)
    (Slots.Syntax.walk (Slots.Syntax.reduced Slots.Syntax.Compiler.emitter)) :=
  (Slots.Syntax.Compiler.expression_fpt _).2.2.1

open Slots.Syntax.Compiler in
#eval show IO Unit from do
  unless catalogue 1 0 == [[]] && catalogue 2 0 == [[]] &&
      catalogue 1 2 == [[0,0],[0,1],[1,0]] &&
      (catalogue 1 4).length == 75 && (catalogue 2 4).length == 1200 do
    throw (IO.userError "dense joint ranks or free digits")
  unless rows 1 1 == [[0,0],[0,1],[1,0],[1,1]] && (rows 1 2).length == 24 do
    throw (IO.userError "degree and token ordering")

open Slots.Syntax.Compiler in
#eval show IO Unit from do
  let b := assemble 3 [[0],[2]] (fun _ => [(1,0)])
  unless b.1 == [[(3,4)],[(5,0)],[(5,6)],[(7,0)]] && b.2 == [(1,0),(3,2)] do
    throw (IO.userError "paired writes and tags with a nonempty prefix")
  let malformed := assemble 0 [[0]] (fun _ => [(9,8),(9,8)])
  unless malformed.1 == [[(0,0),(0,0)],[(2,0)]] do
    throw (IO.userError "saturated addresses and duplicate products")

end LocalRuleAudit

section OrientationAudit
open HasseJump.Clique.Slots.Syntax

/-! ### Tranche 47. Orienting a supplied undirected expression (unverified) -/

#check Compiler.encode_number
#check Orientation.index_injective
#check Orientation.paints_code
#check Orientation.links_code
#check Orientation.Displays.join
#check Orientation.Displays.transform
#check Orientation.Displays.paint
#check Orientation.Displays.outside_eq
#check Orientation.Displays.faces_eq
#check Orientation.Displays.cross_eq
#check Orientation.Displays.live_eq
#check Orientation.Displays.passes_eq
#check Orientation.annotate_named
#check Orientation.scan_term
#check Orientation.translate_eq
#check Orientation.directed_covers
#check Orientation.translate_length
#check Orientation.pts_emit
#check Orientation.advance_size
#check Orientation.scan_size
#check Orientation.pts_scan
#check Orientation.pts_translate
#check Orientation.report_eq
#check Orientation.conditioned_eq
#check Orientation.walk_correct
#check Orientation.rank_seek
#check Orientation.seek_rank
#check Orientation.first_correct
#check Orientation.vertices_eq
#check Orientation.exact_bumps
#check Orientation.vertices_correct
#check Orientation.rank_actual
#check Orientation.rerank
#check Orientation.same_list
#check Orientation.undirected_fpt

#print axioms Compiler.encode_number
#print axioms Compiler.number_code
#print axioms Compiler.number_verts
#print axioms Compiler.number_color
#print axioms Compiler.number_edge
#print axioms Compiler.number_valid
#print axioms Compiler.number_fresh
#print axioms Compiler.number_presents
#print axioms Orientation.pack_injective
#print axioms Orientation.widen_injective
#print axioms Orientation.index_injective
#print axioms Orientation.shades_eq
#print axioms Orientation.paints_code
#print axioms Orientation.links_code
#print axioms Orientation.change_eq
#print axioms Orientation.Displays.join
#print axioms Orientation.Displays.transform
#print axioms Orientation.Displays.paint
#print axioms Orientation.Displays.outside_eq
#print axioms Orientation.Displays.faces_eq
#print axioms Orientation.Displays.cross_eq
#print axioms Orientation.Displays.pairs_eq
#print axioms Orientation.Displays.live_eq
#print axioms Orientation.Displays.passes_eq
#print axioms Orientation.mark_named
#print axioms Orientation.annotate_named
#print axioms Orientation.scan_term
#print axioms Orientation.translate_eq
#print axioms Orientation.directed_covers
#print axioms Orientation.translate_length
#print axioms Orientation.pts_digit
#print axioms Orientation.pts_pack
#print axioms Orientation.pts_outside
#print axioms Orientation.pts_faces
#print axioms Orientation.pts_crosses
#print axioms Orientation.pts_live
#print axioms Orientation.pts_shades
#print axioms Orientation.pts_recolour
#print axioms Orientation.pts_connect
#print axioms Orientation.pts_passes
#print axioms Orientation.pts_advance
#print axioms Orientation.pts_emit
#print axioms Orientation.pts_step
#print axioms Orientation.mass_cons
#print axioms Orientation.repaint_size
#print axioms Orientation.advance_size
#print axioms Orientation.scan_size
#print axioms Orientation.poly_room
#print axioms Orientation.pts_scan
#print axioms Orientation.pts_translate
#print axioms Orientation.translated
#print axioms Orientation.translated_bits
#print axioms Orientation.report_eq
#print axioms Orientation.conditioned_eq
#print axioms Orientation.walk_correct
#print axioms Orientation.rank_seek
#print axioms Orientation.seek_rank
#print axioms Orientation.first_correct
#print axioms Orientation.pts_erase
#print axioms Orientation.report_time
#print axioms Orientation.conditioned_time
#print axioms Orientation.index_time
#print axioms Orientation.vertices_time
#print axioms Orientation.first_time
#print axioms Orientation.undirected_fpt
#print axioms Orientation.optimal_counts
#print axioms Orientation.vertices_eq
#print axioms Orientation.exact_bumps
#print axioms Orientation.vertices_correct
#print axioms Orientation.rank_actual
#print axioms Orientation.rerank
#print axioms Orientation.same_list

example (M : CostModel) : PTS M Orientation.translate := Orientation.pts_translate

example : FPTComputable HasseTreedepth.Param.treeModel
    (Compiler.byPalette fun q : Orientation.Data => q.2.1) Orientation.firstList :=
  (Orientation.undirected_fpt _).2.2.2.2

#eval show IO Unit from do
  let chain : PosetCode := ⟨2,fun i j => decide (i.val < j.val)⟩
  let tape : Tape := [(1,0,0),(1,1,1),(2,0,0),(4,0,1)]
  let out := Orientation.translate (chain,2,tape)
  unless out == (8,2,[(1,1,0),(1,6,1),(2,0,0),(4,1,6),
      (3,7,6),(3,5,4),(3,3,2),(3,1,0),(3,7,5),(3,6,4),(3,3,1),(3,2,0)]) do
    throw (IO.userError "chain orientation, order of passes or leaf names")
  let empty : PosetCode := ⟨0,fun _ _ => false⟩
  unless Orientation.translate (empty,1,[(0,0,0)]) == (4,0,[(0,0,0)]) do
    throw (IO.userError "empty presentation")

#eval show IO Unit from do
  let diamond : PosetCode := ⟨4,fun i j =>
    decide (i.val < j.val ∧ (i.val,j.val) ≠ (1,2))⟩
  let tape : Tape := [(1,0,0),(1,0,3),(2,0,0),(1,1,1),(1,1,2),(2,0,0),(2,0,0),(4,0,1)]
  let out := (Orientation.translate (diamond,2,tape)).2.2
  unless out.length == 30 && (out.filter fun o => o.1 == 4) == [(4,7,0),(4,1,7)] do
    throw (IO.userError "opposite orientations for vertices sharing a base colour")

end OrientationAudit

section ShortcutAudit
open HasseJump.Clique.Slots.Syntax

/-! ### Tranche 48. Strict paths and cover queries from a directed tape (unverified) -/

#check Orientation.pts_blocks
#check Shortcut.scan_arcs
#check Shortcut.edge_iff
#check Shortcut.matrix_path
#check Shortcut.matrix_rel
#check Shortcut.acyclic_iff
#check Shortcut.pts_matrix
#check Shortcut.pts_acyclic
#check Shortcut.code_injective
#check Shortcut.index_injective
#check Shortcut.contacts_eq
#check Shortcut.name_eq
#check Shortcut.decorate_eq
#check Shortcut.occupied_eq
#check Shortcut.assign_code
#check Shortcut.crosses_iff
#check Shortcut.connect_code
#check Shortcut.scan_term
#check Shortcut.translate_eq
#check Shortcut.translated
#check Shortcut.translate_length
#check Shortcut.pts_emit
#check Shortcut.pts_prepare
#check Shortcut.power_time
#check Shortcut.translate_time
#check Shortcut.report_eq
#check Shortcut.conditioned_eq
#check Shortcut.walk_correct
#check Shortcut.rank_seek
#check Shortcut.seek_rank
#check Shortcut.vertices_correct
#check Shortcut.first_correct
#check Shortcut.order_eq
#check Shortcut.same_walk
#check Shortcut.rank_actual
#check Shortcut.rerank
#check Shortcut.same_list
#check Shortcut.dag_fpt

#print axioms Orientation.pts_recode
#print axioms Orientation.pts_writeBlock
#print axioms Orientation.blocks_size
#print axioms Orientation.pts_blocks
#print axioms HasseJump.Clique.Dag.stage_idem
#print axioms Shortcut.scan_arcs
#print axioms Shortcut.edge_iff
#print axioms Shortcut.pts_record
#print axioms Shortcut.pts_arcs
#print axioms Shortcut.pts_edge
#print axioms Shortcut.matrix_path
#print axioms Shortcut.matrix_rel
#print axioms Shortcut.acyclic_iff
#print axioms Shortcut.pts_reachable
#print axioms Shortcut.pts_matrix
#print axioms Shortcut.pts_acyclic
#print axioms Shortcut.bits_length
#print axioms Shortcut.bits_lt
#print axioms Shortcut.tag_lt
#print axioms Shortcut.tag_injective
#print axioms Shortcut.bank
#print axioms Shortcut.code_injective
#print axioms Shortcut.index_injective
#print axioms Shortcut.readBits_eq
#print axioms Shortcut.contacts_eq
#print axioms Shortcut.name_eq
#print axioms Shortcut.decorate_eq
#print axioms Shortcut.pts_readBits
#print axioms Shortcut.pts_contacts
#print axioms Shortcut.pts_name
#print axioms Shortcut.pts_decorate
#print axioms Shortcut.witness_mem
#print axioms Shortcut.present_iff
#print axioms Shortcut.atVertex_eq
#print axioms Shortcut.occupied_eq
#print axioms Shortcut.assign_code
#print axioms Shortcut.crosses_iff
#print axioms Shortcut.connect_code
#print axioms Shortcut.connected
#print axioms Shortcut.scan_term
#print axioms Shortcut.translate_eq
#print axioms Shortcut.translated
#print axioms Shortcut.translate_length
#print axioms Shortcut.pts_atVertex
#print axioms Shortcut.pts_witness
#print axioms Shortcut.pts_occupied
#print axioms Shortcut.pts_reroute
#print axioms Shortcut.pts_crosses
#print axioms Shortcut.pts_connect
#print axioms Shortcut.pts_merge
#print axioms Shortcut.pts_rename
#print axioms Shortcut.pts_emit
#print axioms Shortcut.pts_prepare
#print axioms Shortcut.power_time
#print axioms Shortcut.translate_time
#print axioms Shortcut.power_allowance
#print axioms Shortcut.prepare_time
#print axioms Shortcut.translated_bits
#print axioms Shortcut.report_eq
#print axioms Shortcut.conditioned_eq
#print axioms Shortcut.walk_correct
#print axioms Shortcut.size_count
#print axioms Shortcut.rank_seek
#print axioms Shortcut.seek_rank
#print axioms Shortcut.optimal_counts
#print axioms Shortcut.vertices_correct
#print axioms Shortcut.first_correct
#print axioms Shortcut.order_eq
#print axioms Shortcut.walk_order
#print axioms Shortcut.same_walk
#print axioms Shortcut.vertices_eq
#print axioms Shortcut.rank_actual
#print axioms Shortcut.rerank
#print axioms Shortcut.same_list
#print axioms Shortcut.report_time
#print axioms Shortcut.conditioned_time
#print axioms Shortcut.index_time
#print axioms Shortcut.vertices_time
#print axioms Shortcut.first_time
#print axioms Shortcut.dag_fpt

example (M : CostModel) : Within M (fun q : Source => csize q + 4^q.1)
    Shortcut.translate := Shortcut.translate_time

example : FPTComputable HasseTreedepth.Param.treeModel
    (Compiler.byPalette fun q : Source => q.1) Shortcut.firstList :=
  (Shortcut.dag_fpt _).2.2.2.2

#eval show IO Unit from do
  let empty : Source := (1,0,[(0,0,0)])
  unless Shortcut.acyclic empty && Shortcut.translate empty == (12,0,[(0,1,0)]) do
    throw (IO.userError "empty DAG expression")
  let cycle : Source := (2,2,[(1,0,0),(1,1,1),(2,0,0),(4,0,1),(4,1,0)])
  if Shortcut.acyclic cycle then throw (IO.userError "missing nonempty diagonal path")
  let chain : Source := (3,3,[(1,0,0),(1,2,2),(2,0,0),(1,1,1),(2,0,0),(4,0,1),(4,1,2)])
  unless Shortcut.acyclic chain && rowsOf (Shortcut.matrix chain).lt ==
      [[false,true,true],[false,false,true],[false,false,false]] do
    throw (IO.userError "strict paths through a vertex outside the cut")

#eval show IO Unit from do
  let tape : Tape := [(1,0,0),(1,2,2),(2,0,0),(1,1,1),(2,0,0),(4,0,2),(4,0,1),(4,1,2)]
  let out := Shortcut.translate (3,3,tape)
  unless out == (576,3,[(1,1,0),(1,8,2),(2,0,0),(3,8,78),(3,1,36),(3,78,79),(3,36,37),
      (1,5,1),(2,0,0),(4,5,79),(4,37,5),(3,79,222),(3,5,111),(3,37,54),(3,222,223),
      (3,111,112),(3,54,55)]) do
    throw (IO.userError "shortcut deletion, bank tags or last-use order")
  unless out == Shortcut.translate (3,3,tape ++ [(4,0,2)]) do
    throw (IO.userError "a repeated input link changed the compiled tape")

end ShortcutAudit

section ThinMachineAudit

/-! ### Tranche 49. Thin-set queries and reply costs (unverified) -/

#check Thin.Grid.read_cell
#check Thin.Grid.read_column
#check Thin.Grid.present_iff
#check Thin.Grid.raw_injective
#check Thin.Grid.input_size
#check Thin.Grid.arc_iff
#check Thin.Grid.scan_eq
#check Thin.Grid.pts_build
#check SixCycle.Instance.edge_at
#check SixCycle.pigment_injective
#check SixCycle.Instance.windows_support
#check SixCycle.Instance.startCode_eq
#check SixCycle.Instance.colourCode_eq
#check Thin.Grid.ink_injective
#check Thin.Grid.times_eq
#check Thin.Grid.colours_eq
#check Clique.Sweep.tape_eq
#check Clique.Sweep.pts_tape
#check Thin.Grid.program_eq
#check Thin.Grid.program_length
#check Thin.Grid.program_presents
#check Thin.Grid.pts_query
#check Thin.Grid.maximum_eq
#check Thin.Grid.testValue_eq
#check Thin.Grid.leftOver_optimal
#check Thin.Grid.chooseAt_eq
#check Thin.Grid.word_eq
#check Thin.Grid.checkWord_eq
#check Thin.Grid.recover_word
#check Thin.Grid.testOrder_eq
#check Thin.Grid.pts_testValue
#check Thin.Grid.pts_word
#check Thin.Grid.pts_testOrder
#check Thin.Grid.volume_le
#check Thin.Grid.coded_size
#check Thin.Grid.runs_value
#check Thin.Grid.runs_word
#check Thin.Grid.runs_order
#check Thin.fast_of_value
#check Thin.fast_of_order
#check Thin.binary_lower
#check Thin.Directed.reconstruct
#check Thin.Directed.data_injective
#check Thin.Directed.pts_problem
#check Thin.Directed.report_value
#check Thin.Directed.first_optimal
#check Thin.Directed.volume_le
#check Thin.Directed.binary_lower
#check Thin.call_bound

#print axioms Thin.Grid.read_cell
#print axioms Thin.Grid.read_column
#print axioms Thin.Grid.present_iff
#print axioms Thin.Grid.raw_injective
#print axioms Thin.Grid.pts_raw
#print axioms Thin.Grid.input_size
#print axioms Thin.Grid.split_index
#print axioms Thin.Grid.core_lt
#print axioms Thin.Grid.core_injective
#print axioms Thin.Grid.labels_row
#print axioms Thin.Grid.labels_mark
#print axioms Thin.Grid.labels_local
#print axioms Thin.Grid.block_local
#print axioms Thin.Grid.core_test
#print axioms Thin.Grid.local_test
#print axioms Thin.Grid.side_local
#print axioms Thin.Grid.row_local
#print axioms Thin.Grid.set_local
#print axioms Thin.Grid.arc_iff
#print axioms Thin.Grid.scan_eq
#print axioms Thin.Grid.pts_arcBit
#print axioms Thin.Grid.pts_scan
#print axioms Thin.Grid.pts_build
#print axioms SixCycle.Instance.edge_at
#print axioms SixCycle.pigment_lt
#print axioms SixCycle.pigment_injective
#print axioms SixCycle.Instance.windows_support
#print axioms SixCycle.Instance.target_cover
#print axioms SixCycle.Instance.startCode_eq
#print axioms SixCycle.Instance.colourCode_eq
#print axioms Thin.Grid.name_lt
#print axioms Thin.Grid.name_injective
#print axioms Thin.Grid.ink_injective
#print axioms Thin.Grid.supports
#print axioms Thin.Grid.begins_eq
#print axioms Thin.Grid.reuse_eq
#print axioms Thin.Grid.times_eq
#print axioms Thin.Grid.colours_eq
#print axioms Clique.Sweep.tape_eq
#print axioms Clique.Sweep.pts_queue
#print axioms Clique.Sweep.pts_tape
#print axioms Thin.Grid.program_eq
#print axioms Thin.Grid.tree_spec
#print axioms Thin.Grid.program_length
#print axioms Thin.Grid.program_presents
#print axioms Thin.Grid.pts_target
#print axioms Thin.Grid.pts_times
#print axioms Thin.Grid.pts_colours
#print axioms Thin.Grid.pts_program
#print axioms Thin.Grid.pts_query
#print axioms Thin.Grid.maximum_eq
#print axioms Thin.Grid.answer_true
#print axioms Thin.Grid.testValue_eq
#print axioms Thin.Grid.mem_leftOver
#print axioms Thin.Grid.leftOver_optimal
#print axioms Thin.Grid.mem_candidates
#print axioms Thin.Grid.chooseAt_eq
#print axioms Thin.Grid.word_eq
#print axioms Thin.Grid.checkWord_eq
#print axioms Thin.Grid.recover_word
#print axioms Thin.Grid.testOrder_eq
#print axioms Thin.Grid.pts_testValue
#print axioms Thin.Grid.pts_letters
#print axioms Thin.Grid.pts_checkWord
#print axioms Thin.Grid.pts_word
#print axioms Thin.Grid.pts_testOrder
#print axioms Thin.Grid.vertices_le
#print axioms Thin.Grid.volume_le
#print axioms Thin.Grid.coded_size
#print axioms Thin.Grid.runs_read
#print axioms Thin.Grid.runs_value
#print axioms Thin.Grid.runs_word
#print axioms Thin.Grid.runs_order
#print axioms Thin.fast_of_value
#print axioms Thin.fast_of_order
#print axioms Thin.lower_of_size
#print axioms Thin.binary_lower
#print axioms Thin.Directed.reconstruct
#print axioms Thin.Directed.matrix_eq
#print axioms Thin.Directed.data_injective
#print axioms Thin.Directed.pts_mk
#print axioms Thin.Directed.pts_problem
#print axioms Thin.Directed.report_value
#print axioms Thin.Directed.first_optimal
#print axioms Thin.Directed.volume_le
#print axioms Thin.Directed.lower_of_le
#print axioms Thin.Directed.binary_lower
#print axioms Thin.size_bound
#print axioms Thin.call_bound

example (d : Bool) : PTS treeModel (fun x : Thin.Grid => x.query d) :=
  Thin.Grid.pts_query d

example {M : CostModel} (lower : ¬ SixCycle.BinaryTime M Thin.Grid.answer Thin.Grid.size Thin.Grid.q)
    (d : Bool) :
    (¬ SixCycle.BinaryTime M Thin.value (Thin.volume (d := d)) Thin.width) ∧
      ∀ solve : Thin.Query d → List ℕ, Thin.Optimal solve →
        ¬ SixCycle.BinaryTime M solve Thin.volume Thin.width :=
  (Thin.binary_lower lower d).1

example (lower : ¬ SixCycle.BinaryTime treeModel Thin.Grid.answer Thin.Grid.size Thin.Grid.q) :
    Thin.Directed.Excluded treeModel csize :=
  (Thin.Directed.binary_lower lower).2

#eval show IO Unit from do
  let yes : Thin.Grid := ⟨0,0,fun _ _ => none⟩
  let no : Thin.Grid := ⟨0,1,fun _ _ => none⟩
  unless yes.program == [(0,0,0),(3,2,0),(1,2,1),(2,0,0),
      (3,1,0),(1,1,0),(2,0,0),(4,1,2)] && yes.program == no.program do
    throw (IO.userError "zero-row thin sweep")
  unless yes.testValue 0 && yes.testOrder [0,1] && !no.testValue 0 && !no.testOrder [0,1] do
    throw (IO.userError "zero rows with and without an empty set")
  let g : Thin.RawGrid := (2,2,[[2,0],[1,0]])
  unless Thin.Grid.letters g [7,8,11,12] == [1,1] &&
      Thin.Grid.letters g [5,6,7,8,11,12] == [0,1] do
    throw (IO.userError "first surviving demand and free row")

#eval show IO Unit from do
  let yes : Thin.Grid := ⟨1,1,fun _ _ => some 0⟩
  let no : Thin.Grid := ⟨1,1,fun _ _ => none⟩
  let good := [2,3,18,19,14,15,20,21,16,17,6,7,22,23,24,25,0,1,10,11,12,13,8,9,26,27,28,29,4,5]
  let bad := [2,3,8,18,19,14,15,34,35,30,31,20,21,16,17,36,37,32,33,6,7,4,5,26,27,22,23,28,29,
    24,25,0,1,10,11,12,13,9]
  unless yes.build.raw == (5,[(0,4),(1,2),(1,3),(3,0),(4,2)]) &&
      yes.program.length == 126 && no.program.length == 162 do
    throw (IO.userError "thin arc scan and expression lengths")
  unless yes.testValue 14 && yes.testOrder good && !no.testValue 19 && !no.testOrder bad do
    throw (IO.userError "present cell and missing cell")
  let b : Thin.Directed := ⟨yes.query true⟩
  unless b.data.2.2 == (yes.query false).val.2.2 &&
      rowsOf (Clique.Slots.Syntax.Shortcut.matrix b.data).lt == rowsOf yes.build.target.lt do
    throw (IO.userError "directed tape without a supplied matrix")

end ThinMachineAudit

section BagOutputAudit

/-! ### Tranche 50. Returning a tree of bags and supplying a path (unverified) -/

#check Frontier.build_regions
#check Frontier.accepted_regions
#check Frontier.BagTree.look_root
#check Frontier.BagTree.path_of_mem
#check Frontier.BagTree.Home.root
#check Frontier.BagTree.home_tip
#check Frontier.BagTree.home_join
#check Frontier.BagTree.home_child
#check Frontier.BagTree.coverage
#check Frontier.BagTree.size_of_fits
#check Frontier.BagTree.Valid.treewidth
#check Frontier.BagTree.CoversRegion.symmetrize
#check Frontier.BagTree.mem_fork
#check Frontier.BagTree.fold_write
#check Frontier.BagTree.read_write
#check Frontier.BagTree.read_iff
#check Frontier.BagTree.look_number
#check Frontier.BagTree.width_le
#check Frontier.BagTree.write_length
#check Frontier.Transfer.Traversal.record_postorder
#check Frontier.Transfer.Traversal.decompose_eq
#check Frontier.Transfer.Traversal.decompose_valid
#check Frontier.Transfer.Traversal.decompose_read
#check Frontier.Transfer.Traversal.decompose_bounds
#check Frontier.Transfer.Traversal.pts_bagWidth
#check Frontier.Transfer.Traversal.pts_bagReport
#check Frontier.Transfer.Traversal.bagReport_time
#check Frontier.Transfer.Traversal.decompose_time
#check Frontier.Transfer.Traversal.fpt_decompose
#check Frontier.BagTree.record_at
#check Frontier.BagTree.Valid.row_bound
#check Frontier.BagTree.Valid.tape_bound
#check Frontier.Transfer.Traversal.decompose_size
#check Frontier.Transfer.Traversal.decompose_spec
#check Thin.exclude_call
#check Thin.Grid.source_path_bound
#check Thin.Grid.source_width
#check Thin.Grid.target_width
#check Thin.Grid.testFeedback_eq
#check Thin.Grid.pts_testFeedback
#check Thin.Grid.runs_dfvs
#check Thin.Grid.source_size
#check Thin.feedback_lower
#check PathBags.width_le
#check PathBags.row_length
#check PathBags.mem_row
#check PathBags.Valid.path
#check PathBags.emit_eq
#check PathBags.emit_valid
#check PathBags.emit_bound
#check PathBags.pts_emit
#check Thin.Grid.endsAt_eq
#check Thin.Grid.stops_eq
#check Thin.Grid.bags_valid
#check Thin.Grid.bags_width
#check Thin.Grid.bags_length
#check Thin.Grid.target_pathwidth
#check Thin.Grid.pts_stops
#check Thin.Grid.pts_bags
#check Thin.Grid.pts_plain
#check Thin.Grid.pts_withPath
#check Thin.Grid.path_size
#check Thin.width_lower
#check Thin.plain_lower
#check Thin.path_parameter
#check Thin.supplied_lower
#check Thin.common_lower
#check Sheets.sound_of_regions
#check Sheets.build_sound
#check Sheets.accepted_sound
#check Sheets.selected_regions
#check Sheets.selected_sound
#check Intervals.bagAt_card
#check Intervals.path_of_bags
#check Intervals.path
#check SixCycle.Instance.stopCode_eq
#check SixCycle.Instance.window_start_le
#check Thin.Grid.pts_start
#check Thin.Grid.cap
#check Thin.fast_of_call
#check Thin.Grid.runs_call
#check Thin.Grid.runs_value_on
#check Thin.Grid.runs_order_on
#check Thin.Grid.order_size
#check Thin.Grid.runs_read

#print axioms Frontier.build_regions
#print axioms Frontier.accepted_regions
#print axioms Frontier.BagTree.look_root
#print axioms Frontier.BagTree.path_of_mem
#print axioms Frontier.BagTree.Home.root
#print axioms Frontier.BagTree.home_tip
#print axioms Frontier.BagTree.home_join
#print axioms Frontier.BagTree.home_child
#print axioms Frontier.BagTree.coverage
#print axioms Frontier.BagTree.size_of_fits
#print axioms Frontier.BagTree.Valid.treewidth
#print axioms Frontier.BagTree.CoversRegion.symmetrize
#print axioms Frontier.BagTree.mem_fork
#print axioms Frontier.BagTree.fold_write
#print axioms Frontier.BagTree.read_write
#print axioms Frontier.BagTree.read_iff
#print axioms Frontier.BagTree.look_number
#print axioms Frontier.BagTree.width_le
#print axioms Frontier.BagTree.write_length
#print axioms Frontier.Transfer.Traversal.record_postorder
#print axioms Frontier.Transfer.Traversal.decompose_eq
#print axioms Frontier.Transfer.Traversal.decompose_valid
#print axioms Frontier.Transfer.Traversal.decompose_read
#print axioms Frontier.Transfer.Traversal.decompose_bounds
#print axioms Frontier.Transfer.Traversal.pts_bagWidth
#print axioms Frontier.Transfer.Traversal.pts_bagReport
#print axioms Frontier.Transfer.Traversal.bagReport_time
#print axioms Frontier.Transfer.Traversal.decompose_time
#print axioms Frontier.Transfer.Traversal.fpt_decompose
#print axioms Frontier.BagTree.record_at
#print axioms Frontier.BagTree.Valid.row_bound
#print axioms Frontier.BagTree.Valid.tape_bound
#print axioms Frontier.Transfer.Traversal.decompose_size
#print axioms Frontier.Transfer.Traversal.decompose_spec
#print axioms Thin.exclude_call
#print axioms Thin.Grid.source_path_bound
#print axioms Thin.Grid.source_width
#print axioms Thin.Grid.target_width
#print axioms Thin.Grid.testFeedback_eq
#print axioms Thin.Grid.pts_testFeedback
#print axioms Thin.Grid.runs_dfvs
#print axioms Thin.Grid.source_size
#print axioms Thin.feedback_lower
#print axioms PathBags.width_le
#print axioms PathBags.row_length
#print axioms PathBags.mem_row
#print axioms PathBags.Valid.path
#print axioms PathBags.emit_eq
#print axioms PathBags.emit_valid
#print axioms PathBags.emit_bound
#print axioms PathBags.pts_emit
#print axioms Thin.Grid.endsAt_eq
#print axioms Thin.Grid.stops_eq
#print axioms Thin.Grid.bags_valid
#print axioms Thin.Grid.bags_width
#print axioms Thin.Grid.bags_length
#print axioms Thin.Grid.target_pathwidth
#print axioms Thin.Grid.pts_stops
#print axioms Thin.Grid.pts_bags
#print axioms Thin.Grid.pts_plain
#print axioms Thin.Grid.pts_withPath
#print axioms Thin.Grid.path_size
#print axioms Thin.width_lower
#print axioms Thin.plain_lower
#print axioms Thin.path_parameter
#print axioms Thin.supplied_lower
#print axioms Thin.common_lower
#print axioms Sheets.sound_of_regions
#print axioms Sheets.selected_regions
#print axioms Intervals.bagAt_card
#print axioms Intervals.path_of_bags
#print axioms SixCycle.Instance.stopCode_eq
#print axioms SixCycle.Instance.window_start_le
#print axioms Thin.Grid.pts_start
#print axioms Thin.Grid.cap
#print axioms Thin.fast_of_call
#print axioms Thin.Grid.runs_call
#print axioms Thin.Grid.runs_value_on
#print axioms Thin.Grid.runs_order_on
#print axioms Thin.Grid.order_size

open HasseJump.Frontier.Transfer.Traversal

example : FPTComputable treeModel jumpProblem decompose := fpt_decompose treeModel

example (P : Poset) :
    let a := decompose P
    ∃ T : Frontier.BagTree (Fin P.code.N),
      Frontier.BagTree.Valid (HasseAdj P.code.rel) T a.2.1 ∧
      a.2.2 = Frontier.BagTree.write Fin.val T ∧
      Frontier.BagTree.read a.2.2 = some (Frontier.BagTree.number Fin.val T) :=
  (decompose_spec P).2.2.2.2

example {M : CostModel} (hard : ¬ SixCycle.BinaryTime M Thin.Grid.answer Thin.Grid.size Thin.Grid.q) :
    ¬ SixCycle.BinaryTime M SixCycle.jumpValue (fun p => p.val.code.N)
      (fun p => treewidth (HasseAdj p.val.code.rel)) :=
  (SixCycle.binary_lower (Thin.feedback_lower hard).1).1

example (hard : ¬ SixCycle.BinaryTime treeModel Thin.Grid.answer Thin.Grid.size Thin.Grid.q) :
    Thin.WidthExcluded treeModel Thin.pathOrder csize Thin.supplied :=
  (Thin.supplied_lower hard).1

#eval show IO Unit from do
  let empty : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  unless decompose empty == (0,0,[(true,[])]) &&
      decompose twoChainWindow == (0,1,[(true,[0,1])]) do
    throw (IO.userError "tree decomposition of empty order or two-chain")
  let tape : Frontier.BagTree.Tape :=
    [(true,[0,1,2]),(true,[2,3,4,5,6]),(false,[0,1,2,3,4])]
  match Frontier.BagTree.read tape with
  | some (.fork b (.tip l) (.tip r)) =>
    unless b == [0,1,2,3,4] && l == [0,1,2] && r == [2,3,4,5,6] &&
        Frontier.BagTree.width tape == 4 do
      throw (IO.userError "bag order or width")
  | _ => throw (IO.userError "postorder decomposition")
  unless (Frontier.BagTree.read [(false,[])]).isNone &&
      (Frontier.BagTree.read [(true,[]),(true,[])]).isNone do
    throw (IO.userError "invalid postorder stack")

#eval show IO Unit from do
  let z : Thin.Grid := ⟨0,0,fun _ _ => none⟩
  let bad : Thin.Grid := ⟨0,1,fun _ _ => none⟩
  unless z.bags == [[0,1]] && z.bags == bad.bags && z.testFeedback 0 && !bad.testFeedback 0 do
    throw (IO.userError "zero-row paths and quota")
  let yes : Thin.Grid := ⟨1,1,fun _ _ => some 0⟩
  let no : Thin.Grid := ⟨1,1,fun _ _ => none⟩
  unless yes.bags.length == 5 && no.bags.length == 7 &&
      PathBags.width yes.bags == 13 && PathBags.width no.bags == 13 &&
      yes.testFeedback 0 && !no.testFeedback 1 do
    throw (IO.userError "width of supplied path or feedback test")

end BagOutputAudit

section SolutionAudit

#check Frontier.BagTree.indices
#check Frontier.BagTree.indices_map
#check Frontier.BagTree.indices_iff
#check Frontier.BagTree.restore
#check Frontier.BagTree.restore_number
#check Frontier.BagTree.restore_iff
#check Frontier.BagTree.readFin
#check Frontier.BagTree.readFin_iff
#check Frontier.BagTree.write_injective
#check Frontier.BagTree.look_off
#check Frontier.BagTree.homeBit
#check Frontier.BagTree.homeBit_iff
#check Frontier.BagTree.rowsBit
#check Frontier.BagTree.rowsBit_iff
#check Frontier.BagTree.validBit
#check Frontier.BagTree.validBit_iff
#check Frontier.BagTree.checkAt
#check Frontier.BagTree.checkAt_iff
#check Frontier.BagTree.checkTape
#check Frontier.BagTree.checkTape_iff
#check Frontier.BagTree.checkAt_width
#check Frontier.BagTree.checkTape_treewidth
#check Frontier.Transfer.Traversal.seek_le_success
#check Frontier.Transfer.Traversal.probeAt
#check Frontier.Transfer.Traversal.probeAt_guess
#check Frontier.Transfer.Traversal.guess_le_probe
#check Frontier.Transfer.Traversal.firstBit
#check Frontier.Transfer.Traversal.firstBit_iff
#check Frontier.Transfer.Traversal.bagsBit
#check Frontier.Transfer.Traversal.bagsBit_iff
#check Frontier.Transfer.Traversal.reportBit
#check Frontier.Transfer.Traversal.reportBit_iff
#check Frontier.Transfer.Traversal.reportBit_bounds
#check Frontier.Transfer.Traversal.width_of_match
#check Frontier.Transfer.Traversal.decompose_checked
#check Frontier.Transfer.Traversal.extensionBit
#check Frontier.Transfer.Traversal.extensionBit_iff
#check Frontier.Transfer.Traversal.witnessBit
#check Frontier.Transfer.Traversal.witnessBit_iff
#check Frontier.Transfer.Traversal.jumpResult_value
#check Frontier.Transfer.Traversal.witnessBit_lower
#check Frontier.Transfer.Traversal.optimal_value
#check Frontier.Transfer.Traversal.optimal_witness_iff
#check Frontier.Transfer.Traversal.jumpResult_checked
#check Frontier.Transfer.Traversal.Solution
#check Frontier.Transfer.Traversal.solution
#check Frontier.Transfer.Traversal.solutionBit
#check Frontier.Transfer.Traversal.solutionBit_iff
#check Frontier.Transfer.Traversal.solution_checked
#check Frontier.Transfer.Traversal.solutionBit_bounds
#check Frontier.Transfer.Traversal.solutionBit_optimal
#check Frontier.Transfer.Traversal.solution_spec
#check Frontier.Transfer.Traversal.witnessBit_size
#check Frontier.Transfer.Traversal.reportBit_size
#check Frontier.Transfer.Traversal.solutionBit_size
#check Frontier.Transfer.Traversal.solution_time
#check Frontier.Transfer.Traversal.solution_bound
#check Frontier.Transfer.Traversal.fpt_solution
#check Frontier.Transfer.Traversal.pts_report
#check Frontier.Transfer.Traversal.minimumJumps_size
#check Frontier.Transfer.Traversal.WitnessRows.avoids
#check Frontier.Transfer.Traversal.WitnessRows.avoids_iff
#check Frontier.Transfer.Traversal.WitnessRows.coversAll
#check Frontier.Transfer.Traversal.WitnessRows.coversAll_iff
#check Frontier.Transfer.Traversal.WitnessRows.ordered
#check Frontier.Transfer.Traversal.WitnessRows.ordered_iff
#check Frontier.Transfer.Traversal.WitnessRows.report_count
#check Frontier.Transfer.Traversal.WitnessRows.inspectList
#check Frontier.Transfer.Traversal.WitnessRows.inspectList_eq
#check Frontier.Transfer.Traversal.WitnessRows.pts_avoids
#check Frontier.Transfer.Traversal.WitnessRows.pts_coversAll
#check Frontier.Transfer.Traversal.WitnessRows.pts_ordered
#check Frontier.Transfer.Traversal.WitnessRows.pts_inspectList
#check Frontier.Transfer.Traversal.pts_witnessBit
#check Frontier.Transfer.Traversal.solution_sizePoly
#check Frontier.Transfer.Traversal.review_time
#check Frontier.Transfer.Traversal.optimalBit
#check Frontier.Transfer.Traversal.optimalBit_iff
#check Frontier.Transfer.Traversal.optimalBit_time
#check Frontier.Transfer.Traversal.firstBit_time

#print axioms Frontier.BagTree.indices
#print axioms Frontier.BagTree.indices_map
#print axioms Frontier.BagTree.indices_iff
#print axioms Frontier.BagTree.restore
#print axioms Frontier.BagTree.restore_number
#print axioms Frontier.BagTree.restore_iff
#print axioms Frontier.BagTree.readFin
#print axioms Frontier.BagTree.readFin_iff
#print axioms Frontier.BagTree.write_injective
#print axioms Frontier.BagTree.look_off
#print axioms Frontier.BagTree.homeBit
#print axioms Frontier.BagTree.homeBit_iff
#print axioms Frontier.BagTree.rowsBit
#print axioms Frontier.BagTree.rowsBit_iff
#print axioms Frontier.BagTree.validBit
#print axioms Frontier.BagTree.validBit_iff
#print axioms Frontier.BagTree.checkAt
#print axioms Frontier.BagTree.checkAt_iff
#print axioms Frontier.BagTree.checkTape
#print axioms Frontier.BagTree.checkTape_iff
#print axioms Frontier.BagTree.checkAt_width
#print axioms Frontier.BagTree.checkTape_treewidth
#print axioms Frontier.Transfer.Traversal.seek_le_success
#print axioms Frontier.Transfer.Traversal.probeAt
#print axioms Frontier.Transfer.Traversal.probeAt_guess
#print axioms Frontier.Transfer.Traversal.guess_le_probe
#print axioms Frontier.Transfer.Traversal.firstBit
#print axioms Frontier.Transfer.Traversal.firstBit_iff
#print axioms Frontier.Transfer.Traversal.bagsBit
#print axioms Frontier.Transfer.Traversal.bagsBit_iff
#print axioms Frontier.Transfer.Traversal.reportBit
#print axioms Frontier.Transfer.Traversal.reportBit_iff
#print axioms Frontier.Transfer.Traversal.reportBit_bounds
#print axioms Frontier.Transfer.Traversal.width_of_match
#print axioms Frontier.Transfer.Traversal.decompose_checked
#print axioms Frontier.Transfer.Traversal.extensionBit
#print axioms Frontier.Transfer.Traversal.extensionBit_iff
#print axioms Frontier.Transfer.Traversal.witnessBit
#print axioms Frontier.Transfer.Traversal.witnessBit_iff
#print axioms Frontier.Transfer.Traversal.jumpResult_value
#print axioms Frontier.Transfer.Traversal.witnessBit_lower
#print axioms Frontier.Transfer.Traversal.optimal_value
#print axioms Frontier.Transfer.Traversal.optimal_witness_iff
#print axioms Frontier.Transfer.Traversal.jumpResult_checked
#print axioms Frontier.Transfer.Traversal.Solution
#print axioms Frontier.Transfer.Traversal.solution
#print axioms Frontier.Transfer.Traversal.solutionBit
#print axioms Frontier.Transfer.Traversal.solutionBit_iff
#print axioms Frontier.Transfer.Traversal.solution_checked
#print axioms Frontier.Transfer.Traversal.solutionBit_bounds
#print axioms Frontier.Transfer.Traversal.solutionBit_optimal
#print axioms Frontier.Transfer.Traversal.solution_spec
#print axioms Frontier.Transfer.Traversal.witnessBit_size
#print axioms Frontier.Transfer.Traversal.reportBit_size
#print axioms Frontier.Transfer.Traversal.solutionBit_size
#print axioms Frontier.Transfer.Traversal.solution_time
#print axioms Frontier.Transfer.Traversal.solution_bound
#print axioms Frontier.Transfer.Traversal.fpt_solution
#print axioms Frontier.Transfer.Traversal.pts_report
#print axioms Frontier.Transfer.Traversal.minimumJumps_size
#print axioms Frontier.Transfer.Traversal.WitnessRows.avoids
#print axioms Frontier.Transfer.Traversal.WitnessRows.avoids_iff
#print axioms Frontier.Transfer.Traversal.WitnessRows.coversAll
#print axioms Frontier.Transfer.Traversal.WitnessRows.coversAll_iff
#print axioms Frontier.Transfer.Traversal.WitnessRows.ordered
#print axioms Frontier.Transfer.Traversal.WitnessRows.ordered_iff
#print axioms Frontier.Transfer.Traversal.WitnessRows.report_count
#print axioms Frontier.Transfer.Traversal.WitnessRows.inspectList
#print axioms Frontier.Transfer.Traversal.WitnessRows.inspectList_eq
#print axioms Frontier.Transfer.Traversal.WitnessRows.pts_avoids
#print axioms Frontier.Transfer.Traversal.WitnessRows.pts_coversAll
#print axioms Frontier.Transfer.Traversal.WitnessRows.pts_ordered
#print axioms Frontier.Transfer.Traversal.WitnessRows.pts_inspectList
#print axioms Frontier.Transfer.Traversal.pts_witnessBit
#print axioms Frontier.Transfer.Traversal.solution_sizePoly
#print axioms Frontier.Transfer.Traversal.review_time
#print axioms Frontier.Transfer.Traversal.optimalBit
#print axioms Frontier.Transfer.Traversal.optimalBit_iff
#print axioms Frontier.Transfer.Traversal.optimalBit_time
#print axioms Frontier.Transfer.Traversal.firstBit_time

open HasseJump.Frontier.Transfer.Traversal

example : FPTComputable treeModel jumpProblem solution := fpt_solution treeModel

example (P : Poset) (s : Solution) (h : solutionBit P s = true) :
    let n := P.code.N
    csize s ≤ (2*n+1)*(n*n+n+4) + n*n + 6*n + 10 :=
  solutionBit_size P h

example (P : Poset) (s : Solution) (h : solutionBit P s = true) :
    s.1.1 = (solution P).1.1 ↔
      ∃ v ∈ minJumpExts (R := P.code.rel) univ,
        s.1.2 = v.map Fin.val ∧ s.1.1 = jumps (R := P.code.rel) v :=
  solutionBit_optimal P h

#eval show IO Unit from do
  let s := solution twoChainWindow
  unless solutionBit twoChainWindow s && s == ((0,[0,1]),(0,1,[(true,[0,1])])) &&
      !reportBit twoChainWindow (1,1,[(true,[0,1])]) &&
      !witnessBit twoChainWindow (1,[0,1]) do
    throw (IO.userError "paired output, first successful guess or jump count")

end SolutionAudit

#check HasseJump.WeightedCNF.JumpReduction.question_size
#print axioms HasseJump.WeightedCNF.JumpReduction.question_size
#check HasseJump.WeightedCNF.JumpReduction.answer_bits
#print axioms HasseJump.WeightedCNF.JumpReduction.answer_bits
#check HasseJump.WeightedCNF.JumpReduction.reply_time
#print axioms HasseJump.WeightedCNF.JumpReduction.reply_time
#check HasseJump.WeightedCNF.JumpReduction.transcript
#print axioms HasseJump.WeightedCNF.JumpReduction.transcript
#check HasseJump.WeightedCNF.JumpReduction.fpt
#print axioms HasseJump.WeightedCNF.JumpReduction.fpt

section BagScanAudit

#check Frontier.BagTree.Stack
#check Frontier.BagTree.advance
#check Frontier.BagTree.reduceTape
#check Frontier.BagTree.singleRoot
#check Frontier.BagTree.summarize
#check Frontier.BagTree.reduceTape_write
#check Frontier.BagTree.singleRoot_iff
#check Frontier.BagTree.reduceTape_length
#check Frontier.BagTree.reduceTape_size
#check Frontier.BagTree.pts_reduceTape
#check Frontier.BagTree.pts_singleRoot
#check Frontier.BagTree.Signal
#check Frontier.BagTree.tipSignal
#check Frontier.BagTree.joinSignal
#check Frontier.BagTree.signal
#check Frontier.BagTree.connected
#check Frontier.BagTree.connected_iff
#check Frontier.BagTree.inRange
#check Frontier.BagTree.inRange_iff
#check Frontier.BagTree.record_or_empty
#check Frontier.BagTree.cleanRows
#check Frontier.BagTree.cleanRows_iff
#check Frontier.BagTree.covered
#check Frontier.BagTree.covered_iff
#check Frontier.BagTree.pts_inRange
#check Frontier.BagTree.pts_cleanRows
#check Frontier.BagTree.pts_covered
#check Frontier.BagTree.leafAt
#check Frontier.BagTree.forkAt
#check Frontier.BagTree.scan
#check Frontier.BagTree.shapeBit
#check Frontier.BagTree.shapeBit_iff
#check Frontier.BagTree.allConnected
#check Frontier.BagTree.scan_write
#check Frontier.BagTree.allConnected_iff
#check Frontier.BagTree.signal_size
#check Frontier.BagTree.scan_size
#check Frontier.BagTree.pts_leafAt
#check Frontier.BagTree.pts_forkAt
#check Frontier.BagTree.pts_scan
#check Frontier.BagTree.pts_shapeBit
#check Frontier.BagTree.pts_allConnected
#check Frontier.BagTree.shape_range_iff
#check Frontier.BagTree.inspect
#check Frontier.BagTree.inspect_iff
#check Frontier.BagTree.inspectWidth
#check Frontier.BagTree.inspectWidth_eq
#check Frontier.BagTree.pts_inspect
#check Frontier.BagTree.pts_inspectWidth
#check Frontier.BagTree.within
#check Frontier.BagTree.within_iff
#check Frontier.BagTree.pts_within
#check Frontier.Transfer.Traversal.pts_bagsBit
#check Frontier.Transfer.Traversal.matchReport
#check Frontier.Transfer.Traversal.matchReport_eq
#check Frontier.Transfer.Traversal.assess
#check Frontier.Transfer.Traversal.verdict
#check Frontier.Transfer.Traversal.verdict_eq
#check Frontier.Transfer.Traversal.verdict_optimal_iff
#check Frontier.Transfer.Traversal.verdict_solution
#check Frontier.Transfer.Traversal.pts_matchReport
#check Frontier.Transfer.Traversal.pts_assess
#check Frontier.Transfer.Traversal.reportBit_time
#check Frontier.Transfer.Traversal.solutionBit_time
#check Frontier.Transfer.Traversal.verdict_time
#check Frontier.complete
#check Frontier.Exact.Zone
#check Frontier.Exact.split
#check Frontier.Exact.schedule
#check Frontier.Exact.binary_iff
#check Frontier.Exact.short_iff
#check Frontier.BagTree.shortBit
#check Frontier.BagTree.pts_shortBit
#check Frontier.BagTree.shortBit_size
#check Frontier.BagTree.shortBit_iff
#check Frontier.BagTree.attained
#check Frontier.BagTree.treewidth_le_iff
#check Frontier.Transfer.Traversal.reportBit_attained
#check Frontier.Transfer.Traversal.least_report_width
#check Frontier.Transfer.Traversal.joint_attainment
#check Frontier.Transfer.Traversal.least_pair
#check Frontier.BagTree.enlarge
#check Frontier.BagTree.enlarge_length
#check Frontier.BagTree.enlarge_valid
#check Frontier.BagTree.enlarge_exact
#check Frontier.BagTree.longest
#check Frontier.BagTree.raise_width
#check Frontier.Transfer.Traversal.bagsBit_upper
#check Frontier.Transfer.Traversal.bagsBit_exists
#check Frontier.Transfer.Traversal.report_widths

#print axioms Frontier.BagTree.Stack
#print axioms Frontier.BagTree.advance
#print axioms Frontier.BagTree.reduceTape
#print axioms Frontier.BagTree.singleRoot
#print axioms Frontier.BagTree.summarize
#print axioms Frontier.BagTree.reduceTape_write
#print axioms Frontier.BagTree.singleRoot_iff
#print axioms Frontier.BagTree.reduceTape_length
#print axioms Frontier.BagTree.reduceTape_size
#print axioms Frontier.BagTree.pts_reduceTape
#print axioms Frontier.BagTree.pts_singleRoot
#print axioms Frontier.BagTree.Signal
#print axioms Frontier.BagTree.tipSignal
#print axioms Frontier.BagTree.joinSignal
#print axioms Frontier.BagTree.signal
#print axioms Frontier.BagTree.connected
#print axioms Frontier.BagTree.connected_iff
#print axioms Frontier.BagTree.inRange
#print axioms Frontier.BagTree.inRange_iff
#print axioms Frontier.BagTree.record_or_empty
#print axioms Frontier.BagTree.cleanRows
#print axioms Frontier.BagTree.cleanRows_iff
#print axioms Frontier.BagTree.covered
#print axioms Frontier.BagTree.covered_iff
#print axioms Frontier.BagTree.pts_inRange
#print axioms Frontier.BagTree.pts_cleanRows
#print axioms Frontier.BagTree.pts_covered
#print axioms Frontier.BagTree.leafAt
#print axioms Frontier.BagTree.forkAt
#print axioms Frontier.BagTree.scan
#print axioms Frontier.BagTree.shapeBit
#print axioms Frontier.BagTree.shapeBit_iff
#print axioms Frontier.BagTree.allConnected
#print axioms Frontier.BagTree.scan_write
#print axioms Frontier.BagTree.allConnected_iff
#print axioms Frontier.BagTree.signal_size
#print axioms Frontier.BagTree.scan_size
#print axioms Frontier.BagTree.pts_leafAt
#print axioms Frontier.BagTree.pts_forkAt
#print axioms Frontier.BagTree.pts_scan
#print axioms Frontier.BagTree.pts_shapeBit
#print axioms Frontier.BagTree.pts_allConnected
#print axioms Frontier.BagTree.shape_range_iff
#print axioms Frontier.BagTree.inspect
#print axioms Frontier.BagTree.inspect_iff
#print axioms Frontier.BagTree.inspectWidth
#print axioms Frontier.BagTree.inspectWidth_eq
#print axioms Frontier.BagTree.pts_inspect
#print axioms Frontier.BagTree.pts_inspectWidth
#print axioms Frontier.BagTree.within
#print axioms Frontier.BagTree.within_iff
#print axioms Frontier.BagTree.pts_within
#print axioms Frontier.Transfer.Traversal.pts_bagsBit
#print axioms Frontier.Transfer.Traversal.matchReport
#print axioms Frontier.Transfer.Traversal.matchReport_eq
#print axioms Frontier.Transfer.Traversal.assess
#print axioms Frontier.Transfer.Traversal.verdict
#print axioms Frontier.Transfer.Traversal.verdict_eq
#print axioms Frontier.Transfer.Traversal.verdict_optimal_iff
#print axioms Frontier.Transfer.Traversal.verdict_solution
#print axioms Frontier.Transfer.Traversal.pts_matchReport
#print axioms Frontier.Transfer.Traversal.pts_assess
#print axioms Frontier.Transfer.Traversal.reportBit_time
#print axioms Frontier.Transfer.Traversal.solutionBit_time
#print axioms Frontier.Transfer.Traversal.verdict_time
#print axioms Frontier.complete
#print axioms Frontier.Exact.Zone
#print axioms Frontier.Exact.split
#print axioms Frontier.Exact.schedule
#print axioms Frontier.Exact.binary_iff
#print axioms Frontier.Exact.short_iff
#print axioms Frontier.BagTree.shortBit
#print axioms Frontier.BagTree.pts_shortBit
#print axioms Frontier.BagTree.shortBit_size
#print axioms Frontier.BagTree.shortBit_iff
#print axioms Frontier.BagTree.attained
#print axioms Frontier.BagTree.treewidth_le_iff
#print axioms Frontier.Transfer.Traversal.reportBit_attained
#print axioms Frontier.Transfer.Traversal.least_report_width
#print axioms Frontier.Transfer.Traversal.joint_attainment
#print axioms Frontier.Transfer.Traversal.least_pair
#print axioms Frontier.BagTree.enlarge
#print axioms Frontier.BagTree.enlarge_length
#print axioms Frontier.BagTree.enlarge_valid
#print axioms Frontier.BagTree.enlarge_exact
#print axioms Frontier.BagTree.longest
#print axioms Frontier.BagTree.raise_width
#print axioms Frontier.Transfer.Traversal.bagsBit_upper
#print axioms Frontier.Transfer.Traversal.bagsBit_exists
#print axioms Frontier.Transfer.Traversal.report_widths

open HasseJump.Frontier.Transfer.Traversal

example : PTS treeModel fun x : Poset × ℕ × Frontier.BagTree.Tape =>
    bagsBit x.1 x.2.1 x.2.2 := pts_bagsBit

example (P : Poset) (k : ℕ) :
    treewidth (HasseAdj P.code.rel) ≤ k ↔
      ∃ w, Frontier.BagTree.shortBit P k w = true :=
  Frontier.BagTree.treewidth_le_iff P k

example (P : Poset) :
    IsLeast {p : ℕ × ℕ | ∃ s : Solution, solutionBit P s = true ∧ p = (s.1.1,s.2.2.1)}
      ((jumpResult P).1,treewidth (HasseAdj P.code.rel)) :=
  least_pair P

#eval show IO Unit from do
  let w : Frontier.BagTree.Tape :=
    [(true,[0,1]),(true,[0]),(false,[0]),(true,[]),(false,[])]
  unless Frontier.BagTree.shortBit twoChainWindow 1 w &&
      !Frontier.BagTree.shortBit twoChainWindow 0 w &&
      verdict twoChainWindow ((0,[0,1]),(0,1,w)) == (true,true) &&
      verdict twoChainWindow ((0,[0,1]),(1,1,w)) == (false,false) do
    throw (IO.userError "five-record tree and the first successful guess")

end BagScanAudit

section ResidueAndCircuitAudit
open HasseJump.Clique.Verifier.Sparse

#check AnchorOrder.residue
#check AnchorOrder.returned
#check AnchorOrder.Replies
#check AnchorOrder.residue_lt
#check AnchorOrder.residue_zero
#check AnchorOrder.replies_size
#check WeightedCNF.ResiduePlan
#check WeightedCNF.ResiduePlan.precompose
#check WeightedCNF.ResiduePlan.transcript_size
#check WeightedCNF.ResiduePlan.replies_time
#check WeightedCNF.ResiduePlan.fpt
#check Ledger.Dominated
#check Ledger.dominated_literal
#check Ledger.Dominated.map
#check Ledger.Dominated.prod
#check Ledger.layout
#check Ledger.layout_length
#check Ledger.coeff
#check Ledger.coeff_pos
#check Ledger.mem_layout
#check Ledger.Dominated.covers
#check Ledger.Dominated.expand
#check Ledger.coeff_prod
#check Ledger.prod_layout
#check Circuit.Writer
#check Circuit.Works
#check Circuit.emit_spec
#check Circuit.one_cell
#check Circuit.sum_lines
#check Circuit.wire
#check Circuit.read_sum
#check Circuit.guardBits
#check Circuit.guard_length
#check Circuit.guard_eq
#check Circuit.choices
#check Circuit.literal
#check Circuit.literal_works
#check Circuit.gather
#check Circuit.transfer
#check Circuit.Works.transfer
#check Circuit.crossLine
#check Circuit.cross
#check Circuit.Works.cross
#check Circuit.Directory
#check Circuit.Packet
#check Circuit.selectCells
#check Circuit.ask
#check Circuit.index
#check Circuit.ask_length
#check Circuit.matrix
#check Circuit.fork
#check Circuit.compile
#check Circuit.compile_works
#check Circuit.directory
#check Circuit.prepare
#check Circuit.root_eq
#check Circuit.ask_eq
#check Circuit.columns
#check Circuit.columns_eq
#check Circuit.columns_spec
#check Circuit.answers_spec
#check Circuit.inverse
#check Circuit.pts_selectCells
#check Circuit.pts_relative
#check Circuit.pts_ask
#check Circuit.pts_columns
#check Circuit.Request
#check Circuit.pts_index
#check Circuit.Growth
#check Circuit.Growth.append
#check Circuit.Limits
#check Circuit.Limits.weaken
#check Circuit.emit_growth
#check Circuit.singles
#check Circuit.literal_limits
#check Circuit.Limits.transfer
#check Circuit.Limits.cross
#check Circuit.pair_rows
#check Circuit.scale
#check Circuit.capacity
#check Circuit.row_bound
#check Circuit.compile_limits
#check Circuit.instructions
#check Circuit.budget
#check Circuit.directory_size
#check Circuit.packet_size
#check Circuit.report
#check Circuit.pts_report
#check Circuit.top_eq
#check Circuit.report_spec
#check Circuit.After
#check Circuit.after_packet
#check Circuit.columns_time
#check Circuit.report_time
#check Circuit.index_time
#check Circuit.After.compose

#print axioms AnchorOrder.residue
#print axioms AnchorOrder.returned
#print axioms AnchorOrder.Replies
#print axioms AnchorOrder.residue_lt
#print axioms AnchorOrder.residue_zero
#print axioms AnchorOrder.replies_size
#print axioms WeightedCNF.ResiduePlan
#print axioms WeightedCNF.ResiduePlan.precompose
#print axioms WeightedCNF.ResiduePlan.transcript_size
#print axioms WeightedCNF.ResiduePlan.replies_time
#print axioms WeightedCNF.ResiduePlan.fpt
#print axioms Ledger.Dominated
#print axioms Ledger.dominated_literal
#print axioms Ledger.Dominated.map
#print axioms Ledger.Dominated.prod
#print axioms Ledger.layout
#print axioms Ledger.layout_length
#print axioms Ledger.coeff
#print axioms Ledger.coeff_pos
#print axioms Ledger.mem_layout
#print axioms Ledger.Dominated.covers
#print axioms Ledger.Dominated.expand
#print axioms Ledger.coeff_prod
#print axioms Ledger.prod_layout
#print axioms Circuit.Writer
#print axioms Circuit.Works
#print axioms Circuit.emit_spec
#print axioms Circuit.one_cell
#print axioms Circuit.sum_lines
#print axioms Circuit.wire
#print axioms Circuit.read_sum
#print axioms Circuit.guardBits
#print axioms Circuit.guard_length
#print axioms Circuit.guard_eq
#print axioms Circuit.choices
#print axioms Circuit.literal
#print axioms Circuit.literal_works
#print axioms Circuit.gather
#print axioms Circuit.transfer
#print axioms Circuit.Works.transfer
#print axioms Circuit.crossLine
#print axioms Circuit.cross
#print axioms Circuit.Works.cross
#print axioms Circuit.Directory
#print axioms Circuit.Packet
#print axioms Circuit.selectCells
#print axioms Circuit.ask
#print axioms Circuit.index
#print axioms Circuit.ask_length
#print axioms Circuit.matrix
#print axioms Circuit.fork
#print axioms Circuit.compile
#print axioms Circuit.compile_works
#print axioms Circuit.directory
#print axioms Circuit.prepare
#print axioms Circuit.root_eq
#print axioms Circuit.ask_eq
#print axioms Circuit.columns
#print axioms Circuit.columns_eq
#print axioms Circuit.columns_spec
#print axioms Circuit.answers_spec
#print axioms Circuit.inverse
#print axioms Circuit.pts_selectCells
#print axioms Circuit.pts_relative
#print axioms Circuit.pts_ask
#print axioms Circuit.pts_columns
#print axioms Circuit.Request
#print axioms Circuit.pts_index
#print axioms Circuit.Growth
#print axioms Circuit.Growth.append
#print axioms Circuit.Limits
#print axioms Circuit.Limits.weaken
#print axioms Circuit.emit_growth
#print axioms Circuit.singles
#print axioms Circuit.literal_limits
#print axioms Circuit.Limits.transfer
#print axioms Circuit.Limits.cross
#print axioms Circuit.pair_rows
#print axioms Circuit.scale
#print axioms Circuit.capacity
#print axioms Circuit.row_bound
#print axioms Circuit.compile_limits
#print axioms Circuit.instructions
#print axioms Circuit.budget
#print axioms Circuit.directory_size
#print axioms Circuit.packet_size
#print axioms Circuit.report
#print axioms Circuit.pts_report
#print axioms Circuit.top_eq
#print axioms Circuit.report_spec
#print axioms Circuit.After
#print axioms Circuit.after_packet
#print axioms Circuit.columns_time
#print axioms Circuit.report_time
#print axioms Circuit.index_time
#print axioms Circuit.After.compose

example (P : WeightedCNF.Problem) (r : WeightedCNF.ResiduePlan treeModel P)
    (h : FPTComputable treeModel AnchorOrder.divFour.toParameterized AnchorOrder.residue) :
    FPTComputable treeModel P.base P.value := r.fpt h

example (l : List AnchorOrder.PrimeQuery) :
    csize (l.map AnchorOrder.returned) ≤ 2 * csize l := AnchorOrder.replies_size l

example {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
    (ks : List K) (all : ∀ i, i ∈ ks) (t : Clique.Term V K) (valid : t.Valid) :
    csize (Circuit.prepare ks t) ≤
      Circuit.budget (Fintype.card K) (Fintype.card V) t.nodes ks.length :=
  Circuit.packet_size all valid

example : PTS treeModel fun x : Circuit.Request =>
    Circuit.index x.1 x.2.1 x.2.2.1 x.2.2.2 := Circuit.pts_index

open HasseJump.CountProgram.Guarded in
#eval show IO Unit from do
  let a := storePair [] (mark (Circuit.guardBits 0 [false]) [(1,1)])
  let b := storePair a (mark (Circuit.guardBits 0 [true]) [(1,1)])
  let p := storePair b (mark [] [(2,1),(4,1)])
  let q : Circuit.Packet := (1,p,[(6,true,1),(2,false,0)])
  unless (Circuit.columns q [] [1,0,1]).map Binary.value == [2,0,2] &&
      Binary.value (Circuit.ask q 1 [false]) == 1 &&
      Binary.value (Circuit.ask q 1 [true]) == 1 &&
      Binary.value (Circuit.ask q 1 [true,false]) == 0 &&
      Binary.value (Circuit.index q 1 false [true]).2 == 1 &&
      (Circuit.index q 1 true [true]).1 == [true] do
    throw (IO.userError "masked sum, stable names, overlong prefix or inverse walk")
  let empty : Circuit.Packet := (0,[],[(1,true,0)])
  unless (Circuit.report empty 0).1.map Binary.value == [1] &&
      (Circuit.report empty 0).2 == 0 &&
      Binary.value (Circuit.ask empty 0 [false]) == 0 do
    throw (IO.userError "zero questions")

end ResidueAndCircuitAudit

section TernaryWidthAudit
open HasseJump.Frontier.Transfer.Traversal

#check Frontier.BagTree.CoversRegion.tip
#check Frontier.BagTree.CoversRegion.fork
#check Frontier.BagTree.together
#check Frontier.Exact.insideRows
#check Frontier.Exact.homes
#check Frontier.Exact.induced
#check Frontier.Exact.regionBit
#check Frontier.Exact.regionBit_iff
#check Frontier.Exact.pts_insideRows
#check Frontier.Exact.pts_homes
#check Frontier.Exact.RegionInput
#check Frontier.Exact.pts_induced
#check Frontier.Exact.pts_regionBit
#check Frontier.Exact.cellBit
#check Frontier.Exact.row
#check Frontier.Exact.row_nd
#check Frontier.Exact.row_set
#check Frontier.Exact.row_length
#check Frontier.Exact.key
#check Frontier.Exact.key_mem
#check Frontier.Exact.Witness
#check Frontier.Exact.cellBit_iff
#check Frontier.Exact.Bank
#check Frontier.Exact.pool
#check Frontier.Exact.pick
#check Frontier.Exact.pick_pass
#check Frontier.Exact.nextBank
#check Frontier.Exact.bank
#check Frontier.Exact.bank_length
#check Frontier.Exact.pool_tip
#check Frontier.Exact.pool_fork
#check Frontier.Exact.retain
#check Frontier.Exact.zone_present
#check Frontier.Exact.probe
#check Frontier.Exact.probe_pass
#check Frontier.Exact.probe_iff
#check Frontier.Exact.tapeSpace
#check Frontier.Exact.bankSpace
#check Frontier.Exact.cell_size
#check Frontier.Exact.bank_size
#check Frontier.Exact.bankSpace_poly
#check Frontier.Exact.CellInput
#check Frontier.Exact.pts_cellBit
#check Frontier.Exact.pts_pool
#check Frontier.Exact.pts_pick
#check Frontier.Exact.RoundInput
#check Frontier.Exact.pts_nextBank
#check Frontier.Exact.fails
#check Frontier.Exact.leastWidth
#check Frontier.Exact.minimum
#check Frontier.Exact.fails_iff
#check Frontier.Exact.leastWidth_eq
#check Frontier.Exact.minimum_spec
#check Frontier.Exact.optimal
#check Frontier.Exact.optimal_checked
#check Frontier.Exact.optimal_spec
#check Frontier.Exact.pts_finalBank
#check Frontier.Exact.pts_probe
#check Frontier.Exact.pts_leastWidth
#check Frontier.Exact.pts_minimum_of_power
#check Frontier.Exact.Pad
#check Frontier.Exact.pts_minimum
#check Frontier.Exact.minimum_time
#check Frontier.Exact.thirds
#check Frontier.Exact.thirds_eq
#check Frontier.Exact.enough
#check Frontier.Exact.enough_iff
#check Frontier.Exact.boundedOrder
#check Frontier.Exact.boundedOrder_power
#check Frontier.Exact.improve
#check Frontier.Exact.enabled
#check Frontier.Exact.adaptive
#check Frontier.Exact.adaptive_eq
#check Frontier.Exact.adaptive_spec
#check Frontier.Exact.adaptive_exact
#check Frontier.Exact.pts_thirds
#check Frontier.Exact.pts_improve
#check Frontier.Exact.improve_time
#check Frontier.Exact.optimal_time
#check Frontier.Exact.adaptive_time
#check Frontier.Exact.adaptive_bound
#check Frontier.Exact.fpt_adaptive

#print axioms Frontier.BagTree.CoversRegion.tip
#print axioms Frontier.BagTree.CoversRegion.fork
#print axioms Frontier.BagTree.together
#print axioms Frontier.Exact.insideRows
#print axioms Frontier.Exact.homes
#print axioms Frontier.Exact.induced
#print axioms Frontier.Exact.regionBit
#print axioms Frontier.Exact.regionBit_iff
#print axioms Frontier.Exact.pts_insideRows
#print axioms Frontier.Exact.pts_homes
#print axioms Frontier.Exact.RegionInput
#print axioms Frontier.Exact.pts_induced
#print axioms Frontier.Exact.pts_regionBit
#print axioms Frontier.Exact.cellBit
#print axioms Frontier.Exact.row
#print axioms Frontier.Exact.row_nd
#print axioms Frontier.Exact.row_set
#print axioms Frontier.Exact.row_length
#print axioms Frontier.Exact.key
#print axioms Frontier.Exact.key_mem
#print axioms Frontier.Exact.Witness
#print axioms Frontier.Exact.cellBit_iff
#print axioms Frontier.Exact.Bank
#print axioms Frontier.Exact.pool
#print axioms Frontier.Exact.pick
#print axioms Frontier.Exact.pick_pass
#print axioms Frontier.Exact.nextBank
#print axioms Frontier.Exact.bank
#print axioms Frontier.Exact.bank_length
#print axioms Frontier.Exact.pool_tip
#print axioms Frontier.Exact.pool_fork
#print axioms Frontier.Exact.retain
#print axioms Frontier.Exact.zone_present
#print axioms Frontier.Exact.probe
#print axioms Frontier.Exact.probe_pass
#print axioms Frontier.Exact.probe_iff
#print axioms Frontier.Exact.tapeSpace
#print axioms Frontier.Exact.bankSpace
#print axioms Frontier.Exact.cell_size
#print axioms Frontier.Exact.bank_size
#print axioms Frontier.Exact.bankSpace_poly
#print axioms Frontier.Exact.CellInput
#print axioms Frontier.Exact.pts_cellBit
#print axioms Frontier.Exact.pts_pool
#print axioms Frontier.Exact.pts_pick
#print axioms Frontier.Exact.RoundInput
#print axioms Frontier.Exact.pts_nextBank
#print axioms Frontier.Exact.fails
#print axioms Frontier.Exact.leastWidth
#print axioms Frontier.Exact.minimum
#print axioms Frontier.Exact.fails_iff
#print axioms Frontier.Exact.leastWidth_eq
#print axioms Frontier.Exact.minimum_spec
#print axioms Frontier.Exact.optimal
#print axioms Frontier.Exact.optimal_checked
#print axioms Frontier.Exact.optimal_spec
#print axioms Frontier.Exact.pts_finalBank
#print axioms Frontier.Exact.pts_probe
#print axioms Frontier.Exact.pts_leastWidth
#print axioms Frontier.Exact.pts_minimum_of_power
#print axioms Frontier.Exact.Pad
#print axioms Frontier.Exact.pts_minimum
#print axioms Frontier.Exact.minimum_time
#print axioms Frontier.Exact.thirds
#print axioms Frontier.Exact.thirds_eq
#print axioms Frontier.Exact.enough
#print axioms Frontier.Exact.enough_iff
#print axioms Frontier.Exact.boundedOrder
#print axioms Frontier.Exact.boundedOrder_power
#print axioms Frontier.Exact.improve
#print axioms Frontier.Exact.enabled
#print axioms Frontier.Exact.adaptive
#print axioms Frontier.Exact.adaptive_eq
#print axioms Frontier.Exact.adaptive_spec
#print axioms Frontier.Exact.adaptive_exact
#print axioms Frontier.Exact.pts_thirds
#print axioms Frontier.Exact.pts_improve
#print axioms Frontier.Exact.improve_time
#print axioms Frontier.Exact.optimal_time
#print axioms Frontier.Exact.adaptive_time
#print axioms Frontier.Exact.adaptive_bound
#print axioms Frontier.Exact.fpt_adaptive

example (P : Poset) (k : ℕ) :
    Frontier.BagTree.shortBit P k (Frontier.Exact.probe P k) = true ↔
      treewidth (HasseAdj P.code.rel) ≤ k := Frontier.Exact.probe_iff P k

example (P : Poset) :
    let a := Frontier.Exact.minimum P
    a.1 = treewidth (HasseAdj P.code.rel) ∧ a.2.length = 2*P.code.N+1 ∧
      Frontier.BagTree.width a.2 = a.1 ∧ ∃ T : Frontier.BagTree (Fin P.code.N),
        Frontier.BagTree.readFin P.code.N a.2 = some T ∧
        Frontier.BagTree.Valid (HasseAdj P.code.rel) T a.1 :=
  Frontier.Exact.minimum_spec P

example (M : CostModel) :
    ∃ t, M.Runs Frontier.Exact.minimum t ∧ PolyIn t (fun P => 3^P.code.N + P.code.N) :=
  Frontier.Exact.minimum_time M

example (P : Poset) :
    let s := Frontier.Exact.adaptive P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (decompose P).2.1 :=
  Frontier.Exact.adaptive_spec P

example (P : Poset) (h : 3^P.code.N ≤ (treewidth (HasseAdj P.code.rel)+2)^
    (2*(treewidth (HasseAdj P.code.rel)+1))) :
    Frontier.Exact.enabled P = true ∧ Frontier.Exact.adaptive P = Frontier.Exact.optimal P :=
  Frontier.Exact.adaptive_exact P h

example (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs Frontier.Exact.adaptive time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E :=
  Frontier.Exact.adaptive_bound M

#eval show IO Unit from do
  let empty : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  unless Frontier.Exact.minimum empty == (0,[(true,[])]) &&
      Frontier.Exact.fails twoChainWindow 0 && !Frontier.Exact.fails twoChainWindow 1 do
    throw (IO.userError "empty table or failed width allowances")
  let a := Frontier.Exact.adaptive twoChainWindow
  unless (Frontier.Exact.bank twoChainWindow 1 3).length == 9 &&
      a.2.2.1 == 1 && a.2.2.2.length == 5 && verdict twoChainWindow a == (true,true) do
    throw (IO.userError "ternary table, minimum width or jump verdict")
  let w : Frontier.BagTree.Tape := [(true,[0]),(true,[]),(false,[])]
  unless Frontier.Exact.cellBit twoChainWindow 0 ([0],[]) w &&
      !Frontier.Exact.cellBit twoChainWindow 0 ([0],[1]) w &&
      !Frontier.Exact.regionBit twoChainWindow [0,1] [(true,[0]),(true,[1]),(false,[])] &&
      !Frontier.Exact.regionBit twoChainWindow [0] [(true,[0,1])] do
    throw (IO.userError "wrong root, missing induced edge or extra vertex")
  unless Frontier.Exact.enough 39 0 && !Frontier.Exact.enough 40 0 &&
      Frontier.Exact.thirds 81 4 == 1 && Frontier.Exact.thirds 80 4 == 0 do
    throw (IO.userError "cutoff and truncated division")

end TernaryWidthAudit

section PowerCutoffAudit
open HasseJump.Frontier.Transfer.Traversal

#check Frontier.Exact.pts_budget_power
#check Frontier.Exact.Power.gate
#check Frontier.Exact.Power.gate_iff
#check Frontier.Exact.Power.target
#check Frontier.Exact.Power.target_bound
#check Frontier.Exact.Power.output
#check Frontier.Exact.Power.solve
#check Frontier.Exact.Power.active
#check Frontier.Exact.Power.solve_eq
#check Frontier.Exact.Power.solve_one
#check Frontier.Exact.Power.solve_spec
#check Frontier.Exact.Power.floorGuess
#check Frontier.Exact.Power.floor_iff
#check Frontier.Exact.Power.exact_of_width
#check Frontier.Exact.Power.small
#check Frontier.Exact.Power.region
#check Frontier.Exact.Power.region_exact
#check Frontier.Exact.Power.active_region
#check Frontier.Exact.Power.uniform_iff
#check Frontier.Exact.Power.monotone
#check Frontier.Exact.Power.pts_output
#check Frontier.Exact.Power.output_time
#check Frontier.Exact.Power.solve_time
#check Frontier.Exact.Power.fpt_solve
#check Frontier.Exact.Power.exact_family

#print axioms Frontier.Exact.pts_budget_power
#print axioms Frontier.Exact.Power.gate
#print axioms Frontier.Exact.Power.gate_iff
#print axioms Frontier.Exact.Power.target
#print axioms Frontier.Exact.Power.target_bound
#print axioms Frontier.Exact.Power.output
#print axioms Frontier.Exact.Power.solve
#print axioms Frontier.Exact.Power.active
#print axioms Frontier.Exact.Power.solve_eq
#print axioms Frontier.Exact.Power.solve_one
#print axioms Frontier.Exact.Power.solve_spec
#print axioms Frontier.Exact.Power.floorGuess
#print axioms Frontier.Exact.Power.floor_iff
#print axioms Frontier.Exact.Power.exact_of_width
#print axioms Frontier.Exact.Power.small
#print axioms Frontier.Exact.Power.region
#print axioms Frontier.Exact.Power.region_exact
#print axioms Frontier.Exact.Power.active_region
#print axioms Frontier.Exact.Power.uniform_iff
#print axioms Frontier.Exact.Power.monotone
#print axioms Frontier.Exact.Power.pts_output
#print axioms Frontier.Exact.Power.output_time
#print axioms Frontier.Exact.Power.solve_time
#print axioms Frontier.Exact.Power.fpt_solve
#print axioms Frontier.Exact.Power.exact_family

example (P : Poset) (h : P.code.N ≤ 39) :
    Frontier.Exact.adaptive P = Frontier.Exact.optimal P :=
  Frontier.Exact.Power.small P h

example (A : Poset → Prop) :
    (∃ d, ∀ P, A P → Frontier.Exact.Power.active d P = true) ↔
      ∃ c, ∀ P, A P → Frontier.Exact.Power.region c P :=
  Frontier.Exact.Power.uniform_iff A

example (M : CostModel) (d : ℕ) (A : Poset → Prop)
    (h : ∀ P, A P → Frontier.Exact.Power.region d P) :
    FPTComputable M jumpProblem (Frontier.Exact.Power.solve d) ∧
      ∀ P, A P → (Frontier.Exact.Power.solve d P).2.2.1 = treewidth (HasseAdj P.code.rel) :=
  Frontier.Exact.Power.exact_family M d A h

open HasseJump.Frontier.Exact.Power in
#eval show IO Unit from do
  unless gate 0 0 0 && !gate 0 1 0 && gate 1 39 0 && !gate 1 40 0 &&
      gate 2 78 0 && !gate 2 79 0 do
    throw (IO.userError "fixed power or rounded cutoff")
  unless [0,1,5,6,10,11].map floorGuess == [0,0,0,1,1,2] do
    throw (IO.userError "least possible successful guess")

end PowerCutoffAudit

section ExpressionSearchAudit
open HasseJump.Clique

#check Search.Future
#check Search.Key
#check Search.capacity
#check Search.keys
#check Search.keys_length
#check Search.mem_keys
#check Search.stamp
#check Search.Same
#check Search.stamp_eq
#check Search.Same.paint
#check Search.Same.link
#check Search.Same.fork
#check Search.number_edge_iff
#check Search.swap_paint
#check Search.cap
#check Search.Copy
#check Search.Copy.refl
#check Search.Copy.paint
#check Search.Copy.link
#check Search.Copy.fork
#check Search.Shortest
#check Search.shortest_exists
#check Search.Shortest.children
#check Search.Shortest.nonempty
#check Search.Shortest.merges
#check Search.paletteOf
#check Search.pairsOf
#check Search.pair_iff
#check Search.fork_palette
#check Search.fork_pairs
#check Search.Shortest.paint_lt
#check Search.Shortest.link_lt
#check Search.Shortest.charge
#check Search.horizon
#check Search.Shortest.bound
#check Search.compress
#check Search.Fits
#check Search.Fits.copy
#check Search.pull
#check Search.add
#check Search.fits_paint
#check Search.fits_link
#check Search.Fits.left
#check Search.Fits.right
#check Search.Fits.replace
#check Search.Bank
#check Search.pool
#check Search.trials
#check Search.pool_length
#check Search.pool_empty
#check Search.pool_leaf
#check Search.pool_paint
#check Search.pool_link
#check Search.pool_fork
#check Search.best
#check Search.best_some
#check Search.best_le
#check Search.legal
#check Search.legal_iff
#check Search.fitsBit
#check Search.fitsBit_iff
#check Search.test
#check Search.test_iff
#check Search.step
#check Search.bank
#check Search.bank_succ
#check Search.bank_length
#check Search.pool_bound
#check Search.bank_entry
#check Search.retain
#check Search.at_round
#check Search.complete
#check Search.finalBit
#check Search.final_iff
#check Search.search
#check Search.found
#check Search.attain
#check Search.search_spec
#check Search.Admits
#check Search.search_none
#check Search.Admits.mono
#check Search.first
#check Search.first_spec
#check Search.least
#check Search.minimum
#check Search.least_iff
#check Search.minimum_spec
#check Search.testLimit
#check Search.testLimit_mono
#check Search.roundTests
#check Search.tests
#check Search.tests_bound
#check Search.scanTests
#check Search.scan_bound
#check Search.minimum_tests
#check Search.directedWidth
#check Search.coverWidth
#check Search.directedTape
#check Search.coverTape
#check Search.directed_spec
#check Search.cover_spec
#check Search.width_comparison
#check Search.prepare
#check Search.prepare_spec
#check Search.report_spec
#check Search.conditioned_spec
#check Search.rank_seek
#check Search.seek_rank
#check Search.vertices_spec
#check Search.presentation_independent
#check Search.tapeBudget
#check Search.named_size
#check Search.bank_size
#check Search.space
#check Search.prepared_size
#check Search.queryBudget
#check Search.prepared_time
#check Search.After
#check Search.after_prepare
#check Search.report_time
#check Search.first_time
#check Search.indexing_time

#print axioms Search.Future
#print axioms Search.Key
#print axioms Search.capacity
#print axioms Search.keys
#print axioms Search.keys_length
#print axioms Search.mem_keys
#print axioms Search.stamp
#print axioms Search.Same
#print axioms Search.stamp_eq
#print axioms Search.Same.paint
#print axioms Search.Same.link
#print axioms Search.Same.fork
#print axioms Search.number_edge_iff
#print axioms Search.swap_paint
#print axioms Search.cap
#print axioms Search.Copy
#print axioms Search.Copy.refl
#print axioms Search.Copy.paint
#print axioms Search.Copy.link
#print axioms Search.Copy.fork
#print axioms Search.Shortest
#print axioms Search.shortest_exists
#print axioms Search.Shortest.children
#print axioms Search.Shortest.nonempty
#print axioms Search.Shortest.merges
#print axioms Search.paletteOf
#print axioms Search.pairsOf
#print axioms Search.pair_iff
#print axioms Search.fork_palette
#print axioms Search.fork_pairs
#print axioms Search.Shortest.paint_lt
#print axioms Search.Shortest.link_lt
#print axioms Search.Shortest.charge
#print axioms Search.horizon
#print axioms Search.Shortest.bound
#print axioms Search.compress
#print axioms Search.Fits
#print axioms Search.Fits.copy
#print axioms Search.pull
#print axioms Search.add
#print axioms Search.fits_paint
#print axioms Search.fits_link
#print axioms Search.Fits.left
#print axioms Search.Fits.right
#print axioms Search.Fits.replace
#print axioms Search.Bank
#print axioms Search.pool
#print axioms Search.trials
#print axioms Search.pool_length
#print axioms Search.pool_empty
#print axioms Search.pool_leaf
#print axioms Search.pool_paint
#print axioms Search.pool_link
#print axioms Search.pool_fork
#print axioms Search.best
#print axioms Search.best_some
#print axioms Search.best_le
#print axioms Search.legal
#print axioms Search.legal_iff
#print axioms Search.fitsBit
#print axioms Search.fitsBit_iff
#print axioms Search.test
#print axioms Search.test_iff
#print axioms Search.step
#print axioms Search.bank
#print axioms Search.bank_succ
#print axioms Search.bank_length
#print axioms Search.pool_bound
#print axioms Search.bank_entry
#print axioms Search.retain
#print axioms Search.at_round
#print axioms Search.complete
#print axioms Search.finalBit
#print axioms Search.final_iff
#print axioms Search.search
#print axioms Search.found
#print axioms Search.attain
#print axioms Search.search_spec
#print axioms Search.Admits
#print axioms Search.search_none
#print axioms Search.Admits.mono
#print axioms Search.first
#print axioms Search.first_spec
#print axioms Search.least
#print axioms Search.minimum
#print axioms Search.least_iff
#print axioms Search.minimum_spec
#print axioms Search.testLimit
#print axioms Search.testLimit_mono
#print axioms Search.roundTests
#print axioms Search.tests
#print axioms Search.tests_bound
#print axioms Search.scanTests
#print axioms Search.scan_bound
#print axioms Search.minimum_tests
#print axioms Search.directedWidth
#print axioms Search.coverWidth
#print axioms Search.directedTape
#print axioms Search.coverTape
#print axioms Search.directed_spec
#print axioms Search.cover_spec
#print axioms Search.width_comparison
#print axioms Search.prepare
#print axioms Search.prepare_spec
#print axioms Search.report_spec
#print axioms Search.conditioned_spec
#print axioms Search.rank_seek
#print axioms Search.seek_rank
#print axioms Search.vertices_spec
#print axioms Search.presentation_independent
#print axioms Search.tapeBudget
#print axioms Search.named_size
#print axioms Search.bank_size
#print axioms Search.space
#print axioms Search.prepared_size
#print axioms Search.queryBudget
#print axioms Search.prepared_time
#print axioms Search.After
#print axioms Search.after_prepare
#print axioms Search.report_time
#print axioms Search.first_time
#print axioms Search.indexing_time

example {n k : ℕ} (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G] :
    Search.search d G k = none ↔ ¬ Search.Admits d G k := Search.search_none

example {n k : ℕ} (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G]
    (t : Term (Fin n) (Fin k)) (h : Search.search d G k = some t) :
    t.Presents d G ∧ (Slots.Syntax.named t).length ≤ Search.horizon n ∧
      ∀ u : Term (Fin n) (Fin k), u.Presents d G → t.nodes ≤ u.nodes :=
  Search.search_spec h

example (P : Poset) :
    Search.coverWidth P ≤ Search.directedWidth P ∧
      Search.directedWidth P ≤ 4 * Search.coverWidth P := Search.width_comparison P

example (P : Poset) :
    (Slots.Syntax.Orientation.report (Search.prepare P)).2 = jumpNumber P :=
  (Search.report_spec P).2.1

example (P : Poset) :
    csize (Search.prepare P) ≤ Search.space P.code.N (Search.coverWidth P) :=
  Search.prepared_size P

example (M : CostModel) : Search.After M Slots.Syntax.Orientation.vertices :=
  (Search.indexing_time M).2.2

#eval show IO Unit from do
  let blank := fun _ _ : Fin 0 => False
  letI : DecidableRel blank := fun _ _ => inferInstanceAs (Decidable False)
  unless (Search.search true blank 0).isNone &&
      Search.minimum false blank == (1,0,[(0,0,0)]) do
    throw (IO.userError "the empty term needs a colour")
  let arc := fun x y : Fin 2 => x < y
  let free := fun _ _ : Fin 2 => False
  letI : DecidableRel arc := fun x y => inferInstanceAs (Decidable (x < y))
  letI : DecidableRel free := fun _ _ => inferInstanceAs (Decidable False)
  unless ((Search.search false free 1).map Term.nodes == some 3) &&
      (Search.search true arc 1).isNone do
    throw (IO.userError "single colour feasibility")
  let t : Term (Fin 2) (Fin 2) := .fork (.leaf 0 0) (.leaf 1 1)
  let p : Search.Future (Fin 2) := fun z => z.1 == 0 && z.2 == 1
  let no : Search.Future (Fin 2) := fun _ => false
  unless (Search.keys (List.finRange 2) (List.finRange 2)).length == 144 &&
      Search.fitsBit true arc p t && !Search.fitsBit true arc no t &&
      Search.finalBit true arc (.link 0 1 t) &&
      !Search.finalBit false arc (.link 0 1 t) &&
      !Search.legal (.link 1 1 t) && !Search.legal (.fork t t) do
    throw (IO.userError "future matrix, direction or invalid syntax")
  let longer := Term.paint 0 0 t
  unless (Search.best [longer,t]).map Term.nodes == some 3 do
    throw (IO.userError "later shorter term")

#check Search.functions
#check Search.instruction
#check Search.undDecidable
#check Search.Coded.enumerate
#check Search.Coded.Row
#check Search.Coded.rows
#check Search.Coded.shade
#check Search.Coded.later
#check Search.Coded.decode
#check Search.Coded.rows_eq
#check Search.Coded.shade_eq
#check Search.Coded.pts_shade
#check Search.Coded.pts_later
#check Search.Coded.pts_rows
#check Search.Coded.leaves
#check Search.Coded.distinctLink
#check Search.Coded.clean
#check Search.Coded.clean_iff
#check Search.Coded.pts_clean
#check Search.Coded.read
#check Search.Coded.colour
#check Search.Coded.both
#check Search.Coded.read_spec
#check Search.Coded.pts_read
#check Search.Coded.pts_colour
#check Search.Coded.View
#check Search.Coded.agree
#check Search.Coded.pairOK
#check Search.Coded.matchesGraph
#check Search.Coded.judge
#check Search.Coded.finish
#check Search.Coded.Reflects
#check Search.Coded.reflects_true
#check Search.Coded.reflects_false
#check Search.Coded.matchesGraph_iff
#check Search.Coded.judge_eq
#check Search.Coded.finish_eq
#check Search.Coded.pts_matchesGraph
#check Search.Coded.pts_horizon
#check Search.Coded.pts_judge
#check Search.Coded.pts_finish
#check Search.Coded.candidates
#check Search.Coded.candidates_eq
#check Search.Coded.pts_candidates
#check Search.Coded.candidates_size
#check Search.Coded.pick
#check Search.Coded.pick_eq
#check Search.Coded.pts_pick
#check Search.Coded.advance
#check Search.Coded.iterate
#check Search.Coded.probe
#check Search.Coded.advance_eq
#check Search.Coded.iterate_eq
#check Search.Coded.probe_eq
#check Search.Coded.pts_advance
#check Search.Coded.capacity_mono
#check Search.Coded.seek_cost
#check Search.Coded.iterate_size
#check Search.Coded.pts_iterate
#check Search.Coded.pts_probe
#check Search.Coded.Pad
#check Search.Coded.padCode
#check Search.Coded.unpad
#check Search.Coded.pts_padded
#check Search.Coded.probe_time
#check Search.Coded.wins
#check Search.Coded.winner
#check Search.Coded.synthesize
#check Search.Coded.wins_eq
#check Search.Coded.winner_eq
#check Search.Coded.synthesize_eq
#check Search.Coded.directed_eq
#check Search.Coded.cover_eq
#check Search.Coded.winner_spec
#check Search.Coded.Tick
#check Search.Coded.tick_time
#check Search.Coded.winner_time
#check Search.effort
#check Search.Coded.synthesis_time
#check Search.directed_time
#check Search.cover_time
#check Search.prepare_time
#check Search.allowance_bound
#check Search.orderBudget
#check Search.allowance_poly
#check Search.automatic_report
#check Search.automatic_first
#check Search.Automatic
#check Search.automatic
#check Search.automatic_indexing

#print axioms Search.functions
#print axioms Search.instruction
#print axioms Search.undDecidable
#print axioms Search.Coded.enumerate
#print axioms Search.Coded.Row
#print axioms Search.Coded.rows
#print axioms Search.Coded.shade
#print axioms Search.Coded.later
#print axioms Search.Coded.decode
#print axioms Search.Coded.rows_eq
#print axioms Search.Coded.shade_eq
#print axioms Search.Coded.pts_shade
#print axioms Search.Coded.pts_later
#print axioms Search.Coded.pts_rows
#print axioms Search.Coded.leaves
#print axioms Search.Coded.distinctLink
#print axioms Search.Coded.clean
#print axioms Search.Coded.clean_iff
#print axioms Search.Coded.pts_clean
#print axioms Search.Coded.read
#print axioms Search.Coded.colour
#print axioms Search.Coded.both
#print axioms Search.Coded.read_spec
#print axioms Search.Coded.pts_read
#print axioms Search.Coded.pts_colour
#print axioms Search.Coded.View
#print axioms Search.Coded.agree
#print axioms Search.Coded.pairOK
#print axioms Search.Coded.matchesGraph
#print axioms Search.Coded.judge
#print axioms Search.Coded.finish
#print axioms Search.Coded.Reflects
#print axioms Search.Coded.reflects_true
#print axioms Search.Coded.reflects_false
#print axioms Search.Coded.matchesGraph_iff
#print axioms Search.Coded.judge_eq
#print axioms Search.Coded.finish_eq
#print axioms Search.Coded.pts_matchesGraph
#print axioms Search.Coded.pts_horizon
#print axioms Search.Coded.pts_judge
#print axioms Search.Coded.pts_finish
#print axioms Search.Coded.candidates
#print axioms Search.Coded.candidates_eq
#print axioms Search.Coded.pts_candidates
#print axioms Search.Coded.candidates_size
#print axioms Search.Coded.pick
#print axioms Search.Coded.pick_eq
#print axioms Search.Coded.pts_pick
#print axioms Search.Coded.advance
#print axioms Search.Coded.iterate
#print axioms Search.Coded.probe
#print axioms Search.Coded.advance_eq
#print axioms Search.Coded.iterate_eq
#print axioms Search.Coded.probe_eq
#print axioms Search.Coded.pts_advance
#print axioms Search.Coded.capacity_mono
#print axioms Search.Coded.seek_cost
#print axioms Search.Coded.iterate_size
#print axioms Search.Coded.pts_iterate
#print axioms Search.Coded.pts_probe
#print axioms Search.Coded.Pad
#print axioms Search.Coded.padCode
#print axioms Search.Coded.unpad
#print axioms Search.Coded.pts_padded
#print axioms Search.Coded.probe_time
#print axioms Search.Coded.wins
#print axioms Search.Coded.winner
#print axioms Search.Coded.synthesize
#print axioms Search.Coded.wins_eq
#print axioms Search.Coded.winner_eq
#print axioms Search.Coded.synthesize_eq
#print axioms Search.Coded.directed_eq
#print axioms Search.Coded.cover_eq
#print axioms Search.Coded.winner_spec
#print axioms Search.Coded.Tick
#print axioms Search.Coded.tick_time
#print axioms Search.Coded.winner_time
#print axioms Search.effort
#print axioms Search.Coded.synthesis_time
#print axioms Search.directed_time
#print axioms Search.cover_time
#print axioms Search.prepare_time
#print axioms Search.allowance_bound
#print axioms Search.orderBudget
#print axioms Search.allowance_poly
#print axioms Search.automatic_report
#print axioms Search.automatic_first
#print axioms Search.Automatic
#print axioms Search.automatic
#print axioms Search.automatic_indexing

example (P : PosetCode) (k j : ℕ) :
    Search.Coded.iterate true P k j =
      (Search.bank true (Covers P.rel) (List.finRange P.N) (List.finRange k) j).map
        Slots.Syntax.named :=
  Search.Coded.iterate_eq (Search.Coded.reflects_true P) k j

example (M : CostModel) :
    Slots.Syntax.Within M (fun p => Search.effort p (Search.directedWidth p))
      Search.directedTape := Search.directed_time M

example (M : CostModel) :
    Slots.Syntax.Within M Search.orderBudget Search.coverTape := Search.cover_time M

example (M : CostModel) :
    Slots.Syntax.Within M Search.orderBudget
      (fun p => Slots.Syntax.Orientation.report (Search.prepare p)) :=
  Search.automatic_report M

example (M : CostModel) : Search.Automatic M Slots.Syntax.Orientation.vertices :=
  (Search.automatic_indexing M).2.2

#eval show IO Unit from do
  let P : PosetCode := ⟨2,fun x y => decide (x < y)⟩
  let base : Slots.Syntax.Tape := [(1,0,0),(1,1,1),(2,0,0)]
  let good := base ++ [(4,0,1)]
  let rev := base ++ [(4,1,0)]
  let a : Search.Coded.Row := ([(0,1),(1,2)],[((0,1),true)])
  unless (Search.Coded.rows 2 2).length == 144 && Search.Coded.judge true P a base && !Search.Coded.finish true P base &&
      Search.Coded.finish true P good && !Search.Coded.finish true P rev && Search.Coded.finish false P rev do
    throw (IO.userError "coded future or interpretation")
  unless !Search.Coded.clean (base ++ [(4,1,1),(3,1,0)]) && !Search.Coded.clean (base ++ base ++ [(2,0,0)]) &&
      !Search.Coded.judge true P ([(0,1)],[]) base do
    throw (IO.userError "internal link, repeated name or incomplete colouring")
  unless Search.Coded.candidates 0 1 [] == [[(0,0,0)]] && Search.Coded.pick [] == [] &&
      Search.Coded.pick [good ++ [(3,0,0)],good,rev] == [good] do
    throw (IO.userError "candidate order or tie handling")
  let Q : PosetCode := ⟨1,fun _ _ => false⟩
  unless Search.Coded.probe false PosetCode.empty 0 == [] && Search.Coded.probe true PosetCode.empty 1 == [[(0,0,0)]] &&
      Search.Coded.probe false Q 1 == [[(1,0,0)]] && Search.Coded.probe true P 1 == [] do
    throw (IO.userError "coded palette tests")

end ExpressionSearchAudit

section WeightedPortAudit
open HasseJump.Clique HasseJump.Clique.Verifier

#check Weighted.Bank
#check Weighted.save
#check Weighted.load
#check Weighted.remaining
#check Weighted.bank
#check Weighted.load_bank
#check Weighted.crossing
#check Weighted.crossing_eq
#check Weighted.remaining_eq
#check Weighted.bill
#check Weighted.bill_congr
#check Weighted.bill_univ
#check Weighted.bill_union
#check Weighted.toll
#check Weighted.keep
#check Weighted.fork_eq
#check Weighted.Key
#check Weighted.Row
#check Weighted.start
#check Weighted.single
#check Weighted.liftRow
#check Weighted.paintRow
#check Weighted.linkRow
#check Weighted.joinRow
#check Weighted.Draw
#check Weighted.Draw.parse
#check Weighted.draw_of_parse
#check Weighted.Draw.report
#check Weighted.Draw.payload
#check Weighted.Draw.accepted
#check Weighted.attainable
#check Weighted.storeEq
#check Weighted.prune
#check Weighted.prune_unique
#check Weighted.prune_best
#check Weighted.candidates
#check Weighted.table
#check Weighted.table_unique
#check Weighted.table_sound
#check Weighted.Draw.dominated
#check Weighted.value
#check Weighted.value_eq
#check Weighted.recover
#check Weighted.recover_eq
#check Weighted.vertices
#check Weighted.vertices_eq
#check Weighted.signed_winner
#check Weighted.limit
#check Weighted.table_bound
#check Weighted.work
#check Weighted.trials
#check Weighted.trials_bound
#check Weighted.bill_bound
#check Weighted.Draw.bound
#check Weighted.cover_reach
#check Weighted.oriented
#check Weighted.oriented_trials
#check Weighted.independent
#check Weighted.refined_bound
#check Weighted.Blocks.line
#check Weighted.Blocks.support
#check Weighted.Blocks.colour
#check Weighted.Blocks.valid
#check Weighted.Blocks.no_edges
#check Weighted.Blocks.presents
#check Weighted.Blocks.marks
#check Weighted.Blocks.read_marks
#check Weighted.Blocks.distinct
#check Weighted.Blocks.realize_marks
#check Weighted.Blocks.lower

#print axioms Weighted.Bank
#print axioms Weighted.save
#print axioms Weighted.load
#print axioms Weighted.remaining
#print axioms Weighted.bank
#print axioms Weighted.load_bank
#print axioms Weighted.crossing
#print axioms Weighted.crossing_eq
#print axioms Weighted.remaining_eq
#print axioms Weighted.bill
#print axioms Weighted.bill_congr
#print axioms Weighted.bill_univ
#print axioms Weighted.bill_union
#print axioms Weighted.toll
#print axioms Weighted.keep
#print axioms Weighted.fork_eq
#print axioms Weighted.Key
#print axioms Weighted.Row
#print axioms Weighted.start
#print axioms Weighted.single
#print axioms Weighted.liftRow
#print axioms Weighted.paintRow
#print axioms Weighted.linkRow
#print axioms Weighted.joinRow
#print axioms Weighted.Draw
#print axioms Weighted.Draw.parse
#print axioms Weighted.draw_of_parse
#print axioms Weighted.Draw.report
#print axioms Weighted.Draw.payload
#print axioms Weighted.Draw.accepted
#print axioms Weighted.attainable
#print axioms Weighted.storeEq
#print axioms Weighted.prune
#print axioms Weighted.prune_unique
#print axioms Weighted.prune_best
#print axioms Weighted.candidates
#print axioms Weighted.table
#print axioms Weighted.table_unique
#print axioms Weighted.table_sound
#print axioms Weighted.Draw.dominated
#print axioms Weighted.value
#print axioms Weighted.value_eq
#print axioms Weighted.recover
#print axioms Weighted.recover_eq
#print axioms Weighted.vertices
#print axioms Weighted.vertices_eq
#print axioms Weighted.signed_winner
#print axioms Weighted.limit
#print axioms Weighted.table_bound
#print axioms Weighted.work
#print axioms Weighted.trials
#print axioms Weighted.trials_bound
#print axioms Weighted.bill_bound
#print axioms Weighted.Draw.bound
#print axioms Weighted.cover_reach
#print axioms Weighted.oriented
#print axioms Weighted.oriented_trials
#print axioms Weighted.independent
#print axioms Weighted.refined_bound
#print axioms Weighted.Blocks.line
#print axioms Weighted.Blocks.support
#print axioms Weighted.Blocks.colour
#print axioms Weighted.Blocks.valid
#print axioms Weighted.Blocks.no_edges
#print axioms Weighted.Blocks.presents
#print axioms Weighted.Blocks.marks
#print axioms Weighted.Blocks.read_marks
#print axioms Weighted.Blocks.distinct
#print axioms Weighted.Blocks.realize_marks
#print axioms Weighted.Blocks.lower

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
  {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {t : Term V K} {D : V → V → Prop} {xs : List V}

example (w : V × V → ℕ) (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    Weighted.value xs w t = maxSel w (coversB lt) :=
  Weighted.value_eq w all term reach

example (w : V × V → ℕ) (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    let u := Weighted.vertices lt xs w t
    u ∈ exts lt univ ∧ Weighted.recover xs w t = selOf lt (posUnder u) ∧
      ∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w u :=
  Weighted.vertices_eq w nd all term reach

example (w : V × V → ℤ) (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    SignedDecisions.trim w (Weighted.recover xs (SignedDecisions.clip w) t) ∈
      SignedDecisions.winners w lt :=
  Weighted.signed_winner w all term reach

example (w : V × V → ℕ) :
    (Weighted.table xs w t).card ≤ Sparse.reportSize (Fintype.card K) *
      (Fintype.card V + 1)^(Fintype.card K * 2) :=
  Weighted.table_bound xs w t

example (i : K) (ys : List (K × V)) (all : ∀ x, x ∈ ys) :
    (Fintype.card V + 1)^(Fintype.card K * 2) ≤
      (Weighted.table ys (fun _ => 0) (Weighted.Blocks.line i ys)).card :=
  Weighted.Blocks.lower all _ i

open scoped HasseJump.Clique.Verifier.Weighted in
set_option synthInstance.maxSize 1024 in
#eval show IO Unit from do
  let l : Term (Fin 3) (Fin 2) := .fork (.leaf 0 0) (.leaf 1 0)
  let r : Term (Fin 3) (Fin 2) := .leaf 2 1
  let a : Fin 3 → Weighted.Bank (Fin 3) (Fin 2) :=
    fun x d i => if d && i == 0 then some x else none
  let b : Weighted.Bank (Fin 3) (Fin 2) :=
    fun d i => if !d && i == 1 then some 2 else none
  let w : Fin 3 × Fin 3 → ℕ := fun e => if e == (0,2) then 7 else 2^96 + 3
  let p : Panel (Fin 2) := fun i j => i == 0 && j == 1
  let q : Panel (Fin 2) := fun _ _ => false
  unless Weighted.toll w l r (a 0) b p q == 7 &&
      Weighted.toll w l r (a 1) b p q == 2^96 + 3 &&
      Weighted.toll w l r (a 1) b q p == 0 do
    throw (IO.userError "port identity, direction or weight")
  let kept := Weighted.keep [0,1,2] l r (a 1) b p q
  unless kept true 0 == none && kept false 1 == none do
    throw (IO.userError "paired endpoints still exposed")
  let key := (Weighted.start (Fin 3) (Fin 2)).1
  let rows := Weighted.prune {(key,(2 : ℕ)),(key,(5 : ℕ)),(key,(0 : ℕ))}
  unless rows.card == 1 && decide ((key,5) ∈ rows) do
    throw (IO.userError "pruning should keep the maximum")

end WeightedPortAudit

section WeightedIndexAudit
open HasseJump.Clique HasseJump.Clique.Verifier

#check Counter.zip_agrees
#check Weighted.Draw.retained
#check Weighted.Draw.at_value
#check Weighted.Draw.unary_child
#check Weighted.Draw.fork_children
#check Weighted.Ties.debit
#check Weighted.Ties.score_split
#check Weighted.Ties.Charges
#check Weighted.Ties.winner_iff
#check Weighted.Ties.Charges.winner
#check Weighted.Ties.Cell
#check Weighted.Ties.cellEq
#check Weighted.Ties.Inputs
#check Weighted.Ties.advance
#check Weighted.Ties.merge
#check Weighted.Ties.flags
#check Weighted.Ties.book
#check Weighted.Ties.finalBit
#check Weighted.Ties.count
#check Weighted.Ties.width_eq
#check Weighted.Ties.Accounts
#check Weighted.Ties.Accounts.literal
#check Weighted.Ties.Accounts.map
#check Weighted.Ties.Accounts.prod
#check Weighted.Ties.Accounts.mass
#check Weighted.Ties.Accounts.stored
#check Weighted.Ties.sheet
#check Weighted.Ties.accounts
#check Weighted.Ties.survives
#check Weighted.Ties.trace_cell
#check Weighted.Ties.rows_bound
#check Weighted.Ties.hits
#check Weighted.Ties.count_words
#check Weighted.Ties.accepted_word
#check Weighted.Ties.winning_word
#check Weighted.Ties.family
#check Weighted.Ties.hit_image
#check Weighted.Ties.count_eq
#check Weighted.Ties.compile
#check Weighted.Ties.compile_works
#check Weighted.Ties.directory
#check Weighted.Ties.prepare
#check Weighted.Ties.root_eq
#check Weighted.Ties.ask_eq
#check Weighted.Ties.query
#check Weighted.Ties.total
#check Weighted.Ties.answers_spec
#check Weighted.Ties.inverse
#check Weighted.Ties.oriented_total
#check Weighted.Ties.scale
#check Weighted.Ties.capacity
#check Weighted.Ties.instructions
#check Weighted.Ties.budget
#check Weighted.Ties.row_bound
#check Weighted.Ties.compile_limits
#check Weighted.Ties.directory_size
#check Weighted.Ties.packet_size
#check Weighted.Ties.pts_prefix
#check Weighted.Ties.pts_index
#check Weighted.Ties.After
#check Weighted.Ties.after_packet
#check Weighted.Ties.prefix_time
#check Weighted.Ties.index_time
#check Weighted.Ties.budget_poly
#check Weighted.Ties.After.fixed_palette
#check HasseJump.Clique.Verifier.position
#check HasseJump.Clique.Verifier.position_lt
#check HasseJump.Clique.Verifier.offsets
#check HasseJump.Clique.Verifier.project
#check HasseJump.Clique.Verifier.answer_length
#check HasseJump.Clique.Verifier.read_position
#check HasseJump.Clique.Verifier.project_eq
#check HasseJump.Clique.Verifier.Disjunctive
#check HasseJump.Clique.Verifier.flag_disjunctive
#check HasseJump.Clique.Verifier.panel_disjunctive
#check HasseJump.Clique.Verifier.question_disjunctive
#check HasseJump.Clique.Verifier.probe
#check HasseJump.Clique.Verifier.addresses
#check HasseJump.Clique.Verifier.masks
#check HasseJump.Clique.Verifier.scan
#check HasseJump.Clique.Verifier.scan_row
#check HasseJump.Clique.Verifier.scan_eq
#check HasseJump.Clique.Verifier.masks_size
#check HasseJump.Clique.Verifier.pts_scan
#check Weighted.Ties.Request
#check Weighted.Ties.output
#check Weighted.Ties.pts_output
#check Weighted.Ties.output_time
#check Weighted.Ties.offset_size
#check Weighted.Ties.output_spec
#check Weighted.Ties.number
#check Weighted.Ties.pts_number
#check Weighted.Ties.number_time
#check Weighted.Ties.number_output
#check Weighted.Ties.output_number

#print axioms Counter.zip_agrees
#print axioms Weighted.Draw.retained
#print axioms Weighted.Draw.at_value
#print axioms Weighted.Draw.unary_child
#print axioms Weighted.Draw.fork_children
#print axioms Weighted.Ties.debit
#print axioms Weighted.Ties.score_split
#print axioms Weighted.Ties.Charges
#print axioms Weighted.Ties.winner_iff
#print axioms Weighted.Ties.Charges.winner
#print axioms Weighted.Ties.Cell
#print axioms Weighted.Ties.cellEq
#print axioms Weighted.Ties.Inputs
#print axioms Weighted.Ties.advance
#print axioms Weighted.Ties.merge
#print axioms Weighted.Ties.flags
#print axioms Weighted.Ties.book
#print axioms Weighted.Ties.finalBit
#print axioms Weighted.Ties.count
#print axioms Weighted.Ties.width_eq
#print axioms Weighted.Ties.Accounts
#print axioms Weighted.Ties.Accounts.literal
#print axioms Weighted.Ties.Accounts.map
#print axioms Weighted.Ties.Accounts.prod
#print axioms Weighted.Ties.Accounts.mass
#print axioms Weighted.Ties.Accounts.stored
#print axioms Weighted.Ties.sheet
#print axioms Weighted.Ties.accounts
#print axioms Weighted.Ties.survives
#print axioms Weighted.Ties.trace_cell
#print axioms Weighted.Ties.rows_bound
#print axioms Weighted.Ties.hits
#print axioms Weighted.Ties.count_words
#print axioms Weighted.Ties.accepted_word
#print axioms Weighted.Ties.winning_word
#print axioms Weighted.Ties.family
#print axioms Weighted.Ties.hit_image
#print axioms Weighted.Ties.count_eq
#print axioms Weighted.Ties.compile
#print axioms Weighted.Ties.compile_works
#print axioms Weighted.Ties.directory
#print axioms Weighted.Ties.prepare
#print axioms Weighted.Ties.root_eq
#print axioms Weighted.Ties.ask_eq
#print axioms Weighted.Ties.query
#print axioms Weighted.Ties.total
#print axioms Weighted.Ties.answers_spec
#print axioms Weighted.Ties.inverse
#print axioms Weighted.Ties.oriented_total
#print axioms Weighted.Ties.scale
#print axioms Weighted.Ties.capacity
#print axioms Weighted.Ties.instructions
#print axioms Weighted.Ties.budget
#print axioms Weighted.Ties.row_bound
#print axioms Weighted.Ties.compile_limits
#print axioms Weighted.Ties.directory_size
#print axioms Weighted.Ties.packet_size
#print axioms Weighted.Ties.pts_prefix
#print axioms Weighted.Ties.pts_index
#print axioms Weighted.Ties.After
#print axioms Weighted.Ties.after_packet
#print axioms Weighted.Ties.prefix_time
#print axioms Weighted.Ties.index_time
#print axioms Weighted.Ties.budget_poly
#print axioms Weighted.Ties.After.fixed_palette
#print axioms HasseJump.Clique.Verifier.position
#print axioms HasseJump.Clique.Verifier.position_lt
#print axioms HasseJump.Clique.Verifier.offsets
#print axioms HasseJump.Clique.Verifier.project
#print axioms HasseJump.Clique.Verifier.answer_length
#print axioms HasseJump.Clique.Verifier.read_position
#print axioms HasseJump.Clique.Verifier.project_eq
#print axioms HasseJump.Clique.Verifier.Disjunctive
#print axioms HasseJump.Clique.Verifier.flag_disjunctive
#print axioms HasseJump.Clique.Verifier.panel_disjunctive
#print axioms HasseJump.Clique.Verifier.question_disjunctive
#print axioms HasseJump.Clique.Verifier.probe
#print axioms HasseJump.Clique.Verifier.addresses
#print axioms HasseJump.Clique.Verifier.masks
#print axioms HasseJump.Clique.Verifier.scan
#print axioms HasseJump.Clique.Verifier.scan_row
#print axioms HasseJump.Clique.Verifier.scan_eq
#print axioms HasseJump.Clique.Verifier.masks_size
#print axioms HasseJump.Clique.Verifier.pts_scan
#print axioms Weighted.Ties.Request
#print axioms Weighted.Ties.output
#print axioms Weighted.Ties.pts_output
#print axioms Weighted.Ties.output_time
#print axioms Weighted.Ties.offset_size
#print axioms Weighted.Ties.output_spec
#print axioms Weighted.Ties.number
#print axioms Weighted.Ties.pts_number
#print axioms Weighted.Ties.number_time
#print axioms Weighted.Ties.number_output
#print axioms Weighted.Ties.output_number

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
  {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {t : Term V K} {D : V → V → Prop} {xs : List V} {ks : List K}

example (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (w : V × V → ℤ) :
    Binary.value (Sparse.Circuit.ask (Weighted.Ties.prepare xs ks w t) 0 []) =
      (SignedDecisions.winners w lt).card :=
  Weighted.Ties.total all colors term reach w

example (all : ∀ x, x ∈ xs) (colors : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (w : V × V → ℤ) (p : Binary.Word) :
    Weighted.Ties.count xs ks w t p =
      ((SignedDecisions.winners w lt).filter fun S => p <+: answers ks t S).card :=
  Weighted.Ties.count_eq all colors term reach w p

example (w : V × V → ℤ) (colors : ∀ i, i ∈ ks) (p : Binary.Word) :
    ((Weighted.Ties.book xs ks w t).query p).card ≤
      Weighted.limit (Fintype.card V) (Fintype.card K) + 1 :=
  Weighted.Ties.rows_bound xs w t colors p

example (w : V × V → ℤ) (colors : ∀ i, i ∈ ks) :
    csize (Weighted.Ties.prepare xs ks w t) ≤
      Weighted.Ties.budget (Fintype.card K) (Fintype.card V) t.nodes ks.length :=
  Weighted.Ties.packet_size xs w t colors

example : PTS treeModel Weighted.Ties.output := Weighted.Ties.pts_output
example : PTS treeModel Weighted.Ties.number := Weighted.Ties.pts_number

example {p : Poset} {u : Term (Fin p.code.N) K} {E : Fin p.code.N → Fin p.code.N → Prop}
    (colors : ∀ i, i ∈ ks) (term : u.Presents true E)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen E x y)
    (w : Fin p.code.N × Fin p.code.N → ℤ) (i : Binary.Word)
    (hi : Binary.value i < (SignedDecisions.winners w p.code.rel).card) :
    let vs := List.finRange p.code.N
    let q := Weighted.Ties.prepare vs ks w u
    let bits := (Weighted.Ties.output (q,p.code,offsets vs ks.length u,i)).1
    Binary.value (Weighted.Ties.number (q,masks ks u,bits)) = Binary.value i :=
  (Weighted.Ties.number_output (p := p) (xs := List.finRange p.code.N)
    (by simp) colors term reach w i hi).2

#eval show IO Unit from do
  let leaf : Term Unit Unit := .leaf () ()
  let w : Unit × Unit → ℤ := fun _ => -7
  unless Weighted.Ties.count [()] [()] w leaf [] == 1 &&
      Weighted.Ties.count [()] [()] w leaf [true] == 0 &&
      Weighted.Ties.count [()] [()] w leaf [false,false,false] == 0 &&
      Weighted.Ties.debit w ((),()) == 7 do
    throw (IO.userError "signed singleton, impossible prefix or overlong prefix")
  let ties := Sparse.Ledger.literal 2 Counter.leafBits (fun _ => true)
  let mass := fun p => ties.eval p (fun _ => 1)
  unless mass [] == 4 && mass [true] == 2 && mass [false,true] == 1 do
    throw (IO.userError "tied multiplicities at a fixed key")

#eval show IO Unit from do
  let t : Term (Fin 3) Bool := .fork (.fork (.leaf 2 true) (.leaf 0 false)) (.leaf 1 false)
  let ks := [false,true]
  let pos := offsets [0,1,2] ks.length t
  let chosen := [false,false,false,false,false,true,false,false,false]
  let bits := scan (masks ks t) chosen
  unless pos == [2,3,12,13,0,1] && bits.length == 22 &&
      HasseJump.Clique.Verifier.project pos bits == [false,false,false,true,true,false] &&
      bits.getD 19 false do
    throw (IO.userError "right-to-left panel, vertex permutation or flag projection")
  unless scan (masks ks t) [true,false,false,false,true,true,false,false,true] == bits do
    throw (IO.userError "diagonal entries should be ignored on disjoint cuts")

end WeightedIndexAudit

section MaterializationAudit
open HasseJump.Clique HasseJump.Clique.Verifier

#check HasseJump.Clique.Verifier.PacketDepth.depth
#check HasseJump.Clique.Verifier.PacketDepth.literalBudget
#check HasseJump.Clique.Verifier.PacketDepth.left
#check HasseJump.Clique.Verifier.PacketDepth.right
#check HasseJump.Clique.Verifier.PacketDepth.depth_le_size
#check HasseJump.Clique.Verifier.PacketDepth.eval_bound
#check HasseJump.Clique.Verifier.PacketDepth.list_depth
#check HasseJump.Clique.Verifier.PacketDepth.machine
#check HasseJump.Frontier.Exact.Power.factor
#check HasseJump.Frontier.Exact.Power.absorb
#check HasseJump.Frontier.Exact.Power.base
#check HasseJump.Frontier.Exact.Power.base_ge
#check HasseJump.Frontier.Exact.Power.region_iff_base
#check HasseJump.Frontier.Exact.Power.finalTable
#check HasseJump.Frontier.Exact.Power.final_length
#check HasseJump.Frontier.Exact.Power.pts_final
#check HasseJump.Frontier.Exact.Power.final_time
#check HasseJump.Frontier.Exact.Power.scale
#check HasseJump.Frontier.Exact.Power.Affordable
#check HasseJump.Frontier.Exact.Power.affordable_of_region
#check HasseJump.Frontier.Exact.Power.region_of_affordable
#check HasseJump.Frontier.Exact.Power.affordable_iff
#check HasseJump.AnchorOrder.Batch.unpack
#check HasseJump.AnchorOrder.Batch.unpack_cons
#check HasseJump.AnchorOrder.Batch.unpack_digits
#check HasseJump.AnchorOrder.Batch.unpack_time
#check HasseJump.AnchorOrder.Batch.Mail
#check HasseJump.AnchorOrder.Batch.bits
#check HasseJump.AnchorOrder.Batch.unbox
#check HasseJump.AnchorOrder.Batch.list_encoding
#check HasseJump.AnchorOrder.Batch.bits_spec
#check HasseJump.AnchorOrder.Batch.digit_size
#check HasseJump.AnchorOrder.Batch.bits_size
#check HasseJump.AnchorOrder.Batch.unbox_time
#check HasseJump.WeightedCNF.JumpReduction.readBits
#check HasseJump.WeightedCNF.JumpReduction.readBits_eq
#check HasseJump.WeightedCNF.JumpReduction.binary_size
#check HasseJump.WeightedCNF.JumpReduction.BinaryCost
#check HasseJump.WeightedCNF.JumpReduction.binary_cost
#check HasseJump.Clique.Verifier.Routes.Pair
#check HasseJump.Clique.Verifier.Routes.Rows
#check HasseJump.Clique.Verifier.Routes.select
#check HasseJump.Clique.Verifier.Routes.incoming
#check HasseJump.Clique.Verifier.Routes.outgoing
#check HasseJump.Clique.Verifier.Routes.leaves
#check HasseJump.Clique.Verifier.Routes.has
#check HasseJump.Clique.Verifier.Routes.rectangle
#check HasseJump.Clique.Verifier.Routes.grid
#check HasseJump.Clique.Verifier.Routes.select_eq
#check HasseJump.Clique.Verifier.Routes.leaves_eq
#check HasseJump.Clique.Verifier.Routes.has_iff
#check HasseJump.Clique.Verifier.Routes.rectangle_eq
#check HasseJump.Clique.Verifier.Routes.grid_eq
#check HasseJump.Clique.Verifier.Routes.blankTags
#check HasseJump.Clique.Verifier.Routes.tags
#check HasseJump.Clique.Verifier.Routes.tags_length
#check HasseJump.Clique.Verifier.Routes.tag_mem
#check HasseJump.Clique.Verifier.Routes.tag_position
#check HasseJump.Clique.Verifier.Routes.locate
#check HasseJump.Clique.Verifier.Routes.locate_eq
#check HasseJump.Clique.Verifier.Routes.Env
#check HasseJump.Clique.Verifier.Routes.Input
#check HasseJump.Clique.Verifier.Routes.Output
#check HasseJump.Clique.Verifier.Routes.block
#check HasseJump.Clique.Verifier.Routes.step
#check HasseJump.Clique.Verifier.Routes.emit
#check HasseJump.Clique.Verifier.Routes.read
#check HasseJump.Clique.Verifier.Routes.generate
#check HasseJump.Clique.Verifier.Routes.input
#check HasseJump.Clique.Verifier.Routes.scan_rows
#check HasseJump.Clique.Verifier.Routes.generate_eq
#check HasseJump.Clique.Verifier.Routes.pts_select
#check HasseJump.Clique.Verifier.Routes.pts_leaves
#check HasseJump.Clique.Verifier.Routes.pts_has
#check HasseJump.Clique.Verifier.Routes.pts_grid
#check HasseJump.Clique.Verifier.Routes.pts_block
#check HasseJump.Clique.Verifier.Routes.pts_step
#check HasseJump.Clique.Verifier.Routes.pts_read
#check HasseJump.Clique.Verifier.Routes.blocks_size
#check HasseJump.Clique.Verifier.Routes.pts_blocks
#check HasseJump.Clique.Verifier.Routes.pts_emit
#check HasseJump.Clique.Verifier.Routes.pts_generate
#check HasseJump.Clique.Verifier.Routes.RankArg
#check HasseJump.Clique.Verifier.Routes.SeekArg
#check HasseJump.Clique.Verifier.Routes.rank
#check HasseJump.Clique.Verifier.Routes.seek
#check HasseJump.Clique.Verifier.Routes.pts_rank
#check HasseJump.Clique.Verifier.Routes.pts_seek
#check HasseJump.Clique.Verifier.Routes.size_times
#check HasseJump.Clique.Verifier.Routes.signed_times
#check HasseJump.Clique.Verifier.Routes.rank_eq
#check HasseJump.Clique.Verifier.Routes.seek_eq
#check HasseJump.Clique.Verifier.Routes.RoundTrips
#check HasseJump.Clique.Verifier.Routes.lift_inverse
#check HasseJump.Clique.Verifier.Routes.sizes
#check HasseJump.Clique.Verifier.Routes.signed
#check HasseJump.Clique.Verifier.Routes.BestArg
#check HasseJump.Clique.Verifier.Routes.maximum
#check HasseJump.Clique.Verifier.Routes.optimal
#check HasseJump.Clique.Verifier.Routes.pts_optimal
#check HasseJump.Clique.Verifier.Routes.maximum_eq
#check HasseJump.Clique.Verifier.Routes.optimal_spec
#check HasseJump.Clique.Verifier.Sparse.Circuit.allowance
#check HasseJump.Clique.Verifier.Sparse.Circuit.budget_poly
#check HasseJump.Clique.Verifier.Sparse.Circuit.Uniform
#check HasseJump.Clique.Verifier.Sparse.Circuit.After.uniform
#check HasseJump.Clique.Verifier.Sparse.Circuit.matrix_times
#check HasseJump.Clique.Verifier.Weighted.Ties.mem_layout_of_table
#check HasseJump.Clique.Verifier.Weighted.Ties.table_le_directory
#check HasseJump.Clique.Verifier.Weighted.Ties.directory_lower
#check HasseJump.Clique.Verifier.PacketDepth.directory_depth
#check HasseJump.Clique.Verifier.PacketDepth.directory_time
#check HasseJump.Clique.Verifier.PacketDepth.obstruction
#check HasseJump.Clique.Verifier.PacketDepth.no_fpt
#check HasseJump.Clique.Verifier.Weighted.Lines.Input
#check HasseJump.Clique.Verifier.Weighted.Lines.Vertex
#check HasseJump.Clique.Verifier.Weighted.Lines.vertices
#check HasseJump.Clique.Verifier.Weighted.Lines.expression
#check HasseJump.Clique.Verifier.Weighted.Lines.name
#check HasseJump.Clique.Verifier.Weighted.Lines.request
#check HasseJump.Clique.Verifier.Weighted.Lines.all_vertices
#check HasseJump.Clique.Verifier.Weighted.Lines.presents
#check HasseJump.Clique.Verifier.Weighted.Lines.zero_weights
#check HasseJump.Clique.Verifier.Weighted.Lines.name_lt
#check HasseJump.Clique.Verifier.Weighted.Lines.name_injective
#check HasseJump.Clique.Verifier.Weighted.Lines.line_length
#check HasseJump.Clique.Verifier.Weighted.Lines.instruction
#check HasseJump.Clique.Verifier.Weighted.Lines.request_size
#check HasseJump.Clique.Verifier.Weighted.Lines.packet
#check HasseJump.Clique.Verifier.Weighted.Lines.directory_length
#check HasseJump.Clique.Verifier.Weighted.Lines.Full
#check HasseJump.Clique.Verifier.Weighted.Lines.Full.time
#check HasseJump.Clique.Verifier.Weighted.Lines.Full.no_fpt
#check HasseJump.Clique.Verifier.Weighted.Lines.exact_writer

#print axioms HasseJump.Clique.Verifier.PacketDepth.depth
#print axioms HasseJump.Clique.Verifier.PacketDepth.literalBudget
#print axioms HasseJump.Clique.Verifier.PacketDepth.left
#print axioms HasseJump.Clique.Verifier.PacketDepth.right
#print axioms HasseJump.Clique.Verifier.PacketDepth.depth_le_size
#print axioms HasseJump.Clique.Verifier.PacketDepth.eval_bound
#print axioms HasseJump.Clique.Verifier.PacketDepth.list_depth
#print axioms HasseJump.Clique.Verifier.PacketDepth.machine
#print axioms HasseJump.Frontier.Exact.Power.factor
#print axioms HasseJump.Frontier.Exact.Power.absorb
#print axioms HasseJump.Frontier.Exact.Power.base
#print axioms HasseJump.Frontier.Exact.Power.base_ge
#print axioms HasseJump.Frontier.Exact.Power.region_iff_base
#print axioms HasseJump.Frontier.Exact.Power.finalTable
#print axioms HasseJump.Frontier.Exact.Power.final_length
#print axioms HasseJump.Frontier.Exact.Power.pts_final
#print axioms HasseJump.Frontier.Exact.Power.final_time
#print axioms HasseJump.Frontier.Exact.Power.scale
#print axioms HasseJump.Frontier.Exact.Power.Affordable
#print axioms HasseJump.Frontier.Exact.Power.affordable_of_region
#print axioms HasseJump.Frontier.Exact.Power.region_of_affordable
#print axioms HasseJump.Frontier.Exact.Power.affordable_iff
#print axioms HasseJump.AnchorOrder.Batch.unpack
#print axioms HasseJump.AnchorOrder.Batch.unpack_cons
#print axioms HasseJump.AnchorOrder.Batch.unpack_digits
#print axioms HasseJump.AnchorOrder.Batch.unpack_time
#print axioms HasseJump.AnchorOrder.Batch.Mail
#print axioms HasseJump.AnchorOrder.Batch.bits
#print axioms HasseJump.AnchorOrder.Batch.unbox
#print axioms HasseJump.AnchorOrder.Batch.list_encoding
#print axioms HasseJump.AnchorOrder.Batch.bits_spec
#print axioms HasseJump.AnchorOrder.Batch.digit_size
#print axioms HasseJump.AnchorOrder.Batch.bits_size
#print axioms HasseJump.AnchorOrder.Batch.unbox_time
#print axioms HasseJump.WeightedCNF.JumpReduction.readBits
#print axioms HasseJump.WeightedCNF.JumpReduction.readBits_eq
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_size
#print axioms HasseJump.WeightedCNF.JumpReduction.BinaryCost
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_cost
#print axioms HasseJump.Clique.Verifier.Routes.Pair
#print axioms HasseJump.Clique.Verifier.Routes.Rows
#print axioms HasseJump.Clique.Verifier.Routes.select
#print axioms HasseJump.Clique.Verifier.Routes.incoming
#print axioms HasseJump.Clique.Verifier.Routes.outgoing
#print axioms HasseJump.Clique.Verifier.Routes.leaves
#print axioms HasseJump.Clique.Verifier.Routes.has
#print axioms HasseJump.Clique.Verifier.Routes.rectangle
#print axioms HasseJump.Clique.Verifier.Routes.grid
#print axioms HasseJump.Clique.Verifier.Routes.select_eq
#print axioms HasseJump.Clique.Verifier.Routes.leaves_eq
#print axioms HasseJump.Clique.Verifier.Routes.has_iff
#print axioms HasseJump.Clique.Verifier.Routes.rectangle_eq
#print axioms HasseJump.Clique.Verifier.Routes.grid_eq
#print axioms HasseJump.Clique.Verifier.Routes.blankTags
#print axioms HasseJump.Clique.Verifier.Routes.tags
#print axioms HasseJump.Clique.Verifier.Routes.tags_length
#print axioms HasseJump.Clique.Verifier.Routes.tag_mem
#print axioms HasseJump.Clique.Verifier.Routes.tag_position
#print axioms HasseJump.Clique.Verifier.Routes.locate
#print axioms HasseJump.Clique.Verifier.Routes.locate_eq
#print axioms HasseJump.Clique.Verifier.Routes.Env
#print axioms HasseJump.Clique.Verifier.Routes.Input
#print axioms HasseJump.Clique.Verifier.Routes.Output
#print axioms HasseJump.Clique.Verifier.Routes.block
#print axioms HasseJump.Clique.Verifier.Routes.step
#print axioms HasseJump.Clique.Verifier.Routes.emit
#print axioms HasseJump.Clique.Verifier.Routes.read
#print axioms HasseJump.Clique.Verifier.Routes.generate
#print axioms HasseJump.Clique.Verifier.Routes.input
#print axioms HasseJump.Clique.Verifier.Routes.scan_rows
#print axioms HasseJump.Clique.Verifier.Routes.generate_eq
#print axioms HasseJump.Clique.Verifier.Routes.pts_select
#print axioms HasseJump.Clique.Verifier.Routes.pts_leaves
#print axioms HasseJump.Clique.Verifier.Routes.pts_has
#print axioms HasseJump.Clique.Verifier.Routes.pts_grid
#print axioms HasseJump.Clique.Verifier.Routes.pts_block
#print axioms HasseJump.Clique.Verifier.Routes.pts_step
#print axioms HasseJump.Clique.Verifier.Routes.pts_read
#print axioms HasseJump.Clique.Verifier.Routes.blocks_size
#print axioms HasseJump.Clique.Verifier.Routes.pts_blocks
#print axioms HasseJump.Clique.Verifier.Routes.pts_emit
#print axioms HasseJump.Clique.Verifier.Routes.pts_generate
#print axioms HasseJump.Clique.Verifier.Routes.RankArg
#print axioms HasseJump.Clique.Verifier.Routes.SeekArg
#print axioms HasseJump.Clique.Verifier.Routes.rank
#print axioms HasseJump.Clique.Verifier.Routes.seek
#print axioms HasseJump.Clique.Verifier.Routes.pts_rank
#print axioms HasseJump.Clique.Verifier.Routes.pts_seek
#print axioms HasseJump.Clique.Verifier.Routes.size_times
#print axioms HasseJump.Clique.Verifier.Routes.signed_times
#print axioms HasseJump.Clique.Verifier.Routes.rank_eq
#print axioms HasseJump.Clique.Verifier.Routes.seek_eq
#print axioms HasseJump.Clique.Verifier.Routes.RoundTrips
#print axioms HasseJump.Clique.Verifier.Routes.lift_inverse
#print axioms HasseJump.Clique.Verifier.Routes.sizes
#print axioms HasseJump.Clique.Verifier.Routes.signed
#print axioms HasseJump.Clique.Verifier.Routes.BestArg
#print axioms HasseJump.Clique.Verifier.Routes.maximum
#print axioms HasseJump.Clique.Verifier.Routes.optimal
#print axioms HasseJump.Clique.Verifier.Routes.pts_optimal
#print axioms HasseJump.Clique.Verifier.Routes.maximum_eq
#print axioms HasseJump.Clique.Verifier.Routes.optimal_spec
#print axioms HasseJump.Clique.Verifier.Sparse.Circuit.allowance
#print axioms HasseJump.Clique.Verifier.Sparse.Circuit.budget_poly
#print axioms HasseJump.Clique.Verifier.Sparse.Circuit.Uniform
#print axioms HasseJump.Clique.Verifier.Sparse.Circuit.After.uniform
#print axioms HasseJump.Clique.Verifier.Sparse.Circuit.matrix_times
#print axioms HasseJump.Clique.Verifier.Weighted.Ties.mem_layout_of_table
#print axioms HasseJump.Clique.Verifier.Weighted.Ties.table_le_directory
#print axioms HasseJump.Clique.Verifier.Weighted.Ties.directory_lower
#print axioms HasseJump.Clique.Verifier.PacketDepth.directory_depth
#print axioms HasseJump.Clique.Verifier.PacketDepth.directory_time
#print axioms HasseJump.Clique.Verifier.PacketDepth.obstruction
#print axioms HasseJump.Clique.Verifier.PacketDepth.no_fpt
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.Input
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.Vertex
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.vertices
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.expression
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.name
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.request
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.all_vertices
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.presents
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.zero_weights
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.name_lt
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.name_injective
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.line_length
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.instruction
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.request_size
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.packet
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.directory_length
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.Full
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.Full.time
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.Full.no_fpt
#print axioms HasseJump.Clique.Verifier.Weighted.Lines.exact_writer

example (A : Poset → Prop) :
    Frontier.Exact.Power.Affordable treeModel A Frontier.Exact.Power.finalTable ↔
      ∃ d, ∀ P, A P → Frontier.Exact.Power.active d P = true :=
  Frontier.Exact.Power.affordable_iff A

example {P : WeightedCNF.Problem} (r : WeightedCNF.JumpReduction treeModel P) :
    r.BinaryCost ∧ ∀ x, r.readBits (x,(r.ask x).map AnchorOrder.Batch.bits) = P.value x :=
  ⟨r.binary_cost,r.readBits_eq⟩

example : PTS treeModel Routes.generate := Routes.pts_generate

example : Sparse.Circuit.Uniform treeModel Routes.optimal :=
  (Sparse.Circuit.matrix_times treeModel).2.2

example {writer : Weighted.Lines.Input → Sparse.Circuit.Packet}
    (full : Weighted.Lines.Full writer) :
    ¬ FPTComputable treeModel
      (Slots.Syntax.Compiler.byPalette fun a : Weighted.Lines.Input => a.1.1) writer :=
  full.no_fpt

variable {p : Poset} {k : ℕ} {ks : List (Fin k)} {t : Term (Fin p.code.N) (Fin k)}
  {D : Fin p.code.N → Fin p.code.N → Prop}

example (colors : ∀ c, c ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y) (j : ℕ) :
    Routes.RoundTrips p (Sparse.Circuit.prepare ks t) j (Routes.input ks t)
      (Counter.family ks t p.code.rel [] j) :=
  Routes.sizes (p := p) colors term reach j

example (colors : ∀ c, c ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y)
    (w : Fin p.code.N × Fin p.code.N → ℤ) :
    Routes.RoundTrips p (Weighted.Ties.prepare (List.finRange p.code.N) ks w t)
      0 (Routes.input ks t) (SignedDecisions.winners w p.code.rel) :=
  Routes.signed (p := p) (xs := List.finRange p.code.N) (fun x => by simp) colors term reach w

open HasseJump.AnchorOrder.Batch in
#eval show IO Unit from do
  for n in ([0,1,2,3,17,255,256,2^83+3] : List ℕ) do
    unless unpack (digits n.size 2 n) == n do
      throw (IO.userError "exact binary reply did not decode")
  unless unpack [] == 0 && unpack [0,1,0,0] == 2 do
    throw (IO.userError "zero or padded binary reply")

end MaterializationAudit

section RouteReplay
open HasseJump.Clique HasseJump.Clique.Verifier

#eval show IO Unit from do
  let left : Term (Fin 3) (Fin 2) :=
    .paint 1 0 (.paint 1 0 (.fork (.leaf 2 1) (.leaf 0 0)))
  let t : Term (Fin 3) (Fin 2) := .link 0 1 (.link 0 1 (.fork left (.leaf 1 1)))
  let ks : List (Fin 2) := [0,1,0]
  let out := Routes.generate (Routes.input ks t)
  unless out.1 == masks ks t && out.2 == offsets (List.finRange 3) ks.length t &&
      out.1.length == 42 && out.2 == [2,3,22,23,0,1] do
    throw (IO.userError "postorder routes disagree with singleton probes or leaf positions")
  unless out.1.getD 25 [] == [1,7] && out.1.getD 31 [] == [1,7] &&
      out.1.getD 36 [] == [3,5] && out.1.getD 38 [] == [3,5] do
    throw (IO.userError "repeated palette cells after painting both vertices alike")
  let bits := scan out.1 [true,true]
  unless HasseJump.Clique.Verifier.project out.2 bits == [false,true,true,false,false,false] &&
      bits == scan out.1 [false,true,false,false,true,false,false,false,true,true] do
    throw (IO.userError "short matrix, ignored loops or trailing bit")

#eval show IO Unit from do
  let q := Weighted.Lines.request 1 2
  let out := Routes.generate ((q.1.2.1,List.range q.1.1),q.1.2.2)
  unless q.1.1 == 2 && q.1.2.1 == 4 && q.1.2.2.length == 9 &&
      q.1.2.2.take 4 == [(1,0,0),(1,0,1),(1,1,2),(1,1,3)] &&
      HasseJump.CountProgram.Targets.signed 4 q.2 (3,0) == 0 &&
      out.1.length == 40 && out.2 == List.range 8 do
    throw (IO.userError "named line, implicit zero weights or terminal empty child")
  let z := Weighted.Lines.request 2 0
  unless z.1.2.2 == [(0,0,0)] &&
      Routes.generate ((z.1.2.1,List.range z.1.1),z.1.2.2) == ([],[]) do
    throw (IO.userError "zero vertices should give no questions")

end RouteReplay

#check HasseJump.Frontier.Exact.Power.FPTOn
#check HasseJump.Frontier.Exact.Power.SlicePoly
#check HasseJump.Frontier.Exact.Power.BoundedSlices
#check HasseJump.Frontier.Exact.Power.WidthGates
#check HasseJump.Frontier.Exact.Power.slices_of_fpt
#check HasseJump.Frontier.Exact.Power.gates_of_slices
#check HasseJump.Frontier.Exact.Power.bounded_of_gates
#check HasseJump.Frontier.Exact.Power.fpt_of_bounded
#check HasseJump.Frontier.Exact.Power.fpt_iff_bounded
#check HasseJump.Frontier.Exact.Power.fpt_iff_gates
#check HasseJump.Frontier.Exact.Power.fpt_iff_slices
#check HasseJump.Frontier.Exact.Power.discrete
#check HasseJump.Frontier.Exact.Power.discrete_width
#check HasseJump.Frontier.Exact.Power.no_fpt_writer
#check HasseJump.Frontier.Exact.Power.no_fpt_final
#print axioms HasseJump.Frontier.Exact.Power.FPTOn
#print axioms HasseJump.Frontier.Exact.Power.SlicePoly
#print axioms HasseJump.Frontier.Exact.Power.BoundedSlices
#print axioms HasseJump.Frontier.Exact.Power.WidthGates
#print axioms HasseJump.Frontier.Exact.Power.slices_of_fpt
#print axioms HasseJump.Frontier.Exact.Power.gates_of_slices
#print axioms HasseJump.Frontier.Exact.Power.bounded_of_gates
#print axioms HasseJump.Frontier.Exact.Power.fpt_of_bounded
#print axioms HasseJump.Frontier.Exact.Power.fpt_iff_bounded
#print axioms HasseJump.Frontier.Exact.Power.fpt_iff_gates
#print axioms HasseJump.Frontier.Exact.Power.fpt_iff_slices
#print axioms HasseJump.Frontier.Exact.Power.discrete
#print axioms HasseJump.Frontier.Exact.Power.discrete_width
#print axioms HasseJump.Frontier.Exact.Power.no_fpt_writer
#print axioms HasseJump.Frontier.Exact.Power.no_fpt_final

section WidthSliceAudit
open HasseJump.Frontier.Exact.Power HasseTreedepth Param

example (M : CostModel) (A : Poset → Prop) (h : SlicePoly treeModel A finalTable) :
    FPTOn M A finalTable :=
  fpt_of_bounded M ((fpt_iff_bounded A).mp ((fpt_iff_slices A).mpr h))

example : ¬ SlicePoly treeModel (fun _ => True) finalTable := by
  intro h
  obtain ⟨N,cap⟩ := (fpt_iff_bounded _).mp ((fpt_iff_slices _).mpr h)
  have bad := cap (HasseJump.Frontier.Exact.Power.discrete (N 0+1)) trivial
  rw [discrete_width] at bad
  exact Nat.not_succ_le_self (N 0) bad

#eval show IO Unit from do
  let p := HasseJump.Frontier.Exact.Power.discrete 3
  unless (finalTable p).length == 27 do throw (IO.userError "incomplete antichain bank")

end WidthSliceAudit

#check HasseJump.WeightedCNF.JumpReduction.tagged_time
#check HasseJump.AnchorOrder.Batch.binaryAnswer
#check HasseJump.AnchorOrder.Batch.unpack_answer
#check HasseJump.AnchorOrder.Batch.binaryAnswer_size
#check HasseJump.AnchorOrder.Batch.bits_le
#check HasseJump.AnchorOrder.Batch.mail_size
#check HasseJump.AnchorOrder.Batch.countFour_of_binary
#check HasseJump.WeightedCNF.JumpReduction.binary_run
#check HasseJump.WeightedCNF.JumpReduction.binary_transcript
#check HasseJump.WeightedCNF.JumpReduction.fpt_of_binary
#print axioms HasseJump.WeightedCNF.JumpReduction.tagged_time
#print axioms HasseJump.AnchorOrder.Batch.binaryAnswer
#print axioms HasseJump.AnchorOrder.Batch.unpack_answer
#print axioms HasseJump.AnchorOrder.Batch.binaryAnswer_size
#print axioms HasseJump.AnchorOrder.Batch.bits_le
#print axioms HasseJump.AnchorOrder.Batch.mail_size
#print axioms HasseJump.AnchorOrder.Batch.countFour_of_binary
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_run
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_transcript
#print axioms HasseJump.WeightedCNF.JumpReduction.fpt_of_binary

section BinaryMailAudit
open HasseJump.AnchorOrder HasseTreedepth Param

example (q : Batch.Tagged) : csize ([q,q].map Batch.bits) ≤ 2 * csize [q,q] :=
  Batch.mail_size [q,q]

example (M : CostModel) (h : FPTComputable M fours Batch.binaryAnswer) :
    FPTComputable M fours countFour := Batch.countFour_of_binary h

end BinaryMailAudit

#check HasseJump.Clique.Verifier.Sparse.Dense.Entries
#check HasseJump.Clique.Verifier.Sparse.Dense.Same
#check HasseJump.Clique.Verifier.Sparse.Dense.Same.refl
#check HasseJump.Clique.Verifier.Sparse.Dense.Same.trans
#check HasseJump.Clique.Verifier.Sparse.Dense.Same.add
#check HasseJump.Clique.Verifier.Sparse.Dense.Same.mul
#check HasseJump.Clique.Verifier.Sparse.Dense.dot
#check HasseJump.Clique.Verifier.Sparse.Dense.Models
#check HasseJump.Clique.Verifier.Sparse.Dense.send
#check HasseJump.Clique.Verifier.Sparse.Dense.cross
#check HasseJump.Clique.Verifier.Sparse.Dense.literals
#check HasseJump.Clique.Verifier.Sparse.Dense.models_literals
#check HasseJump.Clique.Verifier.Sparse.Dense.Models.send
#check HasseJump.Clique.Verifier.Sparse.Dense.Models.cross
#check HasseJump.Clique.Verifier.Sparse.Dense.collect
#check HasseJump.Clique.Verifier.Sparse.Dense.collect_length
#check HasseJump.Clique.Verifier.Sparse.Dense.Models.collect
#check HasseJump.Clique.Verifier.Sparse.Dense.pack
#check HasseJump.Clique.Verifier.Sparse.Dense.Models.pack
#check HasseJump.Clique.Verifier.Sparse.Dense.grid
#check HasseJump.Clique.Verifier.Sparse.Dense.pack_table
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_collect
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_pack
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_send
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_cross
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_guardBits
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_literals
#check HasseJump.Clique.Verifier.Sparse.Dense.Frame
#check HasseJump.Clique.Verifier.Sparse.Dense.Stack
#check HasseJump.Clique.Verifier.Sparse.Dense.Env
#check HasseJump.Clique.Verifier.Sparse.Dense.Input
#check HasseJump.Clique.Verifier.Sparse.Dense.area
#check HasseJump.Clique.Verifier.Sparse.Dense.delta
#check HasseJump.Clique.Verifier.Sparse.Dense.rest
#check HasseJump.Clique.Verifier.Sparse.Dense.panels
#check HasseJump.Clique.Verifier.Sparse.Dense.fork
#check HasseJump.Clique.Verifier.Sparse.Dense.models_fork
#check HasseJump.Clique.Verifier.Sparse.Dense.colour
#check HasseJump.Clique.Verifier.Sparse.Dense.colour_val
#check HasseJump.Clique.Verifier.Sparse.Dense.candidates
#check HasseJump.Clique.Verifier.Sparse.Dense.tick
#check HasseJump.Clique.Verifier.Sparse.Dense.scan
#check HasseJump.Clique.Verifier.Sparse.Dense.Lookup
#check HasseJump.Clique.Verifier.Sparse.Dense.Lookup.prod
#check HasseJump.Clique.Verifier.Sparse.Dense.Lookup.apply
#check HasseJump.Clique.Verifier.Sparse.Dense.number
#check HasseJump.Clique.Verifier.Sparse.Dense.number_inj
#check HasseJump.Clique.Verifier.Sparse.Dense.finiteCode
#check HasseJump.Clique.Verifier.Sparse.Dense.reportCode
#check HasseJump.Clique.Verifier.Sparse.Dense.panelCode
#check HasseJump.Clique.Verifier.Sparse.Dense.lookup_report
#check HasseJump.Clique.Verifier.Sparse.Dense.lookup_panel
#check HasseJump.Clique.Verifier.Sparse.Dense.lookup_colour
#check HasseJump.Clique.Verifier.Sparse.Dense.lookup_bool
#check HasseJump.Clique.Verifier.Sparse.Dense.lookup_row
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_pass
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_atom
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_joinRows
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_advance
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_grid
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_cells
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_area
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_panels
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_fork
#check HasseJump.Clique.Verifier.Sparse.Dense.Request
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_candidates
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_tick
#check HasseJump.Clique.Verifier.Sparse.Dense.pack_size
#check HasseJump.Clique.Verifier.Sparse.Dense.growth
#check HasseJump.Clique.Verifier.Sparse.Dense.tick_size
#check HasseJump.Clique.Verifier.Sparse.Dense.stack_size
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_stack
#check HasseJump.Clique.Verifier.Sparse.Dense.input
#check HasseJump.Clique.Verifier.Sparse.Dense.route
#check HasseJump.Clique.Verifier.Sparse.Dense.width
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_route
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_width
#check HasseJump.Clique.Verifier.Sparse.Dense.width_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Root
#check HasseJump.Clique.Verifier.Sparse.Dense.root
#check HasseJump.Clique.Verifier.Sparse.Dense.read
#check HasseJump.Clique.Verifier.Sparse.Dense.ask
#check HasseJump.Clique.Verifier.Sparse.Dense.columns
#check HasseJump.Clique.Verifier.Sparse.Dense.index
#check HasseJump.Clique.Verifier.Sparse.Dense.ask_length
#check HasseJump.Clique.Verifier.Sparse.Dense.ask_value
#check HasseJump.Clique.Verifier.Sparse.Dense.ask_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.columns_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.index_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_root
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_read
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_ask
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_columns
#check HasseJump.Clique.Verifier.Sparse.Dense.Walk
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_index
#check HasseJump.Clique.Verifier.Sparse.Dense.RankArg
#check HasseJump.Clique.Verifier.Sparse.Dense.SeekArg
#check HasseJump.Clique.Verifier.Sparse.Dense.BestArg
#check HasseJump.Clique.Verifier.Sparse.Dense.rank
#check HasseJump.Clique.Verifier.Sparse.Dense.seek
#check HasseJump.Clique.Verifier.Sparse.Dense.maximum
#check HasseJump.Clique.Verifier.Sparse.Dense.optimal
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_rank
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_seek
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_maximum
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_optimal
#check HasseJump.Clique.Verifier.Sparse.Dense.rank_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.seek_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.maximum_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.histogram
#check HasseJump.Clique.Verifier.Sparse.Dense.round_trips
#check HasseJump.Clique.Verifier.Sparse.Dense.optimal_spec
#check HasseJump.Clique.Verifier.Sparse.Dense.first_optimum
#check HasseJump.Clique.Verifier.Sparse.Dense.fixed_palette
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Entries
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Same
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Same.refl
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Same.trans
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Same.add
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Same.mul
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.dot
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Models
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.send
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.cross
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.literals
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.models_literals
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Models.send
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Models.cross
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.collect
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.collect_length
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Models.collect
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pack
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Models.pack
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.grid
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pack_table
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_collect
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_pack
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_send
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_cross
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_guardBits
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_literals
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Frame
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Stack
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Env
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Input
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.area
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.delta
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.rest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.panels
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.fork
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.models_fork
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.colour
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.colour_val
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.candidates
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.tick
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.scan
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Lookup
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Lookup.prod
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Lookup.apply
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.number
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.number_inj
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.finiteCode
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.reportCode
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.panelCode
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.lookup_report
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.lookup_panel
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.lookup_colour
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.lookup_bool
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.lookup_row
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_pass
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_atom
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_joinRows
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_advance
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_grid
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_cells
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_area
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_panels
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_fork
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Request
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_candidates
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_tick
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pack_size
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.growth
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.tick_size
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.stack_size
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_stack
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.input
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.route
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.width
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_route
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_width
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.width_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Root
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.root
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.read
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.ask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.columns
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.index
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.ask_length
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.ask_value
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.ask_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.columns_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.index_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_root
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_read
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_ask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_columns
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Walk
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_index
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.RankArg
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.SeekArg
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.BestArg
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.rank
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.seek
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.maximum
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.optimal
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_rank
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_seek
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_maximum
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_optimal
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.rank_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.seek_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.maximum_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.histogram
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.round_trips
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.optimal_spec
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.first_optimum
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.fixed_palette

#check HasseJump.Clique.Verifier.Sparse.Dense.Answer
#check HasseJump.Clique.Verifier.Sparse.Dense.failure
#check HasseJump.Clique.Verifier.Sparse.Dense.raw
#check HasseJump.Clique.Verifier.Sparse.Dense.accept
#check HasseJump.Clique.Verifier.Sparse.Dense.solve
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_raw
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_accept
#check HasseJump.Clique.Verifier.Sparse.Dense.pts_solve
#check HasseJump.Clique.Verifier.Sparse.Dense.cycle
#check HasseJump.Clique.Verifier.Sparse.Dense.total
#check HasseJump.Clique.Verifier.Sparse.Dense.accept_iff
#check HasseJump.Clique.Verifier.Sparse.Dense.reject
#check HasseJump.Clique.Verifier.Sparse.Dense.solve_spec
#check HasseJump.Clique.Verifier.Sparse.Dense.zero_valid
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Answer
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.failure
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.raw
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.accept
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.solve
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_raw
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_accept
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.pts_solve
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.cycle
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.total
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.accept_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.reject
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.solve_spec
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.zero_valid

#check HasseJump.Frontier.Exact.Active.extra
#check HasseJump.Frontier.Exact.Active.expand
#check HasseJump.Frontier.Exact.Active.expand_pass
#check HasseJump.Frontier.Exact.Active.table
#check HasseJump.Frontier.Exact.Active.table_length
#check HasseJump.Frontier.Exact.Active.present
#check HasseJump.Frontier.Exact.Active.core
#check HasseJump.Frontier.Exact.Active.table_size
#check HasseJump.Frontier.Exact.Active.pts_incident
#check HasseJump.Frontier.Exact.Active.pts_vertices
#check HasseJump.Frontier.Exact.Active.pts_isolates
#check HasseJump.Frontier.Exact.Active.pts_extra
#check HasseJump.Frontier.Exact.Active.pts_expand
#check HasseJump.Frontier.Exact.Active.pts_table
#check HasseJump.Frontier.Exact.Active.allowance
#check HasseJump.Frontier.Exact.Active.test
#check HasseJump.Frontier.Exact.Active.test_iff
#check HasseJump.Frontier.Exact.Active.bounded
#check HasseJump.Frontier.Exact.Active.bounded_power
#check HasseJump.Frontier.Exact.Active.report
#check HasseJump.Frontier.Exact.Active.guarded
#check HasseJump.Frontier.Exact.Active.enabledAt
#check HasseJump.Frontier.Exact.Active.guarded_eq
#check HasseJump.Frontier.Exact.Active.guarded_spec
#check HasseJump.Frontier.Exact.Active.fits
#check HasseJump.Frontier.Exact.Active.fits_exact
#check HasseJump.Frontier.Exact.Active.fits_of_enabled
#check HasseJump.Frontier.Exact.Active.extends_old
#check HasseJump.Frontier.Exact.Active.pts_report
#check HasseJump.Frontier.Exact.Active.report_time
#check HasseJump.Frontier.Exact.Active.guarded_time
#check HasseJump.Frontier.Exact.Active.fpt_guarded
#check HasseJump.Frontier.Exact.Active.exact_on
#check HasseJump.Frontier.Exact.Active.OnFamily
#check HasseJump.Frontier.Exact.Active.OnFamily.add
#check HasseJump.Frontier.Exact.Active.OnFamily.poly
#check HasseJump.Frontier.Exact.Active.smallTable
#check HasseJump.Frontier.Exact.Active.small_of_writer
#check HasseJump.Frontier.Exact.Active.writer_of_small
#check HasseJump.Frontier.Exact.Active.writer_iff
#check HasseJump.Frontier.Exact.Active.joint_of_small
#check HasseJump.Frontier.Exact.Active.lift_length
#check HasseJump.Frontier.Exact.Active.matching
#check HasseJump.Frontier.Exact.Active.matching_width
#check HasseJump.Frontier.Exact.Active.matching_length
#check HasseJump.Frontier.Exact.Active.no_matching_writer
#check HasseJump.Frontier.Exact.Active.no_fpt_reduced
#check HasseJump.Frontier.Exact.Active.searchAt
#check HasseJump.Frontier.Exact.Active.reject
#check HasseJump.Frontier.Exact.Active.least
#check HasseJump.Frontier.Exact.Active.bestTape
#check HasseJump.Frontier.Exact.Active.searchAt_iff
#check HasseJump.Frontier.Exact.Active.least_eq
#check HasseJump.Frontier.Exact.Active.bestTape_spec
#check HasseJump.Frontier.Exact.Active.joint
#check HasseJump.Frontier.Exact.Active.joint_spec
#check HasseJump.Frontier.Exact.Active.incident
#check HasseJump.Frontier.Exact.Active.vertices
#check HasseJump.Frontier.Exact.Active.isolates
#check HasseJump.Frontier.Exact.Active.support
#check HasseJump.Frontier.Exact.Active.in_support
#check HasseJump.Frontier.Exact.Active.endpoints
#check HasseJump.Frontier.Exact.Active.vertices_eq
#check HasseJump.Frontier.Exact.Active.isolates_eq
#check HasseJump.Frontier.Exact.Active.vertices_length
#check HasseJump.Frontier.Exact.Active.key_in
#check HasseJump.Frontier.Exact.Active.separate
#check HasseJump.Frontier.Exact.Active.pts_searchAt
#check HasseJump.Frontier.Exact.Active.pts_least
#check HasseJump.Frontier.Exact.Active.pts_bestTape
#check HasseJump.Frontier.Exact.Active.ActivePad
#check HasseJump.Frontier.Exact.Active.pts_padded
#check HasseJump.Frontier.Exact.Active.bestTape_time
#check HasseJump.Frontier.Exact.Active.joint_time
#check HasseJump.Frontier.Exact.Active.reducedTable
#check HasseJump.Frontier.Exact.Active.reduced_length
#check HasseJump.Frontier.Exact.Active.pts_reduced
#check HasseJump.Frontier.Exact.Active.reduced_time
#check HasseJump.Frontier.Exact.Active.affordable_of_fits
#check HasseJump.Frontier.Exact.Active.fits_of_affordable
#check HasseJump.Frontier.Exact.Active.affordable_iff_enabled
#check HasseJump.Frontier.Exact.Active.discrete_length
#check HasseJump.Frontier.Exact.Active.discrete_exact
#print axioms HasseJump.Frontier.Exact.Active.extra
#print axioms HasseJump.Frontier.Exact.Active.expand
#print axioms HasseJump.Frontier.Exact.Active.expand_pass
#print axioms HasseJump.Frontier.Exact.Active.table
#print axioms HasseJump.Frontier.Exact.Active.table_length
#print axioms HasseJump.Frontier.Exact.Active.present
#print axioms HasseJump.Frontier.Exact.Active.core
#print axioms HasseJump.Frontier.Exact.Active.table_size
#print axioms HasseJump.Frontier.Exact.Active.pts_incident
#print axioms HasseJump.Frontier.Exact.Active.pts_vertices
#print axioms HasseJump.Frontier.Exact.Active.pts_isolates
#print axioms HasseJump.Frontier.Exact.Active.pts_extra
#print axioms HasseJump.Frontier.Exact.Active.pts_expand
#print axioms HasseJump.Frontier.Exact.Active.pts_table
#print axioms HasseJump.Frontier.Exact.Active.allowance
#print axioms HasseJump.Frontier.Exact.Active.test
#print axioms HasseJump.Frontier.Exact.Active.test_iff
#print axioms HasseJump.Frontier.Exact.Active.bounded
#print axioms HasseJump.Frontier.Exact.Active.bounded_power
#print axioms HasseJump.Frontier.Exact.Active.report
#print axioms HasseJump.Frontier.Exact.Active.guarded
#print axioms HasseJump.Frontier.Exact.Active.enabledAt
#print axioms HasseJump.Frontier.Exact.Active.guarded_eq
#print axioms HasseJump.Frontier.Exact.Active.guarded_spec
#print axioms HasseJump.Frontier.Exact.Active.fits
#print axioms HasseJump.Frontier.Exact.Active.fits_exact
#print axioms HasseJump.Frontier.Exact.Active.fits_of_enabled
#print axioms HasseJump.Frontier.Exact.Active.extends_old
#print axioms HasseJump.Frontier.Exact.Active.pts_report
#print axioms HasseJump.Frontier.Exact.Active.report_time
#print axioms HasseJump.Frontier.Exact.Active.guarded_time
#print axioms HasseJump.Frontier.Exact.Active.fpt_guarded
#print axioms HasseJump.Frontier.Exact.Active.exact_on
#print axioms HasseJump.Frontier.Exact.Active.OnFamily
#print axioms HasseJump.Frontier.Exact.Active.OnFamily.add
#print axioms HasseJump.Frontier.Exact.Active.OnFamily.poly
#print axioms HasseJump.Frontier.Exact.Active.smallTable
#print axioms HasseJump.Frontier.Exact.Active.small_of_writer
#print axioms HasseJump.Frontier.Exact.Active.writer_of_small
#print axioms HasseJump.Frontier.Exact.Active.writer_iff
#print axioms HasseJump.Frontier.Exact.Active.joint_of_small
#print axioms HasseJump.Frontier.Exact.Active.lift_length
#print axioms HasseJump.Frontier.Exact.Active.matching
#print axioms HasseJump.Frontier.Exact.Active.matching_width
#print axioms HasseJump.Frontier.Exact.Active.matching_length
#print axioms HasseJump.Frontier.Exact.Active.no_matching_writer
#print axioms HasseJump.Frontier.Exact.Active.no_fpt_reduced
#print axioms HasseJump.Frontier.Exact.Active.searchAt
#print axioms HasseJump.Frontier.Exact.Active.reject
#print axioms HasseJump.Frontier.Exact.Active.least
#print axioms HasseJump.Frontier.Exact.Active.bestTape
#print axioms HasseJump.Frontier.Exact.Active.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Active.least_eq
#print axioms HasseJump.Frontier.Exact.Active.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Active.joint
#print axioms HasseJump.Frontier.Exact.Active.joint_spec
#print axioms HasseJump.Frontier.Exact.Active.incident
#print axioms HasseJump.Frontier.Exact.Active.vertices
#print axioms HasseJump.Frontier.Exact.Active.isolates
#print axioms HasseJump.Frontier.Exact.Active.support
#print axioms HasseJump.Frontier.Exact.Active.in_support
#print axioms HasseJump.Frontier.Exact.Active.endpoints
#print axioms HasseJump.Frontier.Exact.Active.vertices_eq
#print axioms HasseJump.Frontier.Exact.Active.isolates_eq
#print axioms HasseJump.Frontier.Exact.Active.vertices_length
#print axioms HasseJump.Frontier.Exact.Active.key_in
#print axioms HasseJump.Frontier.Exact.Active.separate
#print axioms HasseJump.Frontier.Exact.Active.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Active.pts_least
#print axioms HasseJump.Frontier.Exact.Active.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Active.ActivePad
#print axioms HasseJump.Frontier.Exact.Active.pts_padded
#print axioms HasseJump.Frontier.Exact.Active.bestTape_time
#print axioms HasseJump.Frontier.Exact.Active.joint_time
#print axioms HasseJump.Frontier.Exact.Active.reducedTable
#print axioms HasseJump.Frontier.Exact.Active.reduced_length
#print axioms HasseJump.Frontier.Exact.Active.pts_reduced
#print axioms HasseJump.Frontier.Exact.Active.reduced_time
#print axioms HasseJump.Frontier.Exact.Active.affordable_of_fits
#print axioms HasseJump.Frontier.Exact.Active.fits_of_affordable
#print axioms HasseJump.Frontier.Exact.Active.affordable_iff_enabled
#print axioms HasseJump.Frontier.Exact.Active.discrete_length
#print axioms HasseJump.Frontier.Exact.Active.discrete_exact

section ActiveWidthAudit
open HasseJump.Frontier.Exact HasseTreedepth Param

example (M : CostModel) (A : Poset → Prop) (h : Power.FPTOn treeModel A Active.reducedTable) :
    ∃ t, M.Runs Active.joint t ∧ Active.OnFamily A t :=
  Active.joint_of_small M ((Active.writer_iff A).mp h)

example (n : ℕ) : (Active.reducedTable (Active.matching n)).length = 3^(2*n) :=
  Active.matching_length n

#eval show IO Unit from do
  let p := Power.discrete 3
  unless (Active.reducedTable p).length == 1 &&
      Active.bestTape p == (0,[(true,[]),(true,[0]),(false,[]),(true,[1]),(false,[]),
        (true,[2]),(false,[])]) do
    throw (IO.userError "isolated vertices and empty forks")

end ActiveWidthAudit

#check HasseJump.CountingEncode.cell
#check HasseJump.CountingEncode.panel
#check HasseJump.CountingEncode.collect
#check HasseJump.CountingEncode.write
#check HasseJump.CountingEncode.budget
#check HasseJump.CountingEncode.write_eq
#check HasseJump.CountingEncode.unpack_write
#check HasseJump.CountingEncode.panel_size
#check HasseJump.CountingEncode.pts_collect
#check HasseJump.CountingEncode.word
#check HasseJump.CountingEncode.HasWidth
#check HasseJump.CountingEncode.writer_bound
#check HasseJump.CountingEncode.word_size
#check HasseJump.CountingEncode.word_iff
#check HasseJump.AnchorOrder.Batch.counter_width
#check HasseJump.AnchorOrder.Batch.counter_iff
#check HasseJump.WeightedCNF.model_bits
#check HasseJump.WeightedCNF.source_width
#check HasseJump.WeightedCNF.source_iff
#check HasseJump.WeightedCNF.JumpReduction.WordCost
#check HasseJump.WeightedCNF.JumpReduction.word_cost
#check HasseJump.WeightedCNF.JumpReduction.WordRun
#check HasseJump.WeightedCNF.JumpReduction.word_run
#check HasseJump.CountingEncode.cell_time
#check HasseJump.CountingEncode.panel_time
#check HasseJump.CountingEncode.write_time
#print axioms HasseJump.CountingEncode.cell
#print axioms HasseJump.CountingEncode.panel
#print axioms HasseJump.CountingEncode.collect
#print axioms HasseJump.CountingEncode.write
#print axioms HasseJump.CountingEncode.budget
#print axioms HasseJump.CountingEncode.write_eq
#print axioms HasseJump.CountingEncode.unpack_write
#print axioms HasseJump.CountingEncode.panel_size
#print axioms HasseJump.CountingEncode.pts_collect
#print axioms HasseJump.CountingEncode.word
#print axioms HasseJump.CountingEncode.HasWidth
#print axioms HasseJump.CountingEncode.writer_bound
#print axioms HasseJump.CountingEncode.word_size
#print axioms HasseJump.CountingEncode.word_iff
#print axioms HasseJump.AnchorOrder.Batch.counter_width
#print axioms HasseJump.AnchorOrder.Batch.counter_iff
#print axioms HasseJump.WeightedCNF.model_bits
#print axioms HasseJump.WeightedCNF.source_width
#print axioms HasseJump.WeightedCNF.source_iff
#print axioms HasseJump.WeightedCNF.JumpReduction.WordCost
#print axioms HasseJump.WeightedCNF.JumpReduction.word_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.WordRun
#print axioms HasseJump.WeightedCNF.JumpReduction.word_run
#print axioms HasseJump.CountingEncode.cell_time
#print axioms HasseJump.CountingEncode.panel_time
#print axioms HasseJump.CountingEncode.write_time

section WordOutputAudit
open HasseTreedepth Param HasseJump.AnchorOrder

example (M : CostModel) (h : FPTComputable M fours countFour) :
    FPTComputable M fours Batch.binaryAnswer := (Batch.counter_iff (M := M)).mpr h

example (a w : ℕ) (h : a.size ≤ w) :
    Batch.unpack (HasseJump.CountingEncode.write (a,w)) = a :=
  HasseJump.CountingEncode.unpack_write a w h

#eval show IO Unit from do
  unless HasseJump.CountingEncode.write (0,9) == [] &&
      HasseJump.CountingEncode.write (18,10) == [0,1,0,0,1] &&
      HasseJump.CountingEncode.write (18,4) == [0,1,0,0] do
    throw (IO.userError "significance filter on exact and truncated digits")

end WordOutputAudit

#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Tracks
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.push
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.fold
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.ask_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Cube
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Book
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.triple
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.flag
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.bit
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.unite
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Labels
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Good
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_triple
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_square
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_bits
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_choices
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_mergeKey
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_mergeSheets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_rewrite
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_flags
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies.image
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies.same
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies.map
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies.prod
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves.send
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves.cross
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves.collect
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves.pack
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.pair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.onto
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.bools
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.colours
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.subsets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.covered
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.sets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.raws
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.unique
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.mem
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.addr
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.inj
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.lookup
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.codes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.reports
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.matrices
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.assemble
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.assemble_good
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.generate
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.generate_good
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.exists_good
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Data
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Arg
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Key
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Sheet
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Pile
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Context
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.data
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.square
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.bits
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.choices
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.mergeKey
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.mergeSheets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.tint
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.transform
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.propose
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.keys
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.keep
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.push
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.ask
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.ask_length
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Task
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_propose
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_keys
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_push
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.increase
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.push_size
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pile_size
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_pile
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_ask
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.ColumnsArg
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.MatrixArg
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.WalkArg
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.columns
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.index
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.source
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.rank
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.seek
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.maximum
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.accept
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.solve
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_columns
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_index
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_source
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_rank
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_seek
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_maximum
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_accept
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_solve
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.columns_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.index_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.rank_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.seek_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.maximum_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.accept_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.solve_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.histogram
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.round_trips
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.cycle
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.reject
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.solve_spec
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.attach
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.supplied
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.byPalette
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Advised
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.advised
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Advised.slices
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Advised.generate
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.palette_advice
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.solver_slices
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.queries_fpt
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.solver_fpt
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Labels.key
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Labels.key_inj
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.square_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.bits_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.choices
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.merge
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.context
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned.nil
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned.tail
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned.keep
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned.cons
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.tint_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.propose
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Tracks
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.push
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.fold
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.ask_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Cube
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Book
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.triple
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.flag
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.bit
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.unite
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Labels
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Good
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_triple
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_square
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_bits
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_choices
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_mergeKey
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_mergeSheets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_rewrite
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_flags
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies.image
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies.same
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies.map
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Copies.prod
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves.send
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves.cross
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves.collect
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Moves.pack
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.pair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.onto
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.bools
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.colours
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.subsets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.covered
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.sets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.raws
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.unique
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.mem
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.addr
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.inj
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.lookup
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Domain.codes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.reports
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.matrices
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.assemble
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.assemble_good
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.generate
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.generate_good
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.exists_good
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Data
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Arg
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Key
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Sheet
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Pile
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Context
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.data
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.square
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.bits
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.choices
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.mergeKey
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.mergeSheets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.tint
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.transform
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.propose
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.keys
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.keep
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.push
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.ask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.ask_length
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Task
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_propose
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_keys
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_push
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.increase
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.push_size
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pile_size
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_pile
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_ask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.ColumnsArg
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.MatrixArg
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.WalkArg
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.columns
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.index
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.source
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.rank
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.seek
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.maximum
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.accept
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.solve
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_columns
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_index
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_source
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_rank
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_seek
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_maximum
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_accept
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.pts_solve
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.columns_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.index_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.rank_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.seek_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.maximum_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.accept_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.solve_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.histogram
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.round_trips
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.cycle
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.reject
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.solve_spec
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.attach
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.supplied
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.byPalette
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Advised
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.advised
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Advised.slices
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Advised.generate
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.palette_advice
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.solver_slices
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.queries_fpt
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.solver_fpt
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Labels.key
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Labels.key_inj
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.square_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.bits_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.choices
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.merge
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.context
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned.nil
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned.tail
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned.keep
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Aligned.cons
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.tint_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Describes.propose

#check HasseJump.Frontier.Exact.Blocks.pts_reached
#check HasseJump.Frontier.Exact.Blocks.pts_label
#check HasseJump.Frontier.Exact.Blocks.pts_members
#check HasseJump.Frontier.Exact.Blocks.pts_remaining
#check HasseJump.Frontier.Exact.Blocks.pts_largest
#check HasseJump.Frontier.Exact.Blocks.table_length
#check HasseJump.Frontier.Exact.Blocks.table_size
#check HasseJump.Frontier.Exact.Blocks.pts_keys
#check HasseJump.Frontier.Exact.Blocks.pts_table
#check HasseJump.Frontier.Exact.Blocks.finalTable
#check HasseJump.Frontier.Exact.Blocks.final_length
#check HasseJump.Frontier.Exact.Blocks.final_bounds
#check HasseJump.Frontier.Exact.Blocks.final_time
#check HasseJump.Frontier.Exact.Blocks.smallTable
#check HasseJump.Frontier.Exact.Blocks.small_of_writer
#check HasseJump.Frontier.Exact.Blocks.writer_of_small
#check HasseJump.Frontier.Exact.Blocks.writer_iff
#check HasseJump.Frontier.Exact.Blocks.joint_of_small
#check HasseJump.Frontier.Exact.Blocks.members
#check HasseJump.Frontier.Exact.Blocks.remaining
#check HasseJump.Frontier.Exact.Blocks.largest
#check HasseJump.Frontier.Exact.Blocks.keys
#check HasseJump.Frontier.Exact.Blocks.table
#check HasseJump.Frontier.Exact.Blocks.members_eq
#check HasseJump.Frontier.Exact.Blocks.members_length
#check HasseJump.Frontier.Exact.Blocks.le_largest
#check HasseJump.Frontier.Exact.Blocks.largest_le_iff
#check HasseJump.Frontier.Exact.Blocks.suffix_key
#check HasseJump.Frontier.Exact.Blocks.local_key
#check HasseJump.Frontier.Exact.Blocks.keep
#check HasseJump.Frontier.Exact.Blocks.present
#check HasseJump.Frontier.Exact.Blocks.matching_largest
#check HasseJump.Frontier.Exact.Blocks.matching_bound
#check HasseJump.Frontier.Exact.Blocks.matching_small
#check HasseJump.Frontier.Exact.Blocks.matching_writer
#check HasseJump.Frontier.Exact.Blocks.searchAt
#check HasseJump.Frontier.Exact.Blocks.reject
#check HasseJump.Frontier.Exact.Blocks.least
#check HasseJump.Frontier.Exact.Blocks.bestTape
#check HasseJump.Frontier.Exact.Blocks.searchAt_iff
#check HasseJump.Frontier.Exact.Blocks.least_eq
#check HasseJump.Frontier.Exact.Blocks.bestTape_spec
#check HasseJump.Frontier.Exact.Blocks.joint
#check HasseJump.Frontier.Exact.Blocks.joint_spec
#check HasseJump.Frontier.Exact.Blocks.step
#check HasseJump.Frontier.Exact.Blocks.reached
#check HasseJump.Frontier.Exact.Blocks.label
#check HasseJump.Frontier.Exact.Blocks.group
#check HasseJump.Frontier.Exact.Blocks.suffix
#check HasseJump.Frontier.Exact.Blocks.mem_group
#check HasseJump.Frontier.Exact.Blocks.mem_suffix
#check HasseJump.Frontier.Exact.Blocks.reached_iff
#check HasseJump.Frontier.Exact.Blocks.label_mem
#check HasseJump.Frontier.Exact.Blocks.label_lt
#check HasseJump.Frontier.Exact.Blocks.label_edge
#check HasseJump.Frontier.Exact.Blocks.closed_eq
#check HasseJump.Frontier.Exact.Blocks.separate
#check HasseJump.Frontier.Exact.Blocks.entrance
#check HasseJump.Frontier.Exact.Blocks.partition
#check HasseJump.Frontier.Exact.Blocks.suffix_present
#check HasseJump.Frontier.Exact.Blocks.pts_searchAt
#check HasseJump.Frontier.Exact.Blocks.pts_least
#check HasseJump.Frontier.Exact.Blocks.pts_bestTape
#check HasseJump.Frontier.Exact.Blocks.BlockPad
#check HasseJump.Frontier.Exact.Blocks.pts_padded
#check HasseJump.Frontier.Exact.Blocks.bestTape_time
#check HasseJump.Frontier.Exact.Blocks.joint_time
#check HasseJump.WeightedCNF.JumpReduction.bitRows
#check HasseJump.WeightedCNF.JumpReduction.bit_deletions
#check HasseJump.WeightedCNF.JumpReduction.bit_size
#check HasseJump.WeightedCNF.JumpReduction.bit_reply_size
#check HasseJump.WeightedCNF.JumpReduction.bit_correct
#check HasseJump.WeightedCNF.JumpReduction.PositionCost
#check HasseJump.WeightedCNF.JumpReduction.position_cost
#check HasseJump.CountingPosition.Row
#check HasseJump.CountingPosition.width
#check HasseJump.CountingPosition.expand
#check HasseJump.CountingPosition.reply
#check HasseJump.CountingPosition.expand_time
#check HasseJump.CountingPosition.reply_eq
#check HasseJump.CountingPosition.replies_eq
#check HasseJump.CountingPosition.width_le
#check HasseJump.CountingPosition.calls_le
#check HasseJump.CountingPosition.replies_le
#check HasseJump.CountingPosition.questions_le
#check HasseJump.WeightedCNF.JumpReduction.position_replies
#check HasseJump.WeightedCNF.JumpReduction.PositionRun
#check HasseJump.WeightedCNF.JumpReduction.position_run
#check HasseJump.CountingPosition.problem
#check HasseJump.CountingPosition.lookupSize
#check HasseJump.CountingPosition.lookup_time
#check HasseJump.CountingPosition.digit_code
#check HasseJump.CountingPosition.charge
#check HasseJump.CountingPosition.of_counter
#check HasseJump.CountingPosition.row_eq
#check HasseJump.CountingPosition.digit_time
#check HasseJump.CountingPosition.scan_time
#check HasseJump.CountingPosition.counter_iff
#check HasseJump.CountingPosition.four_iff
#check HasseJump.CountingPosition.source_iff
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.locate
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.locate_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.locateTime
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Pool
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pool
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.can_pool
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pool_entries
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pool_masks
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.address
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.panelId
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.address_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.panelId_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Test
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.together
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.contained
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.equalSet
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.equalRaw
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.sameColour
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.sameBit
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.sameMask
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.sameEntry
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.contained_iff
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.sets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.raw
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.tests_bit
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.tests_colour
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.tests_entry
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.tests_mask
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.use
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.pair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.sub
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.sets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.raw
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_bit
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_colour
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_mask
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_entry
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.keepList
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.BaseData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.More
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.StoreData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.marked
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.baseRead
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.moreRead
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.readOne
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.readTwo
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.readThree
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.storeRead
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Entry
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.portMap
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.entryRead
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.extendLists
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.choicesOf
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.rawLists
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.entries
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Mask
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.masks
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.can_pts
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.comp
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.pair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.cross
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.expand
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.raw
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.can_entries
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.can_masks
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.setRead
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.pair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.bits
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.mark
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.sets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.raw
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.layer
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.colour
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.colour_val
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.writes_colours
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.entries_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.maskRead
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.masks_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.flagsData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.cellsData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.changes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.unions
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.fill
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.flagsData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.cellsData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.paints_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.links_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.unions_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.fill_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_address
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_flagsData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_cellsData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_changes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_unions
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_fill
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.hasPair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.collision
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.roomTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.slotTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.backedTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.guardTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.mask_iff
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.hasPair_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.collision_iff
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.roomTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.slotTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.backedTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.guardTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_hasPair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_collision
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_roomTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_slotTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_backedTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_guardTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.mergeData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.mergeData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_mergeData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.startData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.startData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_startData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.up
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.extra
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.base
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.liftMap
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.applyStore
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.up
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.mapped_image
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.extra
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.pairMap
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.arcs
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.base
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.readPair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.movePair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.liftMap
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.store
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.up
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.pairMap
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.rows
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.extra
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.base
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.liftMap
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.store
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.branchRule
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.branchRead
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.taggedPair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.branchRule_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.taggedPair_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.crossData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.clearData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.spliceRule
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.connectData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.forkData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.crossData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.clearData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.connectData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.forkData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_branchRule
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_taggedPair
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TaggedPort
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_crossData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.SpliceEnv
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_clearData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_spliceRule
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_connectData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_forkData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_implies
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_hits
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_meets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_one
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_atPoints
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_inside
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_escapes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_reachesTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_prior
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_project
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_degreeTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_coverTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_pairTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_rootTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_closedTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_finalTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.implies
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.implies_iff
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.hits
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.meets
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.one
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.atPoints
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.inside
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.escapes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.reachesTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.prior
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.project
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.any_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.hits_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.meets_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.one_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.atPoints_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.inside_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.escapes_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.reachesTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.prior_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.project_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.degreeTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.coverTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pairTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.rootTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.closedTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.degreeTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.coverTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pairTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.rootTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.closedTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.finalTest
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.finalTest_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.initData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.endBit
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Change
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.unary
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.changeData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_unary
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_changeData
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.initData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.endBit_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.operation
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.changeData_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.paint_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.link_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.generate_runs
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.uniform_queries
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.uniform_solver

#print axioms HasseJump.Frontier.Exact.Blocks.pts_reached
#print axioms HasseJump.Frontier.Exact.Blocks.pts_label
#print axioms HasseJump.Frontier.Exact.Blocks.pts_members
#print axioms HasseJump.Frontier.Exact.Blocks.pts_remaining
#print axioms HasseJump.Frontier.Exact.Blocks.pts_largest
#print axioms HasseJump.Frontier.Exact.Blocks.table_length
#print axioms HasseJump.Frontier.Exact.Blocks.table_size
#print axioms HasseJump.Frontier.Exact.Blocks.pts_keys
#print axioms HasseJump.Frontier.Exact.Blocks.pts_table
#print axioms HasseJump.Frontier.Exact.Blocks.finalTable
#print axioms HasseJump.Frontier.Exact.Blocks.final_length
#print axioms HasseJump.Frontier.Exact.Blocks.final_bounds
#print axioms HasseJump.Frontier.Exact.Blocks.final_time
#print axioms HasseJump.Frontier.Exact.Blocks.smallTable
#print axioms HasseJump.Frontier.Exact.Blocks.small_of_writer
#print axioms HasseJump.Frontier.Exact.Blocks.writer_of_small
#print axioms HasseJump.Frontier.Exact.Blocks.writer_iff
#print axioms HasseJump.Frontier.Exact.Blocks.joint_of_small
#print axioms HasseJump.Frontier.Exact.Blocks.members
#print axioms HasseJump.Frontier.Exact.Blocks.remaining
#print axioms HasseJump.Frontier.Exact.Blocks.largest
#print axioms HasseJump.Frontier.Exact.Blocks.keys
#print axioms HasseJump.Frontier.Exact.Blocks.table
#print axioms HasseJump.Frontier.Exact.Blocks.members_eq
#print axioms HasseJump.Frontier.Exact.Blocks.members_length
#print axioms HasseJump.Frontier.Exact.Blocks.le_largest
#print axioms HasseJump.Frontier.Exact.Blocks.largest_le_iff
#print axioms HasseJump.Frontier.Exact.Blocks.suffix_key
#print axioms HasseJump.Frontier.Exact.Blocks.local_key
#print axioms HasseJump.Frontier.Exact.Blocks.keep
#print axioms HasseJump.Frontier.Exact.Blocks.present
#print axioms HasseJump.Frontier.Exact.Blocks.matching_largest
#print axioms HasseJump.Frontier.Exact.Blocks.matching_bound
#print axioms HasseJump.Frontier.Exact.Blocks.matching_small
#print axioms HasseJump.Frontier.Exact.Blocks.matching_writer
#print axioms HasseJump.Frontier.Exact.Blocks.searchAt
#print axioms HasseJump.Frontier.Exact.Blocks.reject
#print axioms HasseJump.Frontier.Exact.Blocks.least
#print axioms HasseJump.Frontier.Exact.Blocks.bestTape
#print axioms HasseJump.Frontier.Exact.Blocks.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Blocks.least_eq
#print axioms HasseJump.Frontier.Exact.Blocks.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Blocks.joint
#print axioms HasseJump.Frontier.Exact.Blocks.joint_spec
#print axioms HasseJump.Frontier.Exact.Blocks.step
#print axioms HasseJump.Frontier.Exact.Blocks.reached
#print axioms HasseJump.Frontier.Exact.Blocks.label
#print axioms HasseJump.Frontier.Exact.Blocks.group
#print axioms HasseJump.Frontier.Exact.Blocks.suffix
#print axioms HasseJump.Frontier.Exact.Blocks.mem_group
#print axioms HasseJump.Frontier.Exact.Blocks.mem_suffix
#print axioms HasseJump.Frontier.Exact.Blocks.reached_iff
#print axioms HasseJump.Frontier.Exact.Blocks.label_mem
#print axioms HasseJump.Frontier.Exact.Blocks.label_lt
#print axioms HasseJump.Frontier.Exact.Blocks.label_edge
#print axioms HasseJump.Frontier.Exact.Blocks.closed_eq
#print axioms HasseJump.Frontier.Exact.Blocks.separate
#print axioms HasseJump.Frontier.Exact.Blocks.entrance
#print axioms HasseJump.Frontier.Exact.Blocks.partition
#print axioms HasseJump.Frontier.Exact.Blocks.suffix_present
#print axioms HasseJump.Frontier.Exact.Blocks.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Blocks.pts_least
#print axioms HasseJump.Frontier.Exact.Blocks.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Blocks.BlockPad
#print axioms HasseJump.Frontier.Exact.Blocks.pts_padded
#print axioms HasseJump.Frontier.Exact.Blocks.bestTape_time
#print axioms HasseJump.Frontier.Exact.Blocks.joint_time
#print axioms HasseJump.WeightedCNF.JumpReduction.bitRows
#print axioms HasseJump.WeightedCNF.JumpReduction.bit_deletions
#print axioms HasseJump.WeightedCNF.JumpReduction.bit_size
#print axioms HasseJump.WeightedCNF.JumpReduction.bit_reply_size
#print axioms HasseJump.WeightedCNF.JumpReduction.bit_correct
#print axioms HasseJump.WeightedCNF.JumpReduction.PositionCost
#print axioms HasseJump.WeightedCNF.JumpReduction.position_cost
#print axioms HasseJump.CountingPosition.Row
#print axioms HasseJump.CountingPosition.width
#print axioms HasseJump.CountingPosition.expand
#print axioms HasseJump.CountingPosition.reply
#print axioms HasseJump.CountingPosition.expand_time
#print axioms HasseJump.CountingPosition.reply_eq
#print axioms HasseJump.CountingPosition.replies_eq
#print axioms HasseJump.CountingPosition.width_le
#print axioms HasseJump.CountingPosition.calls_le
#print axioms HasseJump.CountingPosition.replies_le
#print axioms HasseJump.CountingPosition.questions_le
#print axioms HasseJump.WeightedCNF.JumpReduction.position_replies
#print axioms HasseJump.WeightedCNF.JumpReduction.PositionRun
#print axioms HasseJump.WeightedCNF.JumpReduction.position_run
#print axioms HasseJump.CountingPosition.problem
#print axioms HasseJump.CountingPosition.lookupSize
#print axioms HasseJump.CountingPosition.lookup_time
#print axioms HasseJump.CountingPosition.digit_code
#print axioms HasseJump.CountingPosition.charge
#print axioms HasseJump.CountingPosition.of_counter
#print axioms HasseJump.CountingPosition.row_eq
#print axioms HasseJump.CountingPosition.digit_time
#print axioms HasseJump.CountingPosition.scan_time
#print axioms HasseJump.CountingPosition.counter_iff
#print axioms HasseJump.CountingPosition.four_iff
#print axioms HasseJump.CountingPosition.source_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.locate
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.locate_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.locateTime
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Pool
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pool
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.can_pool
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pool_entries
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pool_masks
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.address
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.panelId
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.address_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.panelId_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Test
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.together
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.contained
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.equalSet
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.equalRaw
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.sameColour
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.sameBit
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.sameMask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.sameEntry
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.contained_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.sets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.raw
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.tests_bit
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.tests_colour
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.tests_entry
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.tests_mask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.use
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.pair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.sub
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.sets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.raw
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_bit
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_colour
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_mask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_entry
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TestTime.keepList
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.BaseData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.More
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.StoreData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.marked
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.baseRead
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.moreRead
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.readOne
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.readTwo
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.readThree
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.storeRead
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Entry
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.portMap
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.entryRead
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.extendLists
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.choicesOf
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.rawLists
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.entries
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Mask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.masks
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.can_pts
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.comp
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.pair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.cross
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.expand
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Can.raw
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.can_entries
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.can_masks
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.setRead
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.pair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.bits
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.mark
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.sets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.raw
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Writes.layer
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.colour
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.colour_val
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.writes_colours
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.entries_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.maskRead
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.masks_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.flagsData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.cellsData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.changes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.unions
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.fill
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.flagsData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.cellsData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.paints_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.links_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.unions_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.fill_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_address
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_flagsData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_cellsData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_changes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_unions
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_fill
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.hasPair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.collision
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.roomTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.slotTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.backedTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.guardTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.mask_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.hasPair_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.collision_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.roomTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.slotTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.backedTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.guardTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_hasPair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_collision
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_roomTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_slotTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_backedTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_guardTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.mergeData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.mergeData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_mergeData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.startData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.startData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_startData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.up
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.extra
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.base
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.liftMap
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Rule.applyStore
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.up
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.mapped_image
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.extra
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.pairMap
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.arcs
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.base
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.readPair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.movePair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.liftMap
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Matches.store
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.up
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.pairMap
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.rows
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.extra
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.base
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.liftMap
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.RuleTime.store
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.branchRule
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.branchRead
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.taggedPair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.branchRule_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.taggedPair_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.crossData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.clearData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.spliceRule
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.connectData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.forkData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.crossData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.clearData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.connectData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.forkData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_branchRule
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_taggedPair
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.TaggedPort
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_crossData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.SpliceEnv
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_clearData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_spliceRule
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_connectData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_forkData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_implies
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_hits
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_meets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_one
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_atPoints
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_inside
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_escapes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_reachesTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_prior
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_project
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_degreeTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_coverTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_pairTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_rootTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pts_closedTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_finalTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.implies
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.implies_iff
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.hits
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.meets
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.one
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.atPoints
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.inside
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.escapes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.reachesTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.prior
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.project
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.any_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.hits_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.meets_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.one_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.atPoints_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.inside_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.escapes_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.reachesTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.prior_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.project_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.degreeTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.coverTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pairTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.rootTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.closedTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.degreeTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.coverTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.pairTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.rootTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests.closedTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.finalTest
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.finalTest_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.initData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.endBit
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Change
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.unary
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.changeData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.time_unary
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.pts_changeData
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.initData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.endBit_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.operation
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.changeData_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.paint_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.link_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.generate_runs
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.uniform_queries
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.uniform_solver

#check HasseJump.Frontier.Exact.Blocks.budget
#check HasseJump.Frontier.Exact.Blocks.check
#check HasseJump.Frontier.Exact.Blocks.check_iff
#check HasseJump.Frontier.Exact.Blocks.nine
#check HasseJump.Frontier.Exact.Blocks.bounded
#check HasseJump.Frontier.Exact.Blocks.bounded_power
#check HasseJump.Frontier.Exact.Blocks.report
#check HasseJump.Frontier.Exact.Blocks.guarded
#check HasseJump.Frontier.Exact.Blocks.guarded_eq
#check HasseJump.Frontier.Exact.Blocks.guarded_spec
#check HasseJump.Frontier.Exact.Blocks.preserves_exact
#check HasseJump.Frontier.Exact.Blocks.matching_exact
#check HasseJump.Frontier.Exact.Blocks.pts_report
#check HasseJump.Frontier.Exact.Blocks.report_time
#check HasseJump.Frontier.Exact.Blocks.guarded_time
#check HasseJump.Frontier.Exact.Blocks.fpt_guarded

#print axioms HasseJump.Frontier.Exact.Blocks.budget
#print axioms HasseJump.Frontier.Exact.Blocks.check
#print axioms HasseJump.Frontier.Exact.Blocks.check_iff
#print axioms HasseJump.Frontier.Exact.Blocks.nine
#print axioms HasseJump.Frontier.Exact.Blocks.bounded
#print axioms HasseJump.Frontier.Exact.Blocks.bounded_power
#print axioms HasseJump.Frontier.Exact.Blocks.report
#print axioms HasseJump.Frontier.Exact.Blocks.guarded
#print axioms HasseJump.Frontier.Exact.Blocks.guarded_eq
#print axioms HasseJump.Frontier.Exact.Blocks.guarded_spec
#print axioms HasseJump.Frontier.Exact.Blocks.preserves_exact
#print axioms HasseJump.Frontier.Exact.Blocks.matching_exact
#print axioms HasseJump.Frontier.Exact.Blocks.pts_report
#print axioms HasseJump.Frontier.Exact.Blocks.report_time
#print axioms HasseJump.Frontier.Exact.Blocks.guarded_time
#print axioms HasseJump.Frontier.Exact.Blocks.fpt_guarded

#check HasseJump.Frontier.Exact.Slices.step
#print axioms HasseJump.Frontier.Exact.Slices.step
#check HasseJump.Frontier.Exact.Slices.reached
#print axioms HasseJump.Frontier.Exact.Slices.reached
#check HasseJump.Frontier.Exact.Slices.label
#print axioms HasseJump.Frontier.Exact.Slices.label
#check HasseJump.Frontier.Exact.Slices.names
#print axioms HasseJump.Frontier.Exact.Slices.names
#check HasseJump.Frontier.Exact.Slices.names_mem
#print axioms HasseJump.Frontier.Exact.Slices.names_mem
#check HasseJump.Frontier.Exact.Slices.tag
#print axioms HasseJump.Frontier.Exact.Slices.tag
#check HasseJump.Frontier.Exact.Slices.link
#print axioms HasseJump.Frontier.Exact.Slices.link
#check HasseJump.Frontier.Exact.Slices.reached_iff
#print axioms HasseJump.Frontier.Exact.Slices.reached_iff
#check HasseJump.Frontier.Exact.Slices.tag_mem
#print axioms HasseJump.Frontier.Exact.Slices.tag_mem
#check HasseJump.Frontier.Exact.Slices.tag_lt
#print axioms HasseJump.Frontier.Exact.Slices.tag_lt
#check HasseJump.Frontier.Exact.Slices.tag_link
#print axioms HasseJump.Frontier.Exact.Slices.tag_link
#check HasseJump.Frontier.Exact.Slices.constant_on
#print axioms HasseJump.Frontier.Exact.Slices.constant_on
#check HasseJump.Frontier.Exact.Slices.part
#print axioms HasseJump.Frontier.Exact.Slices.part
#check HasseJump.Frontier.Exact.Slices.mem_part
#print axioms HasseJump.Frontier.Exact.Slices.mem_part
#check HasseJump.Frontier.Exact.Slices.connected
#print axioms HasseJump.Frontier.Exact.Slices.connected
#check HasseJump.Frontier.Exact.Slices.rows
#print axioms HasseJump.Frontier.Exact.Slices.rows
#check HasseJump.Frontier.Exact.Slices.rows_mem
#print axioms HasseJump.Frontier.Exact.Slices.rows_mem
#check HasseJump.Frontier.Exact.Slices.select
#print axioms HasseJump.Frontier.Exact.Slices.select
#check HasseJump.Frontier.Exact.Slices.entries
#print axioms HasseJump.Frontier.Exact.Slices.entries
#check HasseJump.Frontier.Exact.Slices.keys
#print axioms HasseJump.Frontier.Exact.Slices.keys
#check HasseJump.Frontier.Exact.Slices.table
#print axioms HasseJump.Frontier.Exact.Slices.table
#check HasseJump.Frontier.Exact.Slices.Indexed
#print axioms HasseJump.Frontier.Exact.Slices.Indexed
#check HasseJump.Frontier.Exact.Slices.indexed_univ
#print axioms HasseJump.Frontier.Exact.Slices.indexed_univ
#check HasseJump.Frontier.Exact.Slices.indexed_key
#print axioms HasseJump.Frontier.Exact.Slices.indexed_key
#check HasseJump.Frontier.Exact.Slices.Frame
#print axioms HasseJump.Frontier.Exact.Slices.Frame
#check HasseJump.Frontier.Exact.Slices.first_part
#print axioms HasseJump.Frontier.Exact.Slices.first_part
#check HasseJump.Frontier.Exact.Slices.entrance
#print axioms HasseJump.Frontier.Exact.Slices.entrance
#check HasseJump.Frontier.Exact.Slices.present
#print axioms HasseJump.Frontier.Exact.Slices.present
#check HasseJump.Frontier.Exact.Slices.searchAt
#print axioms HasseJump.Frontier.Exact.Slices.searchAt
#check HasseJump.Frontier.Exact.Slices.reject
#print axioms HasseJump.Frontier.Exact.Slices.reject
#check HasseJump.Frontier.Exact.Slices.least
#print axioms HasseJump.Frontier.Exact.Slices.least
#check HasseJump.Frontier.Exact.Slices.bestTape
#print axioms HasseJump.Frontier.Exact.Slices.bestTape
#check HasseJump.Frontier.Exact.Slices.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Slices.searchAt_iff
#check HasseJump.Frontier.Exact.Slices.least_eq
#print axioms HasseJump.Frontier.Exact.Slices.least_eq
#check HasseJump.Frontier.Exact.Slices.enabled_iff
#print axioms HasseJump.Frontier.Exact.Slices.enabled_iff
#check HasseJump.Frontier.Exact.Slices.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Slices.bestTape_spec
#check HasseJump.Frontier.Exact.Slices.joint
#print axioms HasseJump.Frontier.Exact.Slices.joint
#check HasseJump.Frontier.Exact.Slices.joint_spec
#print axioms HasseJump.Frontier.Exact.Slices.joint_spec
#check HasseJump.Frontier.Exact.Slices.rows_length
#print axioms HasseJump.Frontier.Exact.Slices.rows_length
#check HasseJump.Frontier.Exact.Slices.pts_rows
#print axioms HasseJump.Frontier.Exact.Slices.pts_rows
#check HasseJump.Frontier.Exact.Slices.Query
#print axioms HasseJump.Frontier.Exact.Slices.Query
#check HasseJump.Frontier.Exact.Slices.pts_label
#print axioms HasseJump.Frontier.Exact.Slices.pts_label
#check HasseJump.Frontier.Exact.Slices.pts_entries
#print axioms HasseJump.Frontier.Exact.Slices.pts_entries
#check HasseJump.Frontier.Exact.Slices.pts_keys
#print axioms HasseJump.Frontier.Exact.Slices.pts_keys
#check HasseJump.Frontier.Exact.Slices.table_length
#print axioms HasseJump.Frontier.Exact.Slices.table_length
#check HasseJump.Frontier.Exact.Slices.table_size
#print axioms HasseJump.Frontier.Exact.Slices.table_size
#check HasseJump.Frontier.Exact.Slices.pts_table
#print axioms HasseJump.Frontier.Exact.Slices.pts_table
#check HasseJump.Frontier.Exact.Slices.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Slices.pts_searchAt
#check HasseJump.Frontier.Exact.Slices.pts_least
#print axioms HasseJump.Frontier.Exact.Slices.pts_least
#check HasseJump.Frontier.Exact.Slices.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Slices.pts_bestTape
#check HasseJump.Frontier.Exact.Slices.cutoff_time
#print axioms HasseJump.Frontier.Exact.Slices.cutoff_time
#check HasseJump.Frontier.Exact.Slices.report
#print axioms HasseJump.Frontier.Exact.Slices.report
#check HasseJump.Frontier.Exact.Slices.guarded
#print axioms HasseJump.Frontier.Exact.Slices.guarded
#check HasseJump.Frontier.Exact.Slices.guarded_eq
#print axioms HasseJump.Frontier.Exact.Slices.guarded_eq
#check HasseJump.Frontier.Exact.Slices.exact_of_le
#print axioms HasseJump.Frontier.Exact.Slices.exact_of_le
#check HasseJump.Frontier.Exact.Slices.guarded_spec
#print axioms HasseJump.Frontier.Exact.Slices.guarded_spec
#check HasseJump.Frontier.Exact.Slices.preserves_exact
#print axioms HasseJump.Frontier.Exact.Slices.preserves_exact
#check HasseJump.Frontier.Exact.Slices.pts_report
#print axioms HasseJump.Frontier.Exact.Slices.pts_report
#check HasseJump.Frontier.Exact.Slices.report_time
#print axioms HasseJump.Frontier.Exact.Slices.report_time
#check HasseJump.Frontier.Exact.Slices.guarded_time
#print axioms HasseJump.Frontier.Exact.Slices.guarded_time
#check HasseJump.Frontier.Exact.Slices.fpt_guarded
#print axioms HasseJump.Frontier.Exact.Slices.fpt_guarded
#check HasseJump.Frontier.Exact.Slices.ceiling
#print axioms HasseJump.Frontier.Exact.Slices.ceiling
#check HasseJump.Frontier.Exact.Slices.automaticJoint
#print axioms HasseJump.Frontier.Exact.Slices.automaticJoint
#check HasseJump.Frontier.Exact.Slices.automaticJoint_spec
#print axioms HasseJump.Frontier.Exact.Slices.automaticJoint_spec
#check HasseJump.Frontier.Exact.Slices.automaticJoint_time
#print axioms HasseJump.Frontier.Exact.Slices.automaticJoint_time
#check HasseJump.Frontier.Exact.Slices.limit
#print axioms HasseJump.Frontier.Exact.Slices.limit
#check HasseJump.Frontier.Exact.Slices.limit_power
#print axioms HasseJump.Frontier.Exact.Slices.limit_power
#check HasseJump.Frontier.Exact.Slices.adaptive
#print axioms HasseJump.Frontier.Exact.Slices.adaptive
#check HasseJump.Frontier.Exact.Slices.adaptive_spec
#print axioms HasseJump.Frontier.Exact.Slices.adaptive_spec
#check HasseJump.Frontier.Exact.Slices.adaptive_exact
#print axioms HasseJump.Frontier.Exact.Slices.adaptive_exact
#check HasseJump.Frontier.Exact.Slices.adaptive_preserves
#print axioms HasseJump.Frontier.Exact.Slices.adaptive_preserves
#check HasseJump.Frontier.Exact.Slices.adaptiveReport
#print axioms HasseJump.Frontier.Exact.Slices.adaptiveReport
#check HasseJump.Frontier.Exact.Slices.pts_adaptiveReport
#print axioms HasseJump.Frontier.Exact.Slices.pts_adaptiveReport
#check HasseJump.Frontier.Exact.Slices.adaptiveReport_time
#print axioms HasseJump.Frontier.Exact.Slices.adaptiveReport_time
#check HasseJump.Frontier.Exact.Slices.adaptive_time
#print axioms HasseJump.Frontier.Exact.Slices.adaptive_time
#check HasseJump.Frontier.Exact.Slices.fpt_adaptive
#print axioms HasseJump.Frontier.Exact.Slices.fpt_adaptive
#check HasseJump.Frontier.Exact.Slices.finalTable
#print axioms HasseJump.Frontier.Exact.Slices.finalTable
#check HasseJump.Frontier.Exact.Slices.final_wide
#print axioms HasseJump.Frontier.Exact.Slices.final_wide
#check HasseJump.Frontier.Exact.Slices.final_time
#print axioms HasseJump.Frontier.Exact.Slices.final_time
#check HasseJump.Frontier.Exact.Slices.region
#print axioms HasseJump.Frontier.Exact.Slices.region
#check HasseJump.Frontier.Exact.Slices.Covered
#print axioms HasseJump.Frontier.Exact.Slices.Covered
#check HasseJump.Frontier.Exact.Slices.region_exact
#print axioms HasseJump.Frontier.Exact.Slices.region_exact
#check HasseJump.Frontier.Exact.Slices.lower_region
#print axioms HasseJump.Frontier.Exact.Slices.lower_region
#check HasseJump.Frontier.Exact.Slices.upper_region
#print axioms HasseJump.Frontier.Exact.Slices.upper_region
#check HasseJump.Frontier.Exact.Slices.covered_of_writer
#print axioms HasseJump.Frontier.Exact.Slices.covered_of_writer
#check HasseJump.Frontier.Exact.Slices.writer_of_covered
#print axioms HasseJump.Frontier.Exact.Slices.writer_of_covered
#check HasseJump.Frontier.Exact.Slices.writer_iff
#print axioms HasseJump.Frontier.Exact.Slices.writer_iff
#check HasseJump.Frontier.Exact.Slices.exact_of_writer
#print axioms HasseJump.Frontier.Exact.Slices.exact_of_writer

#check HasseJump.Frontier.Exact.Slices.parts
#print axioms HasseJump.Frontier.Exact.Slices.parts
#check HasseJump.Frontier.Exact.District.words
#print axioms HasseJump.Frontier.Exact.District.words
#check HasseJump.Frontier.Exact.District.words_mem
#print axioms HasseJump.Frontier.Exact.District.words_mem
#check HasseJump.Frontier.Exact.District.panel
#print axioms HasseJump.Frontier.Exact.District.panel
#check HasseJump.Frontier.Exact.District.keys
#print axioms HasseJump.Frontier.Exact.District.keys
#check HasseJump.Frontier.Exact.District.table
#print axioms HasseJump.Frontier.Exact.District.table
#check HasseJump.Frontier.Exact.District.Located
#print axioms HasseJump.Frontier.Exact.District.Located
#check HasseJump.Frontier.Exact.District.located_univ
#print axioms HasseJump.Frontier.Exact.District.located_univ
#check HasseJump.Frontier.Exact.District.located_key
#print axioms HasseJump.Frontier.Exact.District.located_key
#check HasseJump.Frontier.Exact.District.first_part
#print axioms HasseJump.Frontier.Exact.District.first_part
#check HasseJump.Frontier.Exact.District.locate_left
#print axioms HasseJump.Frontier.Exact.District.locate_left
#check HasseJump.Frontier.Exact.District.present
#print axioms HasseJump.Frontier.Exact.District.present
#check HasseJump.Frontier.Exact.District.searchAt
#print axioms HasseJump.Frontier.Exact.District.searchAt
#check HasseJump.Frontier.Exact.District.reject
#print axioms HasseJump.Frontier.Exact.District.reject
#check HasseJump.Frontier.Exact.District.least
#print axioms HasseJump.Frontier.Exact.District.least
#check HasseJump.Frontier.Exact.District.bestTape
#print axioms HasseJump.Frontier.Exact.District.bestTape
#check HasseJump.Frontier.Exact.District.searchAt_iff
#print axioms HasseJump.Frontier.Exact.District.searchAt_iff
#check HasseJump.Frontier.Exact.District.least_eq
#print axioms HasseJump.Frontier.Exact.District.least_eq
#check HasseJump.Frontier.Exact.District.enabled_iff
#print axioms HasseJump.Frontier.Exact.District.enabled_iff
#check HasseJump.Frontier.Exact.District.bestTape_spec
#print axioms HasseJump.Frontier.Exact.District.bestTape_spec
#check HasseJump.Frontier.Exact.District.joint
#print axioms HasseJump.Frontier.Exact.District.joint
#check HasseJump.Frontier.Exact.District.joint_spec
#print axioms HasseJump.Frontier.Exact.District.joint_spec
#check HasseJump.Frontier.Exact.District.pts_words
#print axioms HasseJump.Frontier.Exact.District.pts_words
#check HasseJump.Frontier.Exact.District.pts_panel
#print axioms HasseJump.Frontier.Exact.District.pts_panel
#check HasseJump.Frontier.Exact.District.pts_keys
#print axioms HasseJump.Frontier.Exact.District.pts_keys
#check HasseJump.Frontier.Exact.District.table_length
#print axioms HasseJump.Frontier.Exact.District.table_length
#check HasseJump.Frontier.Exact.District.table_size
#print axioms HasseJump.Frontier.Exact.District.table_size
#check HasseJump.Frontier.Exact.District.pts_table
#print axioms HasseJump.Frontier.Exact.District.pts_table
#check HasseJump.Frontier.Exact.District.pts_searchAt
#print axioms HasseJump.Frontier.Exact.District.pts_searchAt
#check HasseJump.Frontier.Exact.District.pts_least
#print axioms HasseJump.Frontier.Exact.District.pts_least
#check HasseJump.Frontier.Exact.District.pts_bestTape
#print axioms HasseJump.Frontier.Exact.District.pts_bestTape
#check HasseJump.Frontier.Exact.District.cutoff_time
#print axioms HasseJump.Frontier.Exact.District.cutoff_time
#check HasseJump.Frontier.Exact.District.automaticJoint
#print axioms HasseJump.Frontier.Exact.District.automaticJoint
#check HasseJump.Frontier.Exact.District.automaticJoint_spec
#print axioms HasseJump.Frontier.Exact.District.automaticJoint_spec
#check HasseJump.Frontier.Exact.District.scale
#print axioms HasseJump.Frontier.Exact.District.scale
#check HasseJump.Frontier.Exact.District.with_guess
#print axioms HasseJump.Frontier.Exact.District.with_guess
#check HasseJump.Frontier.Exact.District.automaticJoint_time
#print axioms HasseJump.Frontier.Exact.District.automaticJoint_time
#check HasseJump.Frontier.Exact.District.shrink
#print axioms HasseJump.Frontier.Exact.District.shrink
#check HasseJump.Frontier.Exact.District.shrink_eq
#print axioms HasseJump.Frontier.Exact.District.shrink_eq
#check HasseJump.Frontier.Exact.District.budget
#print axioms HasseJump.Frontier.Exact.District.budget
#check HasseJump.Frontier.Exact.District.check
#print axioms HasseJump.Frontier.Exact.District.check
#check HasseJump.Frontier.Exact.District.check_iff
#print axioms HasseJump.Frontier.Exact.District.check_iff
#check HasseJump.Frontier.Exact.District.bounded
#print axioms HasseJump.Frontier.Exact.District.bounded
#check HasseJump.Frontier.Exact.District.bounded_power
#print axioms HasseJump.Frontier.Exact.District.bounded_power
#check HasseJump.Frontier.Exact.District.report
#print axioms HasseJump.Frontier.Exact.District.report
#check HasseJump.Frontier.Exact.District.guarded
#print axioms HasseJump.Frontier.Exact.District.guarded
#check HasseJump.Frontier.Exact.District.active
#print axioms HasseJump.Frontier.Exact.District.active
#check HasseJump.Frontier.Exact.District.guarded_eq
#print axioms HasseJump.Frontier.Exact.District.guarded_eq
#check HasseJump.Frontier.Exact.District.guarded_spec
#print axioms HasseJump.Frontier.Exact.District.guarded_spec
#check HasseJump.Frontier.Exact.District.preserves_exact
#print axioms HasseJump.Frontier.Exact.District.preserves_exact
#check HasseJump.Frontier.Exact.District.pts_shrink
#print axioms HasseJump.Frontier.Exact.District.pts_shrink
#check HasseJump.Frontier.Exact.District.pts_report
#print axioms HasseJump.Frontier.Exact.District.pts_report
#check HasseJump.Frontier.Exact.District.report_time
#print axioms HasseJump.Frontier.Exact.District.report_time
#check HasseJump.Frontier.Exact.District.guarded_time
#print axioms HasseJump.Frontier.Exact.District.guarded_time
#check HasseJump.Frontier.Exact.District.fpt_guarded
#print axioms HasseJump.Frontier.Exact.District.fpt_guarded
#check HasseJump.Frontier.Exact.District.demand
#print axioms HasseJump.Frontier.Exact.District.demand
#check HasseJump.Frontier.Exact.District.Fits
#print axioms HasseJump.Frontier.Exact.District.Fits
#check HasseJump.Frontier.Exact.District.lift_power
#print axioms HasseJump.Frontier.Exact.District.lift_power
#check HasseJump.Frontier.Exact.District.active_of_small_components
#print axioms HasseJump.Frontier.Exact.District.active_of_small_components
#check HasseJump.Frontier.Exact.District.guarded_exact
#print axioms HasseJump.Frontier.Exact.District.guarded_exact
#check HasseJump.Frontier.Exact.District.region_exact
#print axioms HasseJump.Frontier.Exact.District.region_exact
#check HasseJump.Frontier.Exact.District.active_of_fits
#print axioms HasseJump.Frontier.Exact.District.active_of_fits
#check HasseJump.Frontier.Exact.District.power_poly
#print axioms HasseJump.Frontier.Exact.District.power_poly
#check HasseJump.Frontier.Exact.District.width_poly
#print axioms HasseJump.Frontier.Exact.District.width_poly
#check HasseJump.Frontier.Exact.District.uniform_iff
#print axioms HasseJump.Frontier.Exact.District.uniform_iff
#check HasseJump.Frontier.Exact.District.finalTable
#print axioms HasseJump.Frontier.Exact.District.finalTable
#check HasseJump.Frontier.Exact.District.final_wide
#print axioms HasseJump.Frontier.Exact.District.final_wide
#check HasseJump.Frontier.Exact.District.final_time
#print axioms HasseJump.Frontier.Exact.District.final_time
#check HasseJump.Frontier.Exact.District.fits_of_writer
#print axioms HasseJump.Frontier.Exact.District.fits_of_writer
#check HasseJump.Frontier.Exact.District.writer_of_fits
#print axioms HasseJump.Frontier.Exact.District.writer_of_fits
#check HasseJump.Frontier.Exact.District.writer_iff
#print axioms HasseJump.Frontier.Exact.District.writer_iff
#check HasseJump.Frontier.Exact.District.exact_of_writer
#print axioms HasseJump.Frontier.Exact.District.exact_of_writer
#check HasseJump.Frontier.Exact.District.scale_bound
#print axioms HasseJump.Frontier.Exact.District.scale_bound
#check HasseJump.Frontier.Exact.District.demand_of_output
#print axioms HasseJump.Frontier.Exact.District.demand_of_output
#check HasseJump.Frontier.Exact.District.output_of_demand
#print axioms HasseJump.Frontier.Exact.District.output_of_demand
#check HasseJump.Frontier.Exact.District.fpt_iff
#print axioms HasseJump.Frontier.Exact.District.fpt_iff
#check HasseJump.Frontier.Exact.District.joint_of_demand
#print axioms HasseJump.Frontier.Exact.District.joint_of_demand
#check HasseJump.Frontier.Exact.District.slices_poly
#print axioms HasseJump.Frontier.Exact.District.slices_poly

section DistrictWidthAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

example (P : Poset) (K d : ℕ)
    (h : Blocks.largest P+1 ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    (District.guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) :=
  (District.guarded_exact K d P (.inr h)).1

example (A : Poset → Prop) :
    Power.Affordable treeModel A District.finalTable ↔
      ∃ d, ∀ P, A P → District.active d P = true :=
  (District.writer_iff A).trans (District.uniform_iff A).symm

example (M : CostModel) (A : Poset → Prop)
    (h : Power.FPTOn treeModel A District.finalTable) :
    ∃ t, M.Runs District.automaticJoint t ∧ Active.OnFamily A t :=
  District.joint_of_demand M ((District.fpt_iff A).mp h)

#eval show IO Unit from do
  unless (District.keys (Power.discrete 0) 0).length == 1 &&
      (District.keys (Power.discrete 1) 0).length == 20 &&
      (District.keys (Power.discrete 2) 0).length == 81 &&
      District.shrink 26 3 3 == 0 && District.shrink 27 3 3 == 1 do
    throw (IO.userError "component alphabets or equality at power cutoff")

end DistrictWidthAudit

#check HasseJump.CountingPosition.Flat.offset
#print axioms HasseJump.CountingPosition.Flat.offset
#check HasseJump.CountingPosition.Flat.layout
#print axioms HasseJump.CountingPosition.Flat.layout
#check HasseJump.CountingPosition.Flat.restore
#print axioms HasseJump.CountingPosition.Flat.restore
#check HasseJump.CountingPosition.Flat.layout_cons
#print axioms HasseJump.CountingPosition.Flat.layout_cons
#check HasseJump.CountingPosition.Flat.layout_flatten
#print axioms HasseJump.CountingPosition.Flat.layout_flatten
#check HasseJump.CountingPosition.Flat.restore_flatten
#print axioms HasseJump.CountingPosition.Flat.restore_flatten
#check HasseJump.CountingPosition.Flat.questions
#print axioms HasseJump.CountingPosition.Flat.questions
#check HasseJump.CountingPosition.Flat.lengths
#print axioms HasseJump.CountingPosition.Flat.lengths
#check HasseJump.CountingPosition.Flat.target
#print axioms HasseJump.CountingPosition.Flat.target
#check HasseJump.CountingPosition.Flat.question_length
#print axioms HasseJump.CountingPosition.Flat.question_length
#check HasseJump.CountingPosition.Flat.genuine
#print axioms HasseJump.CountingPosition.Flat.genuine
#check HasseJump.CountingPosition.Flat.questions_time
#print axioms HasseJump.CountingPosition.Flat.questions_time
#check HasseJump.CountingPosition.Flat.questions_size
#print axioms HasseJump.CountingPosition.Flat.questions_size
#check HasseJump.CountingPosition.Flat.target_size
#print axioms HasseJump.CountingPosition.Flat.target_size
#check HasseJump.CountingPosition.Flat.layout_time
#print axioms HasseJump.CountingPosition.Flat.layout_time
#check HasseJump.CountingPosition.Flat.restore_time
#print axioms HasseJump.CountingPosition.Flat.restore_time
#check HasseJump.WeightedCNF.withList
#print axioms HasseJump.WeightedCNF.withList
#check HasseJump.WeightedCNF.WordTable
#print axioms HasseJump.WeightedCNF.WordTable
#check HasseJump.WeightedCNF.WordTable.product
#print axioms HasseJump.WeightedCNF.WordTable.product
#check HasseJump.WeightedCNF.WordTable.fixed
#print axioms HasseJump.WeightedCNF.WordTable.fixed
#check HasseJump.WeightedCNF.WordTable.letters
#print axioms HasseJump.WeightedCNF.WordTable.letters
#check HasseJump.WeightedCNF.WordTable.sum_cost
#print axioms HasseJump.WeightedCNF.WordTable.sum_cost
#check HasseJump.WeightedCNF.WordTable.map_cost
#print axioms HasseJump.WeightedCNF.WordTable.map_cost
#check HasseJump.WeightedCNF.WordTable.bool_size
#print axioms HasseJump.WeightedCNF.WordTable.bool_size
#check HasseJump.WeightedCNF.WordTable.run
#print axioms HasseJump.WeightedCNF.WordTable.run
#check HasseJump.WeightedCNF.WordTable.recover
#print axioms HasseJump.WeightedCNF.WordTable.recover
#check HasseJump.WeightedCNF.JumpReduction.positions
#print axioms HasseJump.WeightedCNF.JumpReduction.positions
#check HasseJump.WeightedCNF.JumpReduction.positions_length
#print axioms HasseJump.WeightedCNF.JumpReduction.positions_length
#check HasseJump.WeightedCNF.JumpReduction.positions_size
#print axioms HasseJump.WeightedCNF.JumpReduction.positions_size
#check HasseJump.WeightedCNF.JumpReduction.positions_param
#print axioms HasseJump.WeightedCNF.JumpReduction.positions_param
#check HasseJump.WeightedCNF.JumpReduction.flat_table
#print axioms HasseJump.WeightedCNF.JumpReduction.flat_table
#check HasseJump.WeightedCNF.WordTable.evaluate
#print axioms HasseJump.WeightedCNF.WordTable.evaluate
#check HasseJump.WeightedCNF.WordTable.evaluate_correct
#print axioms HasseJump.WeightedCNF.WordTable.evaluate_correct
#check HasseJump.WeightedCNF.WordTable.evaluate_time
#print axioms HasseJump.WeightedCNF.WordTable.evaluate_time
#check HasseJump.WeightedCNF.WordTable.sublists
#print axioms HasseJump.WeightedCNF.WordTable.sublists
#check HasseJump.WeightedCNF.WordTable.substitute_rows
#print axioms HasseJump.WeightedCNF.WordTable.substitute_rows
#check HasseJump.WeightedCNF.WordTable.row_overhead
#print axioms HasseJump.WeightedCNF.WordTable.row_overhead
#check HasseJump.WeightedCNF.WordTable.substitute_iff
#print axioms HasseJump.WeightedCNF.WordTable.substitute_iff
#check HasseJump.WeightedCNF.WordTable.substitute
#print axioms HasseJump.WeightedCNF.WordTable.substitute
#check HasseJump.WeightedCNF.WordTable.substitute_of_size
#print axioms HasseJump.WeightedCNF.WordTable.substitute_of_size

section FlatListAudit
open HasseJump.CountingPosition.Flat HasseTreedepth Param

example (ns : List ℕ) : (layout ns).flatten = List.range ns.sum := layout_flatten ns

example (xs : List (List Bool)) :
    restore (xs.map List.length) xs.flatten = xs := restore_flatten xs

example (xs : List (List Bool)) : csize xs = csize xs.flatten + 2*xs.length :=
  HasseJump.WeightedCNF.WordTable.row_overhead xs

#eval show IO Unit from do
  unless layout [2,0,3] == [[0,1],[],[2,3,4]] &&
      restore [2,0,3] [true,false,true] == [[true,false],[],[true,false,false]] &&
      restore [0,1] [false,true] == [[],[false]] do
    throw (IO.userError "flat offsets, empty rows or default bits")

end FlatListAudit

#check HasseJump.CountProgram.Targets.post_time
#print axioms HasseJump.CountProgram.Targets.post_time
#check HasseJump.Clique.Biclique.Patch
#print axioms HasseJump.Clique.Biclique.Patch
#check HasseJump.Clique.Biclique.Sealed
#print axioms HasseJump.Clique.Biclique.Sealed
#check HasseJump.Clique.Biclique.single
#print axioms HasseJump.Clique.Biclique.single
#check HasseJump.Clique.Biclique.attach
#print axioms HasseJump.Clique.Biclique.attach
#check HasseJump.Clique.Biclique.combine
#print axioms HasseJump.Clique.Biclique.combine
#check HasseJump.Clique.Biclique.Thin
#print axioms HasseJump.Clique.Biclique.Thin
#check HasseJump.Clique.Biclique.group
#print axioms HasseJump.Clique.Biclique.group
#check HasseJump.Clique.Biclique.core
#print axioms HasseJump.Clique.Biclique.core
#check HasseJump.Clique.Biclique.mem_group
#print axioms HasseJump.Clique.Biclique.mem_group
#check HasseJump.Clique.Biclique.mem_core
#print axioms HasseJump.Clique.Biclique.mem_core
#check HasseJump.Clique.Biclique.grow
#print axioms HasseJump.Clique.Biclique.grow
#check HasseJump.Clique.Biclique.separate
#print axioms HasseJump.Clique.Biclique.separate
#check HasseJump.Clique.Biclique.exterior
#print axioms HasseJump.Clique.Biclique.exterior
#check HasseJump.Clique.Biclique.mem_exterior
#print axioms HasseJump.Clique.Biclique.mem_exterior
#check HasseJump.Clique.Biclique.part
#print axioms HasseJump.Clique.Biclique.part
#check HasseJump.Clique.Biclique.part_small
#print axioms HasseJump.Clique.Biclique.part_small
#check HasseJump.Clique.Biclique.rim
#print axioms HasseJump.Clique.Biclique.rim
#check HasseJump.Clique.Biclique.rim_small
#print axioms HasseJump.Clique.Biclique.rim_small
#check HasseJump.Clique.Biclique.mem_rim
#print axioms HasseJump.Clique.Biclique.mem_rim
#check HasseJump.Clique.Biclique.local_mem
#print axioms HasseJump.Clique.Biclique.local_mem
#check HasseJump.Clique.Biclique.closed
#print axioms HasseJump.Clique.Biclique.closed
#check HasseJump.Clique.Biclique.away
#print axioms HasseJump.Clique.Biclique.away
#check HasseJump.Clique.Biclique.carried
#print axioms HasseJump.Clique.Biclique.carried
#check HasseJump.Clique.Biclique.sibling
#print axioms HasseJump.Clique.Biclique.sibling
#check HasseJump.Clique.Biclique.limit
#print axioms HasseJump.Clique.Biclique.limit
#check HasseJump.Clique.Biclique.Ready
#print axioms HasseJump.Clique.Biclique.Ready
#check HasseJump.Clique.Biclique.step
#print axioms HasseJump.Clique.Biclique.step
#check HasseJump.Clique.Biclique.base
#print axioms HasseJump.Clique.Biclique.base
#check HasseJump.Clique.Biclique.unary
#print axioms HasseJump.Clique.Biclique.unary
#check HasseJump.Clique.Biclique.build
#print axioms HasseJump.Clique.Biclique.build
#check HasseJump.Clique.Biclique.width
#print axioms HasseJump.Clique.Biclique.width
#check HasseJump.Clique.Biclique.hasse
#print axioms HasseJump.Clique.Biclique.hasse
#check HasseJump.Clique.Biclique.companions
#print axioms HasseJump.Clique.Biclique.companions
#check HasseJump.Clique.Biclique.thin_of_bags
#print axioms HasseJump.Clique.Biclique.thin_of_bags
#check HasseJump.Clique.Biclique.side
#print axioms HasseJump.Clique.Biclique.side
#check HasseJump.Clique.Biclique.side_spec
#print axioms HasseJump.Clique.Biclique.side_spec
#check HasseJump.Clique.Biclique.thin_iff
#print axioms HasseJump.Clique.Biclique.thin_iff
#check HasseJump.Clique.Biclique.parameter
#print axioms HasseJump.Clique.Biclique.parameter
#check HasseJump.Clique.Biclique.sandwich
#print axioms HasseJump.Clique.Biclique.sandwich
#check HasseJump.Clique.Biclique.parameter_le
#print axioms HasseJump.Clique.Biclique.parameter_le
#check HasseJump.Clique.Biclique.bounded_iff
#print axioms HasseJump.Clique.Biclique.bounded_iff
#check HasseJump.Clique.Biclique.Packet
#print axioms HasseJump.Clique.Biclique.Packet
#check HasseJump.Clique.Biclique.Batch
#print axioms HasseJump.Clique.Biclique.Batch
#check HasseJump.Clique.Biclique.Output
#print axioms HasseJump.Clique.Biclique.Output
#check HasseJump.Clique.Biclique.pack
#print axioms HasseJump.Clique.Biclique.pack
#check HasseJump.Clique.Biclique.area
#print axioms HasseJump.Clique.Biclique.area
#check HasseJump.Clique.Biclique.ask
#print axioms HasseJump.Clique.Biclique.ask
#check HasseJump.Clique.Biclique.member
#print axioms HasseJump.Clique.Biclique.member
#check HasseJump.Clique.Biclique.rank
#print axioms HasseJump.Clique.Biclique.rank
#check HasseJump.Clique.Biclique.valid
#print axioms HasseJump.Clique.Biclique.valid
#check HasseJump.Clique.Biclique.seek
#print axioms HasseJump.Clique.Biclique.seek
#check HasseJump.Clique.Biclique.reply
#print axioms HasseJump.Clique.Biclique.reply
#check HasseJump.Clique.Biclique.run
#print axioms HasseJump.Clique.Biclique.run
#check HasseJump.Clique.Biclique.square
#print axioms HasseJump.Clique.Biclique.square
#check HasseJump.Clique.Biclique.family
#print axioms HasseJump.Clique.Biclique.family
#check HasseJump.Clique.Biclique.ask_value
#print axioms HasseJump.Clique.Biclique.ask_value
#check HasseJump.Clique.Biclique.too_long
#print axioms HasseJump.Clique.Biclique.too_long
#check HasseJump.Clique.Biclique.member_iff
#print axioms HasseJump.Clique.Biclique.member_iff
#check HasseJump.Clique.Biclique.valid_iff
#print axioms HasseJump.Clique.Biclique.valid_iff
#check HasseJump.Clique.Biclique.realize
#print axioms HasseJump.Clique.Biclique.realize
#check HasseJump.Clique.Biclique.reject_matrix
#print axioms HasseJump.Clique.Biclique.reject_matrix
#check HasseJump.Clique.Biclique.reject_index
#print axioms HasseJump.Clique.Biclique.reject_index
#check HasseJump.Clique.Biclique.rank_eq
#print axioms HasseJump.Clique.Biclique.rank_eq
#check HasseJump.Clique.Biclique.seek_eq
#print axioms HasseJump.Clique.Biclique.seek_eq
#check HasseJump.Clique.Biclique.round_trip
#print axioms HasseJump.Clique.Biclique.round_trip
#check HasseJump.Clique.Biclique.output_spec
#print axioms HasseJump.Clique.Biclique.output_spec
#check HasseJump.Clique.Biclique.pts_area
#print axioms HasseJump.Clique.Biclique.pts_area
#check HasseJump.Clique.Biclique.pts_ask
#print axioms HasseJump.Clique.Biclique.pts_ask
#check HasseJump.Clique.Biclique.pts_rank
#print axioms HasseJump.Clique.Biclique.pts_rank
#check HasseJump.Clique.Biclique.pts_seek
#print axioms HasseJump.Clique.Biclique.pts_seek
#check HasseJump.Clique.Biclique.pts_reply
#print axioms HasseJump.Clique.Biclique.pts_reply
#check HasseJump.Clique.Biclique.measure
#print axioms HasseJump.Clique.Biclique.measure
#check HasseJump.Clique.Biclique.run_time
#print axioms HasseJump.Clique.Biclique.run_time
#check HasseJump.Clique.Biclique.allowance
#print axioms HasseJump.Clique.Biclique.allowance
#check HasseJump.Clique.Biclique.factor_le
#print axioms HasseJump.Clique.Biclique.factor_le
#check HasseJump.Clique.Biclique.byWidth
#print axioms HasseJump.Clique.Biclique.byWidth
#check HasseJump.Clique.Biclique.signed_fpt
#print axioms HasseJump.Clique.Biclique.signed_fpt

#check HasseJump.CountProgram.Targets.prepared_size
#print axioms HasseJump.CountProgram.Targets.prepared_size
#check HasseJump.Clique.Biclique.deliver
#print axioms HasseJump.Clique.Biclique.deliver
#check HasseJump.Clique.Biclique.deliver_time
#print axioms HasseJump.Clique.Biclique.deliver_time
#check HasseJump.Clique.Biclique.deliver_fpt
#print axioms HasseJump.Clique.Biclique.deliver_fpt
#check HasseJump.Clique.Biclique.palette_time
#print axioms HasseJump.Clique.Biclique.palette_time

#check HasseJump.Frontier.Exact.Pairs.edge
#print axioms HasseJump.Frontier.Exact.Pairs.edge
#check HasseJump.Frontier.Exact.Pairs.neighbors
#print axioms HasseJump.Frontier.Exact.Pairs.neighbors
#check HasseJump.Frontier.Exact.Pairs.common
#print axioms HasseJump.Frontier.Exact.Pairs.common
#check HasseJump.Frontier.Exact.Pairs.edge_iff
#print axioms HasseJump.Frontier.Exact.Pairs.edge_iff
#check HasseJump.Frontier.Exact.Pairs.mem_common
#print axioms HasseJump.Frontier.Exact.Pairs.mem_common
#check HasseJump.Frontier.Exact.Pairs.count
#print axioms HasseJump.Frontier.Exact.Pairs.count
#check HasseJump.Frontier.Exact.Pairs.count_eq
#print axioms HasseJump.Frontier.Exact.Pairs.count_eq
#check HasseJump.Frontier.Exact.Pairs.omitBit
#print axioms HasseJump.Frontier.Exact.Pairs.omitBit
#check HasseJump.Frontier.Exact.Pairs.Leaf
#print axioms HasseJump.Frontier.Exact.Pairs.Leaf
#check HasseJump.Frontier.Exact.Pairs.leaf_iff
#print axioms HasseJump.Frontier.Exact.Pairs.leaf_iff
#check HasseJump.Frontier.Exact.Pairs.members
#print axioms HasseJump.Frontier.Exact.Pairs.members
#check HasseJump.Frontier.Exact.Pairs.largest
#print axioms HasseJump.Frontier.Exact.Pairs.largest
#check HasseJump.Frontier.Exact.Pairs.core
#print axioms HasseJump.Frontier.Exact.Pairs.core
#check HasseJump.Frontier.Exact.Pairs.mem_core
#print axioms HasseJump.Frontier.Exact.Pairs.mem_core
#check HasseJump.Frontier.Exact.Pairs.members_eq
#print axioms HasseJump.Frontier.Exact.Pairs.members_eq
#check HasseJump.Frontier.Exact.Pairs.members_length
#print axioms HasseJump.Frontier.Exact.Pairs.members_length
#check HasseJump.Frontier.Exact.Pairs.le_largest
#print axioms HasseJump.Frontier.Exact.Pairs.le_largest
#check HasseJump.Frontier.Exact.Pairs.largest_le
#print axioms HasseJump.Frontier.Exact.Pairs.largest_le
#check HasseJump.Frontier.Exact.Pairs.via_common
#print axioms HasseJump.Frontier.Exact.Pairs.via_common
#check HasseJump.Frontier.Exact.Pairs.leaf_small
#print axioms HasseJump.Frontier.Exact.Pairs.leaf_small
#check HasseJump.Frontier.Exact.Pairs.independent
#print axioms HasseJump.Frontier.Exact.Pairs.independent
#check HasseJump.Frontier.Exact.Pairs.move
#print axioms HasseJump.Frontier.Exact.Pairs.move
#check HasseJump.Frontier.Exact.Pairs.keys
#print axioms HasseJump.Frontier.Exact.Pairs.keys
#check HasseJump.Frontier.Exact.Pairs.table
#print axioms HasseJump.Frontier.Exact.Pairs.table
#check HasseJump.Frontier.Exact.Pairs.Located
#print axioms HasseJump.Frontier.Exact.Pairs.Located
#check HasseJump.Frontier.Exact.Pairs.located_univ
#print axioms HasseJump.Frontier.Exact.Pairs.located_univ
#check HasseJump.Frontier.Exact.Pairs.located_key
#print axioms HasseJump.Frontier.Exact.Pairs.located_key
#check HasseJump.Frontier.Exact.Pairs.first_part
#print axioms HasseJump.Frontier.Exact.Pairs.first_part
#check HasseJump.Frontier.Exact.Pairs.locate_left
#print axioms HasseJump.Frontier.Exact.Pairs.locate_left
#check HasseJump.Frontier.Exact.Pairs.present
#print axioms HasseJump.Frontier.Exact.Pairs.present
#check HasseJump.Frontier.Exact.Pairs.searchAt
#print axioms HasseJump.Frontier.Exact.Pairs.searchAt
#check HasseJump.Frontier.Exact.Pairs.reject
#print axioms HasseJump.Frontier.Exact.Pairs.reject
#check HasseJump.Frontier.Exact.Pairs.least
#print axioms HasseJump.Frontier.Exact.Pairs.least
#check HasseJump.Frontier.Exact.Pairs.bestTape
#print axioms HasseJump.Frontier.Exact.Pairs.bestTape
#check HasseJump.Frontier.Exact.Pairs.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Pairs.searchAt_iff
#check HasseJump.Frontier.Exact.Pairs.least_eq
#print axioms HasseJump.Frontier.Exact.Pairs.least_eq
#check HasseJump.Frontier.Exact.Pairs.enabled_iff
#print axioms HasseJump.Frontier.Exact.Pairs.enabled_iff
#check HasseJump.Frontier.Exact.Pairs.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Pairs.bestTape_spec
#check HasseJump.Frontier.Exact.Pairs.joint
#print axioms HasseJump.Frontier.Exact.Pairs.joint
#check HasseJump.Frontier.Exact.Pairs.joint_spec
#print axioms HasseJump.Frontier.Exact.Pairs.joint_spec
#check HasseJump.Frontier.Exact.Pairs.pts_edge
#print axioms HasseJump.Frontier.Exact.Pairs.pts_edge
#check HasseJump.Frontier.Exact.Pairs.pts_neighbors
#print axioms HasseJump.Frontier.Exact.Pairs.pts_neighbors
#check HasseJump.Frontier.Exact.Pairs.pts_count
#print axioms HasseJump.Frontier.Exact.Pairs.pts_count
#check HasseJump.Frontier.Exact.Pairs.pts_omitBit
#print axioms HasseJump.Frontier.Exact.Pairs.pts_omitBit
#check HasseJump.Frontier.Exact.Pairs.pts_members
#print axioms HasseJump.Frontier.Exact.Pairs.pts_members
#check HasseJump.Frontier.Exact.Pairs.pts_largest
#print axioms HasseJump.Frontier.Exact.Pairs.pts_largest
#check HasseJump.Frontier.Exact.Pairs.pts_keys
#print axioms HasseJump.Frontier.Exact.Pairs.pts_keys
#check HasseJump.Frontier.Exact.Pairs.table_length
#print axioms HasseJump.Frontier.Exact.Pairs.table_length
#check HasseJump.Frontier.Exact.Pairs.table_size
#print axioms HasseJump.Frontier.Exact.Pairs.table_size
#check HasseJump.Frontier.Exact.Pairs.pts_table
#print axioms HasseJump.Frontier.Exact.Pairs.pts_table
#check HasseJump.Frontier.Exact.Pairs.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Pairs.pts_searchAt
#check HasseJump.Frontier.Exact.Pairs.pts_least
#print axioms HasseJump.Frontier.Exact.Pairs.pts_least
#check HasseJump.Frontier.Exact.Pairs.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Pairs.pts_bestTape
#check HasseJump.Frontier.Exact.Pairs.cutoff_time
#print axioms HasseJump.Frontier.Exact.Pairs.cutoff_time
#check HasseJump.Frontier.Exact.Pairs.check
#print axioms HasseJump.Frontier.Exact.Pairs.check
#check HasseJump.Frontier.Exact.Pairs.check_iff
#print axioms HasseJump.Frontier.Exact.Pairs.check_iff
#check HasseJump.Frontier.Exact.Pairs.cutoff
#print axioms HasseJump.Frontier.Exact.Pairs.cutoff
#check HasseJump.Frontier.Exact.Pairs.bounded_power
#print axioms HasseJump.Frontier.Exact.Pairs.bounded_power
#check HasseJump.Frontier.Exact.Pairs.report
#print axioms HasseJump.Frontier.Exact.Pairs.report
#check HasseJump.Frontier.Exact.Pairs.guarded
#print axioms HasseJump.Frontier.Exact.Pairs.guarded
#check HasseJump.Frontier.Exact.Pairs.active
#print axioms HasseJump.Frontier.Exact.Pairs.active
#check HasseJump.Frontier.Exact.Pairs.guarded_eq
#print axioms HasseJump.Frontier.Exact.Pairs.guarded_eq
#check HasseJump.Frontier.Exact.Pairs.active_exact
#print axioms HasseJump.Frontier.Exact.Pairs.active_exact
#check HasseJump.Frontier.Exact.Pairs.guarded_spec
#print axioms HasseJump.Frontier.Exact.Pairs.guarded_spec
#check HasseJump.Frontier.Exact.Pairs.preserves_exact
#print axioms HasseJump.Frontier.Exact.Pairs.preserves_exact
#check HasseJump.Frontier.Exact.Pairs.pts_report
#print axioms HasseJump.Frontier.Exact.Pairs.pts_report
#check HasseJump.Frontier.Exact.Pairs.report_time
#print axioms HasseJump.Frontier.Exact.Pairs.report_time
#check HasseJump.Frontier.Exact.Pairs.guarded_time
#print axioms HasseJump.Frontier.Exact.Pairs.guarded_time
#check HasseJump.Frontier.Exact.Pairs.fpt_guarded
#print axioms HasseJump.Frontier.Exact.Pairs.fpt_guarded
#check HasseJump.Frontier.Exact.Pairs.CoversGroup
#print axioms HasseJump.Frontier.Exact.Pairs.CoversGroup
#check HasseJump.Frontier.Exact.Pairs.LocalCovers
#print axioms HasseJump.Frontier.Exact.Pairs.LocalCovers
#check HasseJump.Frontier.Exact.Pairs.coverNumber
#print axioms HasseJump.Frontier.Exact.Pairs.coverNumber
#check HasseJump.Frontier.Exact.Pairs.cover_spec
#print axioms HasseJump.Frontier.Exact.Pairs.cover_spec
#check HasseJump.Frontier.Exact.Pairs.cover_le
#print axioms HasseJump.Frontier.Exact.Pairs.cover_le
#check HasseJump.Frontier.Exact.Pairs.core_bound
#print axioms HasseJump.Frontier.Exact.Pairs.core_bound
#check HasseJump.Frontier.Exact.Pairs.largest_bound
#print axioms HasseJump.Frontier.Exact.Pairs.largest_bound
#check HasseJump.Frontier.Exact.Pairs.cover_le_largest
#print axioms HasseJump.Frontier.Exact.Pairs.cover_le_largest
#check HasseJump.Frontier.Exact.Pairs.width_le_cover
#print axioms HasseJump.Frontier.Exact.Pairs.width_le_cover
#check HasseJump.Frontier.Exact.Pairs.demand
#print axioms HasseJump.Frontier.Exact.Pairs.demand
#check HasseJump.Frontier.Exact.Pairs.Fits
#print axioms HasseJump.Frontier.Exact.Pairs.Fits
#check HasseJump.Frontier.Exact.Pairs.base_bound
#print axioms HasseJump.Frontier.Exact.Pairs.base_bound
#check HasseJump.Frontier.Exact.Pairs.active_of_covers
#print axioms HasseJump.Frontier.Exact.Pairs.active_of_covers
#check HasseJump.Frontier.Exact.Pairs.guarded_exact
#print axioms HasseJump.Frontier.Exact.Pairs.guarded_exact
#check HasseJump.Frontier.Exact.Pairs.power_bound
#print axioms HasseJump.Frontier.Exact.Pairs.power_bound
#check HasseJump.Frontier.Exact.Pairs.active_of_fits
#print axioms HasseJump.Frontier.Exact.Pairs.active_of_fits
#check HasseJump.Frontier.Exact.Pairs.uniform_iff
#print axioms HasseJump.Frontier.Exact.Pairs.uniform_iff
#check HasseJump.Frontier.Exact.Pairs.automaticJoint
#print axioms HasseJump.Frontier.Exact.Pairs.automaticJoint
#check HasseJump.Frontier.Exact.Pairs.automaticJoint_spec
#print axioms HasseJump.Frontier.Exact.Pairs.automaticJoint_spec
#check HasseJump.Frontier.Exact.Pairs.scale
#print axioms HasseJump.Frontier.Exact.Pairs.scale
#check HasseJump.Frontier.Exact.Pairs.with_guess
#print axioms HasseJump.Frontier.Exact.Pairs.with_guess
#check HasseJump.Frontier.Exact.Pairs.automaticJoint_time
#print axioms HasseJump.Frontier.Exact.Pairs.automaticJoint_time
#check HasseJump.Frontier.Exact.Pairs.cover_time
#print axioms HasseJump.Frontier.Exact.Pairs.cover_time
#check HasseJump.Frontier.Exact.Pairs.coverProblem
#print axioms HasseJump.Frontier.Exact.Pairs.coverProblem
#check HasseJump.Frontier.Exact.Pairs.fpt_cover
#print axioms HasseJump.Frontier.Exact.Pairs.fpt_cover
#check HasseJump.Frontier.Exact.Pairs.finalTable
#print axioms HasseJump.Frontier.Exact.Pairs.finalTable
#check HasseJump.Frontier.Exact.Pairs.final_wide
#print axioms HasseJump.Frontier.Exact.Pairs.final_wide
#check HasseJump.Frontier.Exact.Pairs.final_time
#print axioms HasseJump.Frontier.Exact.Pairs.final_time
#check HasseJump.Frontier.Exact.Pairs.fits_of_writer
#print axioms HasseJump.Frontier.Exact.Pairs.fits_of_writer
#check HasseJump.Frontier.Exact.Pairs.writer_of_fits
#print axioms HasseJump.Frontier.Exact.Pairs.writer_of_fits
#check HasseJump.Frontier.Exact.Pairs.writer_iff
#print axioms HasseJump.Frontier.Exact.Pairs.writer_iff
#check HasseJump.Frontier.Exact.Pairs.scale_bound
#print axioms HasseJump.Frontier.Exact.Pairs.scale_bound
#check HasseJump.Frontier.Exact.Pairs.demand_of_output
#print axioms HasseJump.Frontier.Exact.Pairs.demand_of_output
#check HasseJump.Frontier.Exact.Pairs.output_of_demand
#print axioms HasseJump.Frontier.Exact.Pairs.output_of_demand
#check HasseJump.Frontier.Exact.Pairs.fpt_iff
#print axioms HasseJump.Frontier.Exact.Pairs.fpt_iff
#check HasseJump.Frontier.Exact.Pairs.joint_of_demand
#print axioms HasseJump.Frontier.Exact.Pairs.joint_of_demand

#check HasseJump.Frontier.Exact.Atoms.completeBit
#print axioms HasseJump.Frontier.Exact.Atoms.completeBit
#check HasseJump.Frontier.Exact.Atoms.cuts
#print axioms HasseJump.Frontier.Exact.Atoms.cuts
#check HasseJump.Frontier.Exact.Atoms.Together
#print axioms HasseJump.Frontier.Exact.Atoms.Together
#check HasseJump.Frontier.Exact.Atoms.Together.subset
#print axioms HasseJump.Frontier.Exact.Atoms.Together.subset
#check HasseJump.Frontier.Exact.Atoms.cut_edge
#print axioms HasseJump.Frontier.Exact.Atoms.cut_edge
#check HasseJump.Frontier.Exact.Atoms.cut_length
#print axioms HasseJump.Frontier.Exact.Atoms.cut_length
#check HasseJump.Frontier.Exact.Atoms.same_label
#print axioms HasseJump.Frontier.Exact.Atoms.same_label
#check HasseJump.Frontier.Exact.Atoms.Touches
#print axioms HasseJump.Frontier.Exact.Atoms.Touches
#check HasseJump.Frontier.Exact.Atoms.side
#print axioms HasseJump.Frontier.Exact.Atoms.side
#check HasseJump.Frontier.Exact.Atoms.side_connected
#print axioms HasseJump.Frontier.Exact.Atoms.side_connected
#check HasseJump.Frontier.Exact.Atoms.side_touches
#print axioms HasseJump.Frontier.Exact.Atoms.side_touches
#check HasseJump.Frontier.Exact.Atoms.local_contact
#print axioms HasseJump.Frontier.Exact.Atoms.local_contact
#check HasseJump.Frontier.Exact.Atoms.extend_bag
#print axioms HasseJump.Frontier.Exact.Atoms.extend_bag
#check HasseJump.Frontier.Exact.Atoms.bridge
#print axioms HasseJump.Frontier.Exact.Atoms.bridge
#check HasseJump.Frontier.Exact.Atoms.fitsCut
#print axioms HasseJump.Frontier.Exact.Atoms.fitsCut
#check HasseJump.Frontier.Exact.Atoms.fits
#print axioms HasseJump.Frontier.Exact.Atoms.fits
#check HasseJump.Frontier.Exact.Atoms.fits_iff
#print axioms HasseJump.Frontier.Exact.Atoms.fits_iff
#check HasseJump.Frontier.Exact.Atoms.seed
#print axioms HasseJump.Frontier.Exact.Atoms.seed
#check HasseJump.Frontier.Exact.Atoms.members
#print axioms HasseJump.Frontier.Exact.Atoms.members
#check HasseJump.Frontier.Exact.Atoms.core
#print axioms HasseJump.Frontier.Exact.Atoms.core
#check HasseJump.Frontier.Exact.Atoms.largest
#print axioms HasseJump.Frontier.Exact.Atoms.largest
#check HasseJump.Frontier.Exact.Atoms.mem_core
#print axioms HasseJump.Frontier.Exact.Atoms.mem_core
#check HasseJump.Frontier.Exact.Atoms.members_eq
#print axioms HasseJump.Frontier.Exact.Atoms.members_eq
#check HasseJump.Frontier.Exact.Atoms.members_length
#print axioms HasseJump.Frontier.Exact.Atoms.members_length
#check HasseJump.Frontier.Exact.Atoms.together_core
#print axioms HasseJump.Frontier.Exact.Atoms.together_core
#check HasseJump.Frontier.Exact.Atoms.le_largest
#print axioms HasseJump.Frontier.Exact.Atoms.le_largest
#check HasseJump.Frontier.Exact.Atoms.attaining
#print axioms HasseJump.Frontier.Exact.Atoms.attaining
#check HasseJump.Frontier.Exact.Atoms.retained_bound
#print axioms HasseJump.Frontier.Exact.Atoms.retained_bound
#check HasseJump.Frontier.Exact.Atoms.size_iff
#print axioms HasseJump.Frontier.Exact.Atoms.size_iff
#check HasseJump.Frontier.Exact.Atoms.any_length
#print axioms HasseJump.Frontier.Exact.Atoms.any_length
#check HasseJump.Frontier.Exact.Atoms.le_pairs
#print axioms HasseJump.Frontier.Exact.Atoms.le_pairs
#check HasseJump.Frontier.Exact.Atoms.mono
#print axioms HasseJump.Frontier.Exact.Atoms.mono
#check HasseJump.Frontier.Exact.Atoms.Local
#print axioms HasseJump.Frontier.Exact.Atoms.Local
#check HasseJump.Frontier.Exact.Atoms.Local.alphabet
#print axioms HasseJump.Frontier.Exact.Atoms.Local.alphabet
#check HasseJump.Frontier.Exact.Atoms.Local.bound
#print axioms HasseJump.Frontier.Exact.Atoms.Local.bound
#check HasseJump.Frontier.Exact.Atoms.options
#print axioms HasseJump.Frontier.Exact.Atoms.options
#check HasseJump.Frontier.Exact.Atoms.keys
#print axioms HasseJump.Frontier.Exact.Atoms.keys
#check HasseJump.Frontier.Exact.Atoms.table
#print axioms HasseJump.Frontier.Exact.Atoms.table
#check HasseJump.Frontier.Exact.Atoms.Frame
#print axioms HasseJump.Frontier.Exact.Atoms.Frame
#check HasseJump.Frontier.Exact.Atoms.root
#print axioms HasseJump.Frontier.Exact.Atoms.root
#check HasseJump.Frontier.Exact.Atoms.option_mem
#print axioms HasseJump.Frontier.Exact.Atoms.option_mem
#check HasseJump.Frontier.Exact.Atoms.frame_key
#print axioms HasseJump.Frontier.Exact.Atoms.frame_key
#check HasseJump.Frontier.Exact.Atoms.first_part
#print axioms HasseJump.Frontier.Exact.Atoms.first_part
#check HasseJump.Frontier.Exact.Atoms.entrance
#print axioms HasseJump.Frontier.Exact.Atoms.entrance
#check HasseJump.Frontier.Exact.Atoms.present
#print axioms HasseJump.Frontier.Exact.Atoms.present
#check HasseJump.Frontier.Exact.Atoms.searchAt
#print axioms HasseJump.Frontier.Exact.Atoms.searchAt
#check HasseJump.Frontier.Exact.Atoms.reject
#print axioms HasseJump.Frontier.Exact.Atoms.reject
#check HasseJump.Frontier.Exact.Atoms.least
#print axioms HasseJump.Frontier.Exact.Atoms.least
#check HasseJump.Frontier.Exact.Atoms.bestTape
#print axioms HasseJump.Frontier.Exact.Atoms.bestTape
#check HasseJump.Frontier.Exact.Atoms.passes
#print axioms HasseJump.Frontier.Exact.Atoms.passes
#check HasseJump.Frontier.Exact.Atoms.width_le
#print axioms HasseJump.Frontier.Exact.Atoms.width_le
#check HasseJump.Frontier.Exact.Atoms.searchAt_iff
#print axioms HasseJump.Frontier.Exact.Atoms.searchAt_iff
#check HasseJump.Frontier.Exact.Atoms.least_eq
#print axioms HasseJump.Frontier.Exact.Atoms.least_eq
#check HasseJump.Frontier.Exact.Atoms.enabled_iff
#print axioms HasseJump.Frontier.Exact.Atoms.enabled_iff
#check HasseJump.Frontier.Exact.Atoms.bestTape_spec
#print axioms HasseJump.Frontier.Exact.Atoms.bestTape_spec
#check HasseJump.Frontier.Exact.Atoms.joint
#print axioms HasseJump.Frontier.Exact.Atoms.joint
#check HasseJump.Frontier.Exact.Atoms.joint_spec
#print axioms HasseJump.Frontier.Exact.Atoms.joint_spec
#check HasseJump.Frontier.Exact.Atoms.pts_short
#print axioms HasseJump.Frontier.Exact.Atoms.pts_short
#check HasseJump.Frontier.Exact.Atoms.pts_completeBit
#print axioms HasseJump.Frontier.Exact.Atoms.pts_completeBit
#check HasseJump.Frontier.Exact.Atoms.pts_cuts
#print axioms HasseJump.Frontier.Exact.Atoms.pts_cuts
#check HasseJump.Frontier.Exact.Atoms.pts_fitsCut
#print axioms HasseJump.Frontier.Exact.Atoms.pts_fitsCut
#check HasseJump.Frontier.Exact.Atoms.pts_fits
#print axioms HasseJump.Frontier.Exact.Atoms.pts_fits
#check HasseJump.Frontier.Exact.Atoms.pts_members
#print axioms HasseJump.Frontier.Exact.Atoms.pts_members
#check HasseJump.Frontier.Exact.Atoms.pts_largest
#print axioms HasseJump.Frontier.Exact.Atoms.pts_largest
#check HasseJump.Frontier.Exact.Atoms.pts_options
#print axioms HasseJump.Frontier.Exact.Atoms.pts_options
#check HasseJump.Frontier.Exact.Atoms.pts_keys
#print axioms HasseJump.Frontier.Exact.Atoms.pts_keys
#check HasseJump.Frontier.Exact.Atoms.table_length
#print axioms HasseJump.Frontier.Exact.Atoms.table_length
#check HasseJump.Frontier.Exact.Atoms.table_size
#print axioms HasseJump.Frontier.Exact.Atoms.table_size
#check HasseJump.Frontier.Exact.Atoms.pts_table
#print axioms HasseJump.Frontier.Exact.Atoms.pts_table
#check HasseJump.Frontier.Exact.Atoms.pts_searchAt
#print axioms HasseJump.Frontier.Exact.Atoms.pts_searchAt
#check HasseJump.Frontier.Exact.Atoms.pts_least
#print axioms HasseJump.Frontier.Exact.Atoms.pts_least
#check HasseJump.Frontier.Exact.Atoms.pts_bestTape
#print axioms HasseJump.Frontier.Exact.Atoms.pts_bestTape
#check HasseJump.Frontier.Exact.Atoms.cutoff_time
#print axioms HasseJump.Frontier.Exact.Atoms.cutoff_time
#check HasseJump.Frontier.Exact.Atoms.probe
#print axioms HasseJump.Frontier.Exact.Atoms.probe
#check HasseJump.Frontier.Exact.Atoms.scan
#print axioms HasseJump.Frontier.Exact.Atoms.scan
#check HasseJump.Frontier.Exact.Atoms.allowance
#print axioms HasseJump.Frontier.Exact.Atoms.allowance
#check HasseJump.Frontier.Exact.Atoms.population
#print axioms HasseJump.Frontier.Exact.Atoms.population
#check HasseJump.Frontier.Exact.Atoms.demand
#print axioms HasseJump.Frontier.Exact.Atoms.demand
#check HasseJump.Frontier.Exact.Atoms.width_population
#print axioms HasseJump.Frontier.Exact.Atoms.width_population
#check HasseJump.Frontier.Exact.Atoms.allowance_mono
#print axioms HasseJump.Frontier.Exact.Atoms.allowance_mono
#check HasseJump.Frontier.Exact.Atoms.success
#print axioms HasseJump.Frontier.Exact.Atoms.success
#check HasseJump.Frontier.Exact.Atoms.width_size
#print axioms HasseJump.Frontier.Exact.Atoms.width_size
#check HasseJump.Frontier.Exact.Atoms.scan_eq
#print axioms HasseJump.Frontier.Exact.Atoms.scan_eq
#check HasseJump.Frontier.Exact.Atoms.step_time
#print axioms HasseJump.Frontier.Exact.Atoms.step_time
#check HasseJump.Frontier.Exact.Atoms.scale
#print axioms HasseJump.Frontier.Exact.Atoms.scale
#check HasseJump.Frontier.Exact.Atoms.scan_time
#print axioms HasseJump.Frontier.Exact.Atoms.scan_time
#check HasseJump.Frontier.Exact.Atoms.with_scan
#print axioms HasseJump.Frontier.Exact.Atoms.with_scan
#check HasseJump.Frontier.Exact.Atoms.automaticJoint
#print axioms HasseJump.Frontier.Exact.Atoms.automaticJoint
#check HasseJump.Frontier.Exact.Atoms.automaticJoint_spec
#print axioms HasseJump.Frontier.Exact.Atoms.automaticJoint_spec
#check HasseJump.Frontier.Exact.Atoms.width_budget
#print axioms HasseJump.Frontier.Exact.Atoms.width_budget
#check HasseJump.Frontier.Exact.Atoms.automaticJoint_time
#print axioms HasseJump.Frontier.Exact.Atoms.automaticJoint_time
#check HasseJump.Frontier.Exact.Atoms.atom_time
#print axioms HasseJump.Frontier.Exact.Atoms.atom_time
#check HasseJump.Frontier.Exact.Atoms.atomProblem
#print axioms HasseJump.Frontier.Exact.Atoms.atomProblem
#check HasseJump.Frontier.Exact.Atoms.fpt_atom
#print axioms HasseJump.Frontier.Exact.Atoms.fpt_atom
#check HasseJump.Frontier.Exact.Atoms.check
#print axioms HasseJump.Frontier.Exact.Atoms.check
#check HasseJump.Frontier.Exact.Atoms.check_iff
#print axioms HasseJump.Frontier.Exact.Atoms.check_iff
#check HasseJump.Frontier.Exact.Atoms.cutoff
#print axioms HasseJump.Frontier.Exact.Atoms.cutoff
#check HasseJump.Frontier.Exact.Atoms.bounded_power
#print axioms HasseJump.Frontier.Exact.Atoms.bounded_power
#check HasseJump.Frontier.Exact.Atoms.report
#print axioms HasseJump.Frontier.Exact.Atoms.report
#check HasseJump.Frontier.Exact.Atoms.guarded
#print axioms HasseJump.Frontier.Exact.Atoms.guarded
#check HasseJump.Frontier.Exact.Atoms.active
#print axioms HasseJump.Frontier.Exact.Atoms.active
#check HasseJump.Frontier.Exact.Atoms.active_iff
#print axioms HasseJump.Frontier.Exact.Atoms.active_iff
#check HasseJump.Frontier.Exact.Atoms.cutoff_works
#print axioms HasseJump.Frontier.Exact.Atoms.cutoff_works
#check HasseJump.Frontier.Exact.Atoms.guarded_eq
#print axioms HasseJump.Frontier.Exact.Atoms.guarded_eq
#check HasseJump.Frontier.Exact.Atoms.guarded_spec
#print axioms HasseJump.Frontier.Exact.Atoms.guarded_spec
#check HasseJump.Frontier.Exact.Atoms.guarded_exact
#print axioms HasseJump.Frontier.Exact.Atoms.guarded_exact
#check HasseJump.Frontier.Exact.Atoms.pts_report
#print axioms HasseJump.Frontier.Exact.Atoms.pts_report
#check HasseJump.Frontier.Exact.Atoms.report_time
#print axioms HasseJump.Frontier.Exact.Atoms.report_time
#check HasseJump.Frontier.Exact.Atoms.guarded_time
#print axioms HasseJump.Frontier.Exact.Atoms.guarded_time
#check HasseJump.Frontier.Exact.Atoms.fpt_guarded
#print axioms HasseJump.Frontier.Exact.Atoms.fpt_guarded
#check HasseJump.Frontier.Exact.Atoms.Fits
#print axioms HasseJump.Frontier.Exact.Atoms.Fits
#check HasseJump.Frontier.Exact.Atoms.active_of_population
#print axioms HasseJump.Frontier.Exact.Atoms.active_of_population
#check HasseJump.Frontier.Exact.Atoms.active_of_pairs
#print axioms HasseJump.Frontier.Exact.Atoms.active_of_pairs
#check HasseJump.Frontier.Exact.Atoms.exact_range
#print axioms HasseJump.Frontier.Exact.Atoms.exact_range
#check HasseJump.Frontier.Exact.Atoms.active_of_fits
#print axioms HasseJump.Frontier.Exact.Atoms.active_of_fits
#check HasseJump.Frontier.Exact.Atoms.uniform_iff
#print axioms HasseJump.Frontier.Exact.Atoms.uniform_iff
#check HasseJump.Frontier.Exact.Atoms.finalTable
#print axioms HasseJump.Frontier.Exact.Atoms.finalTable
#check HasseJump.Frontier.Exact.Atoms.final_wide
#print axioms HasseJump.Frontier.Exact.Atoms.final_wide
#check HasseJump.Frontier.Exact.Atoms.final_time
#print axioms HasseJump.Frontier.Exact.Atoms.final_time
#check HasseJump.Frontier.Exact.Atoms.fits_of_writer
#print axioms HasseJump.Frontier.Exact.Atoms.fits_of_writer
#check HasseJump.Frontier.Exact.Atoms.writer_of_fits
#print axioms HasseJump.Frontier.Exact.Atoms.writer_of_fits
#check HasseJump.Frontier.Exact.Atoms.writer_iff
#print axioms HasseJump.Frontier.Exact.Atoms.writer_iff
#check HasseJump.Frontier.Exact.Atoms.scale_bound
#print axioms HasseJump.Frontier.Exact.Atoms.scale_bound
#check HasseJump.Frontier.Exact.Atoms.demand_of_output
#print axioms HasseJump.Frontier.Exact.Atoms.demand_of_output
#check HasseJump.Frontier.Exact.Atoms.output_of_demand
#print axioms HasseJump.Frontier.Exact.Atoms.output_of_demand
#check HasseJump.Frontier.Exact.Atoms.fpt_iff
#print axioms HasseJump.Frontier.Exact.Atoms.fpt_iff
#check HasseJump.Frontier.Exact.Atoms.joint_of_demand
#print axioms HasseJump.Frontier.Exact.Atoms.joint_of_demand

section AtomAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

example (P : Poset) :
    treewidth (HasseAdj P.code.rel) ≤ Atoms.population P ∧
      Atoms.population P ≤ Pairs.largest P (treewidth (HasseAdj P.code.rel)) :=
  ⟨Atoms.width_population P,Atoms.le_pairs P _⟩

example (A : Poset → Prop) :
    Power.Affordable treeModel A Atoms.finalTable ↔
      ∃ d, ∀ P, A P → Atoms.active d P = true :=
  (Atoms.writer_iff A).trans (Atoms.uniform_iff A).symm

example (M : CostModel) :
    FPTComputable M Atoms.atomProblem Atoms.automaticJoint := Atoms.fpt_atom M

#eval show IO Unit from do
  unless (Atoms.keys (Power.discrete 0) 0).length == 4 &&
      (Atoms.keys (Power.discrete 1) 0).length == 1024 &&
      (Atoms.options (Power.discrete 2) 0).length == 90 &&
      Atoms.largest (Power.discrete 3) 2 == 0 do
    throw (IO.userError "clique cuts or independently chosen words on isolates")

end AtomAudit

#check HasseJump.CountingPosition.Paired.even_size
#print axioms HasseJump.CountingPosition.Paired.even_size
#check HasseJump.CountingPosition.Paired.count_bound
#print axioms HasseJump.CountingPosition.Paired.count_bound
#check HasseJump.CountingPosition.Paired.span
#print axioms HasseJump.CountingPosition.Paired.span
#check HasseJump.CountingPosition.Paired.span_le
#print axioms HasseJump.CountingPosition.Paired.span_le
#check HasseJump.CountingPosition.Paired.span_square
#print axioms HasseJump.CountingPosition.Paired.span_square
#check HasseJump.CountingPosition.Paired.pts_span
#print axioms HasseJump.CountingPosition.Paired.pts_span
#check HasseJump.CountingPosition.Paired.Question
#print axioms HasseJump.CountingPosition.Paired.Question
#check HasseJump.CountingPosition.Paired.relevant
#print axioms HasseJump.CountingPosition.Paired.relevant
#check HasseJump.CountingPosition.Paired.pts_relevant
#print axioms HasseJump.CountingPosition.Paired.pts_relevant
#check HasseJump.CountingPosition.Paired.irrelevant
#print axioms HasseJump.CountingPosition.Paired.irrelevant
#check HasseJump.CountingPosition.Paired.relevant_limit
#print axioms HasseJump.CountingPosition.Paired.relevant_limit
#check HasseJump.CountingPosition.Paired.Key
#print axioms HasseJump.CountingPosition.Paired.Key
#check HasseJump.CountingPosition.Paired.key
#print axioms HasseJump.CountingPosition.Paired.key
#check HasseJump.CountingPosition.Paired.sameRows
#print axioms HasseJump.CountingPosition.Paired.sameRows
#check HasseJump.CountingPosition.Paired.sameRows_iff
#print axioms HasseJump.CountingPosition.Paired.sameRows_iff
#check HasseJump.CountingPosition.Paired.same
#print axioms HasseJump.CountingPosition.Paired.same
#check HasseJump.CountingPosition.Paired.same_iff
#print axioms HasseJump.CountingPosition.Paired.same_iff
#check HasseJump.CountingPosition.Paired.answer_eq
#print axioms HasseJump.CountingPosition.Paired.answer_eq
#check HasseJump.CountingPosition.Paired.bank
#print axioms HasseJump.CountingPosition.Paired.bank
#check HasseJump.CountingPosition.Paired.bank_keys
#print axioms HasseJump.CountingPosition.Paired.bank_keys
#check HasseJump.CountingPosition.Paired.bank_nodup
#print axioms HasseJump.CountingPosition.Paired.bank_nodup
#check HasseJump.CountingPosition.Paired.bank_mem
#print axioms HasseJump.CountingPosition.Paired.bank_mem
#check HasseJump.CountingPosition.Paired.pts_key
#print axioms HasseJump.CountingPosition.Paired.pts_key
#check HasseJump.CountingPosition.Paired.pts_same
#print axioms HasseJump.CountingPosition.Paired.pts_same
#check HasseJump.CountingPosition.Paired.pts_bank
#print axioms HasseJump.CountingPosition.Paired.pts_bank
#check HasseJump.CountingPosition.Paired.location
#print axioms HasseJump.CountingPosition.Paired.location
#check HasseJump.CountingPosition.Paired.plan
#print axioms HasseJump.CountingPosition.Paired.plan
#check HasseJump.CountingPosition.Paired.scatter
#print axioms HasseJump.CountingPosition.Paired.scatter
#check HasseJump.CountingPosition.Paired.bank_hit
#print axioms HasseJump.CountingPosition.Paired.bank_hit
#check HasseJump.CountingPosition.Paired.location_le
#print axioms HasseJump.CountingPosition.Paired.location_le
#check HasseJump.CountingPosition.Paired.scatter_correct
#print axioms HasseJump.CountingPosition.Paired.scatter_correct
#check HasseJump.CountingPosition.Paired.plan_size
#print axioms HasseJump.CountingPosition.Paired.plan_size
#check HasseJump.CountingPosition.Paired.pts_plan
#print axioms HasseJump.CountingPosition.Paired.pts_plan
#check HasseJump.CountingPosition.Paired.bank_sublist
#print axioms HasseJump.CountingPosition.Paired.bank_sublist
#check HasseJump.CountingPosition.Paired.bank_size
#print axioms HasseJump.CountingPosition.Paired.bank_size
#check HasseJump.CountingPosition.Paired.bank_clip
#print axioms HasseJump.CountingPosition.Paired.bank_clip
#check HasseJump.CountingPosition.Paired.scatter_time
#print axioms HasseJump.CountingPosition.Paired.scatter_time
#check HasseJump.CountingPosition.Paired.attains
#print axioms HasseJump.CountingPosition.Paired.attains
#check HasseJump.CountingPosition.Paired.least_width
#print axioms HasseJump.CountingPosition.Paired.least_width
#check HasseJump.CountingPosition.Paired.Valid
#print axioms HasseJump.CountingPosition.Paired.Valid
#check HasseJump.CountingPosition.Paired.restricted
#print axioms HasseJump.CountingPosition.Paired.restricted
#check HasseJump.CountingPosition.Paired.valid_code
#print axioms HasseJump.CountingPosition.Paired.valid_code
#check HasseJump.CountingPosition.Paired.negative
#print axioms HasseJump.CountingPosition.Paired.negative
#check HasseJump.CountingPosition.Paired.guardAt
#print axioms HasseJump.CountingPosition.Paired.guardAt
#check HasseJump.CountingPosition.Paired.guardAt_correct
#print axioms HasseJump.CountingPosition.Paired.guardAt_correct
#check HasseJump.CountingPosition.Paired.guardAt_time
#print axioms HasseJump.CountingPosition.Paired.guardAt_time
#check HasseJump.CountingPosition.Paired.guarded_time
#print axioms HasseJump.CountingPosition.Paired.guarded_time
#check HasseJump.CountingPosition.Paired.toRestricted
#print axioms HasseJump.CountingPosition.Paired.toRestricted
#check HasseJump.CountingPosition.Paired.forgetBound
#print axioms HasseJump.CountingPosition.Paired.forgetBound
#check HasseJump.CountingPosition.Paired.restricted_iff
#print axioms HasseJump.CountingPosition.Paired.restricted_iff
#check HasseJump.WeightedCNF.WordTable.distinct_positions
#print axioms HasseJump.WeightedCNF.WordTable.distinct_positions
#check HasseJump.WeightedCNF.CallTable.distinct_positions
#print axioms HasseJump.WeightedCNF.CallTable.distinct_positions
#check HasseJump.WeightedCNF.CallTable.distinct_iff
#print axioms HasseJump.WeightedCNF.CallTable.distinct_iff
#check HasseJump.CountingPosition.Paired.OrderData
#print axioms HasseJump.CountingPosition.Paired.OrderData
#check HasseJump.CountingPosition.Paired.matrices
#print axioms HasseJump.CountingPosition.Paired.matrices
#check HasseJump.CountingPosition.Paired.slots
#print axioms HasseJump.CountingPosition.Paired.slots
#check HasseJump.CountingPosition.Paired.batch
#print axioms HasseJump.CountingPosition.Paired.batch
#check HasseJump.CountingPosition.Paired.batch_keys
#print axioms HasseJump.CountingPosition.Paired.batch_keys
#check HasseJump.CountingPosition.Paired.batch_sum
#print axioms HasseJump.CountingPosition.Paired.batch_sum
#check HasseJump.CountingPosition.Paired.batch_length
#print axioms HasseJump.CountingPosition.Paired.batch_length
#check HasseJump.CountingPosition.Paired.batch_size
#print axioms HasseJump.CountingPosition.Paired.batch_size
#check HasseJump.CountingPosition.Paired.certified
#print axioms HasseJump.CountingPosition.Paired.certified
#check HasseJump.CountingPosition.Paired.erase_certified
#print axioms HasseJump.CountingPosition.Paired.erase_certified
#check HasseJump.CountingPosition.Paired.certified_code
#print axioms HasseJump.CountingPosition.Paired.certified_code
#check HasseJump.CountingPosition.Paired.certified_answers
#print axioms HasseJump.CountingPosition.Paired.certified_answers
#check HasseJump.WeightedCNF.CallTable.restricted_positions
#print axioms HasseJump.WeightedCNF.CallTable.restricted_positions

section DistinctPositionAudit
open HasseJump HasseJump.AnchorOrder HasseJump.CountingPosition HasseTreedepth Param

example (n w : ℕ) :
    (∀ y : Four, fours.size y = 2*n → (countFour y).size ≤ w) ↔ Paired.span n ≤ w :=
  Paired.least_width n w

example (M : CostModel) :
    FPT M Paired.restricted ↔ FPTComputable M fours countFour := Paired.restricted_iff

#eval show IO Unit from do
  unless (List.range 6).map Paired.span == [1,1,2,3,5,7] &&
      Paired.scatter ([true,false],[0,1,2,3,1]) == [false,true,false,false,true] do
    throw (IO.userError "factorial bit width, zero sentinel, repetition or missing reply")

end DistinctPositionAudit

#check HasseJump.Clique.Search.Parts.read_mem
#print axioms HasseJump.Clique.Search.Parts.read_mem
#check HasseJump.Clique.Search.Parts.name
#print axioms HasseJump.Clique.Search.Parts.name
#check HasseJump.Clique.Search.Parts.part
#print axioms HasseJump.Clique.Search.Parts.part
#check HasseJump.Clique.Search.Parts.size_le
#print axioms HasseJump.Clique.Search.Parts.size_le
#check HasseJump.Clique.Search.Parts.inj
#print axioms HasseJump.Clique.Search.Parts.inj
#check HasseJump.Clique.Search.Parts.name_label
#print axioms HasseJump.Clique.Search.Parts.name_label
#check HasseJump.Clique.Search.Parts.locate
#print axioms HasseJump.Clique.Search.Parts.locate
#check HasseJump.Clique.Search.Parts.label_rel
#print axioms HasseJump.Clique.Search.Parts.label_rel
#check HasseJump.Clique.Search.Parts.covers
#print axioms HasseJump.Clique.Search.Parts.covers
#check HasseJump.Clique.Search.Parts.target_iff
#print axioms HasseJump.Clique.Search.Parts.target_iff
#check HasseJump.Clique.Search.Parts.label_target
#print axioms HasseJump.Clique.Search.Parts.label_target
#check HasseJump.Clique.Search.Parts.width_pos
#print axioms HasseJump.Clique.Search.Parts.width_pos
#check HasseJump.Clique.Search.Parts.width_part
#print axioms HasseJump.Clique.Search.Parts.width_part
#check HasseJump.Clique.Search.Parts.move
#print axioms HasseJump.Clique.Search.Parts.move
#check HasseJump.Clique.Search.Parts.move_verts
#print axioms HasseJump.Clique.Search.Parts.move_verts
#check HasseJump.Clique.Search.Parts.move_mem
#print axioms HasseJump.Clique.Search.Parts.move_mem
#check HasseJump.Clique.Search.Parts.move_valid
#print axioms HasseJump.Clique.Search.Parts.move_valid
#check HasseJump.Clique.Search.Parts.move_color
#print axioms HasseJump.Clique.Search.Parts.move_color
#check HasseJump.Clique.Search.Parts.move_edge
#print axioms HasseJump.Clique.Search.Parts.move_edge
#check HasseJump.Clique.Search.Parts.redirect
#print axioms HasseJump.Clique.Search.Parts.redirect
#check HasseJump.Clique.Search.Parts.redirect_eq
#print axioms HasseJump.Clique.Search.Parts.redirect_eq
#check HasseJump.Clique.Search.Parts.extend
#print axioms HasseJump.Clique.Search.Parts.extend
#check HasseJump.Clique.Search.Parts.Script
#print axioms HasseJump.Clique.Search.Parts.Script
#check HasseJump.Clique.Search.Parts.restore
#print axioms HasseJump.Clique.Search.Parts.restore
#check HasseJump.Clique.Search.Parts.script
#print axioms HasseJump.Clique.Search.Parts.script
#check HasseJump.Clique.Search.Parts.colours
#print axioms HasseJump.Clique.Search.Parts.colours
#check HasseJump.Clique.Search.Parts.body
#print axioms HasseJump.Clique.Search.Parts.body
#check HasseJump.Clique.Search.Parts.scripts
#print axioms HasseJump.Clique.Search.Parts.scripts
#check HasseJump.Clique.Search.Parts.assemble
#print axioms HasseJump.Clique.Search.Parts.assemble
#check HasseJump.Clique.Search.Parts.body_cons
#print axioms HasseJump.Clique.Search.Parts.body_cons
#check HasseJump.Clique.Search.Parts.Fragment
#print axioms HasseJump.Clique.Search.Parts.Fragment
#check HasseJump.Clique.Search.Parts.script_width
#print axioms HasseJump.Clique.Search.Parts.script_width
#check HasseJump.Clique.Search.Parts.singleton
#print axioms HasseJump.Clique.Search.Parts.singleton
#check HasseJump.Clique.Search.Parts.join
#print axioms HasseJump.Clique.Search.Parts.join
#check HasseJump.Clique.Search.Parts.fold_spec
#print axioms HasseJump.Clique.Search.Parts.fold_spec
#check HasseJump.Clique.Search.Parts.colours_le_iff
#print axioms HasseJump.Clique.Search.Parts.colours_le_iff
#check HasseJump.Clique.Search.Parts.assembly_spec
#print axioms HasseJump.Clique.Search.Parts.assembly_spec
#check HasseJump.Clique.Search.Parts.palette_eq
#print axioms HasseJump.Clique.Search.Parts.palette_eq
#check HasseJump.Clique.Search.Parts.assemble_spec
#print axioms HasseJump.Clique.Search.Parts.assemble_spec
#check HasseJump.Clique.Search.Parts.largestCall
#print axioms HasseJump.Clique.Search.Parts.largestCall
#check HasseJump.Clique.Search.Parts.map_time
#print axioms HasseJump.Clique.Search.Parts.map_time
#check HasseJump.Clique.Search.Parts.Index
#print axioms HasseJump.Clique.Search.Parts.Index
#check HasseJump.Clique.Search.Parts.cell
#print axioms HasseJump.Clique.Search.Parts.cell
#check HasseJump.Clique.Search.Parts.cell_eq
#print axioms HasseJump.Clique.Search.Parts.cell_eq
#check HasseJump.Clique.Search.Parts.pts_part
#print axioms HasseJump.Clique.Search.Parts.pts_part
#check HasseJump.Clique.Search.Parts.pts_redirect
#print axioms HasseJump.Clique.Search.Parts.pts_redirect
#check HasseJump.Clique.Search.Parts.pts_restore
#print axioms HasseJump.Clique.Search.Parts.pts_restore
#check HasseJump.Clique.Search.Parts.pts_colours
#print axioms HasseJump.Clique.Search.Parts.pts_colours
#check HasseJump.Clique.Search.Parts.pts_body
#print axioms HasseJump.Clique.Search.Parts.pts_body
#check HasseJump.Clique.Search.Parts.localCost
#print axioms HasseJump.Clique.Search.Parts.localCost
#check HasseJump.Clique.Search.Parts.script_time
#print axioms HasseJump.Clique.Search.Parts.script_time
#check HasseJump.Clique.Search.Parts.work
#print axioms HasseJump.Clique.Search.Parts.work
#check HasseJump.Clique.Search.Parts.peak
#print axioms HasseJump.Clique.Search.Parts.peak
#check HasseJump.Clique.Search.Parts.budget
#print axioms HasseJump.Clique.Search.Parts.budget
#check HasseJump.Clique.Search.Parts.work_le
#print axioms HasseJump.Clique.Search.Parts.work_le
#check HasseJump.Clique.Search.Parts.peak_le
#print axioms HasseJump.Clique.Search.Parts.peak_le
#check HasseJump.Clique.Search.Parts.palette_mem
#print axioms HasseJump.Clique.Search.Parts.palette_mem
#check HasseJump.Clique.Search.Parts.power_le
#print axioms HasseJump.Clique.Search.Parts.power_le
#check HasseJump.Clique.Search.Parts.input_time
#print axioms HasseJump.Clique.Search.Parts.input_time
#check HasseJump.Clique.Search.Parts.calls_time
#print axioms HasseJump.Clique.Search.Parts.calls_time
#check HasseJump.Clique.Search.Parts.scripts_time
#print axioms HasseJump.Clique.Search.Parts.scripts_time
#check HasseJump.Clique.Search.Parts.assemble_time
#print axioms HasseJump.Clique.Search.Parts.assemble_time
#check HasseJump.Clique.Search.Parts.dimensions
#print axioms HasseJump.Clique.Search.Parts.dimensions
#check HasseJump.Clique.Search.Parts.panel
#print axioms HasseJump.Clique.Search.Parts.panel
#check HasseJump.Clique.Search.Parts.directory
#print axioms HasseJump.Clique.Search.Parts.directory
#check HasseJump.Clique.Search.Parts.rows_length
#print axioms HasseJump.Clique.Search.Parts.rows_length
#check HasseJump.Clique.Search.Parts.panel_length
#print axioms HasseJump.Clique.Search.Parts.panel_length
#check HasseJump.Clique.Search.Parts.directory_length
#print axioms HasseJump.Clique.Search.Parts.directory_length
#check HasseJump.Clique.Search.Parts.work_le_length
#print axioms HasseJump.Clique.Search.Parts.work_le_length
#check HasseJump.Clique.Search.Parts.dimensions_time
#print axioms HasseJump.Clique.Search.Parts.dimensions_time
#check HasseJump.Clique.Search.Parts.rows_time
#print axioms HasseJump.Clique.Search.Parts.rows_time
#check HasseJump.Clique.Search.Parts.panel_time
#print axioms HasseJump.Clique.Search.Parts.panel_time
#check HasseJump.Clique.Search.Parts.directory_time
#print axioms HasseJump.Clique.Search.Parts.directory_time
#check HasseJump.Clique.Search.Parts.localDiversity
#print axioms HasseJump.Clique.Search.Parts.localDiversity
#check HasseJump.Clique.Search.Parts.byLocalDiversity
#print axioms HasseJump.Clique.Search.Parts.byLocalDiversity
#check HasseJump.Clique.Search.Parts.peak_diversity
#print axioms HasseJump.Clique.Search.Parts.peak_diversity
#check HasseJump.Clique.Search.Parts.by_neighborhoods
#print axioms HasseJump.Clique.Search.Parts.by_neighborhoods
#check HasseJump.Clique.Search.Parts.assemble_fpt
#print axioms HasseJump.Clique.Search.Parts.assemble_fpt
#check HasseJump.Clique.Search.Parts.demand
#print axioms HasseJump.Clique.Search.Parts.demand
#check HasseJump.Clique.Search.Parts.peak_bound
#print axioms HasseJump.Clique.Search.Parts.peak_bound
#check HasseJump.Clique.Search.Parts.ByPalette
#print axioms HasseJump.Clique.Search.Parts.ByPalette
#check HasseJump.Clique.Search.Parts.ByPalette.add
#print axioms HasseJump.Clique.Search.Parts.ByPalette.add
#check HasseJump.Clique.Search.Parts.ByPalette.poly
#print axioms HasseJump.Clique.Search.Parts.ByPalette.poly
#check HasseJump.Clique.Search.Parts.vertices_bound
#print axioms HasseJump.Clique.Search.Parts.vertices_bound
#check HasseJump.Clique.Search.Parts.budget_bound
#print axioms HasseJump.Clique.Search.Parts.budget_bound
#check HasseJump.Clique.Search.Parts.run_of_demand
#print axioms HasseJump.Clique.Search.Parts.run_of_demand
#check HasseJump.Clique.Search.Parts.data
#print axioms HasseJump.Clique.Search.Parts.data
#check HasseJump.Clique.Search.Parts.data_spec
#print axioms HasseJump.Clique.Search.Parts.data_spec
#check HasseJump.Clique.Search.Parts.report_spec
#print axioms HasseJump.Clique.Search.Parts.report_spec
#check HasseJump.Clique.Search.Parts.same_list
#print axioms HasseJump.Clique.Search.Parts.same_list
#check HasseJump.Clique.Search.Parts.data_time
#print axioms HasseJump.Clique.Search.Parts.data_time
#check HasseJump.Clique.Search.Parts.extra_time
#print axioms HasseJump.Clique.Search.Parts.extra_time
#check HasseJump.Clique.Search.Parts.report_time
#print axioms HasseJump.Clique.Search.Parts.report_time
#check HasseJump.Clique.Search.Parts.QueryCost
#print axioms HasseJump.Clique.Search.Parts.QueryCost
#check HasseJump.Clique.Search.Parts.query_time
#print axioms HasseJump.Clique.Search.Parts.query_time
#check HasseJump.Clique.Search.Parts.indexing_time
#print axioms HasseJump.Clique.Search.Parts.indexing_time
#check HasseJump.Clique.Search.Parts.limit
#print axioms HasseJump.Clique.Search.Parts.limit
#check HasseJump.Clique.Search.Parts.local_size_sum
#print axioms HasseJump.Clique.Search.Parts.local_size_sum
#check HasseJump.Clique.Search.Parts.script_length
#print axioms HasseJump.Clique.Search.Parts.script_length
#check HasseJump.Clique.Search.Parts.witness_length
#print axioms HasseJump.Clique.Search.Parts.witness_length
#check HasseJump.Clique.Search.Parts.witness_size
#print axioms HasseJump.Clique.Search.Parts.witness_size
#check HasseJump.Clique.Search.Parts.directory_wide
#print axioms HasseJump.Clique.Search.Parts.directory_wide
#check HasseJump.Clique.Search.Parts.Writer
#print axioms HasseJump.Clique.Search.Parts.Writer
#check HasseJump.Clique.Search.Parts.demand_of_writer
#print axioms HasseJump.Clique.Search.Parts.demand_of_writer
#check HasseJump.Clique.Search.Parts.writer_of_demand
#print axioms HasseJump.Clique.Search.Parts.writer_of_demand
#check HasseJump.Clique.Search.Parts.writer_iff
#print axioms HasseJump.Clique.Search.Parts.writer_iff
#check HasseJump.Clique.Search.Parts.assemble_of_writer
#print axioms HasseJump.Clique.Search.Parts.assemble_of_writer
#check HasseJump.Clique.Search.Parts.chain
#print axioms HasseJump.Clique.Search.Parts.chain
#check HasseJump.Clique.Search.Parts.chain_rel
#print axioms HasseJump.Clique.Search.Parts.chain_rel
#check HasseJump.Clique.Search.Parts.chain_edge
#print axioms HasseJump.Clique.Search.Parts.chain_edge
#check HasseJump.Clique.Search.Parts.chain_width
#print axioms HasseJump.Clique.Search.Parts.chain_width
#check HasseJump.Clique.Search.Parts.total_demand
#print axioms HasseJump.Clique.Search.Parts.total_demand
#check HasseJump.Clique.Search.Parts.chain_demand
#print axioms HasseJump.Clique.Search.Parts.chain_demand
#check HasseJump.Clique.Search.Parts.no_chain_writer
#print axioms HasseJump.Clique.Search.Parts.no_chain_writer
#check HasseJump.Clique.Search.Parts.no_writer
#print axioms HasseJump.Clique.Search.Parts.no_writer

section AssemblyAudit
open HasseJump.Clique.Search HasseTreedepth Param

example : Profiles.width true (Parts.chain 128) ≤ 3 := Parts.chain_width true 128
example : ¬ Parts.Writer treeModel false (fun _ => True) := Parts.no_writer false

#eval show IO Unit from do
  unless Parts.colours [] == 1 && Parts.body [] == [(0,0,0)] &&
      Parts.redirect [3,7] (1,2,1) == (1,2,7) &&
      Parts.redirect [3,7] (3,2,1) == (3,2,1) do
    throw (IO.userError "empty assembly or leaf name redirection")

end AssemblyAudit

#check HasseJump.Clique.Active.Interval.edge
#print axioms HasseJump.Clique.Active.Interval.edge
#check HasseJump.Clique.Active.Interval.lower
#print axioms HasseJump.Clique.Active.Interval.lower
#check HasseJump.Clique.Active.Interval.upper
#print axioms HasseJump.Clique.Active.Interval.upper
#check HasseJump.Clique.Active.Interval.across
#print axioms HasseJump.Clique.Active.Interval.across
#check HasseJump.Clique.Active.Interval.keep
#print axioms HasseJump.Clique.Active.Interval.keep
#check HasseJump.Clique.Active.Interval.edge_iff
#print axioms HasseJump.Clique.Active.Interval.edge_iff
#check HasseJump.Clique.Active.Interval.across_iff
#print axioms HasseJump.Clique.Active.Interval.across_iff
#check HasseJump.Clique.Active.Interval.keep_iff
#print axioms HasseJump.Clique.Active.Interval.keep_iff
#check HasseJump.Clique.Active.Interval.thin
#print axioms HasseJump.Clique.Active.Interval.thin
#check HasseJump.Clique.Active.Interval.sub
#print axioms HasseJump.Clique.Active.Interval.sub
#check HasseJump.Clique.Active.Interval.between
#print axioms HasseJump.Clique.Active.Interval.between
#check HasseJump.Clique.Active.Interval.cover
#print axioms HasseJump.Clique.Active.Interval.cover
#check HasseJump.Clique.Active.Interval.touched
#print axioms HasseJump.Clique.Active.Interval.touched
#check HasseJump.Clique.Active.Interval.recolor
#print axioms HasseJump.Clique.Active.Interval.recolor
#check HasseJump.Clique.Active.Interval.recolor_verts
#print axioms HasseJump.Clique.Active.Interval.recolor_verts
#check HasseJump.Clique.Active.Interval.recolor_at
#print axioms HasseJump.Clique.Active.Interval.recolor_at
#check HasseJump.Clique.Active.Interval.generator
#print axioms HasseJump.Clique.Active.Interval.generator
#check HasseJump.Clique.Active.Interval.generator_path
#print axioms HasseJump.Clique.Active.Interval.generator_path
#check HasseJump.Clique.Active.Interval.Mark
#print axioms HasseJump.Clique.Active.Interval.Mark
#check HasseJump.Clique.Active.Interval.zeroMark
#print axioms HasseJump.Clique.Active.Interval.zeroMark
#check HasseJump.Clique.Active.Interval.marked
#print axioms HasseJump.Clique.Active.Interval.marked
#check HasseJump.Clique.Active.Interval.marked_verts
#print axioms HasseJump.Clique.Active.Interval.marked_verts
#check HasseJump.Clique.Active.Interval.marked_color
#print axioms HasseJump.Clique.Active.Interval.marked_color
#check HasseJump.Clique.Active.Interval.marked_twins
#print axioms HasseJump.Clique.Active.Interval.marked_twins
#check HasseJump.Clique.Active.Interval.cut
#print axioms HasseJump.Clique.Active.Interval.cut
#check HasseJump.Clique.Active.Interval.cut_verts
#print axioms HasseJump.Clique.Active.Interval.cut_verts
#check HasseJump.Clique.Active.Interval.cut_color
#print axioms HasseJump.Clique.Active.Interval.cut_color
#check HasseJump.Clique.Active.Interval.cut_twins
#print axioms HasseJump.Clique.Active.Interval.cut_twins
#check HasseJump.Clique.Active.Interval.marked_map
#print axioms HasseJump.Clique.Active.Interval.marked_map
#check HasseJump.Clique.Active.Interval.cut_grow
#print axioms HasseJump.Clique.Active.Interval.cut_grow
#check HasseJump.Clique.Active.Interval.cut_bags
#print axioms HasseJump.Clique.Active.Interval.cut_bags
#check HasseJump.Clique.Active.Interval.profiles
#print axioms HasseJump.Clique.Active.Interval.profiles
#check HasseJump.Clique.Active.Interval.profile_card
#print axioms HasseJump.Clique.Active.Interval.profile_card
#check HasseJump.Clique.Active.Interval.colors
#print axioms HasseJump.Clique.Active.Interval.colors
#check HasseJump.Clique.Active.Interval.colors_card
#print axioms HasseJump.Clique.Active.Interval.colors_card
#check HasseJump.Clique.Active.Interval.width_thin
#print axioms HasseJump.Clique.Active.Interval.width_thin
#check HasseJump.Clique.Active.Interval.matrix
#print axioms HasseJump.Clique.Active.Interval.matrix
#check HasseJump.Clique.Active.Interval.mask
#print axioms HasseJump.Clique.Active.Interval.mask
#check HasseJump.Clique.Active.Interval.cell
#print axioms HasseJump.Clique.Active.Interval.cell
#check HasseJump.Clique.Active.Interval.weight_eq
#print axioms HasseJump.Clique.Active.Interval.weight_eq
#check HasseJump.Clique.Active.Interval.agree
#print axioms HasseJump.Clique.Active.Interval.agree
#check HasseJump.Clique.Active.Interval.eligible
#print axioms HasseJump.Clique.Active.Interval.eligible
#check HasseJump.Clique.Active.Interval.pts_keep
#print axioms HasseJump.Clique.Active.Interval.pts_keep
#check HasseJump.Clique.Active.Interval.pts_matrix
#print axioms HasseJump.Clique.Active.Interval.pts_matrix
#check HasseJump.Clique.Active.Interval.pts_thin
#print axioms HasseJump.Clique.Active.Interval.pts_thin
#check HasseJump.Clique.Active.Interval.pts_mask
#print axioms HasseJump.Clique.Active.Interval.pts_mask
#check HasseJump.Clique.Active.Interval.testEither
#print axioms HasseJump.Clique.Active.Interval.testEither
#check HasseJump.Clique.Active.Interval.stop
#print axioms HasseJump.Clique.Active.Interval.stop
#check HasseJump.Clique.Active.Interval.originalFirst
#print axioms HasseJump.Clique.Active.Interval.originalFirst
#check HasseJump.Clique.Active.Interval.first
#print axioms HasseJump.Clique.Active.Interval.first
#check HasseJump.Clique.Active.Interval.width
#print axioms HasseJump.Clique.Active.Interval.width
#check HasseJump.Clique.Active.Interval.first_hit
#print axioms HasseJump.Clique.Active.Interval.first_hit
#check HasseJump.Clique.Active.Interval.first_le
#print axioms HasseJump.Clique.Active.Interval.first_le
#check HasseJump.Clique.Active.Interval.stop_hit
#print axioms HasseJump.Clique.Active.Interval.stop_hit
#check HasseJump.Clique.Active.Interval.stop_eq
#print axioms HasseJump.Clique.Active.Interval.stop_eq
#check HasseJump.Clique.Active.Interval.originalFirst_iff
#print axioms HasseJump.Clique.Active.Interval.originalFirst_iff
#check HasseJump.Clique.Active.Interval.chosen_le
#print axioms HasseJump.Clique.Active.Interval.chosen_le
#check HasseJump.Clique.Active.Interval.advance_time
#print axioms HasseJump.Clique.Active.Interval.advance_time
#check HasseJump.Clique.Active.Interval.probeCost
#print axioms HasseJump.Clique.Active.Interval.probeCost
#check HasseJump.Clique.Active.Interval.stop_time
#print axioms HasseJump.Clique.Active.Interval.stop_time
#check HasseJump.Clique.Active.Interval.originalFirst_time
#print axioms HasseJump.Clique.Active.Interval.originalFirst_time
#check HasseJump.Clique.Active.Interval.to_mask
#print axioms HasseJump.Clique.Active.Interval.to_mask
#check HasseJump.Clique.Active.Interval.from_mask
#print axioms HasseJump.Clique.Active.Interval.from_mask
#check HasseJump.Clique.Active.Interval.score_eq
#print axioms HasseJump.Clique.Active.Interval.score_eq
#check HasseJump.Clique.Active.Interval.winners_eq
#print axioms HasseJump.Clique.Active.Interval.winners_eq
#check HasseJump.Clique.Active.Interval.optimum_eq
#print axioms HasseJump.Clique.Active.Interval.optimum_eq
#check HasseJump.Clique.Active.Interval.count_eq
#print axioms HasseJump.Clique.Active.Interval.count_eq
#check HasseJump.Clique.Active.Interval.index_eq
#print axioms HasseJump.Clique.Active.Interval.index_eq
#check HasseJump.Clique.Active.Interval.chosen
#print axioms HasseJump.Clique.Active.Interval.chosen
#check HasseJump.Clique.Active.Interval.build
#print axioms HasseJump.Clique.Active.Interval.build
#check HasseJump.Clique.Active.Interval.deliver
#print axioms HasseJump.Clique.Active.Interval.deliver
#check HasseJump.Clique.Active.Interval.count_same
#print axioms HasseJump.Clique.Active.Interval.count_same
#check HasseJump.Clique.Active.Interval.index_same
#print axioms HasseJump.Clique.Active.Interval.index_same
#check HasseJump.Clique.Active.Interval.packet_tests
#print axioms HasseJump.Clique.Active.Interval.packet_tests
#check HasseJump.Clique.Active.Interval.ask_same
#print axioms HasseJump.Clique.Active.Interval.ask_same
#check HasseJump.Clique.Active.Interval.member_same
#print axioms HasseJump.Clique.Active.Interval.member_same
#check HasseJump.Clique.Active.Interval.rank_same
#print axioms HasseJump.Clique.Active.Interval.rank_same
#check HasseJump.Clique.Active.Interval.seek_same
#print axioms HasseJump.Clique.Active.Interval.seek_same
#check HasseJump.Clique.Active.Interval.reply_same
#print axioms HasseJump.Clique.Active.Interval.reply_same
#check HasseJump.Clique.Active.Interval.allowance
#print axioms HasseJump.Clique.Active.Interval.allowance
#check HasseJump.Clique.Active.Interval.allowance_mono
#print axioms HasseJump.Clique.Active.Interval.allowance_mono
#check HasseJump.Clique.Active.Interval.trial_le
#print axioms HasseJump.Clique.Active.Interval.trial_le
#check HasseJump.Clique.Active.Interval.index_le
#print axioms HasseJump.Clique.Active.Interval.index_le
#check HasseJump.Clique.Active.Interval.probe_le
#print axioms HasseJump.Clique.Active.Interval.probe_le
#check HasseJump.Clique.Active.Interval.chosen_width
#print axioms HasseJump.Clique.Active.Interval.chosen_width
#check HasseJump.Clique.Active.Interval.factor_le
#print axioms HasseJump.Clique.Active.Interval.factor_le
#check HasseJump.Clique.Active.Interval.Below
#print axioms HasseJump.Clique.Active.Interval.Below
#check HasseJump.Clique.Active.Interval.Above
#print axioms HasseJump.Clique.Active.Interval.Above
#check HasseJump.Clique.Active.Interval.below_exists
#print axioms HasseJump.Clique.Active.Interval.below_exists
#check HasseJump.Clique.Active.Interval.above_exists
#print axioms HasseJump.Clique.Active.Interval.above_exists
#check HasseJump.Clique.Active.Interval.Aligned
#print axioms HasseJump.Clique.Active.Interval.Aligned
#check HasseJump.Clique.Active.Interval.extend_classes
#print axioms HasseJump.Clique.Active.Interval.extend_classes
#check HasseJump.Clique.Active.Interval.one_class
#print axioms HasseJump.Clique.Active.Interval.one_class
#check HasseJump.Clique.Active.Interval.Request
#print axioms HasseJump.Clique.Active.Interval.Request
#check HasseJump.Clique.Active.Interval.cost
#print axioms HasseJump.Clique.Active.Interval.cost
#check HasseJump.Clique.Active.Interval.deliver_cost
#print axioms HasseJump.Clique.Active.Interval.deliver_cost
#check HasseJump.Clique.Active.Interval.members
#print axioms HasseJump.Clique.Active.Interval.members
#check HasseJump.Clique.Active.Interval.Bounded
#print axioms HasseJump.Clique.Active.Interval.Bounded
#check HasseJump.Clique.Active.Interval.cluster
#print axioms HasseJump.Clique.Active.Interval.cluster
#check HasseJump.Clique.Active.Interval.bounded_all
#print axioms HasseJump.Clique.Active.Interval.bounded_all
#check HasseJump.Clique.Active.Interval.cluster_le
#print axioms HasseJump.Clique.Active.Interval.cluster_le
#check HasseJump.Clique.Active.Interval.cluster_spec
#print axioms HasseJump.Clique.Active.Interval.cluster_spec
#check HasseJump.Clique.Active.Interval.cover_le_cluster
#print axioms HasseJump.Clique.Active.Interval.cover_le_cluster
#check HasseJump.Clique.Active.Interval.thin_bound
#print axioms HasseJump.Clique.Active.Interval.thin_bound
#check HasseJump.Clique.Active.Interval.width_le
#print axioms HasseJump.Clique.Active.Interval.width_le
#check HasseJump.Clique.Active.Interval.endpoints_bound
#print axioms HasseJump.Clique.Active.Interval.endpoints_bound
#check HasseJump.Clique.Active.Interval.byWidth
#print axioms HasseJump.Clique.Active.Interval.byWidth
#check HasseJump.Clique.Active.Interval.deliver_time
#print axioms HasseJump.Clique.Active.Interval.deliver_time
#check HasseJump.Clique.Active.Interval.deliver_fpt
#print axioms HasseJump.Clique.Active.Interval.deliver_fpt
#check HasseJump.Clique.Active.Interval.palette_bound
#print axioms HasseJump.Clique.Active.Interval.palette_bound
#check HasseJump.Clique.Active.Interval.palette_time
#print axioms HasseJump.Clique.Active.Interval.palette_time
#check HasseJump.Clique.Active.Interval.side
#print axioms HasseJump.Clique.Active.Interval.side
#check HasseJump.Clique.Active.Interval.bound
#print axioms HasseJump.Clique.Active.Interval.bound
#check HasseJump.Clique.Active.Interval.side_le
#print axioms HasseJump.Clique.Active.Interval.side_le
#check HasseJump.Clique.Active.Interval.side_bound
#print axioms HasseJump.Clique.Active.Interval.side_bound
#check HasseJump.Clique.Active.Interval.bounded_iff
#print axioms HasseJump.Clique.Active.Interval.bounded_iff
#check HasseJump.Clique.Active.Interval.side_time
#print axioms HasseJump.Clique.Active.Interval.side_time
#check HasseJump.Clique.Active.Interval.bySide
#print axioms HasseJump.Clique.Active.Interval.bySide
#check HasseJump.Clique.Active.Interval.side_fpt
#print axioms HasseJump.Clique.Active.Interval.side_fpt

section IntervalAudit
open HasseJump.Clique

example (x : CountProgram.Targets.Source) (b : Biclique.Batch) :
    Biclique.reply (Active.Interval.build x) b = Biclique.run (x,b) :=
  Active.Interval.reply_same x b

example (x : CountProgram.Targets.Source) :
    Active.Interval.side x ≤ Active.Interval.width x ∧
      Active.Interval.width x ≤ Active.Interval.cluster x :=
  ⟨Active.Interval.side_le x,Active.Interval.width_le x⟩

example (M : CostModel) :
    ∃ t, M.Runs Active.Interval.deliver t ∧ FPTBound Active.Interval.bySide
      (fun u => t u + csize (Active.Interval.deliver u)) := Active.Interval.side_fpt M

#eval show IO Unit from do
  let signs := List.replicate 4 (List.replicate 4 true)
  let mags := List.replicate 4 (List.replicate 4 [true])
  unless !Active.Interval.keep (chainOrder,signs,mags) 0 1 &&
      Active.Interval.keep (chainOrder,signs,[]) 0 3 &&
      !(Active.Interval.keep (chainOrder,signs,[]) 2 1) do
    throw (IO.userError "interval thinning, signed zero or comparison direction")

end IntervalAudit

#check HasseJump.Clique.Search.Band.distance
#print axioms HasseJump.Clique.Search.Band.distance
#check HasseJump.Clique.Search.Band.row
#print axioms HasseJump.Clique.Search.Band.row
#check HasseJump.Clique.Search.Band.spread
#print axioms HasseJump.Clique.Search.Band.spread
#check HasseJump.Clique.Search.Band.spread_le_iff
#print axioms HasseJump.Clique.Search.Band.spread_le_iff
#check HasseJump.Clique.Search.Band.spread_bound
#print axioms HasseJump.Clique.Search.Band.spread_bound
#check HasseJump.Clique.Search.Band.windows
#print axioms HasseJump.Clique.Search.Band.windows
#check HasseJump.Clique.Search.Band.graph
#print axioms HasseJump.Clique.Search.Band.graph
#check HasseJump.Clique.Search.Band.graph_iff
#print axioms HasseJump.Clique.Search.Band.graph_iff
#check HasseJump.Clique.Search.Band.supports
#print axioms HasseJump.Clique.Search.Band.supports
#check HasseJump.Clique.Search.Band.ink
#print axioms HasseJump.Clique.Search.Band.ink
#check HasseJump.Clique.Search.Band.ink_injective
#print axioms HasseJump.Clique.Search.Band.ink_injective
#check HasseJump.Clique.Search.Band.colours
#print axioms HasseJump.Clique.Search.Band.colours
#check HasseJump.Clique.Search.Band.program
#print axioms HasseJump.Clique.Search.Band.program
#check HasseJump.Clique.Search.Band.tree
#print axioms HasseJump.Clique.Search.Band.tree
#check HasseJump.Clique.Search.Band.program_eq
#print axioms HasseJump.Clique.Search.Band.program_eq
#check HasseJump.Clique.Search.Band.program_spec
#print axioms HasseJump.Clique.Search.Band.program_spec
#check HasseJump.Clique.Search.Band.script
#print axioms HasseJump.Clique.Search.Band.script
#check HasseJump.Clique.Search.Band.band
#print axioms HasseJump.Clique.Search.Band.band
#check HasseJump.Clique.Search.Band.palette
#print axioms HasseJump.Clique.Search.Band.palette
#check HasseJump.Clique.Search.Band.discover
#print axioms HasseJump.Clique.Search.Band.discover
#check HasseJump.Clique.Search.Band.discover_spec
#print axioms HasseJump.Clique.Search.Band.discover_spec
#check HasseJump.Clique.Search.Band.discover_length
#print axioms HasseJump.Clique.Search.Band.discover_length
#check HasseJump.Clique.Search.Band.width_le
#print axioms HasseJump.Clique.Search.Band.width_le
#check HasseJump.Clique.Search.Band.pts_graph
#print axioms HasseJump.Clique.Search.Band.pts_graph
#check HasseJump.Clique.Search.Band.pts_distance
#print axioms HasseJump.Clique.Search.Band.pts_distance
#check HasseJump.Clique.Search.Band.pts_spread
#print axioms HasseJump.Clique.Search.Band.pts_spread
#check HasseJump.Clique.Search.Band.pts_colours
#print axioms HasseJump.Clique.Search.Band.pts_colours
#check HasseJump.Clique.Search.Band.pts_program
#print axioms HasseJump.Clique.Search.Band.pts_program
#check HasseJump.Clique.Search.Band.pts_script
#print axioms HasseJump.Clique.Search.Band.pts_script
#check HasseJump.Clique.Search.Band.pts_discover
#print axioms HasseJump.Clique.Search.Band.pts_discover
#check HasseJump.Clique.Search.Band.report
#print axioms HasseJump.Clique.Search.Band.report
#check HasseJump.Clique.Search.Band.conditioned
#print axioms HasseJump.Clique.Search.Band.conditioned
#check HasseJump.Clique.Search.Band.indexWalk
#print axioms HasseJump.Clique.Search.Band.indexWalk
#check HasseJump.Clique.Search.Band.vertices
#print axioms HasseJump.Clique.Search.Band.vertices
#check HasseJump.Clique.Search.Band.firstList
#print axioms HasseJump.Clique.Search.Band.firstList
#check HasseJump.Clique.Search.Band.conditioned_spec
#print axioms HasseJump.Clique.Search.Band.conditioned_spec
#check HasseJump.Clique.Search.Band.same_walk
#print axioms HasseJump.Clique.Search.Band.same_walk
#check HasseJump.Clique.Search.Band.same_list
#print axioms HasseJump.Clique.Search.Band.same_list
#check HasseJump.Clique.Search.Band.vertices_eq
#print axioms HasseJump.Clique.Search.Band.vertices_eq
#check HasseJump.Clique.Search.Band.report_spec
#print axioms HasseJump.Clique.Search.Band.report_spec
#check HasseJump.Clique.Search.Band.work
#print axioms HasseJump.Clique.Search.Band.work
#check HasseJump.Clique.Search.Band.budget
#print axioms HasseJump.Clique.Search.Band.budget
#check HasseJump.Clique.Search.Band.requested
#print axioms HasseJump.Clique.Search.Band.requested
#check HasseJump.Clique.Search.Band.report_time
#print axioms HasseJump.Clique.Search.Band.report_time
#check HasseJump.Clique.Search.Band.indexing_time
#print axioms HasseJump.Clique.Search.Band.indexing_time
#check HasseJump.Clique.Search.Band.byBand
#print axioms HasseJump.Clique.Search.Band.byBand
#check HasseJump.Clique.Search.Band.fpt
#print axioms HasseJump.Clique.Search.Band.fpt
#check HasseJump.Clique.Search.Band.program_linear
#print axioms HasseJump.Clique.Search.Band.program_linear
#check HasseJump.Clique.Search.Band.discover_linear
#print axioms HasseJump.Clique.Search.Band.discover_linear
#check HasseJump.Clique.Search.Band.embed_lt
#print axioms HasseJump.Clique.Search.Band.embed_lt
#check HasseJump.Clique.Search.Band.band_le_spread
#print axioms HasseJump.Clique.Search.Band.band_le_spread
#check HasseJump.Clique.Search.Band.layers_band
#print axioms HasseJump.Clique.Search.Band.layers_band
#check HasseJump.Clique.Search.Band.chain_band
#print axioms HasseJump.Clique.Search.Band.chain_band
#check HasseJump.Clique.Search.Band.family_time
#print axioms HasseJump.Clique.Search.Band.family_time
#check HasseJump.Clique.Search.Band.chain_separation
#print axioms HasseJump.Clique.Search.Band.chain_separation
#check HasseJump.Clique.Search.Two.no_path
#print axioms HasseJump.Clique.Search.Two.no_path
#check HasseJump.Clique.Search.Two.two_steps
#print axioms HasseJump.Clique.Search.Two.two_steps
#check HasseJump.Clique.Search.Two.local_profiles
#print axioms HasseJump.Clique.Search.Two.local_profiles
#check HasseJump.Clique.Search.Two.size
#print axioms HasseJump.Clique.Search.Two.size
#check HasseJump.Clique.Search.Two.size_le
#print axioms HasseJump.Clique.Search.Two.size_le
#check HasseJump.Clique.Search.Two.small
#print axioms HasseJump.Clique.Search.Two.small
#check HasseJump.Clique.Search.Two.ceiling
#print axioms HasseJump.Clique.Search.Two.ceiling
#check HasseJump.Clique.Search.Two.ceiling_mono
#print axioms HasseJump.Clique.Search.Two.ceiling_mono
#check HasseJump.Clique.Search.Two.peak_le
#print axioms HasseJump.Clique.Search.Two.peak_le
#check HasseJump.Clique.Search.Two.reserve
#print axioms HasseJump.Clique.Search.Two.reserve
#check HasseJump.Clique.Search.Two.test
#print axioms HasseJump.Clique.Search.Two.test
#check HasseJump.Clique.Search.Two.test_iff
#print axioms HasseJump.Clique.Search.Two.test_iff
#check HasseJump.Clique.Search.Two.passes
#print axioms HasseJump.Clique.Search.Two.passes
#check HasseJump.Clique.Search.Two.input
#print axioms HasseJump.Clique.Search.Two.input
#check HasseJump.Clique.Search.Two.allowed
#print axioms HasseJump.Clique.Search.Two.allowed
#check HasseJump.Clique.Search.Two.discover
#print axioms HasseJump.Clique.Search.Two.discover
#check HasseJump.Clique.Search.Two.success
#print axioms HasseJump.Clique.Search.Two.success
#check HasseJump.Clique.Search.Two.fallback
#print axioms HasseJump.Clique.Search.Two.fallback
#check HasseJump.Clique.Search.Two.discover_spec
#print axioms HasseJump.Clique.Search.Two.discover_spec
#check HasseJump.Clique.Search.Two.palette_eq
#print axioms HasseJump.Clique.Search.Two.palette_eq
#check HasseJump.Clique.Search.Two.exact_of_test
#print axioms HasseJump.Clique.Search.Two.exact_of_test
#check HasseJump.Clique.Search.Two.lower
#print axioms HasseJump.Clique.Search.Two.lower
#check HasseJump.Clique.Search.Two.truncated
#print axioms HasseJump.Clique.Search.Two.truncated
#check HasseJump.Clique.Search.Two.exact_of_band
#print axioms HasseJump.Clique.Search.Two.exact_of_band
#check HasseJump.Clique.Search.Two.accepts
#print axioms HasseJump.Clique.Search.Two.accepts
#check HasseJump.Clique.Search.Two.accepts_iff
#print axioms HasseJump.Clique.Search.Two.accepts_iff
#check HasseJump.Clique.Search.Two.pts_size
#print axioms HasseJump.Clique.Search.Two.pts_size
#check HasseJump.Clique.Search.Two.pts_reserve
#print axioms HasseJump.Clique.Search.Two.pts_reserve
#check HasseJump.Clique.Search.Two.pts_test
#print axioms HasseJump.Clique.Search.Two.pts_test
#check HasseJump.Clique.Search.Two.pts_input
#print axioms HasseJump.Clique.Search.Two.pts_input
#check HasseJump.Clique.Search.Two.pts_exact_branch
#print axioms HasseJump.Clique.Search.Two.pts_exact_branch
#check HasseJump.Clique.Search.Two.pts_discover
#print axioms HasseJump.Clique.Search.Two.pts_discover
#check HasseJump.Clique.Search.Two.pts_accepts
#print axioms HasseJump.Clique.Search.Two.pts_accepts
#check HasseJump.Clique.Active.Strata.internal
#print axioms HasseJump.Clique.Active.Strata.internal
#check HasseJump.Clique.Active.Strata.legal
#print axioms HasseJump.Clique.Active.Strata.legal
#check HasseJump.Clique.Active.Strata.winners_eq
#print axioms HasseJump.Clique.Active.Strata.winners_eq
#check HasseJump.Clique.Active.Scc.step
#print axioms HasseJump.Clique.Active.Scc.step
#check HasseJump.Clique.Active.Scc.reaches
#print axioms HasseJump.Clique.Active.Scc.reaches
#check HasseJump.Clique.Active.Scc.Reach
#print axioms HasseJump.Clique.Active.Scc.Reach
#check HasseJump.Clique.Active.Scc.past
#print axioms HasseJump.Clique.Active.Scc.past
#check HasseJump.Clique.Active.Scc.block
#print axioms HasseJump.Clique.Active.Scc.block
#check HasseJump.Clique.Active.Scc.representative
#print axioms HasseJump.Clique.Active.Scc.representative
#check HasseJump.Clique.Active.Scc.reaches_iff
#print axioms HasseJump.Clique.Active.Scc.reaches_iff
#check HasseJump.Clique.Active.Scc.reflexive
#print axioms HasseJump.Clique.Active.Scc.reflexive
#check HasseJump.Clique.Active.Scc.forward
#print axioms HasseJump.Clique.Active.Scc.forward
#check HasseJump.Clique.Active.Scc.backward
#print axioms HasseJump.Clique.Active.Scc.backward
#check HasseJump.Clique.Active.Scc.past_iff
#print axioms HasseJump.Clique.Active.Scc.past_iff
#check HasseJump.Clique.Active.Scc.block_iff
#print axioms HasseJump.Clique.Active.Scc.block_iff
#check HasseJump.Clique.Active.Scc.representative_mem
#print axioms HasseJump.Clique.Active.Scc.representative_mem
#check HasseJump.Clique.Active.Scc.representative_lt
#print axioms HasseJump.Clique.Active.Scc.representative_lt
#check HasseJump.Clique.Active.Scc.representative_le
#print axioms HasseJump.Clique.Active.Scc.representative_le
#check HasseJump.Clique.Active.Scc.representative_iff
#print axioms HasseJump.Clique.Active.Scc.representative_iff
#check HasseJump.Clique.Active.Scc.label
#print axioms HasseJump.Clique.Active.Scc.label
#check HasseJump.Clique.Active.Scc.past_sub
#print axioms HasseJump.Clique.Active.Scc.past_sub
#check HasseJump.Clique.Active.Scc.past_card
#print axioms HasseJump.Clique.Active.Scc.past_card
#check HasseJump.Clique.Active.Scc.past_strict
#print axioms HasseJump.Clique.Active.Scc.past_strict
#check HasseJump.Clique.Active.Scc.label_lt
#print axioms HasseJump.Clique.Active.Scc.label_lt
#check HasseJump.Clique.Active.Scc.same_iff
#print axioms HasseJump.Clique.Active.Scc.same_iff
#check HasseJump.Clique.Active.Scc.along_reach
#print axioms HasseJump.Clique.Active.Scc.along_reach
#check HasseJump.Clique.Active.Scc.mono
#print axioms HasseJump.Clique.Active.Scc.mono
#check HasseJump.Clique.Active.Scc.tie
#print axioms HasseJump.Clique.Active.Scc.tie
#check HasseJump.Clique.Active.Scc.Layers
#print axioms HasseJump.Clique.Active.Scc.Layers
#check HasseJump.Clique.Active.Scc.label_layers
#print axioms HasseJump.Clique.Active.Scc.label_layers
#check HasseJump.Clique.Active.Scc.layers_mono
#print axioms HasseJump.Clique.Active.Scc.layers_mono
#check HasseJump.Clique.Active.Scc.forced_iff
#print axioms HasseJump.Clique.Active.Scc.forced_iff
#check HasseJump.Clique.Active.Scc.pts_step
#print axioms HasseJump.Clique.Active.Scc.pts_step
#check HasseJump.Clique.Active.Scc.pts_reaches
#print axioms HasseJump.Clique.Active.Scc.pts_reaches
#check HasseJump.Clique.Active.Scc.pts_past
#print axioms HasseJump.Clique.Active.Scc.pts_past
#check HasseJump.Clique.Active.Scc.pts_block
#print axioms HasseJump.Clique.Active.Scc.pts_block
#check HasseJump.Clique.Active.Scc.pts_label
#print axioms HasseJump.Clique.Active.Scc.pts_label
#check HasseJump.Clique.Active.Scc.keep
#print axioms HasseJump.Clique.Active.Scc.keep
#check HasseJump.Clique.Active.Scc.keep_iff
#print axioms HasseJump.Clique.Active.Scc.keep_iff
#check HasseJump.Clique.Active.Scc.order
#print axioms HasseJump.Clique.Active.Scc.order
#check HasseJump.Clique.Active.Scc.cut
#print axioms HasseJump.Clique.Active.Scc.cut
#check HasseJump.Clique.Active.Scc.rel_iff
#print axioms HasseJump.Clique.Active.Scc.rel_iff
#check HasseJump.Clique.Active.Scc.cover_iff
#print axioms HasseJump.Clique.Active.Scc.cover_iff
#check HasseJump.Clique.Active.Scc.active_iff_cut
#print axioms HasseJump.Clique.Active.Scc.active_iff_cut
#check HasseJump.Clique.Active.Scc.legal_iff
#print axioms HasseJump.Clique.Active.Scc.legal_iff
#check HasseJump.Clique.Active.Scc.winners_eq
#print axioms HasseJump.Clique.Active.Scc.winners_eq
#check HasseJump.Clique.Active.Scc.optimum_eq
#print axioms HasseJump.Clique.Active.Scc.optimum_eq
#check HasseJump.Clique.Active.Scc.between
#print axioms HasseJump.Clique.Active.Scc.between
#check HasseJump.Clique.Active.Scc.across_iff
#print axioms HasseJump.Clique.Active.Scc.across_iff
#check HasseJump.Clique.Active.Scc.thin_sub
#print axioms HasseJump.Clique.Active.Scc.thin_sub
#check HasseJump.Clique.Active.Scc.thin_cover
#print axioms HasseJump.Clique.Active.Scc.thin_cover
#check HasseJump.Clique.Active.Scc.build
#print axioms HasseJump.Clique.Active.Scc.build
#check HasseJump.Clique.Active.Scc.deliver
#print axioms HasseJump.Clique.Active.Scc.deliver
#check HasseJump.Clique.Active.Scc.count_same
#print axioms HasseJump.Clique.Active.Scc.count_same
#check HasseJump.Clique.Active.Scc.index_same
#print axioms HasseJump.Clique.Active.Scc.index_same
#check HasseJump.Clique.Active.Scc.reply_same
#print axioms HasseJump.Clique.Active.Scc.reply_same
#check HasseJump.Clique.Active.Scc.pts_keep
#print axioms HasseJump.Clique.Active.Scc.pts_keep
#check HasseJump.Clique.Active.Scc.pts_order
#print axioms HasseJump.Clique.Active.Scc.pts_order
#check HasseJump.Clique.Active.Scc.pts_cut
#print axioms HasseJump.Clique.Active.Scc.pts_cut
#check HasseJump.Clique.Active.Scc.width
#print axioms HasseJump.Clique.Active.Scc.width
#check HasseJump.Clique.Active.Scc.cost
#print axioms HasseJump.Clique.Active.Scc.cost
#check HasseJump.Clique.Active.Scc.deliver_cost
#print axioms HasseJump.Clique.Active.Scc.deliver_cost
#check HasseJump.Clique.Active.Scc.byWidth
#print axioms HasseJump.Clique.Active.Scc.byWidth
#check HasseJump.Clique.Active.Scc.deliver_time
#print axioms HasseJump.Clique.Active.Scc.deliver_time
#check HasseJump.Clique.Active.Scc.deliver_fpt
#print axioms HasseJump.Clique.Active.Scc.deliver_fpt
#check HasseJump.Clique.Active.Scc.side
#print axioms HasseJump.Clique.Active.Scc.side
#check HasseJump.Clique.Active.Scc.improves
#print axioms HasseJump.Clique.Active.Scc.improves
#check HasseJump.Clique.Active.Scc.population
#print axioms HasseJump.Clique.Active.Scc.population
#check HasseJump.Clique.Active.Scc.population_le
#print axioms HasseJump.Clique.Active.Scc.population_le
#check HasseJump.Clique.Active.Scc.cluster_le
#print axioms HasseJump.Clique.Active.Scc.cluster_le
#check HasseJump.Clique.Active.Scc.population_bound
#print axioms HasseJump.Clique.Active.Scc.population_bound
#check HasseJump.Clique.Active.Scc.to_component
#print axioms HasseJump.Clique.Active.Scc.to_component
#check HasseJump.Clique.Active.Scc.local_target
#print axioms HasseJump.Clique.Active.Scc.local_target
#check HasseJump.Clique.Active.Scc.palette_le
#print axioms HasseJump.Clique.Active.Scc.palette_le
#check HasseJump.Clique.Active.Scc.side_le
#print axioms HasseJump.Clique.Active.Scc.side_le
#check HasseJump.Clique.Active.Scc.side_bound
#print axioms HasseJump.Clique.Active.Scc.side_bound
#check HasseJump.Clique.Active.Scc.bounded_iff
#print axioms HasseJump.Clique.Active.Scc.bounded_iff
#check HasseJump.Clique.Active.Scc.side_time
#print axioms HasseJump.Clique.Active.Scc.side_time
#check HasseJump.Clique.Active.Scc.bySide
#print axioms HasseJump.Clique.Active.Scc.bySide
#check HasseJump.Clique.Active.Scc.side_fpt
#print axioms HasseJump.Clique.Active.Scc.side_fpt
#check HasseJump.Clique.Active.Interval.equal_word
#print axioms HasseJump.Clique.Active.Interval.equal_word
#check HasseJump.Clique.Active.Interval.cursor_steps
#print axioms HasseJump.Clique.Active.Interval.cursor_steps

#check HasseJump.Clique.Active.Scc.layerOrder
#print axioms HasseJump.Clique.Active.Scc.layerOrder
#check HasseJump.Clique.Active.Scc.splitAt
#print axioms HasseJump.Clique.Active.Scc.splitAt
#check HasseJump.Clique.Active.Scc.split_rel
#print axioms HasseJump.Clique.Active.Scc.split_rel
#check HasseJump.Clique.Active.Scc.same_split
#print axioms HasseJump.Clique.Active.Scc.same_split
#check HasseJump.Clique.Active.Scc.absorbs
#print axioms HasseJump.Clique.Active.Scc.absorbs
#check HasseJump.Clique.Active.Scc.minimizes
#print axioms HasseJump.Clique.Active.Scc.minimizes
#check HasseJump.Clique.Active.Scc.attains
#print axioms HasseJump.Clique.Active.Scc.attains

#check HasseJump.Clique.Grid.pack
#print axioms HasseJump.Clique.Grid.pack
#check HasseJump.Clique.Grid.unpack
#print axioms HasseJump.Clique.Grid.unpack
#check HasseJump.Clique.Grid.blocks
#print axioms HasseJump.Clique.Grid.blocks
#check HasseJump.Clique.Grid.Block
#print axioms HasseJump.Clique.Grid.Block
#check HasseJump.Clique.Grid.row
#print axioms HasseJump.Clique.Grid.row
#check HasseJump.Clique.Grid.cell
#print axioms HasseJump.Clique.Grid.cell
#check HasseJump.Clique.Grid.col
#print axioms HasseJump.Clique.Grid.col
#check HasseJump.Clique.Grid.cases_block
#print axioms HasseJump.Clique.Grid.cases_block
#check HasseJump.Clique.Grid.stage
#print axioms HasseJump.Clique.Grid.stage
#check HasseJump.Clique.Grid.coord
#print axioms HasseJump.Clique.Grid.coord
#check HasseJump.Clique.Grid.row_coord
#print axioms HasseJump.Clique.Grid.row_coord
#check HasseJump.Clique.Grid.col_coord
#print axioms HasseJump.Clique.Grid.col_coord
#check HasseJump.Clique.Grid.cell_coord
#print axioms HasseJump.Clique.Grid.cell_coord
#check HasseJump.Clique.Grid.index
#print axioms HasseJump.Clique.Grid.index
#check HasseJump.Clique.Grid.row_index
#print axioms HasseJump.Clique.Grid.row_index
#check HasseJump.Clique.Grid.col_index
#print axioms HasseJump.Clique.Grid.col_index
#check HasseJump.Clique.Grid.cell_left
#print axioms HasseJump.Clique.Grid.cell_left
#check HasseJump.Clique.Grid.cell_right
#print axioms HasseJump.Clique.Grid.cell_right
#check HasseJump.Clique.Grid.forward
#print axioms HasseJump.Clique.Grid.forward
#check HasseJump.Clique.Grid.forward_rank
#print axioms HasseJump.Clique.Grid.forward_rank
#check HasseJump.Clique.Grid.incidences
#print axioms HasseJump.Clique.Grid.incidences
#check HasseJump.Clique.Grid.test
#print axioms HasseJump.Clique.Grid.test
#check HasseJump.Clique.Grid.Board
#print axioms HasseJump.Clique.Grid.Board
#check HasseJump.Clique.Grid.Line
#print axioms HasseJump.Clique.Grid.Line
#check HasseJump.Clique.Grid.fill
#print axioms HasseJump.Clique.Grid.fill
#check HasseJump.Clique.Grid.cross
#print axioms HasseJump.Clique.Grid.cross
#check HasseJump.Clique.Grid.same
#print axioms HasseJump.Clique.Grid.same
#check HasseJump.Clique.Grid.readRows
#print axioms HasseJump.Clique.Grid.readRows
#check HasseJump.Clique.Grid.boardEquiv
#print axioms HasseJump.Clique.Grid.boardEquiv
#check HasseJump.Clique.Grid.gate
#print axioms HasseJump.Clique.Grid.gate
#check HasseJump.Clique.Grid.rule
#print axioms HasseJump.Clique.Grid.rule
#check HasseJump.Clique.Grid.diagonal
#print axioms HasseJump.Clique.Grid.diagonal
#check HasseJump.Clique.Grid.liftValue
#print axioms HasseJump.Clique.Grid.liftValue
#check HasseJump.Clique.Grid.ordinary
#print axioms HasseJump.Clique.Grid.ordinary
#check HasseJump.Clique.Grid.Sorted
#print axioms HasseJump.Clique.Grid.Sorted
#check HasseJump.Clique.Grid.forget
#print axioms HasseJump.Clique.Grid.forget
#check HasseJump.Clique.Grid.forget_bijective
#print axioms HasseJump.Clique.Grid.forget_bijective
#check HasseJump.Clique.Grid.word
#print axioms HasseJump.Clique.Grid.word
#check HasseJump.Clique.Grid.word_injective
#print axioms HasseJump.Clique.Grid.word_injective
#check HasseJump.Clique.Grid.read_word
#print axioms HasseJump.Clique.Grid.read_word
#check HasseJump.Clique.Grid.unpadded
#print axioms HasseJump.Clique.Grid.unpadded
#check HasseJump.Clique.Grid.sentinel
#print axioms HasseJump.Clique.Grid.sentinel
#check HasseJump.Clique.Grid.padded
#print axioms HasseJump.Clique.Grid.padded
#check HasseJump.Clique.Grid.padded_bijective
#print axioms HasseJump.Clique.Grid.padded_bijective
#check HasseJump.Clique.Grid.word_count
#print axioms HasseJump.Clique.Grid.word_count
#check HasseJump.Clique.Grid.board_iff
#print axioms HasseJump.Clique.Grid.board_iff
#check HasseJump.Clique.Grid.Wiring
#print axioms HasseJump.Clique.Grid.Wiring
#check HasseJump.Clique.Grid.Prize
#print axioms HasseJump.Clique.Grid.Prize
#check HasseJump.Clique.Grid.Rewards
#print axioms HasseJump.Clique.Grid.Rewards
#check HasseJump.Clique.Grid.Compatible
#print axioms HasseJump.Clique.Grid.Compatible
#check HasseJump.Clique.Grid.paid
#print axioms HasseJump.Clique.Grid.paid
#check HasseJump.Clique.Grid.paid_iff
#print axioms HasseJump.Clique.Grid.paid_iff
#check HasseJump.Clique.Grid.score_le_paid
#print axioms HasseJump.Clique.Grid.score_le_paid
#check HasseJump.Clique.Grid.rectangle
#print axioms HasseJump.Clique.Grid.rectangle
#check HasseJump.Clique.Grid.paid_inj
#print axioms HasseJump.Clique.Grid.paid_inj
#check HasseJump.Clique.Grid.score_bound
#print axioms HasseJump.Clique.Grid.score_bound
#check HasseJump.Clique.Grid.Records
#print axioms HasseJump.Clique.Grid.Records
#check HasseJump.Clique.Grid.recorded_values
#print axioms HasseJump.Clique.Grid.recorded_values
#check HasseJump.Clique.Grid.decode_quota
#print axioms HasseJump.Clique.Grid.decode_quota
#check HasseJump.Clique.Grid.encode_quota
#print axioms HasseJump.Clique.Grid.encode_quota
#check HasseJump.Clique.Grid.quota_iff
#print axioms HasseJump.Clique.Grid.quota_iff
#check HasseJump.Clique.Grid.optimum_iff
#print axioms HasseJump.Clique.Grid.optimum_iff
#check HasseJump.Clique.Grid.winner_quota
#print axioms HasseJump.Clique.Grid.winner_quota
#check HasseJump.Clique.Grid.saturated
#print axioms HasseJump.Clique.Grid.saturated
#check HasseJump.Clique.Grid.all_paid
#print axioms HasseJump.Clique.Grid.all_paid
#check HasseJump.Clique.Grid.exact_bumps
#print axioms HasseJump.Clique.Grid.exact_bumps
#check HasseJump.Clique.Grid.records_unique
#print axioms HasseJump.Clique.Grid.records_unique
#check HasseJump.Clique.Grid.recorded_winner_unique
#print axioms HasseJump.Clique.Grid.recorded_winner_unique
#check HasseJump.Clique.Grid.winner_count
#print axioms HasseJump.Clique.Grid.winner_count
#check HasseJump.Clique.Grid.palette
#print axioms HasseJump.Clique.Grid.palette
#check HasseJump.Clique.Grid.total
#print axioms HasseJump.Clique.Grid.total
#check HasseJump.Clique.Grid.Site
#print axioms HasseJump.Clique.Grid.Site
#check HasseJump.Clique.Grid.bank
#print axioms HasseJump.Clique.Grid.bank
#check HasseJump.Clique.Grid.digit
#print axioms HasseJump.Clique.Grid.digit
#check HasseJump.Clique.Grid.upper
#print axioms HasseJump.Clique.Grid.upper
#check HasseJump.Clique.Grid.block
#print axioms HasseJump.Clique.Grid.block
#check HasseJump.Clique.Grid.val
#print axioms HasseJump.Clique.Grid.val
#check HasseJump.Clique.Grid.side
#print axioms HasseJump.Clique.Grid.side
#check HasseJump.Clique.Grid.onto
#print axioms HasseJump.Clique.Grid.onto
#check HasseJump.Clique.Grid.joint
#print axioms HasseJump.Clique.Grid.joint
#check HasseJump.Clique.Grid.nextBit
#print axioms HasseJump.Clique.Grid.nextBit
#check HasseJump.Clique.Grid.wireBit
#print axioms HasseJump.Clique.Grid.wireBit
#check HasseJump.Clique.Grid.wire_iff
#print axioms HasseJump.Clique.Grid.wire_iff
#check HasseJump.Clique.Grid.order
#print axioms HasseJump.Clique.Grid.order
#check HasseJump.Clique.Grid.short
#print axioms HasseJump.Clique.Grid.short
#check HasseJump.Clique.Grid.wiring
#print axioms HasseJump.Clique.Grid.wiring
#check HasseJump.Clique.Grid.widths
#print axioms HasseJump.Clique.Grid.widths
#check HasseJump.Clique.Grid.earns
#print axioms HasseJump.Clique.Grid.earns
#check HasseJump.Clique.Grid.square
#print axioms HasseJump.Clique.Grid.square
#check HasseJump.Clique.Grid.get_square
#print axioms HasseJump.Clique.Grid.get_square
#check HasseJump.Clique.Grid.matrices
#print axioms HasseJump.Clique.Grid.matrices
#check HasseJump.Clique.Grid.query
#print axioms HasseJump.Clique.Grid.query
#check HasseJump.Clique.Grid.weight
#print axioms HasseJump.Clique.Grid.weight
#check HasseJump.Clique.Grid.earns_iff
#print axioms HasseJump.Clique.Grid.earns_iff
#check HasseJump.Clique.Grid.weight_eq
#print axioms HasseJump.Clique.Grid.weight_eq
#check HasseJump.Clique.Grid.rewards
#print axioms HasseJump.Clique.Grid.rewards
#check HasseJump.Clique.Grid.penalty
#print axioms HasseJump.Clique.Grid.penalty
#check HasseJump.Clique.Grid.binary
#print axioms HasseJump.Clique.Grid.binary
#check HasseJump.Clique.Grid.Reaches
#print axioms HasseJump.Clique.Grid.Reaches
#check HasseJump.Clique.Grid.best
#print axioms HasseJump.Clique.Grid.best
#check HasseJump.Clique.Grid.count
#print axioms HasseJump.Clique.Grid.count
#check HasseJump.Clique.Grid.choices
#print axioms HasseJump.Clique.Grid.choices
#check HasseJump.Clique.Grid.available
#print axioms HasseJump.Clique.Grid.available
#check HasseJump.Clique.Grid.threshold
#print axioms HasseJump.Clique.Grid.threshold
#check HasseJump.Clique.Grid.optimal
#print axioms HasseJump.Clique.Grid.optimal
#check HasseJump.Clique.Grid.known
#print axioms HasseJump.Clique.Grid.known
#check HasseJump.Clique.Grid.full_count
#print axioms HasseJump.Clique.Grid.full_count
#check HasseJump.Clique.Grid.empty_prefix
#print axioms HasseJump.Clique.Grid.empty_prefix
#check HasseJump.Clique.Grid.weighted_extension
#print axioms HasseJump.Clique.Grid.weighted_extension
#check HasseJump.Clique.Grid.pts_order
#print axioms HasseJump.Clique.Grid.pts_order
#check HasseJump.Clique.Grid.pts_query
#print axioms HasseJump.Clique.Grid.pts_query
#check HasseJump.Clique.Grid.Request
#print axioms HasseJump.Clique.Grid.Request
#check HasseJump.Clique.Grid.requestCode
#print axioms HasseJump.Clique.Grid.requestCode
#check HasseJump.Clique.Grid.ask
#print axioms HasseJump.Clique.Grid.ask
#check HasseJump.Clique.Grid.skip
#print axioms HasseJump.Clique.Grid.skip
#check HasseJump.Clique.Grid.seek
#print axioms HasseJump.Clique.Grid.seek
#check HasseJump.Clique.Grid.pts_ask
#print axioms HasseJump.Clique.Grid.pts_ask
#check HasseJump.Clique.Grid.pts_seek
#print axioms HasseJump.Clique.Grid.pts_seek
#check HasseJump.Clique.Grid.width
#print axioms HasseJump.Clique.Grid.width
#check HasseJump.Clique.Grid.width_bound
#print axioms HasseJump.Clique.Grid.width_bound
#check HasseJump.Clique.Grid.base
#print axioms HasseJump.Clique.Grid.base
#check HasseJump.Clique.Grid.scoreProblem
#print axioms HasseJump.Clique.Grid.scoreProblem
#check HasseJump.Clique.Grid.suffix
#print axioms HasseJump.Clique.Grid.suffix
#check HasseJump.Clique.Grid.suffix_count
#print axioms HasseJump.Clique.Grid.suffix_count
#check HasseJump.Clique.Grid.suffix_positive
#print axioms HasseJump.Clique.Grid.suffix_positive
#check HasseJump.Clique.Grid.reduction
#print axioms HasseJump.Clique.Grid.reduction
#check HasseJump.Clique.Grid.counting
#print axioms HasseJump.Clique.Grid.counting
#check HasseJump.Clique.Grid.hard_score
#print axioms HasseJump.Clique.Grid.hard_score
#check HasseJump.Clique.Grid.hard_count
#print axioms HasseJump.Clique.Grid.hard_count
#check HasseJump.Clique.Grid.byPalette
#print axioms HasseJump.Clique.Grid.byPalette
#check HasseJump.Clique.Grid.bits_le
#print axioms HasseJump.Clique.Grid.bits_le
#check HasseJump.Clique.Grid.bit_cost
#print axioms HasseJump.Clique.Grid.bit_cost
#check HasseJump.Clique.Grid.subtract_cost
#print axioms HasseJump.Clique.Grid.subtract_cost
#check HasseJump.Clique.Grid.binaryCount
#print axioms HasseJump.Clique.Grid.binaryCount
#check HasseJump.Clique.Grid.binary_size
#print axioms HasseJump.Clique.Grid.binary_size
#check HasseJump.Clique.Grid.unpack_count
#print axioms HasseJump.Clique.Grid.unpack_count
#check HasseJump.Clique.Grid.suffix_fpt
#print axioms HasseJump.Clique.Grid.suffix_fpt
#check HasseJump.Clique.Grid.pull_exact
#print axioms HasseJump.Clique.Grid.pull_exact
#check HasseJump.Clique.Grid.pull_binary
#print axioms HasseJump.Clique.Grid.pull_binary
#check HasseJump.Clique.Grid.Input
#print axioms HasseJump.Clique.Grid.Input
#check HasseJump.Clique.Grid.Replies
#print axioms HasseJump.Clique.Grid.Replies
#check HasseJump.Clique.Grid.trial
#print axioms HasseJump.Clique.Grid.trial
#check HasseJump.Clique.Grid.flag
#print axioms HasseJump.Clique.Grid.flag
#check HasseJump.Clique.Grid.batches
#print axioms HasseJump.Clique.Grid.batches
#check HasseJump.Clique.Grid.firstValid
#print axioms HasseJump.Clique.Grid.firstValid
#check HasseJump.Clique.Grid.flag_iff
#print axioms HasseJump.Clique.Grid.flag_iff
#check HasseJump.Clique.Grid.pts_trial
#print axioms HasseJump.Clique.Grid.pts_trial
#check HasseJump.Clique.Grid.measure_le
#print axioms HasseJump.Clique.Grid.measure_le
#check HasseJump.Clique.Grid.flagReduction
#print axioms HasseJump.Clique.Grid.flagReduction
#check HasseJump.Clique.Grid.hard_flag
#print axioms HasseJump.Clique.Grid.hard_flag
#check HasseJump.Clique.Grid.flag_time
#print axioms HasseJump.Clique.Grid.flag_time
#check HasseJump.Clique.Grid.fpt_flag
#print axioms HasseJump.Clique.Grid.fpt_flag
#check HasseJump.Clique.Grid.collapse
#print axioms HasseJump.Clique.Grid.collapse
#check HasseJump.Clique.Grid.collapse_score
#print axioms HasseJump.Clique.Grid.collapse_score

#check HasseJump.Clique.Grid.ceiling
#print axioms HasseJump.Clique.Grid.ceiling
#check HasseJump.Clique.Grid.actual
#print axioms HasseJump.Clique.Grid.actual
#check HasseJump.Clique.Grid.decide_value
#print axioms HasseJump.Clique.Grid.decide_value
#check HasseJump.Clique.Grid.collapse_value
#print axioms HasseJump.Clique.Grid.collapse_value

section IncidentAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

#check HasseJump.Frontier.Exact.Atoms.Incident.Covers
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Covers
#check HasseJump.Frontier.Exact.Atoms.Incident.Bounded
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Bounded
#check HasseJump.Frontier.Exact.Atoms.Incident.number
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.number
#check HasseJump.Frontier.Exact.Atoms.Incident.spec
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.spec
#check HasseJump.Frontier.Exact.Atoms.Incident.number_le
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.number_le
#check HasseJump.Frontier.Exact.Atoms.Incident.le_order
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.le_order
#check HasseJump.Frontier.Exact.Atoms.Incident.le_component
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.le_component
#check HasseJump.Frontier.Exact.Atoms.Incident.largest_bound
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.largest_bound
#check HasseJump.Frontier.Exact.Atoms.Incident.base_bound
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.base_bound
#check HasseJump.Frontier.Exact.Atoms.Incident.active_of_bound
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.active_of_bound
#check HasseJump.Frontier.Exact.Atoms.Incident.exact_range
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.exact_range
#check HasseJump.Frontier.Exact.Atoms.Incident.cut_card
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.cut_card
#check HasseJump.Frontier.Exact.Atoms.Incident.subcut
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.subcut
#check HasseJump.Frontier.Exact.Atoms.Incident.exits
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.exits
#check HasseJump.Frontier.Exact.Atoms.Incident.reroute
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.reroute
#check HasseJump.Frontier.Exact.Atoms.Incident.number_bound
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.number_bound
#check HasseJump.Frontier.Exact.Atoms.Incident.le_population
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.le_population
#check HasseJump.Frontier.Exact.Atoms.Incident.Survives
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Survives
#check HasseJump.Frontier.Exact.Atoms.Incident.Tight
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Tight
#check HasseJump.Frontier.Exact.Atoms.Incident.Almost
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Almost
#check HasseJump.Frontier.Exact.Atoms.Incident.Ready
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Ready
#check HasseJump.Frontier.Exact.Atoms.Incident.tight_exists
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.tight_exists
#check HasseJump.Frontier.Exact.Atoms.Incident.restrict_tight
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.restrict_tight
#check HasseJump.Frontier.Exact.Atoms.Incident.miss_one
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.miss_one
#check HasseJump.Frontier.Exact.Atoms.Incident.Ready.small
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Ready.small
#check HasseJump.Frontier.Exact.Atoms.Incident.prepare
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.prepare
#check HasseJump.Frontier.Exact.Atoms.Incident.joint_contact
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.joint_contact
#check HasseJump.Frontier.Exact.Atoms.Incident.advance
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.advance
#check HasseJump.Frontier.Exact.Atoms.Incident.Border
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Border
#check HasseJump.Frontier.Exact.Atoms.Incident.divide
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.divide
#check HasseJump.Frontier.Exact.Atoms.Incident.witness
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.witness
#check HasseJump.Frontier.Exact.Atoms.Incident.width_le_number
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.width_le_number
#check HasseJump.Frontier.Exact.Atoms.Incident.cube
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.cube
#check HasseJump.Frontier.Exact.Atoms.Incident.measure
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.measure
#check HasseJump.Frontier.Exact.Atoms.Incident.demand_le
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.demand_le
#check HasseJump.Frontier.Exact.Atoms.Incident.measure_le
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.measure_le
#check HasseJump.Frontier.Exact.Atoms.Incident.Fits
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.Fits
#check HasseJump.Frontier.Exact.Atoms.Incident.fits_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.fits_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.uniform_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.uniform_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.writer_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.writer_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.family_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.family_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.fpt_iff
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.fpt_iff
#check HasseJump.Frontier.Exact.Atoms.Incident.cover_time
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.cover_time
#check HasseJump.Frontier.Exact.Atoms.Incident.problem
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.problem
#check HasseJump.Frontier.Exact.Atoms.Incident.fpt
#print axioms HasseJump.Frontier.Exact.Atoms.Incident.fpt

example (P : Poset) :
    treewidth (HasseAdj P.code.rel) ≤ Atoms.Incident.number P ∧
      Atoms.Incident.number P ≤ Pairs.coverNumber P :=
  ⟨Atoms.Incident.width_le_number P,Atoms.Incident.le_component P⟩

example (P : Poset) (h : 2 ≤ treewidth (HasseAdj P.code.rel)) :
    Atoms.Incident.number P ≤ Atoms.population P ∧
      Atoms.demand P ≤ Atoms.Incident.measure P ^ 3 :=
  ⟨Atoms.Incident.le_population P h,Atoms.Incident.demand_le P⟩

example (A : Poset → Prop) :
    Power.Affordable treeModel A Atoms.finalTable ↔ Atoms.Incident.Fits A :=
  Atoms.Incident.writer_iff A

example (M : CostModel) :
    FPTComputable M Atoms.Incident.problem Atoms.automaticJoint := Atoms.Incident.fpt M

end IncidentAudit

section ProbeAudit
open HasseJump.Clique HasseTreedepth Param

#check HasseJump.Clique.Search.Probe.Tests
#print axioms HasseJump.Clique.Search.Probe.Tests
#check HasseJump.Clique.Search.Probe.start
#print axioms HasseJump.Clique.Search.Probe.start
#check HasseJump.Clique.Search.Probe.one
#print axioms HasseJump.Clique.Search.Probe.one
#check HasseJump.Clique.Search.Probe.Tests.peel
#print axioms HasseJump.Clique.Search.Probe.Tests.peel
#check HasseJump.Clique.Search.Probe.Tests.restrict
#print axioms HasseJump.Clique.Search.Probe.Tests.restrict
#check HasseJump.Clique.Search.Probe.Tests.binary
#print axioms HasseJump.Clique.Search.Probe.Tests.binary
#check HasseJump.Clique.Search.Probe.Balanced
#print axioms HasseJump.Clique.Search.Probe.Balanced
#check HasseJump.Clique.Search.Probe.partition
#print axioms HasseJump.Clique.Search.Probe.partition
#check HasseJump.Clique.Search.Probe.balance
#print axioms HasseJump.Clique.Search.Probe.balance
#check HasseJump.Clique.Search.Probe.witnesses
#print axioms HasseJump.Clique.Search.Probe.witnesses
#check HasseJump.Clique.Search.Probe.Answer
#print axioms HasseJump.Clique.Search.Probe.Answer
#check HasseJump.Clique.Search.Probe.Oracle
#print axioms HasseJump.Clique.Search.Probe.Oracle
#check HasseJump.Clique.Search.Probe.Answer.price
#print axioms HasseJump.Clique.Search.Probe.Answer.price
#check HasseJump.Clique.Search.Probe.Sound
#print axioms HasseJump.Clique.Search.Probe.Sound
#check HasseJump.Clique.Search.Probe.Separates
#print axioms HasseJump.Clique.Search.Probe.Separates
#check HasseJump.Clique.Search.Probe.exists_oracle
#print axioms HasseJump.Clique.Search.Probe.exists_oracle
#check HasseJump.Clique.Search.Probe.certified
#print axioms HasseJump.Clique.Search.Probe.certified
#check HasseJump.Clique.Search.Probe.crossMatrix
#print axioms HasseJump.Clique.Search.Probe.crossMatrix
#check HasseJump.Clique.Search.Probe.entry_iff
#print axioms HasseJump.Clique.Search.Probe.entry_iff
#check HasseJump.Clique.Search.Probe.column_agreement
#print axioms HasseJump.Clique.Search.Probe.column_agreement
#check HasseJump.Clique.Search.Probe.cutRank
#print axioms HasseJump.Clique.Search.Probe.cutRank
#check HasseJump.Clique.Search.Probe.rank_le_load
#print axioms HasseJump.Clique.Search.Probe.rank_le_load
#check HasseJump.Clique.Search.Probe.rank_complement
#print axioms HasseJump.Clique.Search.Probe.rank_complement
#check HasseJump.Clique.Search.Probe.spanning_tests
#print axioms HasseJump.Clique.Search.Probe.spanning_tests
#check HasseJump.Clique.Search.Probe.rank_tests
#print axioms HasseJump.Clique.Search.Probe.rank_tests
#check HasseJump.Clique.Search.Probe.rank_witnesses
#print axioms HasseJump.Clique.Search.Probe.rank_witnesses
#check HasseJump.Clique.Search.Probe.rank_oracle
#print axioms HasseJump.Clique.Search.Probe.rank_oracle
#check HasseJump.Clique.Search.Probe.pairVector
#print axioms HasseJump.Clique.Search.Probe.pairVector
#check HasseJump.Clique.Search.Probe.independent_bound
#print axioms HasseJump.Clique.Search.Probe.independent_bound
#check HasseJump.Clique.Search.Probe.RankCertificate
#print axioms HasseJump.Clique.Search.Probe.RankCertificate
#check HasseJump.Clique.Search.Probe.RankCertificate.minimum
#print axioms HasseJump.Clique.Search.Probe.RankCertificate.minimum
#check HasseJump.Clique.Search.Probe.certified_oracle
#print axioms HasseJump.Clique.Search.Probe.certified_oracle
#check HasseJump.Clique.Search.Probe.owners
#print axioms HasseJump.Clique.Search.Probe.owners
#check HasseJump.Clique.Search.Probe.poolRank
#print axioms HasseJump.Clique.Search.Probe.poolRank
#check HasseJump.Clique.Search.Probe.pool_basis
#print axioms HasseJump.Clique.Search.Probe.pool_basis
#check HasseJump.Clique.Search.Probe.pool_full
#print axioms HasseJump.Clique.Search.Probe.pool_full
#check HasseJump.Clique.Search.Probe.Spanned
#print axioms HasseJump.Clique.Search.Probe.Spanned
#check HasseJump.Clique.Search.Probe.FreeFamily
#print axioms HasseJump.Clique.Search.Probe.FreeFamily
#check HasseJump.Clique.Search.Probe.spanned_mem
#print axioms HasseJump.Clique.Search.Probe.spanned_mem
#check HasseJump.Clique.Search.Probe.Spanned.trans
#print axioms HasseJump.Clique.Search.Probe.Spanned.trans
#check HasseJump.Clique.Search.Probe.FreeFamily.sub
#print axioms HasseJump.Clique.Search.Probe.FreeFamily.sub
#check HasseJump.Clique.Search.Probe.FreeFamily.insert
#print axioms HasseJump.Clique.Search.Probe.FreeFamily.insert
#check HasseJump.Clique.Search.Probe.FreeFamily.restrict
#print axioms HasseJump.Clique.Search.Probe.FreeFamily.restrict
#check HasseJump.Clique.Search.Probe.pool_le
#print axioms HasseJump.Clique.Search.Probe.pool_le
#check HasseJump.Clique.Search.Probe.Matching
#print axioms HasseJump.Clique.Search.Probe.Matching
#check HasseJump.Clique.Search.Probe.Missing
#print axioms HasseJump.Clique.Search.Probe.Missing
#check HasseJump.Clique.Search.Probe.layer
#print axioms HasseJump.Clique.Search.Probe.layer
#check HasseJump.Clique.Search.Probe.Blocked
#print axioms HasseJump.Clique.Search.Probe.Blocked
#check HasseJump.Clique.Search.Probe.source_iff
#print axioms HasseJump.Clique.Search.Probe.source_iff
#check HasseJump.Clique.Search.Probe.step_iff
#print axioms HasseJump.Clique.Search.Probe.step_iff
#check HasseJump.Clique.Search.Probe.layer_mono
#print axioms HasseJump.Clique.Search.Probe.layer_mono
#check HasseJump.Clique.Search.Probe.layer_sub
#print axioms HasseJump.Clique.Search.Probe.layer_sub
#check HasseJump.Clique.Search.Probe.Matching.add
#print axioms HasseJump.Clique.Search.Probe.Matching.add
#check HasseJump.Clique.Search.Probe.Matching.replace
#print axioms HasseJump.Clique.Search.Probe.Matching.replace
#check HasseJump.Clique.Search.Probe.Matching.bound
#print axioms HasseJump.Clique.Search.Probe.Matching.bound
#check HasseJump.Clique.Search.Probe.Arc
#print axioms HasseJump.Clique.Search.Probe.Arc
#check HasseJump.Clique.Search.Probe.back
#print axioms HasseJump.Clique.Search.Probe.back
#check HasseJump.Clique.Search.Probe.Moved
#print axioms HasseJump.Clique.Search.Probe.Moved
#check HasseJump.Clique.Search.Probe.Moved.weaken
#print axioms HasseJump.Clique.Search.Probe.Moved.weaken
#check HasseJump.Clique.Search.Probe.back_spec
#print axioms HasseJump.Clique.Search.Probe.back_spec
#check HasseJump.Clique.Search.Probe.augment
#print axioms HasseJump.Clique.Search.Probe.augment
#check HasseJump.Clique.Search.Probe.subsets
#print axioms HasseJump.Clique.Search.Probe.subsets
#check HasseJump.Clique.Search.Probe.subset_count
#print axioms HasseJump.Clique.Search.Probe.subset_count
#check HasseJump.Clique.Search.Probe.subset_mem
#print axioms HasseJump.Clique.Search.Probe.subset_mem
#check HasseJump.Clique.Search.Probe.cheaper
#print axioms HasseJump.Clique.Search.Probe.cheaper
#check HasseJump.Clique.Search.Probe.batch
#print axioms HasseJump.Clique.Search.Probe.batch
#check HasseJump.Clique.Search.Probe.query
#print axioms HasseJump.Clique.Search.Probe.query
#check HasseJump.Clique.Search.Probe.queries
#print axioms HasseJump.Clique.Search.Probe.queries
#check HasseJump.Clique.Search.Probe.query_spec
#print axioms HasseJump.Clique.Search.Probe.query_spec
#check HasseJump.Clique.Search.Probe.Numeric.Raw
#print axioms HasseJump.Clique.Search.Probe.Numeric.Raw
#check HasseJump.Clique.Search.Probe.Numeric.Service
#print axioms HasseJump.Clique.Search.Probe.Numeric.Service
#check HasseJump.Clique.Search.Probe.Numeric.encode
#print axioms HasseJump.Clique.Search.Probe.Numeric.encode
#check HasseJump.Clique.Search.Probe.Numeric.Implements
#print axioms HasseJump.Clique.Search.Probe.Numeric.Implements
#check HasseJump.Clique.Search.Probe.Numeric.extend
#print axioms HasseJump.Clique.Search.Probe.Numeric.extend
#check HasseJump.Clique.Search.Probe.Numeric.masks
#print axioms HasseJump.Clique.Search.Probe.Numeric.masks
#check HasseJump.Clique.Search.Probe.Numeric.accepts
#print axioms HasseJump.Clique.Search.Probe.Numeric.accepts
#check HasseJump.Clique.Search.Probe.Numeric.price
#print axioms HasseJump.Clique.Search.Probe.Numeric.price
#check HasseJump.Clique.Search.Probe.Numeric.prefer
#print axioms HasseJump.Clique.Search.Probe.Numeric.prefer
#check HasseJump.Clique.Search.Probe.Numeric.winner
#print axioms HasseJump.Clique.Search.Probe.Numeric.winner
#check HasseJump.Clique.Search.Probe.Numeric.chooseCut
#print axioms HasseJump.Clique.Search.Probe.Numeric.chooseCut
#check HasseJump.Clique.Search.Probe.Numeric.project_code
#print axioms HasseJump.Clique.Search.Probe.Numeric.project_code
#check HasseJump.Clique.Search.Probe.Numeric.chooseCut_eq
#print axioms HasseJump.Clique.Search.Probe.Numeric.chooseCut_eq
#check HasseJump.Clique.Search.Probe.Numeric.masks_length
#print axioms HasseJump.Clique.Search.Probe.Numeric.masks_length
#check HasseJump.Clique.Search.Probe.Numeric.pts_masks
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_masks
#check HasseJump.Clique.Search.Probe.Numeric.pts_takeIn
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_takeIn
#check HasseJump.Clique.Search.Probe.Numeric.pts_takeOut
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_takeOut
#check HasseJump.Clique.Search.Probe.Numeric.pts_chooseCut
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_chooseCut
#check HasseJump.Clique.Search.Probe.Numeric.chooseCut_time
#print axioms HasseJump.Clique.Search.Probe.Numeric.chooseCut_time
#check HasseJump.Clique.Search.Probe.Matching.closed
#print axioms HasseJump.Clique.Search.Probe.Matching.closed
#check HasseJump.Clique.Search.Probe.column
#print axioms HasseJump.Clique.Search.Probe.column
#check HasseJump.Clique.Search.Probe.before
#print axioms HasseJump.Clique.Search.Probe.before
#check HasseJump.Clique.Search.Probe.space
#print axioms HasseJump.Clique.Search.Probe.space
#check HasseJump.Clique.Search.Probe.dim
#print axioms HasseJump.Clique.Search.Probe.dim
#check HasseJump.Clique.Search.Probe.masked_rank
#print axioms HasseJump.Clique.Search.Probe.masked_rank
#check HasseJump.Clique.Search.Probe.dim_full
#print axioms HasseJump.Clique.Search.Probe.dim_full
#check HasseJump.Clique.Search.Probe.column_tests
#print axioms HasseJump.Clique.Search.Probe.column_tests
#check HasseJump.Clique.Search.Probe.pivots
#print axioms HasseJump.Clique.Search.Probe.pivots
#check HasseJump.Clique.Search.Probe.pivots_spec
#print axioms HasseJump.Clique.Search.Probe.pivots_spec
#check HasseJump.Clique.Search.Probe.Division
#print axioms HasseJump.Clique.Search.Probe.Division
#check HasseJump.Clique.Search.Probe.peel
#print axioms HasseJump.Clique.Search.Probe.peel
#check HasseJump.Clique.Search.Probe.cut
#print axioms HasseJump.Clique.Search.Probe.cut
#check HasseJump.Clique.Search.Probe.divide
#print axioms HasseJump.Clique.Search.Probe.divide
#check HasseJump.Clique.Search.Probe.Split
#print axioms HasseJump.Clique.Search.Probe.Split
#check HasseJump.Clique.Search.Probe.peel_spec
#print axioms HasseJump.Clique.Search.Probe.peel_spec
#check HasseJump.Clique.Search.Probe.cut_spec
#print axioms HasseJump.Clique.Search.Probe.cut_spec
#check HasseJump.Clique.Search.Probe.divide_spec
#print axioms HasseJump.Clique.Search.Probe.divide_spec
#check HasseJump.Clique.Search.Probe.limit
#print axioms HasseJump.Clique.Search.Probe.limit
#check HasseJump.Clique.Search.Probe.calls
#print axioms HasseJump.Clique.Search.Probe.calls
#check HasseJump.Clique.Search.Probe.Output
#print axioms HasseJump.Clique.Search.Probe.Output
#check HasseJump.Clique.Search.Probe.combine
#print axioms HasseJump.Clique.Search.Probe.combine
#check HasseJump.Clique.Search.Probe.walk
#print axioms HasseJump.Clique.Search.Probe.walk
#check HasseJump.Clique.Search.Probe.Record
#print axioms HasseJump.Clique.Search.Probe.Record
#check HasseJump.Clique.Search.Probe.Record.join
#print axioms HasseJump.Clique.Search.Probe.Record.join
#check HasseJump.Clique.Search.Probe.walk_spec
#print axioms HasseJump.Clique.Search.Probe.walk_spec
#check HasseJump.Clique.Search.Probe.directed_load
#print axioms HasseJump.Clique.Search.Probe.directed_load
#check HasseJump.Clique.Search.Probe.orient
#print axioms HasseJump.Clique.Search.Probe.orient
#check HasseJump.Clique.Search.Probe.Finder
#print axioms HasseJump.Clique.Search.Probe.Finder
#check HasseJump.Clique.Search.Probe.Correct
#print axioms HasseJump.Clique.Search.Probe.Correct
#check HasseJump.Clique.Search.Probe.result
#print axioms HasseJump.Clique.Search.Probe.result
#check HasseJump.Clique.Search.Probe.order
#print axioms HasseJump.Clique.Search.Probe.order
#check HasseJump.Clique.Search.Probe.budget
#print axioms HasseJump.Clique.Search.Probe.budget
#check HasseJump.Clique.Search.Probe.plan
#print axioms HasseJump.Clique.Search.Probe.plan
#check HasseJump.Clique.Search.Probe.record
#print axioms HasseJump.Clique.Search.Probe.record
#check HasseJump.Clique.Search.Probe.count
#print axioms HasseJump.Clique.Search.Probe.count
#check HasseJump.Clique.Search.Probe.perm
#print axioms HasseJump.Clique.Search.Probe.perm
#check HasseJump.Clique.Search.Probe.supports
#print axioms HasseJump.Clique.Search.Probe.supports
#check HasseJump.Clique.Search.Probe.budget_le
#print axioms HasseJump.Clique.Search.Probe.budget_le
#check HasseJump.Clique.Search.Probe.admits
#print axioms HasseJump.Clique.Search.Probe.admits
#check HasseJump.Clique.Search.Probe.orders
#print axioms HasseJump.Clique.Search.Probe.orders
#check HasseJump.Clique.Search.Probe.Numeric.Job
#print axioms HasseJump.Clique.Search.Probe.Numeric.Job
#check HasseJump.Clique.Search.Probe.Numeric.Stack
#print axioms HasseJump.Clique.Search.Probe.Numeric.Stack
#check HasseJump.Clique.Search.Probe.Numeric.merge
#print axioms HasseJump.Clique.Search.Probe.Numeric.merge
#check HasseJump.Clique.Search.Probe.Numeric.dropOne
#print axioms HasseJump.Clique.Search.Probe.Numeric.dropOne
#check HasseJump.Clique.Search.Probe.Numeric.children
#print axioms HasseJump.Clique.Search.Probe.Numeric.children
#check HasseJump.Clique.Search.Probe.Numeric.top
#print axioms HasseJump.Clique.Search.Probe.Numeric.top
#check HasseJump.Clique.Search.Probe.Numeric.advance
#print axioms HasseJump.Clique.Search.Probe.Numeric.advance
#check HasseJump.Clique.Search.Probe.Numeric.tick
#print axioms HasseJump.Clique.Search.Probe.Numeric.tick
#check HasseJump.Clique.Search.Probe.Numeric.seed
#print axioms HasseJump.Clique.Search.Probe.Numeric.seed
#check HasseJump.Clique.Search.Probe.Numeric.ticks
#print axioms HasseJump.Clique.Search.Probe.Numeric.ticks
#check HasseJump.Clique.Search.Probe.Numeric.job
#print axioms HasseJump.Clique.Search.Probe.Numeric.job
#check HasseJump.Clique.Search.Probe.Numeric.jobs
#print axioms HasseJump.Clique.Search.Probe.Numeric.jobs
#check HasseJump.Clique.Search.Probe.Numeric.merge_eq
#print axioms HasseJump.Clique.Search.Probe.Numeric.merge_eq
#check HasseJump.Clique.Search.Probe.Numeric.singleton_code
#print axioms HasseJump.Clique.Search.Probe.Numeric.singleton_code
#check HasseJump.Clique.Search.Probe.Numeric.drop_eq
#print axioms HasseJump.Clique.Search.Probe.Numeric.drop_eq
#check HasseJump.Clique.Search.Probe.Numeric.children_eq
#print axioms HasseJump.Clique.Search.Probe.Numeric.children_eq
#check HasseJump.Clique.Search.Probe.Numeric.bill
#print axioms HasseJump.Clique.Search.Probe.Numeric.bill
#check HasseJump.Clique.Search.Probe.Numeric.tick_time
#print axioms HasseJump.Clique.Search.Probe.Numeric.tick_time
#check HasseJump.Clique.Search.Probe.Numeric.pts_seed
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_seed
#check HasseJump.Clique.Search.Probe.Numeric.pts_ticks
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_ticks
#check HasseJump.Clique.Search.Probe.Numeric.Value
#print axioms HasseJump.Clique.Search.Probe.Numeric.Value
#check HasseJump.Clique.Search.Probe.Numeric.reconstruct
#print axioms HasseJump.Clique.Search.Probe.Numeric.reconstruct
#check HasseJump.Clique.Search.Probe.Numeric.pts_reconstruct
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_reconstruct
#check HasseJump.Clique.Search.Probe.Numeric.Mask
#print axioms HasseJump.Clique.Search.Probe.Numeric.Mask
#check HasseJump.Clique.Search.Probe.Numeric.masked
#print axioms HasseJump.Clique.Search.Probe.Numeric.masked
#check HasseJump.Clique.Search.Probe.Numeric.masked_height
#print axioms HasseJump.Clique.Search.Probe.Numeric.masked_height
#check HasseJump.Clique.Search.Probe.Numeric.masked_edge
#print axioms HasseJump.Clique.Search.Probe.Numeric.masked_edge
#check HasseJump.Clique.Search.Probe.Numeric.pts_masked
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_masked
#check HasseJump.Clique.Search.Probe.Numeric.idle
#print axioms HasseJump.Clique.Search.Probe.Numeric.idle
#check HasseJump.Clique.Search.Probe.Numeric.leaf
#print axioms HasseJump.Clique.Search.Probe.Numeric.leaf
#check HasseJump.Clique.Search.Probe.Numeric.fork
#print axioms HasseJump.Clique.Search.Probe.Numeric.fork
#check HasseJump.Clique.Search.Probe.Numeric.duration
#print axioms HasseJump.Clique.Search.Probe.Numeric.duration
#check HasseJump.Clique.Search.Probe.Numeric.execute
#print axioms HasseJump.Clique.Search.Probe.Numeric.execute
#check HasseJump.Clique.Search.Probe.Numeric.final
#print axioms HasseJump.Clique.Search.Probe.Numeric.final
#check HasseJump.Clique.Search.Probe.Numeric.final_eq
#print axioms HasseJump.Clique.Search.Probe.Numeric.final_eq
#check HasseJump.Clique.Search.Probe.Numeric.Ready
#print axioms HasseJump.Clique.Search.Probe.Numeric.Ready
#check HasseJump.Clique.Search.Probe.Numeric.extra
#print axioms HasseJump.Clique.Search.Probe.Numeric.extra
#check HasseJump.Clique.Search.Probe.Numeric.Ready.step
#print axioms HasseJump.Clique.Search.Probe.Numeric.Ready.step
#check HasseJump.Clique.Search.Probe.Numeric.Ready.length
#print axioms HasseJump.Clique.Search.Probe.Numeric.Ready.length
#check HasseJump.Clique.Search.Probe.Numeric.ready_seed
#print axioms HasseJump.Clique.Search.Probe.Numeric.ready_seed
#check HasseJump.Clique.Search.Probe.Numeric.reached
#print axioms HasseJump.Clique.Search.Probe.Numeric.reached
#check HasseJump.Clique.Search.Probe.Numeric.overhead
#print axioms HasseJump.Clique.Search.Probe.Numeric.overhead
#check HasseJump.Clique.Search.Probe.Numeric.bill_le
#print axioms HasseJump.Clique.Search.Probe.Numeric.bill_le
#check HasseJump.Clique.Search.Probe.iterate_fast
#print axioms HasseJump.Clique.Search.Probe.iterate_fast
#check HasseJump.Clique.Search.Probe.Numeric.fast_order
#print axioms HasseJump.Clique.Search.Probe.Numeric.fast_order
#check HasseJump.Clique.Search.Probe.Numeric.Polynomial
#print axioms HasseJump.Clique.Search.Probe.Numeric.Polynomial
#check HasseJump.Clique.Search.Probe.Numeric.discovery
#print axioms HasseJump.Clique.Search.Probe.Numeric.discovery
#check HasseJump.Clique.Search.Probe.Numeric.reports
#print axioms HasseJump.Clique.Search.Probe.Numeric.reports
#check HasseJump.Clique.Search.Probe.pool_submodular
#print axioms HasseJump.Clique.Search.Probe.pool_submodular
#check HasseJump.Clique.Search.Probe.Enough
#print axioms HasseJump.Clique.Search.Probe.Enough
#check HasseJump.Clique.Search.Probe.Enough.erase_pair
#print axioms HasseJump.Clique.Search.Probe.Enough.erase_pair
#check HasseJump.Clique.Search.Probe.Enough.thin
#print axioms HasseJump.Clique.Search.Probe.Enough.thin
#check HasseJump.Clique.Search.Probe.certificate_of_minimum
#print axioms HasseJump.Clique.Search.Probe.certificate_of_minimum
#check HasseJump.Clique.Search.Probe.certificate_iff
#print axioms HasseJump.Clique.Search.Probe.certificate_iff
#check HasseJump.Clique.Search.Probe.Matching.tight
#print axioms HasseJump.Clique.Search.Probe.Matching.tight
#check HasseJump.Clique.Search.Probe.Matching.contained
#print axioms HasseJump.Clique.Search.Probe.Matching.contained
#check HasseJump.Clique.Search.Probe.Leftmost
#print axioms HasseJump.Clique.Search.Probe.Leftmost
#check HasseJump.Clique.Search.Probe.Matching.least
#print axioms HasseJump.Clique.Search.Probe.Matching.least
#check HasseJump.Clique.Search.Probe.greedy
#print axioms HasseJump.Clique.Search.Probe.greedy
#check HasseJump.Clique.Search.Probe.greedy_spec
#print axioms HasseJump.Clique.Search.Probe.greedy_spec
#check HasseJump.Clique.Search.Probe.initial
#print axioms HasseJump.Clique.Search.Probe.initial
#check HasseJump.Clique.Search.Probe.initial_valid
#print axioms HasseJump.Clique.Search.Probe.initial_valid
#check HasseJump.Clique.Search.Probe.seek
#print axioms HasseJump.Clique.Search.Probe.seek
#check HasseJump.Clique.Search.Probe.Progress
#print axioms HasseJump.Clique.Search.Probe.Progress
#check HasseJump.Clique.Search.Probe.rounds
#print axioms HasseJump.Clique.Search.Probe.rounds
#check HasseJump.Clique.Search.Probe.solve
#print axioms HasseJump.Clique.Search.Probe.solve
#check HasseJump.Clique.Search.Probe.seek_spec
#print axioms HasseJump.Clique.Search.Probe.seek_spec
#check HasseJump.Clique.Search.Probe.rounds_spec
#print axioms HasseJump.Clique.Search.Probe.rounds_spec
#check HasseJump.Clique.Search.Probe.solve_least
#print axioms HasseJump.Clique.Search.Probe.solve_least
#check HasseJump.Clique.Search.Probe.solve_spec
#print axioms HasseJump.Clique.Search.Probe.solve_spec
#check HasseJump.Clique.Search.Probe.solve_oracle
#print axioms HasseJump.Clique.Search.Probe.solve_oracle
#check HasseJump.Clique.Search.Probe.Numeric.VerifiedCut
#print axioms HasseJump.Clique.Search.Probe.Numeric.VerifiedCut
#check HasseJump.Clique.Search.Probe.Numeric.selected
#print axioms HasseJump.Clique.Search.Probe.Numeric.selected
#check HasseJump.Clique.Search.Probe.Numeric.available
#print axioms HasseJump.Clique.Search.Probe.Numeric.available
#check HasseJump.Clique.Search.Probe.Numeric.Returns
#print axioms HasseJump.Clique.Search.Probe.Numeric.Returns
#check HasseJump.Clique.Search.Probe.Numeric.Returns.polynomial
#print axioms HasseJump.Clique.Search.Probe.Numeric.Returns.polynomial
#check HasseJump.Clique.Search.Probe.Numeric.reduction
#print axioms HasseJump.Clique.Search.Probe.Numeric.reduction
#check HasseJump.Clique.Search.Probe.forced
#print axioms HasseJump.Clique.Search.Probe.forced
#check HasseJump.Clique.Search.Probe.Numeric.Values
#print axioms HasseJump.Clique.Search.Probe.Numeric.Values
#check HasseJump.Clique.Search.Probe.Numeric.Bases
#print axioms HasseJump.Clique.Search.Probe.Numeric.Bases
#check HasseJump.Clique.Search.Probe.Numeric.Extracts
#print axioms HasseJump.Clique.Search.Probe.Numeric.Extracts
#check HasseJump.Clique.Search.Probe.Numeric.assemble
#print axioms HasseJump.Clique.Search.Probe.Numeric.assemble
#check HasseJump.Clique.Search.Probe.Numeric.reconstruct_eq
#print axioms HasseJump.Clique.Search.Probe.Numeric.reconstruct_eq
#check HasseJump.Clique.Search.Probe.Numeric.assemble_returns
#print axioms HasseJump.Clique.Search.Probe.Numeric.assemble_returns
#check HasseJump.Clique.Search.Probe.Numeric.via_values
#print axioms HasseJump.Clique.Search.Probe.Numeric.via_values
#check HasseJump.Clique.Search.Probe.Numeric.prefixRank
#print axioms HasseJump.Clique.Search.Probe.Numeric.prefixRank
#check HasseJump.Clique.Search.Probe.Numeric.indices
#print axioms HasseJump.Clique.Search.Probe.Numeric.indices
#check HasseJump.Clique.Search.Probe.Numeric.bases
#print axioms HasseJump.Clique.Search.Probe.Numeric.bases
#check HasseJump.Clique.Search.Probe.Numeric.prefixRank_eq
#print axioms HasseJump.Clique.Search.Probe.Numeric.prefixRank_eq
#check HasseJump.Clique.Search.Probe.Numeric.indices_eq
#print axioms HasseJump.Clique.Search.Probe.Numeric.indices_eq
#check HasseJump.Clique.Search.Probe.Numeric.extracts
#print axioms HasseJump.Clique.Search.Probe.Numeric.extracts
#check HasseJump.Clique.Search.Probe.Numeric.pts_prefixRank
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_prefixRank
#check HasseJump.Clique.Search.Probe.Numeric.pts_indices
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_indices
#check HasseJump.Clique.Search.Probe.Numeric.pts_bases
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_bases
#check HasseJump.Clique.Search.Probe.Numeric.scalar
#print axioms HasseJump.Clique.Search.Probe.Numeric.scalar
#check HasseJump.Clique.Search.Probe.Numeric.Test
#print axioms HasseJump.Clique.Search.Probe.Numeric.Test
#check HasseJump.Clique.Search.Probe.Numeric.Decides
#print axioms HasseJump.Clique.Search.Probe.Numeric.Decides
#check HasseJump.Clique.Search.Probe.Numeric.rejections
#print axioms HasseJump.Clique.Search.Probe.Numeric.rejections
#check HasseJump.Clique.Search.Probe.Numeric.atMost
#print axioms HasseJump.Clique.Search.Probe.Numeric.atMost
#check HasseJump.Clique.Search.Probe.Numeric.feasible
#print axioms HasseJump.Clique.Search.Probe.Numeric.feasible
#check HasseJump.Clique.Search.Probe.Numeric.atMost_spec
#print axioms HasseJump.Clique.Search.Probe.Numeric.atMost_spec
#check HasseJump.Clique.Search.Probe.Numeric.rejections_spec
#print axioms HasseJump.Clique.Search.Probe.Numeric.rejections_spec
#check HasseJump.Clique.Search.Probe.Numeric.pts_rejections
#print axioms HasseJump.Clique.Search.Probe.Numeric.pts_rejections
#check HasseJump.Clique.Search.Probe.Numeric.decision_iff
#print axioms HasseJump.Clique.Search.Probe.Numeric.decision_iff
#check HasseJump.Clique.Search.Probe.Numeric.decision
#print axioms HasseJump.Clique.Search.Probe.Numeric.decision

open Search.Probe

example {V : Type} [DecidableEq V] [Fintype V] (G : V → V → Prop) [DecidableRel G]
    (T W S : Finset V) :
    RankCertificate G T W S ↔ T ∩ S = W ∧
      ∀ A, T ∩ A = W → cutRank G S ≤ cutRank G A :=
  certificate_iff

example (ask : Finder) (ok : Correct ask) (p : Poset) :
    (result ask p).2 ≤ (p.code.N-1) * 2^(3 * Search.Profiles.width false p + 1) ∧
    (order ask p).Perm (List.range p.code.N) :=
  ⟨Search.Probe.count ok p,perm ok p⟩

example (ask : Finder) (ok : Correct ask) (p : Poset) (d : Bool) :
    Search.Exterior.Supports d p (Search.Exterior.intervals p.code.N (order ask p))
      (budget d (Search.Profiles.width false p)) :=
  supports ok p d

example (ask : Finder) (ok : Correct ask) (f : Numeric.Service)
    (impl : Numeric.Implements f ask) (p : Poset) :
    Numeric.final f p = ([],order ask p) :=
  Numeric.final_eq ok impl p

example (M : CostModel) (f : Numeric.Service) (h : Numeric.Returns f) (cost : PTS M f) :
    (∀ d, Search.Exterior.Tapes M d (fun _ => True) (budget d)) ∧
      Search.Exterior.Reports M (fun _ => True) :=
  Numeric.reduction h cost

#eval show IO Unit from do
  unless Numeric.masks [1,4,7] == [[],[1],[4],[1,4],[7],[1,7],[4,7],[1,4,7]] &&
      Numeric.winner [([8],[4],[]),([9],[],[1])] == ([8],[4],[]) &&
      Numeric.children 6 [2,3,4,5] [0,1] ([0,2,4],[1],[0]) == (([2,4],[0,1]),([3,5],[0,1])) &&
      Numeric.children 6 [2,3,4,5] [0,1] ([0],[],[]) == (([2],[]),([3,4,5],[1,2])) do
    throw (IO.userError "terminal masks, first tie, split or refresh")

-- Exercise the stack with a mock service that always cuts away just the
-- prescribed names. No semantic claim about its answers on chains.
#eval show IO Unit from do
  let f : Numeric.Service := fun q => (q.2.2,[],[])
  unless Numeric.final f (Search.Parts.chain 0) == ([],[]) &&
      Numeric.final f (Search.Parts.chain 5) == ([],[0,1,2,3,4]) do
    throw (IO.userError "empty and nonseparating walks")

example {V : Type} [DecidableEq V] [Fintype V] (G : V → V → Prop) [DecidableRel G]
    {T W : Finset V} (sub : W ⊆ T) : Leftmost G T W (Search.Probe.solve G T W) :=
  solve_least sub

example {V : Type} [DecidableEq V] [Fintype V] (G : V → V → Prop) [DecidableRel G]
    {T W : Finset V} (sub : W ⊆ T) (x : V) :
    x ∈ Search.Probe.solve G T W ↔ x ∈ W ∨
      cutRank G (Search.Probe.solve G T W) < cutRank G (Search.Probe.solve G (insert x T) W) :=
  forced sub x

example (M : CostModel) (v : Numeric.Value) (h : Numeric.Values v) (cost : PTS M v) :
    (∀ d, Search.Exterior.Tapes M d (fun _ => True) (budget d)) ∧
      Search.Exterior.Reports M (fun _ => True) :=
  Numeric.scalar h cost

#eval show IO Unit from do
  let p := Search.Parts.chain 4
  let v : Numeric.Value := fun q => if 2 ∈ q.2.1 then 1 else 0
  let r := Numeric.masked (p,[0,2],2)
  unless Numeric.reconstruct v (p,[0,3],[3]) == [2,3] &&
      rowsOf r.code.lt == [[false,true,false,false],[false,false,false,false],
        [false,true,false,false],[false,false,false,false]] do
    throw (IO.userError "exclusion query or masked column prefix")

example (M : CostModel) (q : Numeric.Test) (ok : Numeric.Decides q) (time : PT M q) :
    (∀ d, Search.Exterior.Tapes M d (fun _ => True) (budget d)) ∧
      Search.Exterior.Reports M (fun _ => True) :=
  Numeric.decision ok time

#eval show IO Unit from do
  let d : Numeric.Test := fun q => decide (q.1.2.1.length ≤ q.2)
  let p := Search.Parts.chain 4
  unless Numeric.rejections d (p,[],[]) == 0 &&
      Numeric.rejections d (p,[1,3],[]) == 2 &&
      Numeric.rejections d (p,[0,1,2,3],[]) == 4 &&
      Numeric.rejections d (Search.Parts.chain 0,[],[]) == 0 do
    throw (IO.userError "rank threshold scan including both endpoints")

end ProbeAudit

section ExteriorAudit
open HasseJump.Clique HasseTreedepth Param

#check HasseJump.Clique.Search.Coded.unique_iff
#print axioms HasseJump.Clique.Search.Coded.unique_iff
#check HasseJump.Clique.Search.Coded.origin
#print axioms HasseJump.Clique.Search.Coded.origin
#check HasseJump.Clique.Search.Cuts.Drawing.join_shape
#print axioms HasseJump.Clique.Search.Cuts.Drawing.join_shape
#check HasseJump.Clique.Search.Cuts.Numeric.filtered
#print axioms HasseJump.Clique.Search.Cuts.Numeric.filtered
#check HasseJump.Clique.Search.Cuts.Numeric.pts_least
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_least
#check HasseJump.Clique.Search.Cuts.Numeric.faithful
#print axioms HasseJump.Clique.Search.Cuts.Numeric.faithful
#check HasseJump.Clique.Search.Cuts.Numeric.profile
#print axioms HasseJump.Clique.Search.Cuts.Numeric.profile
#check HasseJump.Clique.Search.Cuts.Numeric.encodePair
#print axioms HasseJump.Clique.Search.Cuts.Numeric.encodePair
#check HasseJump.Clique.Search.Cuts.Numeric.profile_eq
#print axioms HasseJump.Clique.Search.Cuts.Numeric.profile_eq
#check HasseJump.Clique.Search.Cuts.Numeric.pts_profile
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_profile
#check HasseJump.Clique.Search.Cuts.Numeric.pts_distinct
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_distinct
#check HasseJump.Clique.Search.Saturated.Pentagon.start_order
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.start_order
#check HasseJump.Clique.Search.Saturated.Pentagon.Segment.step_order
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.Segment.step_order
#check HasseJump.Clique.Search.Exterior.Tracks
#print axioms HasseJump.Clique.Search.Exterior.Tracks
#check HasseJump.Clique.Search.Exterior.Tracks.refl
#print axioms HasseJump.Clique.Search.Exterior.Tracks.refl
#check HasseJump.Clique.Search.Exterior.Tracks.trans
#print axioms HasseJump.Clique.Search.Exterior.Tracks.trans
#check HasseJump.Clique.Search.Exterior.Tracks.paint
#print axioms HasseJump.Clique.Search.Exterior.Tracks.paint
#check HasseJump.Clique.Search.Exterior.Tracks.link
#print axioms HasseJump.Clique.Search.Exterior.Tracks.link
#check HasseJump.Clique.Search.Exterior.Tracks.fork
#print axioms HasseJump.Clique.Search.Exterior.Tracks.fork
#check HasseJump.Clique.Search.Exterior.Guided
#print axioms HasseJump.Clique.Search.Exterior.Guided
#check HasseJump.Clique.Search.Exterior.Guided.root
#print axioms HasseJump.Clique.Search.Exterior.Guided.root
#check HasseJump.Clique.Search.Exterior.Guided.mono
#print axioms HasseJump.Clique.Search.Exterior.Guided.mono
#check HasseJump.Clique.Search.Exterior.Guided.number
#print axioms HasseJump.Clique.Search.Exterior.Guided.number
#check HasseJump.Clique.Search.Exterior.guided_of_all
#print axioms HasseJump.Clique.Search.Exterior.guided_of_all
#check HasseJump.Clique.Search.Exterior.Pruned
#print axioms HasseJump.Clique.Search.Exterior.Pruned
#check HasseJump.Clique.Search.Exterior.Pruned.paint
#print axioms HasseJump.Clique.Search.Exterior.Pruned.paint
#check HasseJump.Clique.Search.Exterior.index
#print axioms HasseJump.Clique.Search.Exterior.index
#check HasseJump.Clique.Search.Exterior.index_lt
#print axioms HasseJump.Clique.Search.Exterior.index_lt
#check HasseJump.Clique.Search.Exterior.index_eq
#print axioms HasseJump.Clique.Search.Exterior.index_eq
#check HasseJump.Clique.Search.Exterior.pts_index
#print axioms HasseJump.Clique.Search.Exterior.pts_index
#check HasseJump.Clique.Search.Exterior.replace_pair
#print axioms HasseJump.Clique.Search.Exterior.replace_pair
#check HasseJump.Clique.Search.Exterior.compress
#print axioms HasseJump.Clique.Search.Exterior.compress
#check HasseJump.Clique.Search.Exterior.Slot
#print axioms HasseJump.Clique.Search.Exterior.Slot
#check HasseJump.Clique.Search.Exterior.support
#print axioms HasseJump.Clique.Search.Exterior.support
#check HasseJump.Clique.Search.Exterior.points
#print axioms HasseJump.Clique.Search.Exterior.points
#check HasseJump.Clique.Search.Exterior.accepts
#print axioms HasseJump.Clique.Search.Exterior.accepts
#check HasseJump.Clique.Search.Exterior.support_eq
#print axioms HasseJump.Clique.Search.Exterior.support_eq
#check HasseJump.Clique.Search.Exterior.Assigned
#print axioms HasseJump.Clique.Search.Exterior.Assigned
#check HasseJump.Clique.Search.Exterior.accepts_iff
#print axioms HasseJump.Clique.Search.Exterior.accepts_iff
#check HasseJump.Clique.Search.Exterior.address
#print axioms HasseJump.Clique.Search.Exterior.address
#check HasseJump.Clique.Search.Exterior.Listed
#print axioms HasseJump.Clique.Search.Exterior.Listed
#check HasseJump.Clique.Search.Exterior.slots
#print axioms HasseJump.Clique.Search.Exterior.slots
#check HasseJump.Clique.Search.Exterior.slot_count
#print axioms HasseJump.Clique.Search.Exterior.slot_count
#check HasseJump.Clique.Search.Exterior.select
#print axioms HasseJump.Clique.Search.Exterior.select
#check HasseJump.Clique.Search.Exterior.step
#print axioms HasseJump.Clique.Search.Exterior.step
#check HasseJump.Clique.Search.Exterior.table
#print axioms HasseJump.Clique.Search.Exterior.table
#check HasseJump.Clique.Search.Exterior.succ
#print axioms HasseJump.Clique.Search.Exterior.succ
#check HasseJump.Clique.Search.Exterior.bound
#print axioms HasseJump.Clique.Search.Exterior.bound
#check HasseJump.Clique.Search.Exterior.entry
#print axioms HasseJump.Clique.Search.Exterior.entry
#check HasseJump.Clique.Search.Exterior.store
#print axioms HasseJump.Clique.Search.Exterior.store
#check HasseJump.Clique.Search.Exterior.simulate
#print axioms HasseJump.Clique.Search.Exterior.simulate
#check HasseJump.Clique.Search.Exterior.find
#print axioms HasseJump.Clique.Search.Exterior.find
#check HasseJump.Clique.Search.Exterior.found
#print axioms HasseJump.Clique.Search.Exterior.found
#check HasseJump.Clique.Search.Exterior.attain
#print axioms HasseJump.Clique.Search.Exterior.attain
#check HasseJump.Clique.Search.Exterior.AdmitsOn
#print axioms HasseJump.Clique.Search.Exterior.AdmitsOn
#check HasseJump.Clique.Search.Exterior.exact_iff
#print axioms HasseJump.Clique.Search.Exterior.exact_iff
#check HasseJump.Clique.Search.Exterior.Reduced
#print axioms HasseJump.Clique.Search.Exterior.Reduced
#check HasseJump.Clique.Search.Exterior.Contact
#print axioms HasseJump.Clique.Search.Exterior.Contact
#check HasseJump.Clique.Search.Exterior.singletons
#print axioms HasseJump.Clique.Search.Exterior.singletons
#check HasseJump.Clique.Search.Exterior.first_contact
#print axioms HasseJump.Clique.Search.Exterior.first_contact
#check HasseJump.Clique.Search.Exterior.Layout
#print axioms HasseJump.Clique.Search.Exterior.Layout
#check HasseJump.Clique.Search.Exterior.layout_of_context
#print axioms HasseJump.Clique.Search.Exterior.layout_of_context
#check HasseJump.Clique.Search.Exterior.Guided.links
#print axioms HasseJump.Clique.Search.Exterior.Guided.links
#check HasseJump.Clique.Search.Exterior.Guided.paints
#print axioms HasseJump.Clique.Search.Exterior.Guided.paints
#check HasseJump.Clique.Search.Exterior.Layout.draw
#print axioms HasseJump.Clique.Search.Exterior.Layout.draw
#check HasseJump.Clique.Search.Exterior.advance
#print axioms HasseJump.Clique.Search.Exterior.advance
#check HasseJump.Clique.Search.Exterior.run
#print axioms HasseJump.Clique.Search.Exterior.run
#check HasseJump.Clique.Search.Exterior.trial
#print axioms HasseJump.Clique.Search.Exterior.trial
#check HasseJump.Clique.Search.Exterior.run_eq
#print axioms HasseJump.Clique.Search.Exterior.run_eq
#check HasseJump.Clique.Search.Exterior.trial_eq
#print axioms HasseJump.Clique.Search.Exterior.trial_eq
#check HasseJump.Clique.Search.Exterior.wins
#print axioms HasseJump.Clique.Search.Exterior.wins
#check HasseJump.Clique.Search.Exterior.wins_iff
#print axioms HasseJump.Clique.Search.Exterior.wins_iff
#check HasseJump.Clique.Search.Exterior.shortest
#print axioms HasseJump.Clique.Search.Exterior.shortest
#check HasseJump.Clique.Search.Exterior.Supports
#print axioms HasseJump.Clique.Search.Exterior.Supports
#check HasseJump.Clique.Search.Exterior.Supports.admits
#print axioms HasseJump.Clique.Search.Exterior.Supports.admits
#check HasseJump.Clique.Search.Exterior.AdmitsOn.layout
#print axioms HasseJump.Clique.Search.Exterior.AdmitsOn.layout
#check HasseJump.Clique.Search.Exterior.AdmitsOn.top
#print axioms HasseJump.Clique.Search.Exterior.AdmitsOn.top
#check HasseJump.Clique.Search.Exterior.AdmitsOn.lower
#print axioms HasseJump.Clique.Search.Exterior.AdmitsOn.lower
#check HasseJump.Clique.Search.Exterior.AdmitsOn.mono
#print axioms HasseJump.Clique.Search.Exterior.AdmitsOn.mono
#check HasseJump.Clique.Search.Exterior.pts_accepts
#print axioms HasseJump.Clique.Search.Exterior.pts_accepts
#check HasseJump.Clique.Search.Exterior.pts_advance
#print axioms HasseJump.Clique.Search.Exterior.pts_advance
#check HasseJump.Clique.Search.Exterior.Input
#print axioms HasseJump.Clique.Search.Exterior.Input
#check HasseJump.Clique.Search.Exterior.stop
#print axioms HasseJump.Clique.Search.Exterior.stop
#check HasseJump.Clique.Search.Exterior.winner
#print axioms HasseJump.Clique.Search.Exterior.winner
#check HasseJump.Clique.Search.Exterior.solve
#print axioms HasseJump.Clique.Search.Exterior.solve
#check HasseJump.Clique.Search.Exterior.stopped
#print axioms HasseJump.Clique.Search.Exterior.stopped
#check HasseJump.Clique.Search.Exterior.winner_le
#print axioms HasseJump.Clique.Search.Exterior.winner_le
#check HasseJump.Clique.Search.Exterior.success
#print axioms HasseJump.Clique.Search.Exterior.success
#check HasseJump.Clique.Search.Exterior.spec
#print axioms HasseJump.Clique.Search.Exterior.spec
#check HasseJump.Clique.Search.Exterior.failure_iff
#print axioms HasseJump.Clique.Search.Exterior.failure_iff
#check HasseJump.Clique.Search.Exterior.optimal
#print axioms HasseJump.Clique.Search.Exterior.optimal
#check HasseJump.Clique.Search.Exterior.volume
#print axioms HasseJump.Clique.Search.Exterior.volume
#check HasseJump.Clique.Search.Exterior.volume_mono
#print axioms HasseJump.Clique.Search.Exterior.volume_mono
#check HasseJump.Clique.Search.Exterior.spaceBound
#print axioms HasseJump.Clique.Search.Exterior.spaceBound
#check HasseJump.Clique.Search.Exterior.run_size
#print axioms HasseJump.Clique.Search.Exterior.run_size
#check HasseJump.Clique.Search.Exterior.pts_run
#print axioms HasseJump.Clique.Search.Exterior.pts_run
#check HasseJump.Clique.Search.Exterior.pts_trial
#print axioms HasseJump.Clique.Search.Exterior.pts_trial
#check HasseJump.Clique.Search.Exterior.trial_time
#print axioms HasseJump.Clique.Search.Exterior.trial_time
#check HasseJump.Clique.Search.Exterior.Screen.rounds
#print axioms HasseJump.Clique.Search.Exterior.Screen.rounds
#check HasseJump.Clique.Search.Exterior.Screen.test
#print axioms HasseJump.Clique.Search.Exterior.Screen.test
#check HasseJump.Clique.Search.Exterior.Screen.sound
#print axioms HasseJump.Clique.Search.Exterior.Screen.sound
#check HasseJump.Clique.Search.Exterior.Screen.stored
#print axioms HasseJump.Clique.Search.Exterior.Screen.stored
#check HasseJump.Clique.Search.Exterior.Screen.test_iff
#print axioms HasseJump.Clique.Search.Exterior.Screen.test_iff
#check HasseJump.Clique.Search.Exterior.effort
#print axioms HasseJump.Clique.Search.Exterior.effort
#check HasseJump.Clique.Search.Exterior.time
#print axioms HasseJump.Clique.Search.Exterior.time
#check HasseJump.Clique.Search.Exterior.problem
#print axioms HasseJump.Clique.Search.Exterior.problem
#check HasseJump.Clique.Search.Exterior.fpt
#print axioms HasseJump.Clique.Search.Exterior.fpt
#check HasseJump.Clique.Search.Exterior.Screen.viable
#print axioms HasseJump.Clique.Search.Exterior.Screen.viable
#check HasseJump.Clique.Search.Exterior.Screen.viable_iff
#print axioms HasseJump.Clique.Search.Exterior.Screen.viable_iff
#check HasseJump.Clique.Search.Exterior.Screen.estimate
#print axioms HasseJump.Clique.Search.Exterior.Screen.estimate
#check HasseJump.Clique.Search.Exterior.Screen.zero_iff
#print axioms HasseJump.Clique.Search.Exterior.Screen.zero_iff
#check HasseJump.Clique.Search.Exterior.Screen.bounds
#print axioms HasseJump.Clique.Search.Exterior.Screen.bounds
#check HasseJump.Clique.Search.Exterior.Screen.positive
#print axioms HasseJump.Clique.Search.Exterior.Screen.positive
#check HasseJump.Clique.Search.Exterior.mask
#print axioms HasseJump.Clique.Search.Exterior.mask
#check HasseJump.Clique.Search.Exterior.allSets
#print axioms HasseJump.Clique.Search.Exterior.allSets
#check HasseJump.Clique.Search.Exterior.count
#print axioms HasseJump.Clique.Search.Exterior.count
#check HasseJump.Clique.Search.Exterior.listed_all
#print axioms HasseJump.Clique.Search.Exterior.listed_all
#check HasseJump.Clique.Search.Exterior.full
#print axioms HasseJump.Clique.Search.Exterior.full
#check HasseJump.Clique.Search.Exterior.full_optimal
#print axioms HasseJump.Clique.Search.Exterior.full_optimal
#check HasseJump.Clique.Search.Exterior.discover
#print axioms HasseJump.Clique.Search.Exterior.discover
#check HasseJump.Clique.Search.Exterior.discover_spec
#print axioms HasseJump.Clique.Search.Exterior.discover_spec
#check HasseJump.Clique.Search.Exterior.pts_allSets
#print axioms HasseJump.Clique.Search.Exterior.pts_allSets
#check HasseJump.Clique.Search.Exterior.sets_time
#print axioms HasseJump.Clique.Search.Exterior.sets_time
#check HasseJump.Clique.Search.Exterior.budget
#print axioms HasseJump.Clique.Search.Exterior.budget
#check HasseJump.Clique.Search.Exterior.discover_time
#print axioms HasseJump.Clique.Search.Exterior.discover_time
#check HasseJump.Clique.Search.Exterior.window
#print axioms HasseJump.Clique.Search.Exterior.window
#check HasseJump.Clique.Search.Exterior.intervals
#print axioms HasseJump.Clique.Search.Exterior.intervals
#check HasseJump.Clique.Search.Exterior.interval_count
#print axioms HasseJump.Clique.Search.Exterior.interval_count
#check HasseJump.Clique.Search.Exterior.infix_mem
#print axioms HasseJump.Clique.Search.Exterior.infix_mem
#check HasseJump.Clique.Search.Exterior.pts_intervals
#print axioms HasseJump.Clique.Search.Exterior.pts_intervals
#check HasseJump.Clique.Search.Exterior.pts_leaves
#print axioms HasseJump.Clique.Search.Exterior.pts_leaves
#check HasseJump.Clique.Search.Exterior.leaf_set
#print axioms HasseJump.Clique.Search.Exterior.leaf_set
#check HasseJump.Clique.Search.Exterior.leaf_perm
#print axioms HasseJump.Clique.Search.Exterior.leaf_perm
#check HasseJump.Clique.Search.Exterior.leaf_intervals
#print axioms HasseJump.Clique.Search.Exterior.leaf_intervals
#check HasseJump.Clique.Search.Exterior.ordered
#print axioms HasseJump.Clique.Search.Exterior.ordered
#check HasseJump.Clique.Search.Exterior.own_order
#print axioms HasseJump.Clique.Search.Exterior.own_order
#check HasseJump.Clique.Search.Exterior.permutation_iff
#print axioms HasseJump.Clique.Search.Exterior.permutation_iff
#check HasseJump.Clique.Search.Exterior.Fast
#print axioms HasseJump.Clique.Search.Exterior.Fast
#check HasseJump.Clique.Search.Exterior.fast_input
#print axioms HasseJump.Clique.Search.Exterior.fast_input
#check HasseJump.Clique.Search.Exterior.Fast.pair
#print axioms HasseJump.Clique.Search.Exterior.Fast.pair
#check HasseJump.Clique.Search.Exterior.Fast.post
#print axioms HasseJump.Clique.Search.Exterior.Fast.post
#check HasseJump.Clique.Search.Exterior.Usable
#print axioms HasseJump.Clique.Search.Exterior.Usable
#check HasseJump.Clique.Search.Exterior.request
#print axioms HasseJump.Clique.Search.Exterior.request
#check HasseJump.Clique.Search.Exterior.Fast.synthesize
#print axioms HasseJump.Clique.Search.Exterior.Fast.synthesize
#check HasseJump.Clique.Search.Exterior.Fast.intervals
#print axioms HasseJump.Clique.Search.Exterior.Fast.intervals
#check HasseJump.Clique.Search.Exterior.Tapes
#print axioms HasseJump.Clique.Search.Exterior.Tapes
#check HasseJump.Clique.Search.Exterior.Orders
#print axioms HasseJump.Clique.Search.Exterior.Orders
#check HasseJump.Clique.Search.Exterior.Guides
#print axioms HasseJump.Clique.Search.Exterior.Guides
#check HasseJump.Clique.Search.Exterior.Layouts
#print axioms HasseJump.Clique.Search.Exterior.Layouts
#check HasseJump.Clique.Search.Exterior.Tapes.orders
#print axioms HasseJump.Clique.Search.Exterior.Tapes.orders
#check HasseJump.Clique.Search.Exterior.Orders.guides
#print axioms HasseJump.Clique.Search.Exterior.Orders.guides
#check HasseJump.Clique.Search.Exterior.Guides.tapes
#print axioms HasseJump.Clique.Search.Exterior.Guides.tapes
#check HasseJump.Clique.Search.Exterior.orders_iff
#print axioms HasseJump.Clique.Search.Exterior.orders_iff
#check HasseJump.Clique.Search.Exterior.guides_iff
#print axioms HasseJump.Clique.Search.Exterior.guides_iff
#check HasseJump.Clique.Search.Exterior.exact_discovery
#print axioms HasseJump.Clique.Search.Exterior.exact_discovery
#check HasseJump.Clique.Search.Exterior.Tapes.layouts
#print axioms HasseJump.Clique.Search.Exterior.Tapes.layouts
#check HasseJump.Clique.Search.Exterior.Layouts.tapes
#print axioms HasseJump.Clique.Search.Exterior.Layouts.tapes
#check HasseJump.Clique.Search.Exterior.approximate_discovery
#print axioms HasseJump.Clique.Search.Exterior.approximate_discovery
#check HasseJump.Clique.Search.Exterior.Fast.compile
#print axioms HasseJump.Clique.Search.Exterior.Fast.compile
#check HasseJump.Clique.Search.Exterior.Reports
#print axioms HasseJump.Clique.Search.Exterior.Reports
#check HasseJump.Clique.Search.Exterior.Tapes.reports
#print axioms HasseJump.Clique.Search.Exterior.Tapes.reports
#check HasseJump.Clique.Search.Exterior.Layouts.reports
#print axioms HasseJump.Clique.Search.Exterior.Layouts.reports
#check HasseJump.Clique.Search.Exterior.Orders.reports
#print axioms HasseJump.Clique.Search.Exterior.Orders.reports
#check HasseJump.Clique.Search.Exterior.Screen.size
#print axioms HasseJump.Clique.Search.Exterior.Screen.size
#check HasseJump.Clique.Search.Exterior.Screen.pts_test
#print axioms HasseJump.Clique.Search.Exterior.Screen.pts_test
#check HasseJump.Clique.Search.Exterior.Screen.pts_estimate
#print axioms HasseJump.Clique.Search.Exterior.Screen.pts_estimate
#check HasseJump.Clique.Search.Exterior.Screen.criterion
#print axioms HasseJump.Clique.Search.Exterior.Screen.criterion
#check HasseJump.Clique.Search.Exterior.Screen.order_criterion
#print axioms HasseJump.Clique.Search.Exterior.Screen.order_criterion
#check HasseJump.Clique.Search.Exterior.natural
#print axioms HasseJump.Clique.Search.Exterior.natural
#check HasseJump.Clique.Search.Exterior.pts_natural
#print axioms HasseJump.Clique.Search.Exterior.pts_natural
#check HasseJump.Clique.Search.Exterior.quadratic
#print axioms HasseJump.Clique.Search.Exterior.quadratic
#check HasseJump.Clique.Search.Exterior.tails
#print axioms HasseJump.Clique.Search.Exterior.tails
#check HasseJump.Clique.Search.Exterior.Tails
#print axioms HasseJump.Clique.Search.Exterior.Tails
#check HasseJump.Clique.Search.Exterior.tail_search
#print axioms HasseJump.Clique.Search.Exterior.tail_search
#check HasseJump.Clique.Search.Exterior.separation
#print axioms HasseJump.Clique.Search.Exterior.separation
#check HasseJump.Clique.Search.Exterior.Screen.redirect
#print axioms HasseJump.Clique.Search.Exterior.Screen.redirect
#check HasseJump.Clique.Search.Exterior.Screen.restore
#print axioms HasseJump.Clique.Search.Exterior.Screen.restore
#check HasseJump.Clique.Search.Exterior.Screen.recover
#print axioms HasseJump.Clique.Search.Exterior.Screen.recover
#check HasseJump.Clique.Search.Exterior.Screen.palette
#print axioms HasseJump.Clique.Search.Exterior.Screen.palette
#check HasseJump.Clique.Search.Exterior.Screen.small
#print axioms HasseJump.Clique.Search.Exterior.Screen.small
#check HasseJump.Clique.Search.Exterior.Screen.cost
#print axioms HasseJump.Clique.Search.Exterior.Screen.cost
#check HasseJump.Clique.Search.Exterior.Screen.guarded
#print axioms HasseJump.Clique.Search.Exterior.Screen.guarded
#check HasseJump.Clique.Search.Exterior.Screen.by_estimate
#print axioms HasseJump.Clique.Search.Exterior.Screen.by_estimate
#check HasseJump.Clique.Search.Exterior.span
#print axioms HasseJump.Clique.Search.Exterior.span
#check HasseJump.Clique.Search.Exterior.short_edge
#print axioms HasseJump.Clique.Search.Exterior.short_edge
#check HasseJump.Clique.Search.Exterior.Matching.diagram
#print axioms HasseJump.Clique.Search.Exterior.Matching.diagram
#check HasseJump.Clique.Search.Exterior.Matching.arcs
#print axioms HasseJump.Clique.Search.Exterior.Matching.arcs
#check HasseJump.Clique.Search.Exterior.Matching.neighbours
#print axioms HasseJump.Clique.Search.Exterior.Matching.neighbours
#check HasseJump.Clique.Search.Exterior.Matching.reduced
#print axioms HasseJump.Clique.Search.Exterior.Matching.reduced
#check HasseJump.Clique.Search.Exterior.Matching.contact
#print axioms HasseJump.Clique.Search.Exterior.Matching.contact
#check HasseJump.Clique.Search.Exterior.Matching.interval_lower
#print axioms HasseJump.Clique.Search.Exterior.Matching.interval_lower
#check HasseJump.Clique.Search.Exterior.Matching.two
#print axioms HasseJump.Clique.Search.Exterior.Matching.two
#check HasseJump.Clique.Search.Exterior.Matching.no_bound
#print axioms HasseJump.Clique.Search.Exterior.Matching.no_bound
#check HasseJump.Clique.Search.Exterior.Matching.upper
#print axioms HasseJump.Clique.Search.Exterior.Matching.upper
#check HasseJump.Clique.Search.Exterior.Matching.sharp
#print axioms HasseJump.Clique.Search.Exterior.Matching.sharp

example (p : Poset) (d : Bool) (D : List (List ℕ)) (k : ℕ) :
    Search.Exterior.wins d p D k = true ↔ Search.Exterior.AdmitsOn d p D k :=
  Search.Exterior.wins_iff d p D k

example (d : Bool) (M : CostModel) : PTS M (Search.Exterior.Screen.estimate d) :=
  Search.Exterior.Screen.pts_estimate d

example (d : Bool) (M : CostModel) :
    Slots.Syntax.Within M (Search.Exterior.Screen.cost d) (Search.Exterior.solve d) :=
  Search.Exterior.Screen.guarded d M

example (q : Search.Exterior.Input) (d : Bool) :
    (Search.Exterior.solve d q).2.2 = [] ↔ ¬ ∃ k, Search.Exterior.AdmitsOn d q.1 q.2 k :=
  Search.Exterior.failure_iff d q

example (d : Bool) (M : CostModel) :
    Slots.Syntax.Within M (Search.Exterior.effort d) (Search.Exterior.solve d) :=
  Search.Exterior.time d M

example (d : Bool) (M : CostModel) :
    Slots.Syntax.Within M (fun p : Poset =>
      2^p.code.N + Search.Exterior.volume (Search.Profiles.width d p) + p.code.N)
      (Search.Exterior.discover d) :=
  Search.Exterior.discover_time d M

example (d : Bool) (M : CostModel) (A : Poset → Prop) (g : ℕ → ℕ) :
    Search.Exterior.Orders M d A g ↔ Search.Exterior.Tapes M d A g :=
  Search.Exterior.orders_iff

example (M : CostModel) (A : Poset → Prop) (g : ℕ → ℕ)
    (h : Search.Exterior.Layouts M false A g) : Search.Exterior.Reports M A :=
  h.reports

example (d : Bool) : Search.Exterior.Tapes treeModel d Search.Exterior.Tails id ∧
    ¬ Search.Saturated.Local.Writer treeModel d Search.Exterior.Tails :=
  Search.Exterior.separation d

example (d : Bool) (m : ℕ) (pos : 0 < m) :
    let p := Search.Exterior.Matching.diagram m
    Search.Profiles.width d p = 2 ∧ Search.Exterior.winner d (p,Search.Exterior.natural p) = m+1 :=
  ⟨Search.Exterior.Matching.two d pos,Search.Exterior.Matching.sharp d pos⟩

#eval show IO Unit from do
  let p := Search.Parts.chain 3
  unless Search.Exterior.index true p [0,2] 0 == 0 &&
      Search.Exterior.index true p [0,2] 2 == 1 &&
      Search.Exterior.index false p [0,2] 2 == 0 &&
      (Search.Exterior.allSets 4).length == 16 &&
      (Search.Exterior.slots (Search.Exterior.allSets 3) 2).length == 1152 do
    throw (IO.userError "exterior row numbering or slot count")

#eval show IO Unit from do
  let p := Search.Parts.chain 0
  unless Search.Exterior.Screen.estimate true (p,[[]]) == 1 &&
      Search.Exterior.Screen.estimate false (p,[]) == 0 &&
      Search.Exterior.Screen.estimate true (Search.Parts.chain 2,[[0],[1],[0,1]]) == 2 &&
      Search.Exterior.trial true p [[]] 1 == [[(0,0,0)]] &&
      Search.Exterior.trial false p [] 1 == [] &&
      (Search.Exterior.intervals 4 (List.range 4)).length == 25 &&
      Search.Coded.leaves (Slots.Syntax.named Search.Saturated.Pentagon.base) == List.range 5 do
    throw (IO.userError "empty guide, intervals or pentagon order")

end ExteriorAudit

section SaturationAudit
open HasseJump.Clique HasseTreedepth Param

#check HasseJump.Clique.Search.Coded.paintRows
#print axioms HasseJump.Clique.Search.Coded.paintRows
#check HasseJump.Clique.Search.Coded.paintKey
#print axioms HasseJump.Clique.Search.Coded.paintKey
#check HasseJump.Clique.Search.Coded.paintRows_eq
#print axioms HasseJump.Clique.Search.Coded.paintRows_eq
#check HasseJump.Clique.Search.Coded.shade_first
#print axioms HasseJump.Clique.Search.Coded.shade_first
#check HasseJump.Clique.Search.Coded.paintRows_length
#print axioms HasseJump.Clique.Search.Coded.paintRows_length
#check HasseJump.Clique.Search.Coded.pts_paintRows
#print axioms HasseJump.Clique.Search.Coded.pts_paintRows
#check HasseJump.Clique.Search.Woods.Tree
#print axioms HasseJump.Clique.Search.Woods.Tree
#check HasseJump.Clique.Search.Woods.Quiet
#print axioms HasseJump.Clique.Search.Woods.Quiet
#check HasseJump.Clique.Search.Woods.twig
#print axioms HasseJump.Clique.Search.Woods.twig
#check HasseJump.Clique.Search.Woods.graft
#print axioms HasseJump.Clique.Search.Woods.graft
#check HasseJump.Clique.Search.Woods.unchanged
#print axioms HasseJump.Clique.Search.Woods.unchanged
#check HasseJump.Clique.Search.Woods.Sprout
#print axioms HasseJump.Clique.Search.Woods.Sprout
#check HasseJump.Clique.Search.Woods.twig_spec
#print axioms HasseJump.Clique.Search.Woods.twig_spec
#check HasseJump.Clique.Search.Woods.Sprout.paint
#print axioms HasseJump.Clique.Search.Woods.Sprout.paint
#check HasseJump.Clique.Search.Woods.Sprout.link
#print axioms HasseJump.Clique.Search.Woods.Sprout.link
#check HasseJump.Clique.Search.Woods.Sprout.left
#print axioms HasseJump.Clique.Search.Woods.Sprout.left
#check HasseJump.Clique.Search.Woods.Sprout.right
#print axioms HasseJump.Clique.Search.Woods.Sprout.right
#check HasseJump.Clique.Search.Woods.graft_spec
#print axioms HasseJump.Clique.Search.Woods.graft_spec
#check HasseJump.Clique.Search.Woods.Sparse
#print axioms HasseJump.Clique.Search.Woods.Sparse
#check HasseJump.Clique.Search.Woods.live
#print axioms HasseJump.Clique.Search.Woods.live
#check HasseJump.Clique.Search.Woods.leaf
#print axioms HasseJump.Clique.Search.Woods.leaf
#check HasseJump.Clique.Search.Woods.choices
#print axioms HasseJump.Clique.Search.Woods.choices
#check HasseJump.Clique.Search.Woods.advance
#print axioms HasseJump.Clique.Search.Woods.advance
#check HasseJump.Clique.Search.Woods.order
#print axioms HasseJump.Clique.Search.Woods.order
#check HasseJump.Clique.Search.Woods.passes
#print axioms HasseJump.Clique.Search.Woods.passes
#check HasseJump.Clique.Search.Woods.mem_live
#print axioms HasseJump.Clique.Search.Woods.mem_live
#check HasseJump.Clique.Search.Woods.leaf_iff
#print axioms HasseJump.Clique.Search.Woods.leaf_iff
#check HasseJump.Clique.Search.Woods.choices_ne_nil
#print axioms HasseJump.Clique.Search.Woods.choices_ne_nil
#check HasseJump.Clique.Search.Woods.expand
#print axioms HasseJump.Clique.Search.Woods.expand
#check HasseJump.Clique.Search.Woods.expand_eq
#print axioms HasseJump.Clique.Search.Woods.expand_eq
#check HasseJump.Clique.Search.Woods.State
#print axioms HasseJump.Clique.Search.Woods.State
#check HasseJump.Clique.Search.Woods.seed
#print axioms HasseJump.Clique.Search.Woods.seed
#check HasseJump.Clique.Search.Woods.near
#print axioms HasseJump.Clique.Search.Woods.near
#check HasseJump.Clique.Search.Woods.put
#print axioms HasseJump.Clique.Search.Woods.put
#check HasseJump.Clique.Search.Woods.build
#print axioms HasseJump.Clique.Search.Woods.build
#check HasseJump.Clique.Search.Woods.near_iff
#print axioms HasseJump.Clique.Search.Woods.near_iff
#check HasseJump.Clique.Search.Woods.near_one
#print axioms HasseJump.Clique.Search.Woods.near_one
#check HasseJump.Clique.Search.Woods.suffix
#print axioms HasseJump.Clique.Search.Woods.suffix
#check HasseJump.Clique.Search.Woods.order_nodup
#print axioms HasseJump.Clique.Search.Woods.order_nodup
#check HasseJump.Clique.Search.Woods.order_range
#print axioms HasseJump.Clique.Search.Woods.order_range
#check HasseJump.Clique.Search.Woods.listed
#print axioms HasseJump.Clique.Search.Woods.listed
#check HasseJump.Clique.Search.Woods.passes_iff
#print axioms HasseJump.Clique.Search.Woods.passes_iff
#check HasseJump.Clique.Search.Woods.Built
#print axioms HasseJump.Clique.Search.Woods.Built
#check HasseJump.Clique.Search.Woods.Built.isolate
#print axioms HasseJump.Clique.Search.Woods.Built.isolate
#check HasseJump.Clique.Search.Woods.Built.attach
#print axioms HasseJump.Clique.Search.Woods.Built.attach
#check HasseJump.Clique.Search.Woods.rebuild
#print axioms HasseJump.Clique.Search.Woods.rebuild
#check HasseJump.Clique.Search.Woods.pts_live
#print axioms HasseJump.Clique.Search.Woods.pts_live
#check HasseJump.Clique.Search.Woods.pts_leaf
#print axioms HasseJump.Clique.Search.Woods.pts_leaf
#check HasseJump.Clique.Search.Woods.pts_choices
#print axioms HasseJump.Clique.Search.Woods.pts_choices
#check HasseJump.Clique.Search.Woods.pts_advance
#print axioms HasseJump.Clique.Search.Woods.pts_advance
#check HasseJump.Clique.Search.Woods.space
#print axioms HasseJump.Clique.Search.Woods.space
#check HasseJump.Clique.Search.Woods.pts_order
#print axioms HasseJump.Clique.Search.Woods.pts_order
#check HasseJump.Clique.Search.Woods.pts_passes
#print axioms HasseJump.Clique.Search.Woods.pts_passes
#check HasseJump.Clique.Search.Woods.pts_put
#print axioms HasseJump.Clique.Search.Woods.pts_put
#check HasseJump.Clique.Search.Woods.bound
#print axioms HasseJump.Clique.Search.Woods.bound
#check HasseJump.Clique.Search.Woods.build_size
#print axioms HasseJump.Clique.Search.Woods.build_size
#check HasseJump.Clique.Search.Woods.pts_build
#print axioms HasseJump.Clique.Search.Woods.pts_build
#check HasseJump.Clique.Search.Woods.raw
#print axioms HasseJump.Clique.Search.Woods.raw
#check HasseJump.Clique.Search.Woods.raw_spec
#print axioms HasseJump.Clique.Search.Woods.raw_spec
#check HasseJump.Clique.Search.Woods.eligible
#print axioms HasseJump.Clique.Search.Woods.eligible
#check HasseJump.Clique.Search.Woods.forestTape
#print axioms HasseJump.Clique.Search.Woods.forestTape
#check HasseJump.Clique.Search.Woods.forest_eligible
#print axioms HasseJump.Clique.Search.Woods.forest_eligible
#check HasseJump.Clique.Search.Woods.forest_spec
#print axioms HasseJump.Clique.Search.Woods.forest_spec
#check HasseJump.Clique.Search.Woods.three
#print axioms HasseJump.Clique.Search.Woods.three
#check HasseJump.Clique.Search.Woods.pts_raw
#print axioms HasseJump.Clique.Search.Woods.pts_raw
#check HasseJump.Clique.Search.Woods.pts_eligible
#print axioms HasseJump.Clique.Search.Woods.pts_eligible
#check HasseJump.Clique.Search.Woods.pts_forestTape
#print axioms HasseJump.Clique.Search.Woods.pts_forestTape
#check HasseJump.Clique.Search.Woods.ready
#print axioms HasseJump.Clique.Search.Woods.ready
#check HasseJump.Clique.Search.Woods.choose
#print axioms HasseJump.Clique.Search.Woods.choose
#check HasseJump.Clique.Search.Woods.choose_spec
#print axioms HasseJump.Clique.Search.Woods.choose_spec
#check HasseJump.Clique.Search.Woods.palette
#print axioms HasseJump.Clique.Search.Woods.palette
#check HasseJump.Clique.Search.Woods.minimum
#print axioms HasseJump.Clique.Search.Woods.minimum
#check HasseJump.Clique.Search.Woods.ready_of_forest
#print axioms HasseJump.Clique.Search.Woods.ready_of_forest
#check HasseJump.Clique.Search.Woods.ready_of_band
#print axioms HasseJump.Clique.Search.Woods.ready_of_band
#check HasseJump.Clique.Search.Woods.pts_ready
#print axioms HasseJump.Clique.Search.Woods.pts_ready
#check HasseJump.Clique.Search.Woods.pts_choose
#print axioms HasseJump.Clique.Search.Woods.pts_choose
#check HasseJump.Clique.Search.Saturated.PaintMap
#print axioms HasseJump.Clique.Search.Saturated.PaintMap
#check HasseJump.Clique.Search.Saturated.safe
#print axioms HasseJump.Clique.Search.Saturated.safe
#check HasseJump.Clique.Search.Saturated.pairs
#print axioms HasseJump.Clique.Search.Saturated.pairs
#check HasseJump.Clique.Search.Saturated.pair_iff
#print axioms HasseJump.Clique.Search.Saturated.pair_iff
#check HasseJump.Clique.Search.Saturated.pairs_bound
#print axioms HasseJump.Clique.Search.Saturated.pairs_bound
#check HasseJump.Clique.Search.Saturated.complete
#print axioms HasseJump.Clique.Search.Saturated.complete
#check HasseJump.Clique.Search.Saturated.reuse
#print axioms HasseJump.Clique.Search.Saturated.reuse
#check HasseJump.Clique.Search.Saturated.colourings
#print axioms HasseJump.Clique.Search.Saturated.colourings
#check HasseJump.Clique.Search.Saturated.covered
#print axioms HasseJump.Clique.Search.Saturated.covered
#check HasseJump.Clique.Search.Saturated.charge
#print axioms HasseJump.Clique.Search.Saturated.charge
#check HasseJump.Clique.Search.Saturated.limit
#print axioms HasseJump.Clique.Search.Saturated.limit
#check HasseJump.Clique.Search.Saturated.check
#print axioms HasseJump.Clique.Search.Saturated.check
#check HasseJump.Clique.Search.Saturated.check_iff
#print axioms HasseJump.Clique.Search.Saturated.check_iff
#check HasseJump.Clique.Search.Saturated.select
#print axioms HasseJump.Clique.Search.Saturated.select
#check HasseJump.Clique.Search.Saturated.round
#print axioms HasseJump.Clique.Search.Saturated.round
#check HasseJump.Clique.Search.Saturated.table
#print axioms HasseJump.Clique.Search.Saturated.table
#check HasseJump.Clique.Search.Saturated.succ
#print axioms HasseJump.Clique.Search.Saturated.succ
#check HasseJump.Clique.Search.Saturated.width_bound
#print axioms HasseJump.Clique.Search.Saturated.width_bound
#check HasseJump.Clique.Search.Saturated.entry
#print axioms HasseJump.Clique.Search.Saturated.entry
#check HasseJump.Clique.Search.Saturated.store
#print axioms HasseJump.Clique.Search.Saturated.store
#check HasseJump.Clique.Search.Saturated.simulate
#print axioms HasseJump.Clique.Search.Saturated.simulate
#check HasseJump.Clique.Search.Saturated.find
#print axioms HasseJump.Clique.Search.Saturated.find
#check HasseJump.Clique.Search.Saturated.found
#print axioms HasseJump.Clique.Search.Saturated.found
#check HasseJump.Clique.Search.Saturated.attain
#print axioms HasseJump.Clique.Search.Saturated.attain
#check HasseJump.Clique.Search.Saturated.exact_iff
#print axioms HasseJump.Clique.Search.Saturated.exact_iff
#check HasseJump.Clique.Search.Saturated.Numeric.Digits
#print axioms HasseJump.Clique.Search.Saturated.Numeric.Digits
#check HasseJump.Clique.Search.Saturated.Numeric.permits
#print axioms HasseJump.Clique.Search.Saturated.Numeric.permits
#check HasseJump.Clique.Search.Saturated.Numeric.allowed
#print axioms HasseJump.Clique.Search.Saturated.Numeric.allowed
#check HasseJump.Clique.Search.Saturated.Numeric.block
#print axioms HasseJump.Clique.Search.Saturated.Numeric.block
#check HasseJump.Clique.Search.Saturated.Numeric.all_range
#print axioms HasseJump.Clique.Search.Saturated.Numeric.all_range
#check HasseJump.Clique.Search.Saturated.Numeric.allowed_eq
#print axioms HasseJump.Clique.Search.Saturated.Numeric.allowed_eq
#check HasseJump.Clique.Search.Saturated.Numeric.append_eq
#print axioms HasseJump.Clique.Search.Saturated.Numeric.append_eq
#check HasseJump.Clique.Search.Saturated.Numeric.accept
#print axioms HasseJump.Clique.Search.Saturated.Numeric.accept
#check HasseJump.Clique.Search.Saturated.Numeric.keep
#print axioms HasseJump.Clique.Search.Saturated.Numeric.keep
#check HasseJump.Clique.Search.Saturated.Numeric.stepList
#print axioms HasseJump.Clique.Search.Saturated.Numeric.stepList
#check HasseJump.Clique.Search.Saturated.Numeric.run
#print axioms HasseJump.Clique.Search.Saturated.Numeric.run
#check HasseJump.Clique.Search.Saturated.Numeric.trial
#print axioms HasseJump.Clique.Search.Saturated.Numeric.trial
#check HasseJump.Clique.Search.Saturated.Numeric.accept_eq
#print axioms HasseJump.Clique.Search.Saturated.Numeric.accept_eq
#check HasseJump.Clique.Search.Saturated.Numeric.keep_eq
#print axioms HasseJump.Clique.Search.Saturated.Numeric.keep_eq
#check HasseJump.Clique.Search.Saturated.Numeric.step_eq
#print axioms HasseJump.Clique.Search.Saturated.Numeric.step_eq
#check HasseJump.Clique.Search.Saturated.Numeric.run_eq
#print axioms HasseJump.Clique.Search.Saturated.Numeric.run_eq
#check HasseJump.Clique.Search.Saturated.Numeric.trial_eq
#print axioms HasseJump.Clique.Search.Saturated.Numeric.trial_eq
#check HasseJump.Clique.Search.Saturated.Numeric.pts_allowed
#print axioms HasseJump.Clique.Search.Saturated.Numeric.pts_allowed
#check HasseJump.Clique.Search.Saturated.Numeric.pts_block
#print axioms HasseJump.Clique.Search.Saturated.Numeric.pts_block
#check HasseJump.Clique.Search.Saturated.Numeric.pts_accept
#print axioms HasseJump.Clique.Search.Saturated.Numeric.pts_accept
#check HasseJump.Clique.Search.Saturated.Numeric.pts_keep
#print axioms HasseJump.Clique.Search.Saturated.Numeric.pts_keep
#check HasseJump.Clique.Search.Saturated.Numeric.pts_step
#print axioms HasseJump.Clique.Search.Saturated.Numeric.pts_step
#check HasseJump.Clique.Search.Saturated.volume
#print axioms HasseJump.Clique.Search.Saturated.volume
#check HasseJump.Clique.Search.Saturated.count
#print axioms HasseJump.Clique.Search.Saturated.count
#check HasseJump.Clique.Search.Saturated.Numeric.spaceBound
#print axioms HasseJump.Clique.Search.Saturated.Numeric.spaceBound
#check HasseJump.Clique.Search.Saturated.Numeric.run_size
#print axioms HasseJump.Clique.Search.Saturated.Numeric.run_size
#check HasseJump.Clique.Search.Saturated.Numeric.pts_run
#print axioms HasseJump.Clique.Search.Saturated.Numeric.pts_run
#check HasseJump.Clique.Search.Saturated.Numeric.pts_trial
#print axioms HasseJump.Clique.Search.Saturated.Numeric.pts_trial
#check HasseJump.Clique.Search.Saturated.Numeric.trial_time
#print axioms HasseJump.Clique.Search.Saturated.Numeric.trial_time
#check HasseJump.Clique.Search.Saturated.wins
#print axioms HasseJump.Clique.Search.Saturated.wins
#check HasseJump.Clique.Search.Saturated.winner
#print axioms HasseJump.Clique.Search.Saturated.winner
#check HasseJump.Clique.Search.Saturated.synthesize
#print axioms HasseJump.Clique.Search.Saturated.synthesize
#check HasseJump.Clique.Search.Saturated.reflects
#print axioms HasseJump.Clique.Search.Saturated.reflects
#check HasseJump.Clique.Search.Saturated.wins_iff
#print axioms HasseJump.Clique.Search.Saturated.wins_iff
#check HasseJump.Clique.Search.Saturated.winner_eq
#print axioms HasseJump.Clique.Search.Saturated.winner_eq
#check HasseJump.Clique.Search.Saturated.spec
#print axioms HasseJump.Clique.Search.Saturated.spec
#check HasseJump.Clique.Search.Saturated.effort
#print axioms HasseJump.Clique.Search.Saturated.effort
#check HasseJump.Clique.Search.Saturated.tick_time
#print axioms HasseJump.Clique.Search.Saturated.tick_time
#check HasseJump.Clique.Search.Saturated.input_time
#print axioms HasseJump.Clique.Search.Saturated.input_time
#check HasseJump.Clique.Search.Saturated.time
#print axioms HasseJump.Clique.Search.Saturated.time
#check HasseJump.Clique.Search.Saturated.Local.request
#print axioms HasseJump.Clique.Search.Saturated.Local.request
#check HasseJump.Clique.Search.Saturated.Local.solve
#print axioms HasseJump.Clique.Search.Saturated.Local.solve
#check HasseJump.Clique.Search.Saturated.Local.solve_spec
#print axioms HasseJump.Clique.Search.Saturated.Local.solve_spec
#check HasseJump.Clique.Search.Saturated.Local.work
#print axioms HasseJump.Clique.Search.Saturated.Local.work
#check HasseJump.Clique.Search.Saturated.Local.work_eq
#print axioms HasseJump.Clique.Search.Saturated.Local.work_eq
#check HasseJump.Clique.Search.Saturated.Local.work_le
#print axioms HasseJump.Clique.Search.Saturated.Local.work_le
#check HasseJump.Clique.Search.Saturated.Local.request_size
#print axioms HasseJump.Clique.Search.Saturated.Local.request_size
#check HasseJump.Clique.Search.Saturated.Local.pts_request
#print axioms HasseJump.Clique.Search.Saturated.Local.pts_request
#check HasseJump.Clique.Search.Saturated.Local.cost
#print axioms HasseJump.Clique.Search.Saturated.Local.cost
#check HasseJump.Clique.Search.Saturated.Local.solve_time
#print axioms HasseJump.Clique.Search.Saturated.Local.solve_time
#check HasseJump.Clique.Search.Saturated.Local.piece
#print axioms HasseJump.Clique.Search.Saturated.Local.piece
#check HasseJump.Clique.Search.Saturated.Local.pieces
#print axioms HasseJump.Clique.Search.Saturated.Local.pieces
#check HasseJump.Clique.Search.Saturated.Local.assemble
#print axioms HasseJump.Clique.Search.Saturated.Local.assemble
#check HasseJump.Clique.Search.Saturated.Local.piece_width
#print axioms HasseJump.Clique.Search.Saturated.Local.piece_width
#check HasseJump.Clique.Search.Saturated.Local.colours_eq
#print axioms HasseJump.Clique.Search.Saturated.Local.colours_eq
#check HasseJump.Clique.Search.Saturated.Local.spec
#print axioms HasseJump.Clique.Search.Saturated.Local.spec
#check HasseJump.Clique.Search.Saturated.Local.peak
#print axioms HasseJump.Clique.Search.Saturated.Local.peak
#check HasseJump.Clique.Search.Saturated.Local.budget
#print axioms HasseJump.Clique.Search.Saturated.Local.budget
#check HasseJump.Clique.Search.Saturated.Local.fee
#print axioms HasseJump.Clique.Search.Saturated.Local.fee
#check HasseJump.Clique.Search.Saturated.Local.work_bound
#print axioms HasseJump.Clique.Search.Saturated.Local.work_bound
#check HasseJump.Clique.Search.Saturated.Local.peak_le
#print axioms HasseJump.Clique.Search.Saturated.Local.peak_le
#check HasseJump.Clique.Search.Saturated.Local.piece_time
#print axioms HasseJump.Clique.Search.Saturated.Local.piece_time
#check HasseJump.Clique.Search.Saturated.Local.collect
#print axioms HasseJump.Clique.Search.Saturated.Local.collect
#check HasseJump.Clique.Search.Saturated.Local.time
#print axioms HasseJump.Clique.Search.Saturated.Local.time
#check HasseJump.Clique.Search.Saturated.Local.by_palette
#print axioms HasseJump.Clique.Search.Saturated.Local.by_palette
#check HasseJump.Clique.Search.Saturated.Local.residual
#print axioms HasseJump.Clique.Search.Saturated.Local.residual
#check HasseJump.Clique.Search.Saturated.Local.residual_bound
#print axioms HasseJump.Clique.Search.Saturated.Local.residual_bound
#check HasseJump.Clique.Search.Saturated.Local.parameter
#print axioms HasseJump.Clique.Search.Saturated.Local.parameter
#check HasseJump.Clique.Search.Saturated.Local.fpt
#print axioms HasseJump.Clique.Search.Saturated.Local.fpt
#check HasseJump.Clique.Search.Saturated.Local.bulk
#print axioms HasseJump.Clique.Search.Saturated.Local.bulk
#check HasseJump.Clique.Search.Saturated.Local.bulk_le
#print axioms HasseJump.Clique.Search.Saturated.Local.bulk_le
#check HasseJump.Clique.Search.Saturated.Local.certified
#print axioms HasseJump.Clique.Search.Saturated.Local.certified
#check HasseJump.Clique.Search.Saturated.Local.global_bulk
#print axioms HasseJump.Clique.Search.Saturated.Local.global_bulk
#check HasseJump.Clique.Search.Saturated.Local.compiler_bound
#print axioms HasseJump.Clique.Search.Saturated.Local.compiler_bound
#check HasseJump.Clique.Search.Saturated.Local.compiler_time
#print axioms HasseJump.Clique.Search.Saturated.Local.compiler_time
#check HasseJump.Clique.Search.Saturated.Local.includeClass
#print axioms HasseJump.Clique.Search.Saturated.Local.includeClass
#check HasseJump.Clique.Search.Saturated.Local.include_injective
#print axioms HasseJump.Clique.Search.Saturated.Local.include_injective
#check HasseJump.Clique.Search.Saturated.Local.include_edge
#print axioms HasseJump.Clique.Search.Saturated.Local.include_edge
#check HasseJump.Clique.Search.Saturated.Local.eligible_part
#print axioms HasseJump.Clique.Search.Saturated.Local.eligible_part
#check HasseJump.Clique.Search.Saturated.Local.no_requests
#print axioms HasseJump.Clique.Search.Saturated.Local.no_requests
#check HasseJump.Clique.Search.Saturated.Local.eligible_peak
#print axioms HasseJump.Clique.Search.Saturated.Local.eligible_peak
#check HasseJump.Clique.Search.Saturated.Local.chain_forest
#print axioms HasseJump.Clique.Search.Saturated.Local.chain_forest
#check HasseJump.Clique.Search.Saturated.Local.chain_peak
#print axioms HasseJump.Clique.Search.Saturated.Local.chain_peak
#check HasseJump.Clique.Search.Saturated.Local.on_eligible
#print axioms HasseJump.Clique.Search.Saturated.Local.on_eligible
#check HasseJump.Clique.Search.Saturated.Local.narrow
#print axioms HasseJump.Clique.Search.Saturated.Local.narrow
#check HasseJump.Clique.Search.Saturated.Local.ready_eq
#print axioms HasseJump.Clique.Search.Saturated.Local.ready_eq
#check HasseJump.Clique.Search.Saturated.Local.same_residual
#print axioms HasseJump.Clique.Search.Saturated.Local.same_residual
#check HasseJump.Clique.Search.Saturated.Local.bounds
#print axioms HasseJump.Clique.Search.Saturated.Local.bounds
#check HasseJump.Clique.Search.Saturated.Pentagon.less
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.less
#check HasseJump.Clique.Search.Saturated.Pentagon.lessDecidable
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.lessDecidable
#check HasseJump.Clique.Search.Saturated.Pentagon.tail
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.tail
#check HasseJump.Clique.Search.Saturated.Pentagon.rel
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.rel
#check HasseJump.Clique.Search.Saturated.Pentagon.bounded
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.bounded
#check HasseJump.Clique.Search.Saturated.Pentagon.distinct
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.distinct
#check HasseJump.Clique.Search.Saturated.Pentagon.size
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.size
#check HasseJump.Clique.Search.Saturated.Pentagon.whole
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.whole
#check HasseJump.Clique.Search.Saturated.Pentagon.arc
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.arc
#check HasseJump.Clique.Search.Saturated.Pentagon.arcDecidable
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.arcDecidable
#check HasseJump.Clique.Search.Saturated.Pentagon.edge_iff
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.edge_iff
#check HasseJump.Clique.Search.Saturated.Pentagon.base
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.base
#check HasseJump.Clique.Search.Saturated.Pentagon.Segment
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.Segment
#check HasseJump.Clique.Search.Saturated.Pentagon.start
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.start
#check HasseJump.Clique.Search.Saturated.Pentagon.cyclic
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.cyclic
#check HasseJump.Clique.Search.Saturated.Pentagon.large
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.large
#check HasseJump.Clique.Search.Saturated.Pentagon.unresolved
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.unresolved
#check HasseJump.Clique.Search.Saturated.Local.shape
#print axioms HasseJump.Clique.Search.Saturated.Local.shape
#check HasseJump.Clique.Search.Saturated.Local.rows
#print axioms HasseJump.Clique.Search.Saturated.Local.rows
#check HasseJump.Clique.Search.Saturated.Local.directory
#print axioms HasseJump.Clique.Search.Saturated.Local.directory
#check HasseJump.Clique.Search.Saturated.Local.shape_volume
#print axioms HasseJump.Clique.Search.Saturated.Local.shape_volume
#check HasseJump.Clique.Search.Saturated.Local.rows_length
#print axioms HasseJump.Clique.Search.Saturated.Local.rows_length
#check HasseJump.Clique.Search.Saturated.Local.directory_length
#print axioms HasseJump.Clique.Search.Saturated.Local.directory_length
#check HasseJump.Clique.Search.Saturated.Local.peak_length
#print axioms HasseJump.Clique.Search.Saturated.Local.peak_length
#check HasseJump.Clique.Search.Saturated.Local.shape_time
#print axioms HasseJump.Clique.Search.Saturated.Local.shape_time
#check HasseJump.Clique.Search.Saturated.Local.paint_time
#print axioms HasseJump.Clique.Search.Saturated.Local.paint_time
#check HasseJump.Clique.Search.Saturated.Local.rows_time
#print axioms HasseJump.Clique.Search.Saturated.Local.rows_time
#check HasseJump.Clique.Search.Saturated.Local.directory_time
#print axioms HasseJump.Clique.Search.Saturated.Local.directory_time
#check HasseJump.Clique.Search.Saturated.Local.Writer
#print axioms HasseJump.Clique.Search.Saturated.Local.Writer
#check HasseJump.Clique.Search.Saturated.Local.peak_of_writer
#print axioms HasseJump.Clique.Search.Saturated.Local.peak_of_writer
#check HasseJump.Clique.Search.Saturated.Local.writer_of_peak
#print axioms HasseJump.Clique.Search.Saturated.Local.writer_of_peak
#check HasseJump.Clique.Search.Saturated.Local.writer_iff
#print axioms HasseJump.Clique.Search.Saturated.Local.writer_iff
#check HasseJump.Clique.Search.Saturated.Local.of_full
#print axioms HasseJump.Clique.Search.Saturated.Local.of_full
#check HasseJump.Clique.Search.Saturated.Local.strict
#print axioms HasseJump.Clique.Search.Saturated.Local.strict
#check HasseJump.Clique.Search.Saturated.Pentagon.expensive
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.expensive
#check HasseJump.Clique.Search.Saturated.Pentagon.long
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.long
#check HasseJump.Clique.Search.Saturated.Pentagon.obstruction
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.obstruction
#check HasseJump.Clique.Search.Saturated.Pentagon.no_writer
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.no_writer
#check HasseJump.Clique.Search.Saturated.Local.data
#print axioms HasseJump.Clique.Search.Saturated.Local.data
#check HasseJump.Clique.Search.Saturated.Local.data_spec
#print axioms HasseJump.Clique.Search.Saturated.Local.data_spec
#check HasseJump.Clique.Search.Saturated.Local.report_spec
#print axioms HasseJump.Clique.Search.Saturated.Local.report_spec
#check HasseJump.Clique.Search.Saturated.Local.same_list
#print axioms HasseJump.Clique.Search.Saturated.Local.same_list
#check HasseJump.Clique.Search.Saturated.Local.copy_time
#print axioms HasseJump.Clique.Search.Saturated.Local.copy_time
#check HasseJump.Clique.Search.Saturated.Local.data_time
#print axioms HasseJump.Clique.Search.Saturated.Local.data_time
#check HasseJump.Clique.Search.Saturated.Local.extra_time
#print axioms HasseJump.Clique.Search.Saturated.Local.extra_time
#check HasseJump.Clique.Search.Saturated.Local.report_time
#print axioms HasseJump.Clique.Search.Saturated.Local.report_time
#check HasseJump.Clique.Search.Saturated.Local.QueryCost
#print axioms HasseJump.Clique.Search.Saturated.Local.QueryCost
#check HasseJump.Clique.Search.Saturated.Local.query_time
#print axioms HasseJump.Clique.Search.Saturated.Local.query_time
#check HasseJump.Clique.Search.Saturated.Local.indexing_time
#print axioms HasseJump.Clique.Search.Saturated.Local.indexing_time
#check HasseJump.Clique.Search.Saturated.Pentagon.Segment.step
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.Segment.step
#check HasseJump.Clique.Search.Saturated.Pentagon.segment
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.segment
#check HasseJump.Clique.Search.Saturated.Pentagon.short
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.short
#check HasseJump.Clique.Search.Saturated.Pentagon.three
#print axioms HasseJump.Clique.Search.Saturated.Pentagon.three

example (p : Poset) (d : Bool) (k : ℕ) :
    Search.Saturated.wins d p k = true ↔ Search.Profiles.width d p ≤ k :=
  Search.Saturated.wins_iff d p k

example (M : CostModel) (d : Bool) :
    Slots.Syntax.Within M
      (fun p => (Search.Profiles.width d p+1)^p.code.N + p.code.N)
      (Search.Saturated.synthesize d) :=
  Search.Saturated.time M d

example (p : Poset) (h : HasseJump.ForestAfter (HasseAdj p.code.rel) ∅) (d : Bool) :
    (Search.Woods.choose d p).1 = Search.Profiles.width d p ∧
      Search.Saturated.Local.residual d p = 0 :=
  ⟨Search.Woods.palette d p (Search.Woods.ready_of_forest d p (Search.Woods.forest_eligible p h)),
    Search.Saturated.Local.no_requests p d (Search.Woods.forest_eligible p h)⟩

example (p : Poset) (d : Bool) :
    ∃ t : Term (Fin p.code.N) (Fin (Search.Profiles.width d p)),
      t.Presents d (Search.Profiles.target d p) ∧
      Search.Saturated.Local.assemble d p = Slots.Syntax.source t :=
  Search.Saturated.Local.spec d p

example (M : CostModel) (d : Bool) (F : Poset → Prop)
    (h : Search.Saturated.Local.Writer treeModel d F) :
    ∃ t, M.Runs (Search.Saturated.Local.assemble d) t ∧ Search.Parts.ByPalette d F
      (fun p => t p + csize (Search.Saturated.Local.assemble d p)) :=
  Search.Saturated.Local.by_palette d M (Search.Saturated.Local.peak_of_writer h)

example (M : CostModel) :
    Slots.Syntax.Within M (Search.Saturated.Local.budget false)
      (fun p => Slots.Syntax.Orientation.firstList (Search.Saturated.Local.data p)) :=
  (Search.Saturated.Local.report_time M).2

example (n : ℕ) (d : Bool) :
    let p := Search.Saturated.Pentagon.tail n
    Search.Profiles.width d p = 3 ∧ 4^(n+5) ≤ (Search.Saturated.Local.directory d p).length :=
  ⟨Search.Saturated.Pentagon.three n d,Search.Saturated.Pentagon.long d n⟩

#eval show IO Unit from do
  let p := Search.Parts.chain 3
  let row := [(0,1),(1,2),(2,1)]
  unless (Search.Coded.paintRows 3 2).length == 27 &&
      Search.Saturated.Numeric.block true p.code 2 row == [] &&
      Search.Saturated.Numeric.block false p.code 2 row == [(4,1,0),(4,0,1)] &&
      Search.Saturated.Numeric.trial true PosetCode.empty 2 == [[(0,0,0),(4,1,0),(4,0,1)]] do
    throw (IO.userError "shared colours or empty rectangles")

-- Check the quotient obstruction in the kernel. Recomputing its
-- representatives inside every adjacency test is expensive in the interpreter.
example : Search.Woods.eligible (Search.Saturated.Pentagon.tail 2) = false :=
  Search.Saturated.Pentagon.cyclic 2

#eval show IO Unit from do
  let p := Search.Parts.chain 3
  let q := Search.Saturated.Pentagon.tail 2
  unless Search.Saturated.Pentagon.base.nodes == 15 &&
      Search.legal Search.Saturated.Pentagon.base && Search.Woods.passes (Search.Parts.chain 0) &&
      Search.Woods.order p == [0,1,2] && (Search.Woods.raw p).2.2.length == 13 &&
      !Search.Woods.passes q && Search.Woods.order q == [6,5] &&
      (Search.Profiles.quotient q).code.N == 7 && Search.Band.spread q == 3 do
    throw (IO.userError "peeling, reconstruction or pentagon obstruction")

end SaturationAudit

section CutPaletteAudit
open HasseJump.Clique HasseTreedepth Param

#check HasseJump.Clique.Search.Cuts.row
#print axioms HasseJump.Clique.Search.Cuts.row
#check HasseJump.Clique.Search.Cuts.load
#print axioms HasseJump.Clique.Search.Cuts.load
#check HasseJump.Clique.Search.Cuts.same
#print axioms HasseJump.Clique.Search.Cuts.same
#check HasseJump.Clique.Search.Cuts.forget
#print axioms HasseJump.Clique.Search.Cuts.forget
#check HasseJump.Clique.Search.Cuts.load_le
#print axioms HasseJump.Clique.Search.Cuts.load_le
#check HasseJump.Clique.Search.Cuts.Plan
#print axioms HasseJump.Clique.Search.Cuts.Plan
#check HasseJump.Clique.Search.Cuts.Plan.bound
#print axioms HasseJump.Clique.Search.Cuts.Plan.bound
#check HasseJump.Clique.Search.Cuts.Plan.mono
#print axioms HasseJump.Clique.Search.Cuts.Plan.mono
#check HasseJump.Clique.Search.Cuts.occupied
#print axioms HasseJump.Clique.Search.Cuts.occupied
#check HasseJump.Clique.Search.Cuts.twins_bound
#print axioms HasseJump.Clique.Search.Cuts.twins_bound
#check HasseJump.Clique.Search.Cuts.of_context
#print axioms HasseJump.Clique.Search.Cuts.of_context
#check HasseJump.Clique.Search.Cuts.necessary
#print axioms HasseJump.Clique.Search.Cuts.necessary
#check HasseJump.Clique.Search.Cuts.align
#print axioms HasseJump.Clique.Search.Cuts.align
#check HasseJump.Clique.Search.Cuts.Names
#print axioms HasseJump.Clique.Search.Cuts.Names
#check HasseJump.Clique.Search.Cuts.fresh
#print axioms HasseJump.Clique.Search.Cuts.fresh
#check HasseJump.Clique.Search.Cuts.siblings
#print axioms HasseJump.Clique.Search.Cuts.siblings
#check HasseJump.Clique.Search.Cuts.Apart
#print axioms HasseJump.Clique.Search.Cuts.Apart
#check HasseJump.Clique.Search.Cuts.Separated
#print axioms HasseJump.Clique.Search.Cuts.Separated
#check HasseJump.Clique.Search.Cuts.Separated.links
#print axioms HasseJump.Clique.Search.Cuts.Separated.links
#check HasseJump.Clique.Search.Cuts.Separated.paints
#print axioms HasseJump.Clique.Search.Cuts.Separated.paints
#check HasseJump.Clique.Search.Cuts.Apart.budget
#print axioms HasseJump.Clique.Search.Cuts.Apart.budget
#check HasseJump.Clique.Search.Cuts.separate_plan
#print axioms HasseJump.Clique.Search.Cuts.separate_plan
#check HasseJump.Clique.Search.Cuts.Banks
#print axioms HasseJump.Clique.Search.Cuts.Banks
#check HasseJump.Clique.Search.Cuts.Banks.swap
#print axioms HasseJump.Clique.Search.Cuts.Banks.swap
#check HasseJump.Clique.Search.Cuts.Banks.coarsen
#print axioms HasseJump.Clique.Search.Cuts.Banks.coarsen
#check HasseJump.Clique.Search.Cuts.Banks.rotate
#print axioms HasseJump.Clique.Search.Cuts.Banks.rotate
#check HasseJump.Clique.Search.Cuts.Contact
#print axioms HasseJump.Clique.Search.Cuts.Contact
#check HasseJump.Clique.Search.Cuts.Banks.contact
#print axioms HasseJump.Clique.Search.Cuts.Banks.contact
#check HasseJump.Clique.Search.Cuts.Banks.rectangle
#print axioms HasseJump.Clique.Search.Cuts.Banks.rectangle
#check HasseJump.Clique.Search.Cuts.toll
#print axioms HasseJump.Clique.Search.Cuts.toll
#check HasseJump.Clique.Search.Cuts.Drawing
#print axioms HasseJump.Clique.Search.Cuts.Drawing
#check HasseJump.Clique.Search.Cuts.Drawing.join
#print axioms HasseJump.Clique.Search.Cuts.Drawing.join
#check HasseJump.Clique.Search.Cuts.Plan.draw
#print axioms HasseJump.Clique.Search.Cuts.Plan.draw
#check HasseJump.Clique.Search.Cuts.cost
#print axioms HasseJump.Clique.Search.Cuts.cost
#check HasseJump.Clique.Search.Cuts.Plan.present
#print axioms HasseJump.Clique.Search.Cuts.Plan.present
#check HasseJump.Clique.Search.Cuts.Admissible
#print axioms HasseJump.Clique.Search.Cuts.Admissible
#check HasseJump.Clique.Search.Cuts.positive
#print axioms HasseJump.Clique.Search.Cuts.positive
#check HasseJump.Clique.Search.Cuts.exact_iff
#print axioms HasseJump.Clique.Search.Cuts.exact_iff
#check HasseJump.Clique.Search.Cuts.doubling
#print axioms HasseJump.Clique.Search.Cuts.doubling
#check HasseJump.Clique.Search.Cuts.step
#print axioms HasseJump.Clique.Search.Cuts.step
#check HasseJump.Clique.Search.Cuts.table
#print axioms HasseJump.Clique.Search.Cuts.table
#check HasseJump.Clique.Search.Cuts.test
#print axioms HasseJump.Clique.Search.Cuts.test
#check HasseJump.Clique.Search.Cuts.sound
#print axioms HasseJump.Clique.Search.Cuts.sound
#check HasseJump.Clique.Search.Cuts.Plan.stored
#print axioms HasseJump.Clique.Search.Cuts.Plan.stored
#check HasseJump.Clique.Search.Cuts.table_iff
#print axioms HasseJump.Clique.Search.Cuts.table_iff
#check HasseJump.Clique.Search.Cuts.test_iff
#print axioms HasseJump.Clique.Search.Cuts.test_iff
#check HasseJump.Clique.Search.Cuts.capacity
#print axioms HasseJump.Clique.Search.Cuts.capacity
#check HasseJump.Clique.Search.Cuts.choices
#print axioms HasseJump.Clique.Search.Cuts.choices
#check HasseJump.Clique.Search.Cuts.trivial_plan
#print axioms HasseJump.Clique.Search.Cuts.trivial_plan
#check HasseJump.Clique.Search.Cuts.single
#print axioms HasseJump.Clique.Search.Cuts.single
#check HasseJump.Clique.Search.Cuts.paired
#print axioms HasseJump.Clique.Search.Cuts.paired
#check HasseJump.Clique.Search.Cuts.single_spec
#print axioms HasseJump.Clique.Search.Cuts.single_spec
#check HasseJump.Clique.Search.Cuts.paired_spec
#print axioms HasseJump.Clique.Search.Cuts.paired_spec
#check HasseJump.Clique.Search.Cuts.paired_le
#print axioms HasseJump.Clique.Search.Cuts.paired_le
#check HasseJump.Clique.Search.Cuts.paired_size
#print axioms HasseJump.Clique.Search.Cuts.paired_size
#check HasseJump.Clique.Search.Cuts.minimum_iff
#print axioms HasseJump.Clique.Search.Cuts.minimum_iff
#check HasseJump.Clique.Search.Cuts.witness
#print axioms HasseJump.Clique.Search.Cuts.witness
#check HasseJump.Clique.Search.Cuts.targetDecidable
#print axioms HasseJump.Clique.Search.Cuts.targetDecidable
#check HasseJump.Clique.Search.Cuts.no_loop
#print axioms HasseJump.Clique.Search.Cuts.no_loop
#check HasseJump.Clique.Search.Cuts.reverse
#print axioms HasseJump.Clique.Search.Cuts.reverse
#check HasseJump.Clique.Search.Cuts.lower
#print axioms HasseJump.Clique.Search.Cuts.lower
#check HasseJump.Clique.Search.Cuts.upper
#print axioms HasseJump.Clique.Search.Cuts.upper
#check HasseJump.Clique.Search.Cuts.separated_iff
#print axioms HasseJump.Clique.Search.Cuts.separated_iff
#check HasseJump.Clique.Search.Cuts.optimal
#print axioms HasseJump.Clique.Search.Cuts.optimal
#check HasseJump.Clique.Search.Cuts.interval
#print axioms HasseJump.Clique.Search.Cuts.interval
#check HasseJump.Clique.Search.Cuts.accepts
#print axioms HasseJump.Clique.Search.Cuts.accepts
#check HasseJump.Clique.Search.Cuts.accepts_iff
#print axioms HasseJump.Clique.Search.Cuts.accepts_iff
#check HasseJump.Clique.Search.Cuts.Numeric.code
#print axioms HasseJump.Clique.Search.Cuts.Numeric.code
#check HasseJump.Clique.Search.Cuts.Numeric.inside
#print axioms HasseJump.Clique.Search.Cuts.Numeric.inside
#check HasseJump.Clique.Search.Cuts.Numeric.count
#print axioms HasseJump.Clique.Search.Cuts.Numeric.count
#check HasseJump.Clique.Search.Cuts.Numeric.count_eq
#print axioms HasseJump.Clique.Search.Cuts.Numeric.count_eq
#check HasseJump.Clique.Search.Cuts.Numeric.pts_count
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_count
#check HasseJump.Clique.Search.Cuts.Numeric.Masks
#print axioms HasseJump.Clique.Search.Cuts.Numeric.Masks
#check HasseJump.Clique.Search.Cuts.Numeric.bank
#print axioms HasseJump.Clique.Search.Cuts.Numeric.bank
#check HasseJump.Clique.Search.Cuts.Numeric.takeIn
#print axioms HasseJump.Clique.Search.Cuts.Numeric.takeIn
#check HasseJump.Clique.Search.Cuts.Numeric.takeOut
#print axioms HasseJump.Clique.Search.Cuts.Numeric.takeOut
#check HasseJump.Clique.Search.Cuts.Numeric.code_length
#print axioms HasseJump.Clique.Search.Cuts.Numeric.code_length
#check HasseJump.Clique.Search.Cuts.Numeric.full
#print axioms HasseJump.Clique.Search.Cuts.Numeric.full
#check HasseJump.Clique.Search.Cuts.Numeric.stored
#print axioms HasseJump.Clique.Search.Cuts.Numeric.stored
#check HasseJump.Clique.Search.Cuts.Numeric.parts
#print axioms HasseJump.Clique.Search.Cuts.Numeric.parts
#check HasseJump.Clique.Search.Cuts.Numeric.select
#print axioms HasseJump.Clique.Search.Cuts.Numeric.select
#check HasseJump.Clique.Search.Cuts.Numeric.listed
#print axioms HasseJump.Clique.Search.Cuts.Numeric.listed
#check HasseJump.Clique.Search.Cuts.Numeric.listed_iff
#print axioms HasseJump.Clique.Search.Cuts.Numeric.listed_iff
#check HasseJump.Clique.Search.Cuts.Numeric.pairBit
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pairBit
#check HasseJump.Clique.Search.Cuts.Numeric.keep
#print axioms HasseJump.Clique.Search.Cuts.Numeric.keep
#check HasseJump.Clique.Search.Cuts.Numeric.update
#print axioms HasseJump.Clique.Search.Cuts.Numeric.update
#check HasseJump.Clique.Search.Cuts.Numeric.run
#print axioms HasseJump.Clique.Search.Cuts.Numeric.run
#check HasseJump.Clique.Search.Cuts.Numeric.run_iff
#print axioms HasseJump.Clique.Search.Cuts.Numeric.run_iff
#check HasseJump.Clique.Search.Cuts.Numeric.probe
#print axioms HasseJump.Clique.Search.Cuts.Numeric.probe
#check HasseJump.Clique.Search.Cuts.Numeric.probe_eq
#print axioms HasseJump.Clique.Search.Cuts.Numeric.probe_eq
#check HasseJump.Clique.Search.Cuts.Numeric.pts_listed
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_listed
#check HasseJump.Clique.Search.Cuts.Numeric.pts_pairBit
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_pairBit
#check HasseJump.Clique.Search.Cuts.Numeric.pts_keep
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_keep
#check HasseJump.Clique.Search.Cuts.Numeric.pts_update
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_update
#check HasseJump.Clique.Search.Cuts.Numeric.run_size
#print axioms HasseJump.Clique.Search.Cuts.Numeric.run_size
#check HasseJump.Clique.Search.Cuts.Numeric.pts_test
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_test
#check HasseJump.Clique.Search.Cuts.Numeric.endpoints
#print axioms HasseJump.Clique.Search.Cuts.Numeric.endpoints
#check HasseJump.Clique.Search.Cuts.Numeric.pts_endpoints
#print axioms HasseJump.Clique.Search.Cuts.Numeric.pts_endpoints
#check HasseJump.Clique.Search.Cuts.Numeric.time
#print axioms HasseJump.Clique.Search.Cuts.Numeric.time
#check HasseJump.Clique.Search.Cuts.Local.span
#print axioms HasseJump.Clique.Search.Cuts.Local.span
#check HasseJump.Clique.Search.Cuts.Local.restrict
#print axioms HasseJump.Clique.Search.Cuts.Local.restrict
#check HasseJump.Clique.Search.Cuts.Local.call
#print axioms HasseJump.Clique.Search.Cuts.Local.call
#check HasseJump.Clique.Search.Cuts.Local.coarse
#print axioms HasseJump.Clique.Search.Cuts.Local.coarse
#check HasseJump.Clique.Search.Cuts.Local.bounds
#print axioms HasseJump.Clique.Search.Cuts.Local.bounds
#check HasseJump.Clique.Search.Cuts.Local.local_interval
#print axioms HasseJump.Clique.Search.Cuts.Local.local_interval
#check HasseJump.Clique.Search.Cuts.Local.upper_le
#print axioms HasseJump.Clique.Search.Cuts.Local.upper_le
#check HasseJump.Clique.Search.Cuts.Local.contains
#print axioms HasseJump.Clique.Search.Cuts.Local.contains
#check HasseJump.Clique.Search.Cuts.Local.spec
#print axioms HasseJump.Clique.Search.Cuts.Local.spec
#check HasseJump.Clique.Search.Cuts.Local.exact_small
#print axioms HasseJump.Clique.Search.Cuts.Local.exact_small
#check HasseJump.Clique.Search.Cuts.Local.pts_span
#print axioms HasseJump.Clique.Search.Cuts.Local.pts_span
#check HasseJump.Clique.Search.Cuts.Local.pts_restrict
#print axioms HasseJump.Clique.Search.Cuts.Local.pts_restrict
#check HasseJump.Clique.Search.Cuts.Local.charge
#print axioms HasseJump.Clique.Search.Cuts.Local.charge
#check HasseJump.Clique.Search.Cuts.Local.fee
#print axioms HasseJump.Clique.Search.Cuts.Local.fee
#check HasseJump.Clique.Search.Cuts.Local.budget
#print axioms HasseJump.Clique.Search.Cuts.Local.budget
#check HasseJump.Clique.Search.Cuts.Local.trial
#print axioms HasseJump.Clique.Search.Cuts.Local.trial
#check HasseJump.Clique.Search.Cuts.Local.call_time
#print axioms HasseJump.Clique.Search.Cuts.Local.call_time
#check HasseJump.Clique.Search.Cuts.Local.coarse_time
#print axioms HasseJump.Clique.Search.Cuts.Local.coarse_time
#check HasseJump.Clique.Search.Cuts.Local.time
#print axioms HasseJump.Clique.Search.Cuts.Local.time
#check HasseJump.Clique.Search.Cuts.Local.Fits
#print axioms HasseJump.Clique.Search.Cuts.Local.Fits
#check HasseJump.Clique.Search.Cuts.Local.fits_iff
#print axioms HasseJump.Clique.Search.Cuts.Local.fits_iff
#check HasseJump.Clique.Search.Cuts.Local.by_palette
#print axioms HasseJump.Clique.Search.Cuts.Local.by_palette
#check HasseJump.Clique.Search.Cuts.Local.masks
#print axioms HasseJump.Clique.Search.Cuts.Local.masks
#check HasseJump.Clique.Search.Cuts.Local.length
#print axioms HasseJump.Clique.Search.Cuts.Local.length
#check HasseJump.Clique.Search.Cuts.Local.masks_time
#print axioms HasseJump.Clique.Search.Cuts.Local.masks_time
#check HasseJump.Clique.Search.Cuts.Local.writer_iff
#print axioms HasseJump.Clique.Search.Cuts.Local.writer_iff
#check HasseJump.Clique.Flat.Shallow
#print axioms HasseJump.Clique.Flat.Shallow
#check HasseJump.Clique.Flat.backwards
#print axioms HasseJump.Clique.Flat.backwards
#check HasseJump.Clique.Flat.direct
#print axioms HasseJump.Clique.Flat.direct
#check HasseJump.Clique.Flat.size
#print axioms HasseJump.Clique.Flat.size
#check HasseJump.Clique.Flat.support
#print axioms HasseJump.Clique.Flat.support
#check HasseJump.Clique.Flat.colors
#print axioms HasseJump.Clique.Flat.colors
#check HasseJump.Clique.Flat.separated
#print axioms HasseJump.Clique.Flat.separated
#check HasseJump.Clique.Flat.undirected
#print axioms HasseJump.Clique.Flat.undirected
#check HasseJump.Clique.Flat.valid
#print axioms HasseJump.Clique.Flat.valid
#check HasseJump.Clique.Flat.rectangle
#print axioms HasseJump.Clique.Flat.rectangle
#check HasseJump.Clique.Flat.link_safe
#print axioms HasseJump.Clique.Flat.link_safe
#check HasseJump.Clique.Flat.safe
#print axioms HasseJump.Clique.Flat.safe
#check HasseJump.Clique.Flat.presents
#print axioms HasseJump.Clique.Flat.presents
#check HasseJump.Clique.Flat.forget
#print axioms HasseJump.Clique.Flat.forget
#check HasseJump.Clique.Flat.shallow
#print axioms HasseJump.Clique.Flat.shallow
#check HasseJump.Clique.Flat.length_iff
#print axioms HasseJump.Clique.Flat.length_iff
#check HasseJump.Clique.Flat.equal_width
#print axioms HasseJump.Clique.Flat.equal_width
#check HasseJump.Clique.Flat.shortest
#print axioms HasseJump.Clique.Flat.shortest
#check HasseJump.Clique.Flat.flipBit
#print axioms HasseJump.Clique.Flat.flipBit
#check HasseJump.Clique.Flat.block
#print axioms HasseJump.Clique.Flat.block
#check HasseJump.Clique.Flat.translate
#print axioms HasseJump.Clique.Flat.translate
#check HasseJump.Clique.Flat.flip_eq
#print axioms HasseJump.Clique.Flat.flip_eq
#check HasseJump.Clique.Flat.scan
#print axioms HasseJump.Clique.Flat.scan
#check HasseJump.Clique.Flat.translate_eq
#print axioms HasseJump.Clique.Flat.translate_eq
#check HasseJump.Clique.Flat.pts_flip
#print axioms HasseJump.Clique.Flat.pts_flip
#check HasseJump.Clique.Flat.pts_block
#print axioms HasseJump.Clique.Flat.pts_block
#check HasseJump.Clique.Flat.pts_translate
#print axioms HasseJump.Clique.Flat.pts_translate
#check HasseJump.Clique.Flat.translated
#print axioms HasseJump.Clique.Flat.translated
#check HasseJump.Clique.Flat.row_iff
#print axioms HasseJump.Clique.Flat.row_iff
#check HasseJump.Clique.Flat.equal_load
#print axioms HasseJump.Clique.Flat.equal_load
#check HasseJump.Clique.Flat.equal_table
#print axioms HasseJump.Clique.Flat.equal_table
#check HasseJump.Clique.Flat.plan_iff
#print axioms HasseJump.Clique.Flat.plan_iff
#check HasseJump.Clique.Flat.equal_test
#print axioms HasseJump.Clique.Flat.equal_test
#check HasseJump.Clique.Flat.equal_single
#print axioms HasseJump.Clique.Flat.equal_single
#check HasseJump.Clique.Flat.equal_paired
#print axioms HasseJump.Clique.Flat.equal_paired
#check HasseJump.Clique.Flat.equal_lower
#print axioms HasseJump.Clique.Flat.equal_lower
#check HasseJump.Clique.Flat.equal_upper
#print axioms HasseJump.Clique.Flat.equal_upper
#check HasseJump.Clique.Flat.report
#print axioms HasseJump.Clique.Flat.report
#check HasseJump.Clique.Flat.conditioned
#print axioms HasseJump.Clique.Flat.conditioned
#check HasseJump.Clique.Flat.indexWalk
#print axioms HasseJump.Clique.Flat.indexWalk
#check HasseJump.Clique.Flat.vertices
#print axioms HasseJump.Clique.Flat.vertices
#check HasseJump.Clique.Flat.firstList
#print axioms HasseJump.Clique.Flat.firstList
#check HasseJump.Clique.Flat.conditioned_eq
#print axioms HasseJump.Clique.Flat.conditioned_eq
#check HasseJump.Clique.Flat.same_walk
#print axioms HasseJump.Clique.Flat.same_walk
#check HasseJump.Clique.Flat.same_list
#print axioms HasseJump.Clique.Flat.same_list
#check HasseJump.Clique.Flat.vertices_eq
#print axioms HasseJump.Clique.Flat.vertices_eq
#check HasseJump.Clique.Flat.report_spec
#print axioms HasseJump.Clique.Flat.report_spec
#check HasseJump.Clique.Flat.report_time
#print axioms HasseJump.Clique.Flat.report_time
#check HasseJump.Clique.Flat.conditioned_time
#print axioms HasseJump.Clique.Flat.conditioned_time
#check HasseJump.Clique.Flat.index_time
#print axioms HasseJump.Clique.Flat.index_time
#check HasseJump.Clique.Flat.vertices_time
#print axioms HasseJump.Clique.Flat.vertices_time
#check HasseJump.Clique.Flat.first_time
#print axioms HasseJump.Clique.Flat.first_time
#check HasseJump.Clique.Flat.fpt
#print axioms HasseJump.Clique.Flat.fpt

example (p : Poset) (d : Bool) :
    Search.Cuts.lower d p ≤ Search.Profiles.width d p ∧
      Search.Profiles.width d p ≤ Search.Cuts.upper d p ∧
      Search.Cuts.upper d p ≤ 2 * Search.Cuts.lower d p :=
  Search.Cuts.interval d p

example (p : Poset) (d : Bool) (k : ℕ) :
    Search.Cuts.upper d p ≤ k ↔ Search.Cuts.Admissible d (Search.Profiles.target d p) k :=
  Search.Cuts.separated_iff d p k

example (M : CostModel) (d : Bool) :
    ∃ t, M.Runs (Search.Cuts.Numeric.endpoints d) t ∧
      PolyIn t (fun p => 2^p.code.N + p.code.N) := Search.Cuts.Numeric.time d M

example (p : Poset) (h : p.code.height ≤ 2) :
    Search.Cuts.Numeric.endpoints true p = Search.Cuts.Numeric.endpoints false p :=
  Prod.ext (Flat.equal_lower h) (Flat.equal_upper h)

example (k n : ℕ) :
    Search.directedWidth (Grid.order k n) = Search.coverWidth (Grid.order k n) :=
  Flat.equal_width (Grid.short k n)

example (M : CostModel) :
    FPTComputable M (Slots.Syntax.Compiler.byPalette fun q : Slots.Syntax.Orientation.Data =>
      q.2.1) Flat.report := (Flat.fpt M).1

example (p : Poset) (d : Bool) (h : Search.Profiles.width d p ≤ 2) :
    Search.Cuts.Local.bounds d p = (Search.Profiles.width d p,Search.Profiles.width d p) :=
  Search.Cuts.Local.exact_small d p h

example (M : CostModel) (d : Bool) (F : Poset → Prop)
    (h : ∃ t, treeModel.Runs Search.Cuts.Local.masks t ∧ Search.Parts.ByPalette d F t) :
    ∃ t, M.Runs (Search.Cuts.Local.bounds d) t ∧ Search.Parts.ByPalette d F
      (fun p => t p + csize (Search.Cuts.Local.bounds d p)) :=
  Search.Cuts.Local.by_palette M ((Search.Cuts.Local.writer_iff d F).mp h)

/- Both induced orders close over a list. Share that list between matrix lookups
   in the interpreter, so that a single bit does not rerun the component search
   and the profile search. The two changes of evaluation order are definitional. -/
namespace ComponentAudit
open HasseJump.Clique.Search Frontier.Exact.Blocks

@[noinline] private def induced (p : Poset) (xs : List ℕ)
    (h : ∀ i : Fin xs.length, xs.getD i.val 0 < p.code.N) : PosetCode :=
  ⟨xs.length,fun i j => p.code.lt ⟨xs.getD i.val 0,h i⟩ ⟨xs.getD j.val 0,h j⟩⟩

private def part (p : Poset) (i : ℕ) : Poset :=
  ⟨induced p (members p i) (fun x => (Parts.name p i x).isLt), (Parts.part p i).isPoset⟩

private def quotient (p : Poset) : Poset :=
  ⟨induced p (Profiles.roots p) (fun x => (Profiles.embed p x).isLt),
    (Profiles.quotient p).isPoset⟩

private def coarse (d : Bool) (p : Poset) :=
  Cuts.Local.span ((List.range p.code.N).map fun i => Cuts.Numeric.endpoints d (quotient (part p i)))

private def size (p : Poset) :=
  maxList ((List.range p.code.N).map fun i => (quotient (part p i)).code.N)

private def masks (p : Poset) := Cuts.Numeric.bank (size p)

private def test (L e : ℕ) (p : Poset) :=
  let r := size p
  decide (1 ≤ Frontier.Exact.District.shrink
    (Frontier.Exact.District.shrink (Two.reserve L e p) (r+2) r) 2 ((r+1)*(r+1)))

private def band (p : Poset) := Band.spread (quotient p)

private def sweep (p : Poset) := Profiles.inflate p (Band.script (quotient p))

private def discover (L e : ℕ) (d : Bool) (p : Poset) :=
  bif test L e p then Parts.assemble d (Two.input L e p) else sweep p

example : @part = @Parts.part := rfl
example : @quotient = @Profiles.quotient := rfl
example : @coarse = @Cuts.Local.coarse := rfl
example : @masks = @Cuts.Local.masks := rfl
example : @test = @Two.test := rfl
example : @band = @Band.band := rfl
example : @sweep = @Band.discover := rfl
example : @discover = @Two.discover := rfl

end ComponentAudit

private def cutChain : Poset :=
  ⟨⟨3,fun i j => decide (i < j)⟩,by
    show IsStrictOrder (Fin 3) (fun i j => decide (i < j) = true)
    simp only [decide_eq_true_eq]
    infer_instance⟩

#eval show IO Unit from do
  let p := cutChain
  let e : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩
  unless Search.Cuts.Numeric.endpoints true e == (1,1) &&
      Search.Cuts.Numeric.endpoints true p == (2,3) &&
      Search.Cuts.Numeric.endpoints false p == (1,2) &&
      ComponentAudit.coarse true p == (2,3) &&
      (ComponentAudit.masks p).length == 27 &&
      !Search.Cuts.Numeric.probe true p 2 2 &&
      Search.Cuts.Numeric.probe true p 2 3 &&
      Search.Cuts.Numeric.probe false p 1 2 do
    throw (IO.userError "outside rows or sibling budgets")

#eval show IO Unit from do
  let p : PosetCode := ⟨2,fun i j => decide (i < j)⟩
  let xs : Slots.Syntax.Tape := [(1,0,0),(1,1,1),(2,0,0),(4,1,0),(4,0,1)]
  unless Flat.translate (p,2,xs) == (2,2,[(1,0,0),(1,1,1),(2,0,0),(4,0,1),(4,0,1)]) do
    throw (IO.userError "reverse link and repeated contact")

end CutPaletteAudit

section GridAudit
open HasseJump.Clique HasseTreedepth Param

example (M : CostModel) (d : Bool)
    (h : FPTComputable M (Grid.byPalette d) Grid.best) :
    ∀ P, W1 M P → FPT M P := Grid.collapse_value h

example (k n : ℕ) : (Grid.order k n).code.height ≤ 2 ∧
    Search.directedWidth (Grid.order k n) ≤ 4 * (k + k*k + k) + 1 :=
  ⟨Grid.short k n,(Grid.widths k n).2⟩

example (g : GraphCode) (k : ℕ) :
    Grid.Reaches (Grid.query false false (g,k)) (Grid.blocks k) ↔ clique.Yes (g,k) :=
  Grid.threshold g k false

example (g : GraphCode) (k : ℕ) (neg : Bool) :
    Grid.best (Grid.query true neg (g,k)) = Grid.blocks k ∧
    Grid.count (Grid.query true neg (g,k)) =
      Nat.card (WeightedCNF.Cliques g.graph k) + (if k = 0 then 0 else 1) :=
  ⟨Grid.known g k neg,Grid.full_count g k neg⟩

example (M : CostModel) (d : Bool) :
    W1Hard M (Grid.scoreProblem d) ∧ W1Hard M (Grid.firstValid d) :=
  ⟨Grid.hard_score M d,Grid.hard_flag M d⟩

example (M : CostModel) (d : Bool)
    (h : FPTComputable M (Grid.byPalette d) Grid.binaryCount)
    (P : WeightedCNF.Problem) (hp : WeightedCNF.SharpW1 M P) :
    FPTComputable M P.base P.value := Grid.pull_binary h hp

example (M : CostModel) (d : Bool)
    (h : FPTComputable M (Grid.batches d) Biclique.run) :
    ∀ P, W1 M P → FPT M P := Grid.collapse h

#eval show IO Unit from do
  let g : GraphCode := ⟨2,fun x y => decide (x.val > y.val)⟩
  let x := Grid.query false true (g,2)
  let y := Grid.query true false (g,2)
  let pay := fun w i j => HasseJump.Binary.value (HasseJump.Binary.weight w (i,j))
  unless x.1.code.N == 48 && Grid.blocks 2 == 8 &&
      Grid.wireBit 2 2 0 19 && !Grid.wireBit 2 2 18 1 && Grid.wireBit 2 2 20 1 do
    throw (IO.userError "grid order or reverse contacts")
  unless !entry x.2.1 18 21 && entry x.2.1 20 19 && entry x.2.1 22 23 &&
      pay x.2.2 20 19 == 1 && pay y.2.2 20 19 == 0 && pay y.2.2 22 23 == 1 do
    throw (IO.userError "grid sign, sorted adjacency or sentinel")
  unless (Grid.trial false (g,0)).2.2.2 == [[]] &&
      (Grid.trial true (g,2)).2.2.2 == [[true]] do
    throw (IO.userError "empty and nonempty grid indices")

end GridAudit

section SweepAudit
open HasseJump.Clique.Search

example (d : Bool) (p : Poset) : min 3 (Two.discover 4 0 d p).1 = min 3 (Profiles.width d p) :=
  Two.truncated 4 0 d p le_rfl

example (d : Bool) (n : ℕ) :
    (Two.discover 4 0 d (Parts.chain n)).1 = Profiles.width d (Parts.chain n) :=
  Two.exact_of_band 4 0 d _ le_rfl (Band.chain_band n)

example (M : CostModel) (d : Bool) : PTS M (Two.discover 4 0 d) := Two.pts_discover 4 0 d

#eval show IO Unit from do
  let y := Parts.chain 5
  unless ComponentAudit.band chainOrder == 1 &&
      (ComponentAudit.sweep chainOrder).2.2.length == 16 &&
      ComponentAudit.test 4 0 chainOrder && !(ComponentAudit.test 4 0 y) &&
      ComponentAudit.test 4 6 y &&
      (ComponentAudit.discover 4 0 false y).1 == 3 do
    throw (IO.userError "representative sweep, cutoff or fallback")

end SweepAudit

section StrongComponentAudit
open HasseJump.Clique

example (x : CountProgram.Targets.Source) (f : Fin x.1.code.N → ℕ)
    (ok : Active.Scc.Layers x f) :
    Active.Scc.cut (Active.Scc.splitAt x f) = Active.Scc.cut x := Active.Scc.absorbs x f ok

example (x : CountProgram.Targets.Source) (b : Biclique.Batch) :
    Biclique.reply (Active.Scc.build x) b = Biclique.run (x,b) := Active.Scc.reply_same x b

example (x : CountProgram.Targets.Source) :
    Active.Scc.side x ≤ Active.Scc.width x ∧ Active.Scc.width x ≤ Active.Interval.width x ∧
      Active.Scc.side x ≤ Active.Interval.side x :=
  ⟨Active.Scc.side_le x,Active.Scc.improves x⟩

example (M : CostModel) :
    ∃ t, M.Runs Active.Scc.deliver t ∧ FPTBound Active.Scc.bySide
      (fun u => t u + csize (Active.Scc.deliver u)) := Active.Scc.side_fpt M

#eval show IO Unit from do
  let x : CountProgram.Targets.Source :=
    (chainOrder,List.replicate 4 (List.replicate 4 true),[[[],[false,false]],[[],[],[true]]])
  unless Active.Scc.block x 0 == [0,1] && Active.Scc.block x 3 == [2,3] &&
      Active.Scc.keep x 0 1 && !(Active.Scc.keep x 1 2) && Active.Scc.keep x 2 3 &&
      !(Active.Scc.keep x 0 3) do
    throw (IO.userError "signed zero, negative cut or missing magnitude")

end StrongComponentAudit

section PairCoverAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

example (P : Poset) (L : ℕ) (h : treewidth (HasseAdj P.code.rel) ≤ L) :
    Pairs.coverNumber P ≤ Pairs.largest P L ∧
      Pairs.largest P L ≤ Pairs.coverNumber P + Pairs.coverNumber P * Pairs.coverNumber P * L :=
  ⟨Pairs.cover_le_largest P L h,Pairs.largest_bound P L⟩

example (P : Poset) (K d : ℕ)
    (h : Pairs.coverNumber P ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    (Pairs.guarded K (d+1) P).2.2.1 = treewidth (HasseAdj P.code.rel) :=
  (Pairs.guarded_exact K d P (.inr h)).1

example (A : Poset → Prop) :
    Power.Affordable treeModel A Pairs.finalTable ↔
      ∃ d, ∀ P, A P → Pairs.active d P = true :=
  (Pairs.writer_iff A).trans (Pairs.uniform_iff A).symm

example (M : CostModel) :
    FPTComputable M Pairs.coverProblem Pairs.automaticJoint :=
  Pairs.fpt_cover M

#eval show IO Unit from do
  unless (Pairs.keys (Power.discrete 0) 0).length == 4 &&
      (Pairs.keys (Power.discrete 1) 0).length == 64 &&
      (Pairs.keys (Power.discrete 2) 0).length == 324 &&
      Pairs.largest (Power.discrete 3) 2 == 0 do
    throw (IO.userError "pair threshold or nominal extra letter on isolates")

end PairCoverAudit

#check HasseJump.WeightedCNF.CallTable
#print axioms HasseJump.WeightedCNF.CallTable
#check HasseJump.WeightedCNF.WordTable.calls
#print axioms HasseJump.WeightedCNF.WordTable.calls
#check HasseJump.WeightedCNF.CallTable.written_iff
#print axioms HasseJump.WeightedCNF.CallTable.written_iff
#check HasseJump.WeightedCNF.CallTable.sum_cost
#print axioms HasseJump.WeightedCNF.CallTable.sum_cost
#check HasseJump.WeightedCNF.CallTable.map_cost
#print axioms HasseJump.WeightedCNF.CallTable.map_cost
#check HasseJump.WeightedCNF.CallTable.run
#print axioms HasseJump.WeightedCNF.CallTable.run
#check HasseJump.WeightedCNF.CallTable.shape
#print axioms HasseJump.WeightedCNF.CallTable.shape
#check HasseJump.WeightedCNF.CallTable.merge
#print axioms HasseJump.WeightedCNF.CallTable.merge
#check HasseJump.WeightedCNF.CallTable.merge_correct
#print axioms HasseJump.WeightedCNF.CallTable.merge_correct
#check HasseJump.WeightedCNF.CallTable.merge_time
#print axioms HasseJump.WeightedCNF.CallTable.merge_time
#check HasseJump.WeightedCNF.CallTable.shape_time
#print axioms HasseJump.WeightedCNF.CallTable.shape_time
#check HasseJump.WeightedCNF.CallTable.shape_size_eq
#print axioms HasseJump.WeightedCNF.CallTable.shape_size_eq
#check HasseJump.WeightedCNF.CallTable.shape_size
#print axioms HasseJump.WeightedCNF.CallTable.shape_size
#check HasseJump.WeightedCNF.CallTable.expand
#print axioms HasseJump.WeightedCNF.CallTable.expand
#check HasseJump.WeightedCNF.CallTable.expand_length
#print axioms HasseJump.WeightedCNF.CallTable.expand_length
#check HasseJump.WeightedCNF.CallTable.expand_count
#print axioms HasseJump.WeightedCNF.CallTable.expand_count
#check HasseJump.WeightedCNF.CallTable.expand_time
#print axioms HasseJump.WeightedCNF.CallTable.expand_time
#check HasseJump.WeightedCNF.CallTable.substitute
#print axioms HasseJump.WeightedCNF.CallTable.substitute
#check HasseJump.WeightedCNF.DepthCode
#print axioms HasseJump.WeightedCNF.DepthCode
#check HasseJump.WeightedCNF.DepthCode.bool
#print axioms HasseJump.WeightedCNF.DepthCode.bool
#check HasseJump.WeightedCNF.DepthCode.fin
#print axioms HasseJump.WeightedCNF.DepthCode.fin
#check HasseJump.WeightedCNF.DepthCode.recode
#print axioms HasseJump.WeightedCNF.DepthCode.recode
#check HasseJump.WeightedCNF.DepthCode.pair
#print axioms HasseJump.WeightedCNF.DepthCode.pair
#check HasseJump.WeightedCNF.DepthCode.member
#print axioms HasseJump.WeightedCNF.DepthCode.member
#check HasseJump.WeightedCNF.DepthCode.list
#print axioms HasseJump.WeightedCNF.DepthCode.list
#check HasseJump.WeightedCNF.DepthTable
#print axioms HasseJump.WeightedCNF.DepthTable
#check HasseJump.WeightedCNF.WordTable.depths
#print axioms HasseJump.WeightedCNF.WordTable.depths
#check HasseJump.WeightedCNF.DepthTable.substitute
#print axioms HasseJump.WeightedCNF.DepthTable.substitute
#check HasseJump.WeightedCNF.DepthTable.written
#print axioms HasseJump.WeightedCNF.DepthTable.written
#check HasseJump.WeightedCNF.WordTable.substitute_of_depth
#print axioms HasseJump.WeightedCNF.WordTable.substitute_of_depth
#check HasseJump.WeightedCNF.Leaf.initial
#print axioms HasseJump.WeightedCNF.Leaf.initial
#check HasseJump.WeightedCNF.Leaf.binary
#print axioms HasseJump.WeightedCNF.Leaf.binary
#check HasseJump.WeightedCNF.Leaf.source
#print axioms HasseJump.WeightedCNF.Leaf.source
#check HasseJump.WeightedCNF.Leaf.first
#print axioms HasseJump.WeightedCNF.Leaf.first
#check HasseJump.WeightedCNF.Leaf.second
#print axioms HasseJump.WeightedCNF.Leaf.second
#check HasseJump.WeightedCNF.Leaf.start
#print axioms HasseJump.WeightedCNF.Leaf.start
#check HasseJump.WeightedCNF.Leaf.replace
#print axioms HasseJump.WeightedCNF.Leaf.replace
#check HasseJump.WeightedCNF.Leaf.solved
#print axioms HasseJump.WeightedCNF.Leaf.solved
#check HasseJump.WeightedCNF.Leaf.code
#print axioms HasseJump.WeightedCNF.Leaf.code
#check HasseJump.WeightedCNF.Leaf.long
#print axioms HasseJump.WeightedCNF.Leaf.long
#check HasseJump.WeightedCNF.Leaf.unwritten
#print axioms HasseJump.WeightedCNF.Leaf.unwritten
#check HasseJump.WeightedCNF.Leaf.separation
#print axioms HasseJump.WeightedCNF.Leaf.separation

#check HasseJump.CountingPosition.Flat.limit
#print axioms HasseJump.CountingPosition.Flat.limit
#check HasseJump.CountingPosition.Flat.clip
#print axioms HasseJump.CountingPosition.Flat.clip
#check HasseJump.CountingPosition.Flat.clip_answer
#print axioms HasseJump.CountingPosition.Flat.clip_answer
#check HasseJump.CountingPosition.Flat.four_code
#print axioms HasseJump.CountingPosition.Flat.four_code
#check HasseJump.CountingPosition.Flat.clip_code
#print axioms HasseJump.CountingPosition.Flat.clip_code
#check HasseJump.CountingPosition.Flat.clip_time
#print axioms HasseJump.CountingPosition.Flat.clip_time
#check HasseJump.WeightedCNF.CallTable.normalize
#print axioms HasseJump.WeightedCNF.CallTable.normalize
#check HasseJump.WeightedCNF.CallTable.positions_iff
#print axioms HasseJump.WeightedCNF.CallTable.positions_iff

section CallTableAudit
open HasseTreedepth Param HasseJump.WeightedCNF

example {M : CostModel} {P : Problem} {T U : ParamProblem}
    {qs : P.base.I → List T.I} (r : CallTable M P T qs) (R : TTReduction M T U) :
    CallTable M P U (fun x => ((qs x).map R.queries).flatten) := r.substitute R

open HasseJump.CountingPosition.Flat in
example (q : HasseJump.AnchorOrder.Four × ℕ) :
    target.answer (clip q) = target.answer q ∧ csize (clip q) ≤ 16*(target.size q+1)^2 :=
  ⟨clip_answer q,clip_code q⟩

example (k : ℕ) : DepthCode (Fin k × List (List Bool)) :=
  (DepthCode.fin k).pair DepthCode.bool.list.list

example : CallTable treeModel Leaf.source Leaf.binary Leaf.second ∧
    FPT treeModel Leaf.binary ∧ ¬ WordTable treeModel Leaf.source Leaf.binary Leaf.second :=
  Leaf.separation treeModel

#eval show IO Unit from do
  unless Leaf.second 0 == [1] && Leaf.second 8 == [256] &&
      csize (Leaf.second 20) == 1048579 &&
      HasseJump.Clique.Verifier.PacketDepth.depth (enc (Leaf.second 20)) == 1 do
    throw (IO.userError "singleton size, value or depth")

end CallTableAudit

#check HasseJump.CountProgram.Targets.nonneg_eq
#print axioms HasseJump.CountProgram.Targets.nonneg_eq
#check HasseJump.CountProgram.Targets.pts_nonneg
#print axioms HasseJump.CountProgram.Targets.pts_nonneg
#check HasseJump.Clique.Search.Profiles.Pull
#print axioms HasseJump.Clique.Search.Profiles.Pull
#check HasseJump.Clique.Search.Profiles.Pull.presents
#print axioms HasseJump.Clique.Search.Profiles.Pull.presents
#check HasseJump.Clique.Search.Profiles.Pull.fork
#print axioms HasseJump.Clique.Search.Profiles.Pull.fork
#check HasseJump.Clique.Search.Profiles.Pull.paint
#print axioms HasseJump.Clique.Search.Profiles.Pull.paint
#check HasseJump.Clique.Search.Profiles.Pull.link
#print axioms HasseJump.Clique.Search.Profiles.Pull.link
#check HasseJump.Clique.Search.Profiles.fork_card
#print axioms HasseJump.Clique.Search.Profiles.fork_card
#check HasseJump.Clique.Search.Profiles.leaves_le
#print axioms HasseJump.Clique.Search.Profiles.leaves_le
#check HasseJump.Clique.Search.Profiles.trim
#print axioms HasseJump.Clique.Search.Profiles.trim
#check HasseJump.Clique.Search.Profiles.full_card
#print axioms HasseJump.Clique.Search.Profiles.full_card
#check HasseJump.Clique.Search.Profiles.representatives
#print axioms HasseJump.Clique.Search.Profiles.representatives
#check HasseJump.Clique.Search.Profiles.cluster
#print axioms HasseJump.Clique.Search.Profiles.cluster
#check HasseJump.Clique.Search.Profiles.cluster_spec
#print axioms HasseJump.Clique.Search.Profiles.cluster_spec
#check HasseJump.Clique.Search.Profiles.members
#print axioms HasseJump.Clique.Search.Profiles.members
#check HasseJump.Clique.Search.Profiles.members_iff
#print axioms HasseJump.Clique.Search.Profiles.members_iff
#check HasseJump.Clique.Search.Profiles.clone
#print axioms HasseJump.Clique.Search.Profiles.clone
#check HasseJump.Clique.Search.Profiles.clone_spec
#print axioms HasseJump.Clique.Search.Profiles.clone_spec
#check HasseJump.Clique.Search.Profiles.profile
#print axioms HasseJump.Clique.Search.Profiles.profile
#check HasseJump.Clique.Search.Profiles.same
#print axioms HasseJump.Clique.Search.Profiles.same
#check HasseJump.Clique.Search.Profiles.same_iff
#print axioms HasseJump.Clique.Search.Profiles.same_iff
#check HasseJump.Clique.Search.Profiles.leader
#print axioms HasseJump.Clique.Search.Profiles.leader
#check HasseJump.Clique.Search.Profiles.leader_spec
#print axioms HasseJump.Clique.Search.Profiles.leader_spec
#check HasseJump.Clique.Search.Profiles.roots
#print axioms HasseJump.Clique.Search.Profiles.roots
#check HasseJump.Clique.Search.Profiles.roots_mem
#print axioms HasseJump.Clique.Search.Profiles.roots_mem
#check HasseJump.Clique.Search.Profiles.leader_mem
#print axioms HasseJump.Clique.Search.Profiles.leader_mem
#check HasseJump.Clique.Search.Profiles.root_mem
#print axioms HasseJump.Clique.Search.Profiles.root_mem
#check HasseJump.Clique.Search.Profiles.embed
#print axioms HasseJump.Clique.Search.Profiles.embed
#check HasseJump.Clique.Search.Profiles.quotient
#print axioms HasseJump.Clique.Search.Profiles.quotient
#check HasseJump.Clique.Search.Profiles.size_le
#print axioms HasseJump.Clique.Search.Profiles.size_le
#check HasseJump.Clique.Search.Profiles.project
#print axioms HasseJump.Clique.Search.Profiles.project
#check HasseJump.Clique.Search.Profiles.labels
#print axioms HasseJump.Clique.Search.Profiles.labels
#check HasseJump.Clique.Search.Profiles.labels_length
#print axioms HasseJump.Clique.Search.Profiles.labels_length
#check HasseJump.Clique.Search.Profiles.project_val
#print axioms HasseJump.Clique.Search.Profiles.project_val
#check HasseJump.Clique.Search.Profiles.project_embed
#print axioms HasseJump.Clique.Search.Profiles.project_embed
#check HasseJump.Clique.Search.Profiles.onto
#print axioms HasseJump.Clique.Search.Profiles.onto
#check HasseJump.Clique.Search.Profiles.project_iff
#print axioms HasseJump.Clique.Search.Profiles.project_iff
#check HasseJump.Clique.Search.Profiles.same_class
#print axioms HasseJump.Clique.Search.Profiles.same_class
#check HasseJump.Clique.Search.Profiles.rel_iff
#print axioms HasseJump.Clique.Search.Profiles.rel_iff
#check HasseJump.Clique.Search.Profiles.covers_iff
#print axioms HasseJump.Clique.Search.Profiles.covers_iff
#check HasseJump.Clique.Search.Profiles.scatter
#print axioms HasseJump.Clique.Search.Profiles.scatter
#check HasseJump.Clique.Search.Profiles.names
#print axioms HasseJump.Clique.Search.Profiles.names
#check HasseJump.Clique.Search.Profiles.spread
#print axioms HasseJump.Clique.Search.Profiles.spread
#check HasseJump.Clique.Search.Profiles.inflate
#print axioms HasseJump.Clique.Search.Profiles.inflate
#check HasseJump.Clique.Search.Profiles.scatter_eq
#print axioms HasseJump.Clique.Search.Profiles.scatter_eq
#check HasseJump.Clique.Search.Profiles.names_eq
#print axioms HasseJump.Clique.Search.Profiles.names_eq
#check HasseJump.Clique.Search.Profiles.inflate_eq
#print axioms HasseJump.Clique.Search.Profiles.inflate_eq
#check HasseJump.Clique.Search.Profiles.admits_iff
#print axioms HasseJump.Clique.Search.Profiles.admits_iff
#check HasseJump.Clique.Search.Profiles.shortest
#print axioms HasseJump.Clique.Search.Profiles.shortest
#check HasseJump.Clique.Search.Profiles.target
#print axioms HasseJump.Clique.Search.Profiles.target
#check HasseJump.Clique.Search.Profiles.width
#print axioms HasseJump.Clique.Search.Profiles.width
#check HasseJump.Clique.Search.Profiles.original
#print axioms HasseJump.Clique.Search.Profiles.original
#check HasseJump.Clique.Search.Profiles.discover
#print axioms HasseJump.Clique.Search.Profiles.discover
#check HasseJump.Clique.Search.Profiles.target_eq
#print axioms HasseJump.Clique.Search.Profiles.target_eq
#check HasseJump.Clique.Search.Profiles.original_spec
#print axioms HasseJump.Clique.Search.Profiles.original_spec
#check HasseJump.Clique.Search.Profiles.width_eq
#print axioms HasseJump.Clique.Search.Profiles.width_eq
#check HasseJump.Clique.Search.Profiles.discover_spec
#print axioms HasseJump.Clique.Search.Profiles.discover_spec
#check HasseJump.Clique.Search.Profiles.width_le
#print axioms HasseJump.Clique.Search.Profiles.width_le
#check HasseJump.Clique.Search.Profiles.directed_twins
#print axioms HasseJump.Clique.Search.Profiles.directed_twins
#check HasseJump.Clique.Search.Profiles.class_minimum
#print axioms HasseJump.Clique.Search.Profiles.class_minimum
#check HasseJump.Clique.Search.Profiles.size_twice
#print axioms HasseJump.Clique.Search.Profiles.size_twice
#check HasseJump.Clique.Search.Profiles.pts_profile
#print axioms HasseJump.Clique.Search.Profiles.pts_profile
#check HasseJump.Clique.Search.Profiles.pts_leader
#print axioms HasseJump.Clique.Search.Profiles.pts_leader
#check HasseJump.Clique.Search.Profiles.pts_roots
#print axioms HasseJump.Clique.Search.Profiles.pts_roots
#check HasseJump.Clique.Search.Profiles.pts_labels
#print axioms HasseJump.Clique.Search.Profiles.pts_labels
#check HasseJump.Clique.Search.Profiles.cell
#print axioms HasseJump.Clique.Search.Profiles.cell
#check HasseJump.Clique.Search.Profiles.cell_eq
#print axioms HasseJump.Clique.Search.Profiles.cell_eq
#check HasseJump.Clique.Search.Profiles.pts_quotient
#print axioms HasseJump.Clique.Search.Profiles.pts_quotient
#check HasseJump.Clique.Search.Profiles.pts_scatter
#print axioms HasseJump.Clique.Search.Profiles.pts_scatter
#check HasseJump.Clique.Search.Profiles.pts_names
#print axioms HasseJump.Clique.Search.Profiles.pts_names
#check HasseJump.Clique.Search.Profiles.pts_spread
#print axioms HasseJump.Clique.Search.Profiles.pts_spread
#check HasseJump.Clique.Search.Profiles.pts_inflate
#print axioms HasseJump.Clique.Search.Profiles.pts_inflate
#check HasseJump.Clique.Search.Profiles.budget
#print axioms HasseJump.Clique.Search.Profiles.budget
#check HasseJump.Clique.Search.Profiles.input_time
#print axioms HasseJump.Clique.Search.Profiles.input_time
#check HasseJump.Clique.Search.Profiles.discover_time
#print axioms HasseJump.Clique.Search.Profiles.discover_time
#check HasseJump.Clique.Search.Profiles.adjacent
#print axioms HasseJump.Clique.Search.Profiles.adjacent
#check HasseJump.Clique.Search.Profiles.diversity
#print axioms HasseJump.Clique.Search.Profiles.diversity
#check HasseJump.Clique.Search.Profiles.one_bit
#print axioms HasseJump.Clique.Search.Profiles.one_bit
#check HasseJump.Clique.Search.Profiles.classes_le
#print axioms HasseJump.Clique.Search.Profiles.classes_le
#check HasseJump.Clique.Search.Profiles.diversity_le
#print axioms HasseJump.Clique.Search.Profiles.diversity_le
#check HasseJump.Clique.Search.Profiles.data
#print axioms HasseJump.Clique.Search.Profiles.data
#check HasseJump.Clique.Search.Profiles.data_spec
#print axioms HasseJump.Clique.Search.Profiles.data_spec
#check HasseJump.Clique.Search.Profiles.report_spec
#print axioms HasseJump.Clique.Search.Profiles.report_spec
#check HasseJump.Clique.Search.Profiles.same_list
#print axioms HasseJump.Clique.Search.Profiles.same_list
#check HasseJump.Clique.Search.Profiles.data_time
#print axioms HasseJump.Clique.Search.Profiles.data_time
#check HasseJump.Clique.Search.Profiles.extra_time
#print axioms HasseJump.Clique.Search.Profiles.extra_time
#check HasseJump.Clique.Search.Profiles.report_time
#print axioms HasseJump.Clique.Search.Profiles.report_time
#check HasseJump.Clique.Search.Profiles.QueryCost
#print axioms HasseJump.Clique.Search.Profiles.QueryCost
#check HasseJump.Clique.Search.Profiles.query_time
#print axioms HasseJump.Clique.Search.Profiles.query_time
#check HasseJump.Clique.Search.Profiles.indexing_time
#print axioms HasseJump.Clique.Search.Profiles.indexing_time
#check HasseJump.Clique.Search.Profiles.byDiversity
#print axioms HasseJump.Clique.Search.Profiles.byDiversity
#check HasseJump.Clique.Search.Profiles.by_neighborhoods
#print axioms HasseJump.Clique.Search.Profiles.by_neighborhoods
#check HasseJump.Clique.Search.Profiles.discover_fpt
#print axioms HasseJump.Clique.Search.Profiles.discover_fpt
#check HasseJump.Clique.Search.Profiles.palette_power
#print axioms HasseJump.Clique.Search.Profiles.palette_power
#check HasseJump.Clique.Active.along
#print axioms HasseJump.Clique.Active.along
#check HasseJump.Clique.Active.spacing
#print axioms HasseJump.Clique.Active.spacing
#check HasseJump.Clique.Active.Legal
#print axioms HasseJump.Clique.Active.Legal
#check HasseJump.Clique.Active.readback
#print axioms HasseJump.Clique.Active.readback
#check HasseJump.Clique.Active.winner_legal
#print axioms HasseJump.Clique.Active.winner_legal
#check HasseJump.Clique.Active.mem_winner
#print axioms HasseJump.Clique.Active.mem_winner
#check HasseJump.Clique.Active.readback_inj
#print axioms HasseJump.Clique.Active.readback_inj
#check HasseJump.Clique.Active.score_readback
#print axioms HasseJump.Clique.Active.score_readback
#check HasseJump.Clique.Active.readback_mem_iff
#print axioms HasseJump.Clique.Active.readback_mem_iff
#check HasseJump.Clique.Active.transfer_bij
#print axioms HasseJump.Clique.Active.transfer_bij
#check HasseJump.Clique.Active.transfer
#print axioms HasseJump.Clique.Active.transfer
#check HasseJump.Clique.Active.transfer_value
#print axioms HasseJump.Clique.Active.transfer_value
#check HasseJump.Clique.Active.keep_cover
#print axioms HasseJump.Clique.Active.keep_cover
#check HasseJump.Clique.Active.descend
#print axioms HasseJump.Clique.Active.descend
#check HasseJump.Clique.Active.ascend
#print axioms HasseJump.Clique.Active.ascend
#check HasseJump.Clique.Active.wt
#print axioms HasseJump.Clique.Active.wt
#check HasseJump.Clique.Active.usable
#print axioms HasseJump.Clique.Active.usable
#check HasseJump.Clique.Active.incident
#print axioms HasseJump.Clique.Active.incident
#check HasseJump.Clique.Active.active
#print axioms HasseJump.Clique.Active.active
#check HasseJump.Clique.Active.usable_iff
#print axioms HasseJump.Clique.Active.usable_iff
#check HasseJump.Clique.Active.ends
#print axioms HasseJump.Clique.Active.ends
#check HasseJump.Clique.Active.active_iff
#print axioms HasseJump.Clique.Active.active_iff
#check HasseJump.Clique.Active.endpoints
#print axioms HasseJump.Clique.Active.endpoints
#check HasseJump.Clique.Active.amount
#print axioms HasseJump.Clique.Active.amount
#check HasseJump.Clique.Active.mem_endpoints
#print axioms HasseJump.Clique.Active.mem_endpoints
#check HasseJump.Clique.Active.amount_eq
#print axioms HasseJump.Clique.Active.amount_eq
#check HasseJump.Clique.Active.amount_le
#print axioms HasseJump.Clique.Active.amount_le
#check HasseJump.Clique.Active.middle
#print axioms HasseJump.Clique.Active.middle
#check HasseJump.Clique.Active.choices
#print axioms HasseJump.Clique.Active.choices
#check HasseJump.Clique.Active.choices_iff
#print axioms HasseJump.Clique.Active.choices_iff
#check HasseJump.Clique.Active.takeFirst
#print axioms HasseJump.Clique.Active.takeFirst
#check HasseJump.Clique.Active.takeFirst_sub
#print axioms HasseJump.Clique.Active.takeFirst_sub
#check HasseJump.Clique.Active.takeFirst_hit
#print axioms HasseJump.Clique.Active.takeFirst_hit
#check HasseJump.Clique.Active.retained
#print axioms HasseJump.Clique.Active.retained
#check HasseJump.Clique.Active.retained_le
#print axioms HasseJump.Clique.Active.retained_le
#check HasseJump.Clique.Active.in_range
#print axioms HasseJump.Clique.Active.in_range
#check HasseJump.Clique.Active.endpoint_mem
#print axioms HasseJump.Clique.Active.endpoint_mem
#check HasseJump.Clique.Active.chosen
#print axioms HasseJump.Clique.Active.chosen
#check HasseJump.Clique.Active.old
#print axioms HasseJump.Clique.Active.old
#check HasseJump.Clique.Active.original
#print axioms HasseJump.Clique.Active.original
#check HasseJump.Clique.Active.suborder
#print axioms HasseJump.Clique.Active.suborder
#check HasseJump.Clique.Active.grid
#print axioms HasseJump.Clique.Active.grid
#check HasseJump.Clique.Active.sign
#print axioms HasseJump.Clique.Active.sign
#check HasseJump.Clique.Active.magnitude
#print axioms HasseJump.Clique.Active.magnitude
#check HasseJump.Clique.Active.reduce
#print axioms HasseJump.Clique.Active.reduce
#check HasseJump.Clique.Active.name
#print axioms HasseJump.Clique.Active.name
#check HasseJump.Clique.Active.name_val
#print axioms HasseJump.Clique.Active.name_val
#check HasseJump.Clique.Active.inj
#print axioms HasseJump.Clique.Active.inj
#check HasseJump.Clique.Active.rel
#print axioms HasseJump.Clique.Active.rel
#check HasseJump.Clique.Active.locate
#print axioms HasseJump.Clique.Active.locate
#check HasseJump.Clique.Active.included
#print axioms HasseJump.Clique.Active.included
#check HasseJump.Clique.Active.witness
#print axioms HasseJump.Clique.Active.witness
#check HasseJump.Clique.Active.size
#print axioms HasseJump.Clique.Active.size
#check HasseJump.Clique.Active.size_le_input
#print axioms HasseJump.Clique.Active.size_le_input
#check HasseJump.Clique.Active.grid_cell
#print axioms HasseJump.Clique.Active.grid_cell
#check HasseJump.Clique.Active.read_weight
#print axioms HasseJump.Clique.Active.read_weight
#check HasseJump.Clique.Active.weights
#print axioms HasseJump.Clique.Active.weights
#check HasseJump.Clique.Active.negative
#print axioms HasseJump.Clique.Active.negative
#check HasseJump.Clique.Active.supported
#print axioms HasseJump.Clique.Active.supported
#check HasseJump.Clique.Active.paid
#print axioms HasseJump.Clique.Active.paid
#check HasseJump.Clique.Active.down
#print axioms HasseJump.Clique.Active.down
#check HasseJump.Clique.Active.up
#print axioms HasseJump.Clique.Active.up
#check HasseJump.Clique.Active.opt
#print axioms HasseJump.Clique.Active.opt
#check HasseJump.Clique.Active.bijection
#print axioms HasseJump.Clique.Active.bijection
#check HasseJump.Clique.Active.count_eq
#print axioms HasseJump.Clique.Active.count_eq
#check HasseJump.Clique.Active.optimum_eq
#print axioms HasseJump.Clique.Active.optimum_eq
#check HasseJump.Clique.Active.readCell
#print axioms HasseJump.Clique.Active.readCell
#check HasseJump.Clique.Active.shrink
#print axioms HasseJump.Clique.Active.shrink
#check HasseJump.Clique.Active.restoreCell
#print axioms HasseJump.Clique.Active.restoreCell
#check HasseJump.Clique.Active.expand
#print axioms HasseJump.Clique.Active.expand
#check HasseJump.Clique.Active.addresses
#print axioms HasseJump.Clique.Active.addresses
#check HasseJump.Clique.Active.cell_eq
#print axioms HasseJump.Clique.Active.cell_eq
#check HasseJump.Clique.Active.shrink_eq
#print axioms HasseJump.Clique.Active.shrink_eq
#check HasseJump.Clique.Active.restore_eq
#print axioms HasseJump.Clique.Active.restore_eq
#check HasseJump.Clique.Active.expand_eq
#print axioms HasseJump.Clique.Active.expand_eq
#check HasseJump.Clique.Active.renameArc
#print axioms HasseJump.Clique.Active.renameArc
#check HasseJump.Clique.Active.renamePrefix
#print axioms HasseJump.Clique.Active.renamePrefix
#check HasseJump.Clique.Active.rename_accepts
#print axioms HasseJump.Clique.Active.rename_accepts
#check HasseJump.Clique.Active.transfer_count
#print axioms HasseJump.Clique.Active.transfer_count
#check HasseJump.Clique.Active.transfer_rank
#print axioms HasseJump.Clique.Active.transfer_rank
#check HasseJump.Clique.Active.transfer_unrank
#print axioms HasseJump.Clique.Active.transfer_unrank
#check HasseJump.Clique.Active.Packet
#print axioms HasseJump.Clique.Active.Packet
#check HasseJump.Clique.Active.build
#print axioms HasseJump.Clique.Active.build
#check HasseJump.Clique.Active.test
#print axioms HasseJump.Clique.Active.test
#check HasseJump.Clique.Active.recover
#print axioms HasseJump.Clique.Active.recover
#check HasseJump.Clique.Active.answer
#print axioms HasseJump.Clique.Active.answer
#check HasseJump.Clique.Active.deliver
#print axioms HasseJump.Clique.Active.deliver
#check HasseJump.Clique.Active.prefix_count
#print axioms HasseJump.Clique.Active.prefix_count
#check HasseJump.Clique.Active.total
#print axioms HasseJump.Clique.Active.total
#check HasseJump.Clique.Active.test_eq
#print axioms HasseJump.Clique.Active.test_eq
#check HasseJump.Clique.Active.reject
#print axioms HasseJump.Clique.Active.reject
#check HasseJump.Clique.Active.reject_index
#print axioms HasseJump.Clique.Active.reject_index
#check HasseJump.Clique.Active.round_trip
#print axioms HasseJump.Clique.Active.round_trip
#check HasseJump.Clique.Active.output_spec
#print axioms HasseJump.Clique.Active.output_spec
#check HasseJump.Clique.Active.pts_vertices
#print axioms HasseJump.Clique.Active.pts_vertices
#check HasseJump.Clique.Active.pts_usable
#print axioms HasseJump.Clique.Active.pts_usable
#check HasseJump.Clique.Active.pts_incident
#print axioms HasseJump.Clique.Active.pts_incident
#check HasseJump.Clique.Active.pts_endpoints
#print axioms HasseJump.Clique.Active.pts_endpoints
#check HasseJump.Clique.Active.pts_amount
#print axioms HasseJump.Clique.Active.pts_amount
#check HasseJump.Clique.Active.pts_choices
#print axioms HasseJump.Clique.Active.pts_choices
#check HasseJump.Clique.Active.pts_takeFirst
#print axioms HasseJump.Clique.Active.pts_takeFirst
#check HasseJump.Clique.Active.pts_retained
#print axioms HasseJump.Clique.Active.pts_retained
#check HasseJump.Clique.Active.pts_grid
#print axioms HasseJump.Clique.Active.pts_grid
#check HasseJump.Clique.Active.pts_suborder
#print axioms HasseJump.Clique.Active.pts_suborder
#check HasseJump.Clique.Active.pts_reduce
#print axioms HasseJump.Clique.Active.pts_reduce
#check HasseJump.Clique.Active.pts_readCell
#print axioms HasseJump.Clique.Active.pts_readCell
#check HasseJump.Clique.Active.pts_shrink
#print axioms HasseJump.Clique.Active.pts_shrink
#check HasseJump.Clique.Active.pts_restoreCell
#print axioms HasseJump.Clique.Active.pts_restoreCell
#check HasseJump.Clique.Active.pts_expand
#print axioms HasseJump.Clique.Active.pts_expand
#check HasseJump.Clique.Active.pts_test
#print axioms HasseJump.Clique.Active.pts_test
#check HasseJump.Clique.Active.pts_recover
#print axioms HasseJump.Clique.Active.pts_recover
#check HasseJump.Clique.Active.pts_answer
#print axioms HasseJump.Clique.Active.pts_answer
#check HasseJump.Clique.Active.Job
#print axioms HasseJump.Clique.Active.Job
#check HasseJump.Clique.Active.cost
#print axioms HasseJump.Clique.Active.cost
#check HasseJump.Clique.Active.deliver_cost
#print axioms HasseJump.Clique.Active.deliver_cost
#check HasseJump.Clique.Active.allowance
#print axioms HasseJump.Clique.Active.allowance
#check HasseJump.Clique.Active.width_le
#print axioms HasseJump.Clique.Active.width_le
#check HasseJump.Clique.Active.allowance_le
#print axioms HasseJump.Clique.Active.allowance_le
#check HasseJump.Clique.Active.byEndpoints
#print axioms HasseJump.Clique.Active.byEndpoints
#check HasseJump.Clique.Active.deliver_time
#print axioms HasseJump.Clique.Active.deliver_time
#check HasseJump.Clique.Active.deliver_fpt
#print axioms HasseJump.Clique.Active.deliver_fpt
#check HasseJump.Clique.Active.palette_time
#print axioms HasseJump.Clique.Active.palette_time

section ProfileSearchAudit
open HasseJump.Clique.Search.Profiles

example (p : Poset) :
    diversity p ≤ (quotient p).code.N ∧ (quotient p).code.N ≤ diversity p * 2 :=
  ⟨diversity_le p,classes_le p⟩

example (p : Poset) : Clique.Search.coverWidth (quotient p) = Clique.Search.coverWidth p :=
  width_eq false p

example (M : CostModel) (d : Bool) :
    ∃ t, M.Runs (discover d) t ∧ FPTBound byDiversity (fun p => t p + csize (discover d p)) :=
  discover_fpt M d

#eval show IO Unit from do
  let p := Frontier.Exact.Power.discrete 3
  unless Clique.Search.Profiles.roots p == [0] && labels p == [0,0,0] &&
      Clique.Search.Profiles.roots chainOrder == [0,1,2,3] &&
      (quotient (Frontier.Exact.Power.discrete 0)).code.N == 0 &&
      inflate p (1,1,[(1,0,0)]) == (1,3,[(1,0,0),(1,0,1),(1,0,2),(2,0,0),(2,0,0)]) do
    throw (IO.userError "profile representatives or right-associated expansion")

end ProfileSearchAudit

section ActiveSignedAudit
open HasseJump.Clique

example (x : CountProgram.Targets.Source) :
    (Active.reduce x).1.code.N ≤ Active.amount x + Active.amount x * Active.amount x ∧
    (Active.opt x).card = (Active.opt (Active.reduce x)).card :=
  ⟨Active.size x,Active.count_eq x⟩

example (x : CountProgram.Targets.Source) :
    Binary.value (Biclique.ask (Active.build x).2.2 []) = (Active.opt x).card :=
  Active.total x

example (M : CostModel) :
    ∃ t, M.Runs Active.deliver t ∧ FPTBound Active.byEndpoints
      (fun u => t u + csize (Active.deliver u)) := Active.deliver_fpt M

#eval show IO Unit from do
  let signs := List.replicate 4 (List.replicate 4 true)
  let mags := List.replicate 4 (List.replicate 4 [true])
  let x : CountProgram.Targets.Source := (chainOrder,signs,mags)
  let no := List.replicate 16 false
  let b : Biclique.Batch := ([[],[false]],[no,[],[true]],[[],[true],[false]])
  let a := (Active.deliver (x,b)).2
  unless Active.retained x == [] && Active.amount (chainOrder,signs,[]) == 4 &&
      a.1.map Binary.value == [1,0] && a.2.1.map Prod.fst == [true,false,false] &&
      a.2.2 == [(true,no,[0,1,2,3]),(false,[],[]),(true,no,[0,1,2,3])] do
    throw (IO.userError "negative chain, signed zero, or empty retained packet")
  let v := [false,true,false,false]
  let z := Active.expand 4 [1,3] v
  unless z == List.replicate 7 false ++ [true] ++ List.replicate 8 false &&
      Active.shrink 4 [1,3] z == v do
    throw (IO.userError "nonconsecutive retained coordinates")

end ActiveSignedAudit

section BicliqueBatchAudit
open HasseJump HasseJump.Clique HasseTreedepth Param

example (P : Poset) (h : Biclique.Thin (HasseAdj P.code.rel) 1) :
    treewidth (HasseAdj P.code.rel) ≤ 3 * Search.coverWidth P - 1 := by
  simpa only [Biclique.limit,Nat.mul_one] using Biclique.hasse P (by decide : 0 < 1) h

example (M : CostModel) : FPTComputable M Biclique.byWidth Biclique.run :=
  Biclique.signed_fpt M

example (P : Poset) (w : CountProgram.Targets.Weights) (i : Binary.Word)
    (h : (Biclique.family P w).card ≤ Binary.value i) :
    Biclique.seek (Biclique.pack (P,w)) i = (false,[],[]) :=
  Biclique.reject_index P w i h

#eval show IO Unit from do
  let p := HasseJump.Frontier.Exact.Power.discrete 0
  let b : Biclique.Batch := ([[],[true]],[[],[false]],[[],[true],[false,false]])
  let a := Biclique.run ((p,[],[]),b)
  unless a.1.map Binary.value == [1,0] &&
      a.2.1.map Prod.fst == [true,false] &&
      a.2.2 == [(true,[],[]),(false,[],[]),(true,[],[])] do
    throw (IO.userError "empty signed batch, matrix length or padded indices")

end BicliqueBatchAudit

section BoundaryWidthAudit
open HasseJump HasseJump.Frontier.Exact HasseTreedepth Param

example (P : Poset) (K : ℕ) :
    Slices.least P K = min (K+1) (treewidth (HasseAdj P.code.rel)) :=
  Slices.least_eq P K

example (P : Poset) (K d : ℕ) (h : Slices.region K d P) :
    (Slices.adaptive K d P).2.2.1 = treewidth (HasseAdj P.code.rel) :=
  Slices.region_exact h

example (A : Poset → Prop) :
    Power.Affordable treeModel A Slices.finalTable ↔ Slices.Covered A :=
  Slices.writer_iff A

#eval show IO Unit from do
  unless (Slices.rows 2 2).length == 7 && (Slices.keys (Power.discrete 1) 0).length == 16 &&
      Slices.limit 1 1 0 10 == 5 && Slices.limit 1 1 0 11 == 1 do
    throw (IO.userError "boundary words, repeated keys or adaptive threshold")

end BoundaryWidthAudit

#check HasseJump.AnchorOrder.Batch.reduceDigits
#print axioms HasseJump.AnchorOrder.Batch.reduceDigits
#check HasseJump.AnchorOrder.Batch.pts_reduceDigits
#print axioms HasseJump.AnchorOrder.Batch.pts_reduceDigits
#check HasseJump.AnchorOrder.Batch.finish_digits
#print axioms HasseJump.AnchorOrder.Batch.finish_digits
#check HasseJump.WeightedCNF.JumpReduction.withMail
#print axioms HasseJump.WeightedCNF.JumpReduction.withMail
#check HasseJump.WeightedCNF.JumpReduction.TotalMail
#print axioms HasseJump.WeightedCNF.JumpReduction.TotalMail
#check HasseJump.WeightedCNF.JumpReduction.total_of_bitPT
#print axioms HasseJump.WeightedCNF.JumpReduction.total_of_bitPT
#check HasseJump.WeightedCNF.JumpReduction.lift_mail
#print axioms HasseJump.WeightedCNF.JumpReduction.lift_mail
#check HasseJump.WeightedCNF.JumpReduction.pull_mail
#print axioms HasseJump.WeightedCNF.JumpReduction.pull_mail
#check HasseJump.WeightedCNF.JumpReduction.total_precompose
#print axioms HasseJump.WeightedCNF.JumpReduction.total_precompose
#check HasseJump.WeightedCNF.JumpReduction.TotalWord
#print axioms HasseJump.WeightedCNF.JumpReduction.TotalWord
#check HasseJump.WeightedCNF.JumpReduction.total_word
#print axioms HasseJump.WeightedCNF.JumpReduction.total_word
#check HasseJump.CountingPosition.Tape
#print axioms HasseJump.CountingPosition.Tape
#check HasseJump.CountingPosition.AddressRow
#print axioms HasseJump.CountingPosition.AddressRow
#check HasseJump.CountingPosition.addressRow
#print axioms HasseJump.CountingPosition.addressRow
#check HasseJump.CountingPosition.addresses
#print axioms HasseJump.CountingPosition.addresses
#check HasseJump.CountingPosition.sample
#print axioms HasseJump.CountingPosition.sample
#check HasseJump.CountingPosition.fillRow
#print axioms HasseJump.CountingPosition.fillRow
#check HasseJump.CountingPosition.fill
#print axioms HasseJump.CountingPosition.fill
#check HasseJump.CountingPosition.results
#print axioms HasseJump.CountingPosition.results
#check HasseJump.CountingPosition.tape
#print axioms HasseJump.CountingPosition.tape
#check HasseJump.CountingPosition.pts_addresses
#print axioms HasseJump.CountingPosition.pts_addresses
#check HasseJump.CountingPosition.fill_tape
#print axioms HasseJump.CountingPosition.fill_tape
#check HasseJump.CountingPosition.fill_size
#print axioms HasseJump.CountingPosition.fill_size
#check HasseJump.CountingPosition.sample_time
#print axioms HasseJump.CountingPosition.sample_time
#check HasseJump.CountingPosition.fillRow_time
#print axioms HasseJump.CountingPosition.fillRow_time
#check HasseJump.CountingPosition.fill_time
#print axioms HasseJump.CountingPosition.fill_time
#check HasseJump.WeightedCNF.JumpReduction.TapeCost
#print axioms HasseJump.WeightedCNF.JumpReduction.TapeCost
#check HasseJump.WeightedCNF.JumpReduction.tape_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.tape_cost
#check HasseJump.CountingPosition.strip
#print axioms HasseJump.CountingPosition.strip
#check HasseJump.CountingPosition.strip_time
#print axioms HasseJump.CountingPosition.strip_time
#check HasseJump.CountingPosition.strip_eq
#print axioms HasseJump.CountingPosition.strip_eq
#check HasseJump.WeightedCNF.JumpReduction.tape_size
#print axioms HasseJump.WeightedCNF.JumpReduction.tape_size
#check HasseJump.WeightedCNF.JumpReduction.tape_replies
#print axioms HasseJump.WeightedCNF.JumpReduction.tape_replies
#check HasseJump.WeightedCNF.JumpReduction.TapeRun
#print axioms HasseJump.WeightedCNF.JumpReduction.TapeRun
#check HasseJump.WeightedCNF.JumpReduction.tape_run
#print axioms HasseJump.WeightedCNF.JumpReduction.tape_run

section UntaggedTapeAudit
open HasseJump HasseJump.AnchorOrder HasseTreedepth Param

example (qs : List Batch.Tagged) (y : CountingPosition.Tape) :
    csize (CountingPosition.fill qs y) ≤ 4 * csize qs :=
  CountingPosition.fill_size qs y

example (qs : List Batch.Tagged) :
    CountingPosition.fill qs (CountingPosition.tape qs) =
      (qs.map CountingPosition.expand).map CountingPosition.reply :=
  CountingPosition.fill_tape qs

#eval show IO Unit from do
  let y : CountingPosition.Tape := [[],[false,true],[true]]
  unless CountingPosition.sample y (1,1) == 1 && CountingPosition.sample y (0,0) == 0 &&
      CountingPosition.sample y (3,0) == 0 && CountingPosition.sample y (2,1) == 0 do
    throw (IO.userError "bit addresses or default false")

end UntaggedTapeAudit

#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Line
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Line
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Block
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Block
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Config
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Config
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.blankKeys
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.blankKeys
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.atomLine
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.atomLine
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.copies
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.copies
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.products
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.products
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.emit
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.emit
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.config
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.config
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.cell
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.cell
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.literal
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.literal
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.evaluate
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.evaluate
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.step
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.step
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Realizes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Realizes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Realizes.read
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Realizes.read
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pack_realizes
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pack_realizes
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.product_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.product_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.copy_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.copy_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Packed
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Packed
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Packed.tail
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Packed.tail
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Packed.keep
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Packed.keep
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.evaluate_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.evaluate_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.step_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.step_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.scan
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.scan
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_copies
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_copies
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_products
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_products
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_emit
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_emit
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_cell
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_cell
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_literal
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_literal
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Job
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Job
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_evaluate
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_evaluate
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_step
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_step
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.extra
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.extra
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.step_size
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.step_size
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.run_size
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.run_size
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_run
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_run
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Program
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Program
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Packet
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Packet
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.env
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.env
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.prepare
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.prepare
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.width
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.width
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.root
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.root
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.View
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.View
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.view
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.view
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.read
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.read
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.ask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.ask
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.columns
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.columns
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.index
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.index
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.rank
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.rank
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.seek
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.seek
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.maximum
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.maximum
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.accept
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.accept
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.solve
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.solve
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.ask_length
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.ask_length
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.root_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.root_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.ask_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.ask_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.columns_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.columns_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.index_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.index_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.rank_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.rank_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.seek_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.seek_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.maximum_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.maximum_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.solve_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.solve_eq
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_prepare
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_prepare
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_width
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_width
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_view
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_view
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_read
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_read
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_columns
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_columns
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_ask
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_ask
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Walk
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Walk
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Request
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.Request
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_index
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_index
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_rank
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_rank
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_seek
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_seek
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_maximum
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_maximum
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_solve
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.pts_solve
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.byTape
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.byTape
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.build
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.build
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.build_time
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.build_time
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.batch
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.batch
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.answer
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.answer
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.batch_time
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.batch_time
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.all_batches
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.all_batches
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.histogram
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.histogram
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.indices
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.indices
#check HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.answers_eq
#print axioms HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates.answers_eq

section GatePacketAudit
open HasseJump.Clique.Verifier.Sparse.Dense.Reader HasseTreedepth Param

example (M : CostModel) :
    ∃ t, M.Runs Gates.build t ∧ FPTBound Gates.byTape (fun x => t x + csize (Gates.build x)) :=
  Gates.build_time M

example (q : Arg) (w : HasseJump.Binary.Word) (js : List ℕ) :
    Gates.columns (Gates.prepare q,w,js) = columns (q,w,js) :=
  Gates.columns_eq q w js

example (M : CostModel) :
    FPTComputable M (byPalette (List HasseJump.Binary.Word)) (Gates.answer Gates.solve) :=
  (Gates.all_batches M).2.2.2

#eval show IO Unit from do
  let k : Key := (0,1)
  let c : Gates.Config := (([k,k],1),3,[true,false])
  let r : Sheet := [(k,[true]),(k,[true])]
  let a : Gates.Block := (2,[(k,(k,k),[true],[false]),(k,(k,k),[true],[true])])
  let s := Gates.step c (0,[r,r]) a
  unless Gates.evaluate c (0,[r]) a == [] && s.1 == 2 &&
      s.2 == [[(k,[true,false,false]),(k,[true,false,false])]] do
    throw (IO.userError "underflow, panel offsets or repeated grid keys")

end GatePacketAudit

section ComponentWidthAudit
open HasseJump.Frontier.Exact HasseTreedepth Param

example (M : CostModel) (n : ℕ) :
    Power.FPTOn M (fun P => ∃ i, P = Active.matching i) Blocks.finalTable ∧
      (Blocks.finalTable (Active.matching n)).length ≤ 20*n+1 :=
  ⟨Blocks.matching_writer M,Blocks.matching_bound n⟩

example (P : Poset) :
    (Blocks.bestTape P).1 = HasseJump.treewidth (HasseAdj P.code.rel) ∧
      (Blocks.bestTape P).2.length = 2*P.code.N+1 :=
  ⟨Blocks.least_eq P,(Blocks.bestTape_spec P).2.1⟩

#eval show IO Unit from do
  let p := Power.discrete 3
  unless (Blocks.keys (Power.discrete 0)).length == 1 &&
      Blocks.largest p == 1 && (Blocks.finalTable p).length == 13 &&
      (Blocks.bestTape p).1 == 0 && (Blocks.bestTape p).2.length == 7 do
    throw (IO.userError "component keys, empty suffix or width on isolated vertices")

example (d n : ℕ) :
    Blocks.guarded d (Active.matching n) = Blocks.joint (Active.matching n) :=
  Blocks.matching_exact d n

end ComponentWidthAudit

section PositionAudit
open HasseJump HasseJump.AnchorOrder HasseTreedepth Param

example (M : CostModel) :
    FPT M (CountingPosition.problem fours countFour) ↔ FPTComputable M fours countFour :=
  CountingPosition.four_iff

example (qs : List Batch.Tagged) :
    csize ((qs.map CountingPosition.expand).map CountingPosition.reply) ≤ 4 * csize qs :=
  CountingPosition.replies_le qs

#eval show IO Unit from do
  unless ((List.range 7).map fun i => digit 2 18 i) == [0,1,0,0,1,0,0] &&
      CountingPosition.lookupSize ([1,0,1],2^100) == 104 do
    throw (IO.userError "zero padding or binary index size")

end PositionAudit

section GeneratedPaletteAudit
open HasseJump.Clique.Verifier.Sparse HasseTreedepth Param

example (M : CostModel) : ∃ t, M.Runs Dense.Reader.generate t :=
  Dense.Reader.Wire.generate_runs M

example (M : CostModel) :
    FPTComputable M (Dense.Reader.byPalette HasseJump.Binary.Word)
      (Dense.Reader.supplied Dense.Reader.generate Dense.Reader.solve) :=
  (Dense.Reader.Wire.uniform_queries M).2.2.2

open HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire in
#eval show IO Unit from do
  let xs : List Mask := [[],[(0,1)],[(1,0)]]
  let a := initData (some (0,false,true))
  let b := initData (some (1,true,false))
  let c := forkData 2 [(0,1)] [] a b
  unless (masks 2).length == 16 && locate sameMask 2 xs [(2,3),(0,1)] == 1 &&
      locate sameMask 2 xs [(0,0)] == 3 && c.2 && !(endBit a) &&
      !(endBit c) && endBit (changeData true (2,0,1) c) do
    throw (IO.userError "decoded addresses, open slots or a selected pair before and after linking")

end GeneratedPaletteAudit

section PaletteReaderAudit
open HasseJump.Clique.Verifier.Sparse HasseTreedepth Param

example {k : ℕ} [NeZero k] (q : Dense.Input k) (i : HasseJump.Binary.Word) :
    Dense.Reader.solve ((Dense.Reader.generate k,Dense.Reader.data q),i) = Dense.solve (q,i) :=
  Dense.Reader.solve_eq (Dense.Reader.generate_good k) q i

example (M : CostModel) {t : ℕ → ℕ} (h : M.Runs Dense.Reader.generate t) :
    FPTComputable M (Dense.Reader.byPalette HasseJump.Binary.Word)
      (Dense.Reader.supplied Dense.Reader.generate Dense.Reader.solve) :=
  (Dense.Reader.queries_fpt h).2.2.2

#eval show IO Unit from do
  let b : Dense.Reader.Book :=
    ((([0,1],[0]),1,[false,true]),([[[0,1],[1,0]]],[[[true]]]),([],[]),[[[[1]]]])
  unless (Dense.Reader.Domain.subsets [0,1,2]).length == 8 &&
      Dense.Reader.flag b 0 (false,true) == 1 && Dense.Reader.bit b 0 0 0 &&
      !(Dense.Reader.bit b 0 0 1) && Dense.Reader.unite b 0 0 0 0 == 1 &&
      Dense.Reader.unite b 42 0 0 0 == 0 do
    throw (IO.userError "palette lookup and out-of-range defaults")

end PaletteReaderAudit

section TapeOnlyAudit
open HasseJump.Clique HasseJump.Clique.Verifier HasseTreedepth Param
example (M : CostModel) :
    PTS M (Sparse.Dense.solve (k := 1)) := Sparse.Dense.pts_solve

example {n : ℕ} {t : Term (Fin n) (Fin 2)} (h : Slots.Syntax.Shortcut.Valid t) :
    Sparse.Dense.accept (Sparse.Dense.input (List.finRange 2) t) [false,false] = true := by
  have all : ∀ i : Fin 2, i ∈ List.finRange 2 := by simp
  exact (Sparse.Dense.accept_iff all h [false,false]).mpr (Sparse.Dense.zero_valid all h)
end TapeOnlyAudit

section DenseTapeAudit
open HasseJump.Clique HasseJump.Clique.Verifier HasseTreedepth Param

example (M : CostModel) : PTS M (Sparse.Dense.optimal (k := 2)) :=
  (Sparse.Dense.fixed_palette M 2).2.2.2

example {n : ℕ} {t : Term (Fin n) (Fin 1)} (ok : t.Valid) (full : ∀ x, x ∈ t.verts) :
    Sparse.Dense.ask (Sparse.Dense.input [0,0] t) 0 =
      Sparse.Circuit.ask (Sparse.Circuit.prepare [0,0] t) 0 :=
  Sparse.Dense.ask_eq (fun i => by simp [Subsingleton.elim i (0 : Fin 1)]) ok full 0

#eval show IO Unit from do
  let xs : Sparse.Dense.Entries ℕ := [(1,[true,true]),(1,[true]),(2,[false,true])]
  unless Sparse.Dense.pack 2 [0,1,2] xs ==
      [(0,[false,false]),(1,[false,false]),(2,[false,true])] do
    throw (IO.userError "unused row or modular cancellation")
  unless Sparse.Dense.pack 3 [1] xs == [(1,[false,false,true])] do
    throw (IO.userError "lost a duplicate contribution")
  let ys : Sparse.Dense.Entries ℕ := [(0,[true,true])]
  unless Sparse.Dense.pack 3 [(1,0)] (Sparse.Dense.cross 3 xs ys) ==
      [((1,0),[false,false,true])] do throw (IO.userError "product modulo eight")
  unless Sparse.Dense.collect 0 xs (fun _ => true) == [] do
    throw (IO.userError "zero precision")

end DenseTapeAudit


private def chainOrderIn : OrderIn :=
  ⟨(chainOrder, mapS Fin.val pathSched4), pathParent4, pathSched4, isSched_path4, rfl, by
    intro i j hij
    apply hcomp_chain4 i j
    apply (coversB_eq_true ((· < ·) : Fin 4 → Fin 4 → Prop)).mpr
    rw [coversB_eq_true] at hij
    change Covers (fun a b : Fin 4 => decide (a < b) = true) i j at hij
    simpa only [decide_eq_true_eq] using hij⟩

private def emptyOrderIn : OrderIn :=
  ⟨(⟨PosetCode.empty, PosetCode.isPoset_empty⟩, []), fun _ => none, [],
    ⟨by simp, by simp, fun x => Fin.elim0 x, by simp⟩, rfl, fun x => Fin.elim0 x⟩

#eval show IO Unit from do
  let data : ForestSchedule.Data := ([0,0,0,0], [[false]], [0])
  let made := ForestSchedule.build data
  unless made.1 = [0,1,2,3] ∧ Certificate.test (chainOrder.code,made) do
    throw (IO.userError "single bag schedule")
  unless Binary.vertices (emptyOrderIn, []) = [] do throw (IO.userError "empty list")
  unless Binary.vertices (chainOrderIn, []) = [0,1,2,3] do throw (IO.userError "chain list")
  let cert := Certificate.encode pathParent4
  unless Certificate.test (chainOrder.code, cert, chainOrderIn.val.2) do
    throw (IO.userError "coded validation")
  if Certificate.test (chainOrder.code, cert, chainOrderIn.val.2.reverse) then
    throw (IO.userError "reversed certificate")
  let forkCode : PosetCode := ⟨3, fun i j => decide (vLt i j)⟩
  unless Refinement.finish forkCode [false,false,true] = [0,2,1] do
    throw (IO.userError "fork list")
  let lt := fun i j : Fin 3 => i < j
  let w := fun e : Fin 3 × Fin 3 => if e.1 = 0 then 13 else 5
  let u := weightedWitness lt w [2, 1, 0]
  unless u = [0, 1, 2] ∧ bumpWeight lt w u = 18 do throw (IO.userError "weighted chain")
  unless weightedRun w allStates (coversB lt) 0 pathSched3 = 18 do throw (IO.userError "weighted DP")
  let bits := fun e : Fin 3 × Fin 3 => if e.2 = 2 then [true,true,true,false,true] else []
  let vs : List (Fin 3) := [0,1,2]
  unless Binary.recover bits vLt (vs.product vs) 0 rootSched3 =
      [false,false,true,false,false,false,false,false,false] do
    throw (IO.userError "binary fork incidence vector")
  unless Binary.value (Binary.add [true,true,true] [true]) = 8 do
    throw (IO.userError "binary carry")
  let fork := fun e : Fin 3 × Fin 3 => if e.2 = 2 then 23 else 0
  unless weightedRun fork allStates (coversB vLt) 0 rootSched3 = 23 do throw (IO.userError "weighted fork")
  let R := recoverBumps fork vLt [0, 1, 2] 0 rootSched3
  unless R 0 2 && !R 0 1 do throw (IO.userError "decoded fork")
  unless optimalTest vLt fork 0 rootSched3 R do throw (IO.userError "optimal membership")
  if meetsAll vLt 0 rootSched3 (coversB vLt) then throw (IO.userError "incompatible fork")
  unless doubleList [0, 3] = [0, 1, 6, 7] do throw (IO.userError "deletion list")
  unless runAutomatic chainOrder = 3 do throw (IO.userError "automatic chain")
  unless validate pathParent4 pathSched4 (coversB ((· < ·) : Fin 4 → Fin 4 → Prop)) do
    throw (IO.userError "rejected valid schedule")
  if validate pathParent4 pathSched4.reverse (coversB ((· < ·) : Fin 4 → Fin 4 → Prop)) then
    throw (IO.userError "accepted reversed schedule")
  let tests := [fun x : Bool => x]
  unless decisionRank tests univ true = 1 ∧ decisionUnrank tests univ 0 = {false} do
    throw (IO.userError "conditioned decisions")
  IO.println "weighted chain 18, fork 23 decoded, automatic chain 3, valid accepted, reversed rejected, ranks 0/1"

#eval show IO Unit from do
  unless coverRows chainOrder.code = rows4 do throw (IO.userError "computed cover rows")
  unless runOrder chainOrderIn = 3 do throw (IO.userError "order matrix of four-chain")
  unless runOrder emptyOrderIn = 0 do throw (IO.userError "empty order")
  IO.println "order matrices with covers computed: four-chain 3, empty 0"


#eval show IO Unit from do
  let v := runSched fourChainIn
  unless v = 3 do throw (IO.userError s!"coded programme on the four-chain: {v}")
  unless depth fourChainIn.1 = 3 do throw (IO.userError "depth of the four-chain schedule")
  unless powF 3 4 = 81 do throw (IO.userError "powF 3 4")
  unless (allStates 3).length = 832 do throw (IO.userError "states on three positions")
  unless (allStates 3).length ≤ 3 ^ 3 * 4 ^ 3 do throw (IO.userError "state bound on three positions")
  IO.println s!"coded programme, universes computed, on the four-chain: {v} (depth {depth fourChainIn.1}); states 3: {(allStates 3).length} ≤ {3 ^ 3 * 4 ^ 3}; powF 3 4 = {powF 3 4}"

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

#check HasseJump.Frontier.Exact.Completion.joinPair
#print axioms HasseJump.Frontier.Exact.Completion.joinPair
#check HasseJump.Frontier.Exact.Completion.Inside
#print axioms HasseJump.Frontier.Exact.Completion.Inside
#check HasseJump.Frontier.Exact.Completion.restrictWidth
#print axioms HasseJump.Frontier.Exact.Completion.restrictWidth
#check HasseJump.Frontier.Exact.Completion.fill
#print axioms HasseJump.Frontier.Exact.Completion.fill
#check HasseJump.Frontier.Exact.Completion.Decides
#print axioms HasseJump.Frontier.Exact.Completion.Decides
#check HasseJump.Frontier.Exact.Completion.Sealed
#print axioms HasseJump.Frontier.Exact.Completion.Sealed
#check HasseJump.Frontier.Exact.Completion.scan
#print axioms HasseJump.Frontier.Exact.Completion.scan
#check HasseJump.Frontier.Exact.Completion.fill_spec
#print axioms HasseJump.Frontier.Exact.Completion.fill_spec
#check HasseJump.Frontier.Exact.Completion.Sealed.adj
#print axioms HasseJump.Frontier.Exact.Completion.Sealed.adj
#check HasseJump.Frontier.Exact.Completion.CliqueOn
#print axioms HasseJump.Frontier.Exact.Completion.CliqueOn
#check HasseJump.Frontier.Exact.Completion.lowest
#print axioms HasseJump.Frontier.Exact.Completion.lowest
#check HasseJump.Frontier.Exact.Completion.clique_size
#print axioms HasseJump.Frontier.Exact.Completion.clique_size
#check HasseJump.Frontier.Exact.Completion.entrance
#print axioms HasseJump.Frontier.Exact.Completion.entrance
#check HasseJump.Frontier.Exact.Completion.contacts
#print axioms HasseJump.Frontier.Exact.Completion.contacts
#check HasseJump.Frontier.Exact.Completion.choices
#print axioms HasseJump.Frontier.Exact.Completion.choices
#check HasseJump.Frontier.Exact.Completion.component
#print axioms HasseJump.Frontier.Exact.Completion.component
#check HasseJump.Frontier.Exact.Completion.available
#print axioms HasseJump.Frontier.Exact.Completion.available
#check HasseJump.Frontier.Exact.Completion.step
#print axioms HasseJump.Frontier.Exact.Completion.step
#check HasseJump.Frontier.Exact.Completion.tree
#print axioms HasseJump.Frontier.Exact.Completion.tree
#check HasseJump.Frontier.Exact.Completion.tree_spec
#print axioms HasseJump.Frontier.Exact.Completion.tree_spec
#check HasseJump.Frontier.Exact.Completion.extract
#print axioms HasseJump.Frontier.Exact.Completion.extract
#check HasseJump.Frontier.Exact.Completion.base
#print axioms HasseJump.Frontier.Exact.Completion.base
#check HasseJump.Frontier.Exact.Completion.missing
#print axioms HasseJump.Frontier.Exact.Completion.missing
#check HasseJump.Frontier.Exact.Completion.covers
#print axioms HasseJump.Frontier.Exact.Completion.covers
#check HasseJump.Frontier.Exact.Completion.attempts
#print axioms HasseJump.Frontier.Exact.Completion.attempts
#check HasseJump.Frontier.Exact.Completion.base_width
#print axioms HasseJump.Frontier.Exact.Completion.base_width
#check HasseJump.Frontier.Exact.Completion.Service
#print axioms HasseJump.Frontier.Exact.Completion.Service
#check HasseJump.Frontier.Exact.Completion.budget
#print axioms HasseJump.Frontier.Exact.Completion.budget
#check HasseJump.Frontier.Exact.Completion.output
#print axioms HasseJump.Frontier.Exact.Completion.output
#check HasseJump.Frontier.Exact.Completion.budget_eq
#print axioms HasseJump.Frontier.Exact.Completion.budget_eq
#check HasseJump.Frontier.Exact.Completion.output_at
#print axioms HasseJump.Frontier.Exact.Completion.output_at
#check HasseJump.Frontier.Exact.Completion.output_spec
#print axioms HasseJump.Frontier.Exact.Completion.output_spec

#check HasseJump.next_map
#print axioms HasseJump.next_map

section CompressionAudit
open HasseJump HasseTreedepth Param

example (P : Poset) (low : P.code.height ≤ 2) :
    PairProjection.test P.code = true ↔ KnownPairs P.code :=
  PairProjection.test_iff low

example (y : AnchorOrder.Four) :
    AnchorOrder.countFour y = PairProjection.countStars (PairProjection.compress y) ∧
      PairProjection.stars.param (PairProjection.compress y) ≤ AnchorOrder.fours.param y :=
  ⟨PairProjection.count_compress y,PairProjection.param_compress y⟩

example (M : CostModel) (h : FPTComputable M AnchorOrder.fours AnchorOrder.countFour) :
    FPTComputable M PairProjection.stars PairProjection.countStars :=
  PairProjection.equivalent.mp h

#eval show IO Unit from do
  let chain : PosetCode := ⟨6,fun i j =>
    decide (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ (j.val = i.val+1 ∨ j.val = i.val+3))⟩
  let cycle : PosetCode := ⟨4,fun i j => decide (i.val % 2 = 0 ∧ j.val % 2 = 1)⟩
  let odd : PosetCode := ⟨1,fun _ _ => false⟩
  let empty : PosetCode := ⟨0,fun _ _ => false⟩
  unless PairProjection.test chain && !(PairProjection.bit chain 0 2) &&
      (PairProjection.code chain).N == 3 &&
      HasseJump.entry (HasseTreedepth.Param.rowsOf (PairProjection.code chain).lt) 0 2 &&
      !PairProjection.test cycle && !PairProjection.test odd && PairProjection.test empty &&
      PairProjection.owners [2,0,3,5,4] == [0,1,2] do
    throw (IO.userError "pair projection, strict closure or deletion owners")

end CompressionAudit

#check HasseJump.PairProjection.generators
#print axioms HasseJump.PairProjection.generators
#check HasseJump.PairProjection.lift_count
#print axioms HasseJump.PairProjection.lift_count
#check HasseJump.PairProjection.consecutive
#print axioms HasseJump.PairProjection.consecutive
#check HasseJump.PairProjection.bit
#print axioms HasseJump.PairProjection.bit
#check HasseJump.PairProjection.code
#print axioms HasseJump.PairProjection.code
#check HasseJump.PairProjection.pts_code
#print axioms HasseJump.PairProjection.pts_code
#check HasseJump.PairProjection.Half
#print axioms HasseJump.PairProjection.Half
#check HasseJump.PairProjection.arc
#print axioms HasseJump.PairProjection.arc
#check HasseJump.PairProjection.reach
#print axioms HasseJump.PairProjection.reach
#check HasseJump.PairProjection.cover_arc
#print axioms HasseJump.PairProjection.cover_arc
#check HasseJump.PairProjection.EvenSize
#print axioms HasseJump.PairProjection.EvenSize
#check HasseJump.PairProjection.label
#print axioms HasseJump.PairProjection.label
#check HasseJump.PairProjection.arc_iff
#print axioms HasseJump.PairProjection.arc_iff
#check HasseJump.PairProjection.Private
#print axioms HasseJump.PairProjection.Private
#check HasseJump.PairProjection.ranked
#print axioms HasseJump.PairProjection.ranked
#check HasseJump.PairProjection.shallow
#print axioms HasseJump.PairProjection.shallow
#check HasseJump.PairProjection.relabel
#print axioms HasseJump.PairProjection.relabel
#check HasseJump.PairProjection.recognize
#print axioms HasseJump.PairProjection.recognize
#check HasseJump.PairProjection.project
#print axioms HasseJump.PairProjection.project
#check HasseJump.PairProjection.checkRow
#print axioms HasseJump.PairProjection.checkRow
#check HasseJump.PairProjection.test
#print axioms HasseJump.PairProjection.test
#check HasseJump.PairProjection.pts_test
#print axioms HasseJump.PairProjection.pts_test
#check HasseJump.PairProjection.test_iff
#print axioms HasseJump.PairProjection.test_iff
#check HasseJump.PairProjection.delta
#print axioms HasseJump.PairProjection.delta
#check HasseJump.PairProjection.potential
#print axioms HasseJump.PairProjection.potential
#check HasseJump.PairProjection.no_five
#print axioms HasseJump.PairProjection.no_five
#check HasseJump.PairProjection.Fan
#print axioms HasseJump.PairProjection.Fan
#check HasseJump.PairProjection.Move
#print axioms HasseJump.PairProjection.Move
#check HasseJump.PairProjection.destination
#print axioms HasseJump.PairProjection.destination
#check HasseJump.PairProjection.uniform_stars
#print axioms HasseJump.PairProjection.uniform_stars
#check HasseJump.PairProjection.project_stars
#print axioms HasseJump.PairProjection.project_stars
#check HasseJump.PairProjection.owners
#print axioms HasseJump.PairProjection.owners
#check HasseJump.PairProjection.owners_length
#print axioms HasseJump.PairProjection.owners_length
#check HasseJump.PairProjection.pts_owners
#print axioms HasseJump.PairProjection.pts_owners
#check HasseJump.PairProjection.owners_valid
#print axioms HasseJump.PairProjection.owners_valid
#check HasseJump.PairProjection.copy_edges
#print axioms HasseJump.PairProjection.copy_edges
#check HasseJump.PairProjection.deletion
#print axioms HasseJump.PairProjection.deletion
#check HasseJump.PairProjection.Uniform
#print axioms HasseJump.PairProjection.Uniform
#check HasseJump.PairProjection.stars
#print axioms HasseJump.PairProjection.stars
#check HasseJump.PairProjection.countStars
#print axioms HasseJump.PairProjection.countStars
#check HasseJump.PairProjection.compress
#print axioms HasseJump.PairProjection.compress
#check HasseJump.PairProjection.count_compress
#print axioms HasseJump.PairProjection.count_compress
#check HasseJump.PairProjection.size_compress
#print axioms HasseJump.PairProjection.size_compress
#check HasseJump.PairProjection.param_compress
#print axioms HasseJump.PairProjection.param_compress
#check HasseJump.PairProjection.pts_compress
#print axioms HasseJump.PairProjection.pts_compress
#check HasseJump.PairProjection.expand
#print axioms HasseJump.PairProjection.expand
#check HasseJump.PairProjection.pts_expand
#print axioms HasseJump.PairProjection.pts_expand
#check HasseJump.PairProjection.big
#print axioms HasseJump.PairProjection.big
#check HasseJump.PairProjection.small
#print axioms HasseJump.PairProjection.small
#check HasseJump.PairProjection.down
#print axioms HasseJump.PairProjection.down
#check HasseJump.PairProjection.up
#print axioms HasseJump.PairProjection.up
#check HasseJump.PairProjection.equivalent
#print axioms HasseJump.PairProjection.equivalent

#check HasseJump.Frontier.contract_width
#print axioms HasseJump.Frontier.contract_width
#check HasseJump.Frontier.contract_stars
#print axioms HasseJump.Frontier.contract_stars
#check HasseJump.Frontier.Exact.Incidence.Points
#print axioms HasseJump.Frontier.Exact.Incidence.Points
#check HasseJump.Frontier.Exact.Incidence.endpoint
#print axioms HasseJump.Frontier.Exact.Incidence.endpoint
#check HasseJump.Frontier.Exact.Incidence.lt
#print axioms HasseJump.Frontier.Exact.Incidence.lt
#check HasseJump.Frontier.Exact.Incidence.flat
#print axioms HasseJump.Frontier.Exact.Incidence.flat
#check HasseJump.Frontier.Exact.Incidence.height
#print axioms HasseJump.Frontier.Exact.Incidence.height
#check HasseJump.Frontier.Exact.Incidence.link
#print axioms HasseJump.Frontier.Exact.Incidence.link
#check HasseJump.Frontier.Exact.Incidence.reflect
#print axioms HasseJump.Frontier.Exact.Incidence.reflect
#check HasseJump.Frontier.Exact.Incidence.preserve
#print axioms HasseJump.Frontier.Exact.Incidence.preserve
#check HasseJump.Frontier.Exact.Incidence.iff_width
#print axioms HasseJump.Frontier.Exact.Incidence.iff_width

#check HasseJump.PairProjection.width
#print axioms HasseJump.PairProjection.width

#check HasseJump.Frontier.Exact.Completion.trial
#print axioms HasseJump.Frontier.Exact.Completion.trial
#check HasseJump.Frontier.Exact.Completion.Reliable
#print axioms HasseJump.Frontier.Exact.Completion.Reliable
#check HasseJump.Frontier.Exact.Completion.limited
#print axioms HasseJump.Frontier.Exact.Completion.limited
#check HasseJump.Frontier.Exact.Incidence.number
#print axioms HasseJump.Frontier.Exact.Incidence.number
#check HasseJump.Frontier.Exact.Incidence.matrix
#print axioms HasseJump.Frontier.Exact.Incidence.matrix
#check HasseJump.Frontier.Exact.Incidence.read
#print axioms HasseJump.Frontier.Exact.Incidence.read
#check HasseJump.Frontier.Exact.Incidence.query
#print axioms HasseJump.Frontier.Exact.Incidence.query
#check HasseJump.Frontier.Exact.Incidence.size
#print axioms HasseJump.Frontier.Exact.Incidence.size
#check HasseJump.Frontier.Exact.Incidence.short
#print axioms HasseJump.Frontier.Exact.Incidence.short
#check HasseJump.Frontier.Exact.Incidence.query_iff
#print axioms HasseJump.Frontier.Exact.Incidence.query_iff
#check HasseJump.Frontier.Exact.Incidence.Oracle
#print axioms HasseJump.Frontier.Exact.Incidence.Oracle
#check HasseJump.Frontier.Exact.Incidence.service
#print axioms HasseJump.Frontier.Exact.Incidence.service
#check HasseJump.Frontier.Exact.Incidence.solve
#print axioms HasseJump.Frontier.Exact.Incidence.solve
#check HasseJump.Frontier.Exact.Incidence.Answers
#print axioms HasseJump.Frontier.Exact.Incidence.Answers
#check HasseJump.Frontier.Exact.Incidence.usable
#print axioms HasseJump.Frontier.Exact.Incidence.usable
#check HasseJump.Frontier.Exact.Incidence.locate
#print axioms HasseJump.Frontier.Exact.Incidence.locate
#check HasseJump.Frontier.Exact.Incidence.solve_spec
#print axioms HasseJump.Frontier.Exact.Incidence.solve_spec

#check HasseJump.Frontier.Exact.Incidence.decision
#print axioms HasseJump.Frontier.Exact.Incidence.decision
#check HasseJump.Frontier.Exact.Incidence.answers
#print axioms HasseJump.Frontier.Exact.Incidence.answers
section WidthDecisionAudit
open HasseJump HasseTreedepth Param HasseJump.Frontier.Exact
open HasseJump.Frontier.Transfer.Traversal (verdict)

example (P : Poset) (d : Incidence.Oracle)
    (ok : Incidence.Answers d P.code.N (treewidth (HasseAdj P.code.rel))) :
    verdict P (Incidence.solve P d) = (true,true) := (Incidence.solve_spec (P := P) ok).1

example (P : Poset) :
    (Incidence.solve P Incidence.decision).2.2.1 = treewidth (HasseAdj P.code.rel) := (Incidence.example_report P).2.1

example (P : Poset) (d : Incidence.Oracle)
    (h : ∀ q ∈ Incidence.transcript P d, d q.1 q.2 = Incidence.decision q.1 q.2) :
    ∀ q ∈ Incidence.transcript P d,
      Incidence.Allowed P.code.N (treewidth (HasseAdj P.code.rel)) q :=
  (Incidence.local_spec P d h).2.2.2.2

end WidthDecisionAudit

#check HasseJump.Frontier.Exact.Incidence.example_report
#print axioms HasseJump.Frontier.Exact.Incidence.example_report

#check HasseJump.Frontier.Exact.Completion.trials
#print axioms HasseJump.Frontier.Exact.Completion.trials
#check HasseJump.Frontier.Exact.Completion.trials_length
#print axioms HasseJump.Frontier.Exact.Completion.trials_length
#check HasseJump.Frontier.Exact.Completion.replay
#print axioms HasseJump.Frontier.Exact.Completion.replay
#check HasseJump.Frontier.Exact.Completion.trials_fit
#print axioms HasseJump.Frontier.Exact.Completion.trials_fit
#check HasseJump.Frontier.Exact.Incidence.Request
#print axioms HasseJump.Frontier.Exact.Incidence.Request
#check HasseJump.Frontier.Exact.Incidence.record
#print axioms HasseJump.Frontier.Exact.Incidence.record
#check HasseJump.Frontier.Exact.Incidence.transcript
#print axioms HasseJump.Frontier.Exact.Incidence.transcript
#check HasseJump.Frontier.Exact.Incidence.same_report
#print axioms HasseJump.Frontier.Exact.Incidence.same_report
#check HasseJump.Frontier.Exact.Incidence.Allowed
#print axioms HasseJump.Frontier.Exact.Incidence.Allowed
#check HasseJump.Frontier.Exact.Incidence.calls
#print axioms HasseJump.Frontier.Exact.Incidence.calls
#check HasseJump.Frontier.Exact.Incidence.local_spec
#print axioms HasseJump.Frontier.Exact.Incidence.local_spec

#check HasseJump.Clique.Search.Probe.Elim.Sheet
#print axioms HasseJump.Clique.Search.Probe.Elim.Sheet
#check HasseJump.Clique.Search.Probe.Elim.vector
#print axioms HasseJump.Clique.Search.Probe.Elim.vector
#check HasseJump.Clique.Search.Probe.Elim.pivot
#print axioms HasseJump.Clique.Search.Probe.Elim.pivot
#check HasseJump.Clique.Search.Probe.Elim.clearRow
#print axioms HasseJump.Clique.Search.Probe.Elim.clearRow
#check HasseJump.Clique.Search.Probe.Elim.step
#print axioms HasseJump.Clique.Search.Probe.Elim.step
#check HasseJump.Clique.Search.Probe.Elim.hull
#print axioms HasseJump.Clique.Search.Probe.Elim.hull
#check HasseJump.Clique.Search.Probe.Elim.Inside
#print axioms HasseJump.Clique.Search.Probe.Elim.Inside
#check HasseJump.Clique.Search.Probe.Elim.pivot_spec
#print axioms HasseJump.Clique.Search.Probe.Elim.pivot_spec
#check HasseJump.Clique.Search.Probe.Elim.vector_clear
#print axioms HasseJump.Clique.Search.Probe.Elim.vector_clear
#check HasseJump.Clique.Search.Probe.Elim.pivot_mem
#print axioms HasseJump.Clique.Search.Probe.Elim.pivot_mem
#check HasseJump.Clique.Search.Probe.Elim.step_le
#print axioms HasseJump.Clique.Search.Probe.Elim.step_le
#check HasseJump.Clique.Search.Probe.Elim.step_iff
#print axioms HasseJump.Clique.Search.Probe.Elim.step_iff
#check HasseJump.Clique.Search.Probe.Elim.step_zero
#print axioms HasseJump.Clique.Search.Probe.Elim.step_zero
#check HasseJump.Clique.Search.Probe.Elim.scan_spec
#print axioms HasseJump.Clique.Search.Probe.Elim.scan_spec
#check HasseJump.Clique.Search.Probe.Elim.run
#print axioms HasseJump.Clique.Search.Probe.Elim.run
#check HasseJump.Clique.Search.Probe.Elim.run_iff
#print axioms HasseJump.Clique.Search.Probe.Elim.run_iff
#check HasseJump.Clique.Search.Probe.Elim.contains
#print axioms HasseJump.Clique.Search.Probe.Elim.contains
#check HasseJump.Clique.Search.Probe.Elim.contains_iff
#print axioms HasseJump.Clique.Search.Probe.Elim.contains_iff
#check HasseJump.Clique.Search.Probe.Elim.budget
#print axioms HasseJump.Clique.Search.Probe.Elim.budget
#check HasseJump.Clique.Search.Probe.Elim.scan_size
#print axioms HasseJump.Clique.Search.Probe.Elim.scan_size
#check HasseJump.Clique.Search.Probe.Elim.pts_run
#print axioms HasseJump.Clique.Search.Probe.Elim.pts_run
#check HasseJump.Clique.Search.Probe.Elim.pts_contains
#print axioms HasseJump.Clique.Search.Probe.Elim.pts_contains
#check HasseJump.Clique.Search.Probe.Table.Tag
#print axioms HasseJump.Clique.Search.Probe.Table.Tag
#check HasseJump.Clique.Search.Probe.Table.Bank
#print axioms HasseJump.Clique.Search.Probe.Table.Bank
#check HasseJump.Clique.Search.Probe.Table.Tickets
#print axioms HasseJump.Clique.Search.Probe.Table.Tickets
#check HasseJump.Clique.Search.Probe.Table.Input
#print axioms HasseJump.Clique.Search.Probe.Table.Input
#check HasseJump.Clique.Search.Probe.Table.Check
#print axioms HasseJump.Clique.Search.Probe.Table.Check
#check HasseJump.Clique.Search.Probe.Table.tags
#print axioms HasseJump.Clique.Search.Probe.Table.tags
#check HasseJump.Clique.Search.Probe.Table.free
#print axioms HasseJump.Clique.Search.Probe.Table.free
#check HasseJump.Clique.Search.Probe.Table.same
#print axioms HasseJump.Clique.Search.Probe.Table.same
#check HasseJump.Clique.Search.Probe.Table.clip
#print axioms HasseJump.Clique.Search.Probe.Table.clip
#check HasseJump.Clique.Search.Probe.Table.drop
#print axioms HasseJump.Clique.Search.Probe.Table.drop
#check HasseJump.Clique.Search.Probe.Table.add
#print axioms HasseJump.Clique.Search.Probe.Table.add
#check HasseJump.Clique.Search.Probe.Table.seed
#print axioms HasseJump.Clique.Search.Probe.Table.seed
#check HasseJump.Clique.Search.Probe.Table.start
#print axioms HasseJump.Clique.Search.Probe.Table.start
#check HasseJump.Clique.Search.Probe.Table.exits
#print axioms HasseJump.Clique.Search.Probe.Table.exits
#check HasseJump.Clique.Search.Probe.Table.swaps
#print axioms HasseJump.Clique.Search.Probe.Table.swaps
#check HasseJump.Clique.Search.Probe.Table.options
#print axioms HasseJump.Clique.Search.Probe.Table.options
#check HasseJump.Clique.Search.Probe.Table.grow
#print axioms HasseJump.Clique.Search.Probe.Table.grow
#check HasseJump.Clique.Search.Probe.Table.tick
#print axioms HasseJump.Clique.Search.Probe.Table.tick
#check HasseJump.Clique.Search.Probe.Table.search
#print axioms HasseJump.Clique.Search.Probe.Table.search
#check HasseJump.Clique.Search.Probe.Table.improve
#print axioms HasseJump.Clique.Search.Probe.Table.improve
#check HasseJump.Clique.Search.Probe.Table.finish
#print axioms HasseJump.Clique.Search.Probe.Table.finish
#check HasseJump.Clique.Search.Probe.Table.value
#print axioms HasseJump.Clique.Search.Probe.Table.value
#check HasseJump.Clique.Search.Probe.Table.name
#print axioms HasseJump.Clique.Search.Probe.Table.name
#check HasseJump.Clique.Search.Probe.Table.name_injective
#print axioms HasseJump.Clique.Search.Probe.Table.name_injective
#check HasseJump.Clique.Search.Probe.Table.Lists
#print axioms HasseJump.Clique.Search.Probe.Table.Lists
#check HasseJump.Clique.Search.Probe.Table.Checks
#print axioms HasseJump.Clique.Search.Probe.Table.Checks
#check HasseJump.Clique.Search.Probe.Table.same_iff
#print axioms HasseJump.Clique.Search.Probe.Table.same_iff
#check HasseJump.Clique.Search.Probe.Table.tag_mem
#print axioms HasseJump.Clique.Search.Probe.Table.tag_mem
#check HasseJump.Clique.Search.Probe.Table.Lists.mem
#print axioms HasseJump.Clique.Search.Probe.Table.Lists.mem
#check HasseJump.Clique.Search.Probe.Table.Lists.length
#print axioms HasseJump.Clique.Search.Probe.Table.Lists.length
#check HasseJump.Clique.Search.Probe.Table.Lists.push
#print axioms HasseJump.Clique.Search.Probe.Table.Lists.push
#check HasseJump.Clique.Search.Probe.Table.Lists.remove
#print axioms HasseJump.Clique.Search.Probe.Table.Lists.remove
#check HasseJump.Clique.Search.Probe.Table.Lists.trim
#print axioms HasseJump.Clique.Search.Probe.Table.Lists.trim
#check HasseJump.Clique.Search.Probe.Table.tags_code
#print axioms HasseJump.Clique.Search.Probe.Table.tags_code
#check HasseJump.Clique.Search.Probe.Table.input
#print axioms HasseJump.Clique.Search.Probe.Table.input
#check HasseJump.Clique.Search.Probe.Table.allowed
#print axioms HasseJump.Clique.Search.Probe.Table.allowed
#check HasseJump.Clique.Search.Probe.Table.free_list
#print axioms HasseJump.Clique.Search.Probe.Table.free_list
#check HasseJump.Clique.Search.Probe.Table.seed_spec
#print axioms HasseJump.Clique.Search.Probe.Table.seed_spec
#check HasseJump.Clique.Search.Probe.Table.LayerTable
#print axioms HasseJump.Clique.Search.Probe.Table.LayerTable
#check HasseJump.Clique.Search.Probe.Table.start_spec
#print axioms HasseJump.Clique.Search.Probe.Table.start_spec
#check HasseJump.Clique.Search.Probe.Table.first_mem
#print axioms HasseJump.Clique.Search.Probe.Table.first_mem
#check HasseJump.Clique.Search.Probe.Table.has_item
#print axioms HasseJump.Clique.Search.Probe.Table.has_item
#check HasseJump.Clique.Search.Probe.Table.old
#print axioms HasseJump.Clique.Search.Probe.Table.old
#check HasseJump.Clique.Search.Probe.Table.old_iff
#print axioms HasseJump.Clique.Search.Probe.Table.old_iff
#check HasseJump.Clique.Search.Probe.Table.swap_iff
#print axioms HasseJump.Clique.Search.Probe.Table.swap_iff
#check HasseJump.Clique.Search.Probe.Table.options_iff
#print axioms HasseJump.Clique.Search.Probe.Table.options_iff
#check HasseJump.Clique.Search.Probe.Table.choose_spec
#print axioms HasseJump.Clique.Search.Probe.Table.choose_spec
#check HasseJump.Clique.Search.Probe.Table.grow_spec
#print axioms HasseJump.Clique.Search.Probe.Table.grow_spec
#check HasseJump.Clique.Search.Probe.Table.exit_free
#print axioms HasseJump.Clique.Search.Probe.Table.exit_free
#check HasseJump.Clique.Search.Probe.Table.search_layer
#print axioms HasseJump.Clique.Search.Probe.Table.search_layer
#check HasseJump.Clique.Search.Probe.Table.stable
#print axioms HasseJump.Clique.Search.Probe.Table.stable
#check HasseJump.Clique.Search.Probe.Table.capacity
#print axioms HasseJump.Clique.Search.Probe.Table.capacity
#check HasseJump.Clique.Search.Probe.Table.capacity_le
#print axioms HasseJump.Clique.Search.Probe.Table.capacity_le
#check HasseJump.Clique.Search.Probe.Table.matching_le
#print axioms HasseJump.Clique.Search.Probe.Table.matching_le
#check HasseJump.Clique.Search.Probe.Table.improve_spec
#print axioms HasseJump.Clique.Search.Probe.Table.improve_spec
#check HasseJump.Clique.Search.Probe.Table.rounds_lower
#print axioms HasseJump.Clique.Search.Probe.Table.rounds_lower
#check HasseJump.Clique.Search.Probe.Table.finish_length
#print axioms HasseJump.Clique.Search.Probe.Table.finish_length
#check HasseJump.Clique.Search.Probe.Table.values
#print axioms HasseJump.Clique.Search.Probe.Table.values
#check HasseJump.Clique.Search.Probe.Table.bit
#print axioms HasseJump.Clique.Search.Probe.Table.bit
#check HasseJump.Clique.Search.Probe.Table.row
#print axioms HasseJump.Clique.Search.Probe.Table.row
#check HasseJump.Clique.Search.Probe.Table.check
#print axioms HasseJump.Clique.Search.Probe.Table.check
#check HasseJump.Clique.Search.Probe.Table.row_eq
#print axioms HasseJump.Clique.Search.Probe.Table.row_eq
#check HasseJump.Clique.Search.Probe.Table.check_spec
#print axioms HasseJump.Clique.Search.Probe.Table.check_spec
#check HasseJump.Clique.Search.Probe.Table.pts_row
#print axioms HasseJump.Clique.Search.Probe.Table.pts_row
#check HasseJump.Clique.Search.Probe.Table.pts_check
#print axioms HasseJump.Clique.Search.Probe.Table.pts_check
#check HasseJump.Clique.Search.Probe.Table.pts_orderSize
#print axioms HasseJump.Clique.Search.Probe.Table.pts_orderSize
#check HasseJump.Clique.Search.Probe.Table.pts_tags
#print axioms HasseJump.Clique.Search.Probe.Table.pts_tags
#check HasseJump.Clique.Search.Probe.Table.pts_free
#print axioms HasseJump.Clique.Search.Probe.Table.pts_free
#check HasseJump.Clique.Search.Probe.Table.pts_drop
#print axioms HasseJump.Clique.Search.Probe.Table.pts_drop
#check HasseJump.Clique.Search.Probe.Table.pts_clip
#print axioms HasseJump.Clique.Search.Probe.Table.pts_clip
#check HasseJump.Clique.Search.Probe.Table.clip_size
#print axioms HasseJump.Clique.Search.Probe.Table.clip_size
#check HasseJump.Clique.Search.Probe.Table.pts_seed
#print axioms HasseJump.Clique.Search.Probe.Table.pts_seed
#check HasseJump.Clique.Search.Probe.Table.pts_start
#print axioms HasseJump.Clique.Search.Probe.Table.pts_start
#check HasseJump.Clique.Search.Probe.Table.pts_exits
#print axioms HasseJump.Clique.Search.Probe.Table.pts_exits
#check HasseJump.Clique.Search.Probe.Table.pts_tick
#print axioms HasseJump.Clique.Search.Probe.Table.pts_tick
#check HasseJump.Clique.Search.Probe.Table.ticketBudget
#print axioms HasseJump.Clique.Search.Probe.Table.ticketBudget
#check HasseJump.Clique.Search.Probe.Table.grow_size
#print axioms HasseJump.Clique.Search.Probe.Table.grow_size
#check HasseJump.Clique.Search.Probe.Table.pts_search
#print axioms HasseJump.Clique.Search.Probe.Table.pts_search
#check HasseJump.Clique.Search.Probe.Table.pts_improve
#print axioms HasseJump.Clique.Search.Probe.Table.pts_improve
#check HasseJump.Clique.Search.Probe.Table.pts_finish
#print axioms HasseJump.Clique.Search.Probe.Table.pts_finish
#check HasseJump.Clique.Search.Probe.Table.pts_value
#print axioms HasseJump.Clique.Search.Probe.Table.pts_value
#check HasseJump.Clique.Search.Probe.Table.minimum
#print axioms HasseJump.Clique.Search.Probe.Table.minimum
#check HasseJump.Clique.Search.Probe.Table.service
#print axioms HasseJump.Clique.Search.Probe.Table.service
#check HasseJump.Clique.Search.Probe.Table.permutation
#print axioms HasseJump.Clique.Search.Probe.Table.permutation
#check HasseJump.Clique.Search.Probe.Table.minimum_spec
#print axioms HasseJump.Clique.Search.Probe.Table.minimum_spec
#check HasseJump.Clique.Search.Probe.Table.pts_minimum
#print axioms HasseJump.Clique.Search.Probe.Table.pts_minimum
#check HasseJump.Clique.Search.Probe.Table.threshold
#print axioms HasseJump.Clique.Search.Probe.Table.threshold
#check HasseJump.Clique.Search.Probe.Table.service_spec
#print axioms HasseJump.Clique.Search.Probe.Table.service_spec
#check HasseJump.Clique.Search.Probe.Table.pts_service
#print axioms HasseJump.Clique.Search.Probe.Table.pts_service
#check HasseJump.Clique.Search.Probe.Table.implements
#print axioms HasseJump.Clique.Search.Probe.Table.implements
#check HasseJump.Clique.Search.Probe.Table.common
#print axioms HasseJump.Clique.Search.Probe.Table.common
#check HasseJump.Clique.Search.Probe.Table.discovery
#print axioms HasseJump.Clique.Search.Probe.Table.discovery
#check HasseJump.PairProjection.Envelope
#print axioms HasseJump.PairProjection.Envelope
#check HasseJump.PairProjection.send
#print axioms HasseJump.PairProjection.send
#check HasseJump.PairProjection.receive
#print axioms HasseJump.PairProjection.receive
#check HasseJump.PairProjection.round_trip
#print axioms HasseJump.PairProjection.round_trip
#check HasseJump.PairProjection.mail
#print axioms HasseJump.PairProjection.mail
#check HasseJump.PairProjection.pts_send
#print axioms HasseJump.PairProjection.pts_send
#check HasseJump.PairProjection.owner_set
#print axioms HasseJump.PairProjection.owner_set
#check HasseJump.PairProjection.owner_count
#print axioms HasseJump.PairProjection.owner_count
#check HasseJump.PairProjection.request_half
#print axioms HasseJump.PairProjection.request_half
#check HasseJump.WeightedCNF.JumpReduction.envelopes
#print axioms HasseJump.WeightedCNF.JumpReduction.envelopes
#check HasseJump.WeightedCNF.JumpReduction.Doubled
#print axioms HasseJump.WeightedCNF.JumpReduction.Doubled
#check HasseJump.WeightedCNF.JumpReduction.StarCost
#print axioms HasseJump.WeightedCNF.JumpReduction.StarCost
#check HasseJump.WeightedCNF.JumpReduction.star_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.star_cost
#check HasseJump.WeightedCNF.JumpReduction.star_parameters
#print axioms HasseJump.WeightedCNF.JumpReduction.star_parameters
#check HasseJump.Clique.Search.Probe.advance_path
#print axioms HasseJump.Clique.Search.Probe.advance_path

#check HasseJump.PairProjection.Words
#print axioms HasseJump.PairProjection.Words
#check HasseJump.PairProjection.questions
#print axioms HasseJump.PairProjection.questions
#check HasseJump.PairProjection.replies
#print axioms HasseJump.PairProjection.replies
#check HasseJump.PairProjection.restore
#print axioms HasseJump.PairProjection.restore
#check HasseJump.PairProjection.replies_eq
#print axioms HasseJump.PairProjection.replies_eq
#check HasseJump.PairProjection.replies_size
#print axioms HasseJump.PairProjection.replies_size
#check HasseJump.PairProjection.restore_eq
#print axioms HasseJump.PairProjection.restore_eq
#check HasseJump.PairProjection.pts_questions
#print axioms HasseJump.PairProjection.pts_questions
#check HasseJump.PairProjection.pts_restore
#print axioms HasseJump.PairProjection.pts_restore
#check HasseJump.WeightedCNF.JumpReduction.ordinary
#print axioms HasseJump.WeightedCNF.JumpReduction.ordinary
#check HasseJump.WeightedCNF.JumpReduction.PlainCost
#print axioms HasseJump.WeightedCNF.JumpReduction.PlainCost
#check HasseJump.WeightedCNF.JumpReduction.plain_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.plain_cost
#check HasseJump.WeightedCNF.JumpReduction.ordinary_parameters
#print axioms HasseJump.WeightedCNF.JumpReduction.ordinary_parameters

open HasseJump.PairProjection HasseJump in
#eval show IO Unit from do
  unless owners (doubleList []) == [] && owners (doubleList [0,4,4,7]) == [0,4,7] &&
      owners [1,2,5] == [0,1,2] do
    throw (IO.userError "paired, repeated or single-copy deletions")

#check HasseJump.Clique.Search.Probe.rank_zero_iff
#print axioms HasseJump.Clique.Search.Probe.rank_zero_iff
#check HasseJump.Clique.Search.Probe.Numeric.flat_reply
#print axioms HasseJump.Clique.Search.Probe.Numeric.flat_reply
#check HasseJump.Clique.Search.Probe.Table.first_pair
#print axioms HasseJump.Clique.Search.Probe.Table.first_pair
#check HasseJump.Clique.Search.Probe.Table.pairs_order
#print axioms HasseJump.Clique.Search.Probe.Table.pairs_order
#check HasseJump.Clique.Search.Probe.Table.gap
#print axioms HasseJump.Clique.Search.Probe.Table.gap
#check HasseJump.Clique.Search.Probe.Table.primary
#print axioms HasseJump.Clique.Search.Probe.Table.primary
#check HasseJump.Clique.Search.Probe.Table.together
#print axioms HasseJump.Clique.Search.Probe.Table.together
#check HasseJump.Clique.Search.Probe.Table.build
#print axioms HasseJump.Clique.Search.Probe.Table.build
#check HasseJump.Clique.Search.Probe.Table.primary_admits
#print axioms HasseJump.Clique.Search.Probe.Table.primary_admits
#check HasseJump.Clique.Search.Probe.Table.combine_guide
#print axioms HasseJump.Clique.Search.Probe.Table.combine_guide
#check HasseJump.Clique.Search.Probe.Table.build_time
#print axioms HasseJump.Clique.Search.Probe.Table.build_time
#check HasseJump.Clique.Search.Probe.Table.build_spec
#print axioms HasseJump.Clique.Search.Probe.Table.build_spec
#check HasseJump.Clique.Search.Probe.Table.build_le
#print axioms HasseJump.Clique.Search.Probe.Table.build_le
#check HasseJump.Clique.Search.Probe.Table.extra
#print axioms HasseJump.Clique.Search.Probe.Table.extra
#check HasseJump.Clique.Search.Probe.Table.improved
#print axioms HasseJump.Clique.Search.Probe.Table.improved
#check HasseJump.Clique.Search.Probe.Table.improved_time
#print axioms HasseJump.Clique.Search.Probe.Table.improved_time
#check HasseJump.Clique.Search.Probe.Table.extra_admits
#print axioms HasseJump.Clique.Search.Probe.Table.extra_admits
#check HasseJump.Clique.Search.Probe.Table.improved_bounds
#print axioms HasseJump.Clique.Search.Probe.Table.improved_bounds
#check HasseJump.Clique.Search.Probe.Table.improved_exact
#print axioms HasseJump.Clique.Search.Probe.Table.improved_exact
#check HasseJump.Clique.Search.Probe.Table.repaired
#print axioms HasseJump.Clique.Search.Probe.Table.repaired

section ProbeMachineAudit
open HasseTreedepth Param HasseJump.Clique.Search HasseJump.Clique.Search.Probe

example (M : CostModel) : PTS M Elim.contains := Elim.pts_contains

example (M : CostModel) : Numeric.Values Table.minimum ∧ PTS M Table.minimum :=
  ⟨Table.minimum_spec,Table.pts_minimum⟩

example (M : CostModel) :
    Numeric.Decides (Numeric.atMost Table.minimum) ∧ PT M (Numeric.atMost Table.minimum) :=
  Table.threshold

example (M : CostModel) : Numeric.Returns Table.service ∧ PTS M Table.service :=
  ⟨Table.service_spec,Table.pts_service⟩

example (M : CostModel) :
    (∀ d, Exterior.Fast M d (fun _ => True) Table.permutation) ∧
    ∀ p, (Table.permutation p).Perm (List.range p.code.N) ∧
      ∀ d, Exterior.Supports d p (Exterior.intervals p.code.N (Table.permutation p))
        (Probe.budget d (Profiles.width false p)) :=
  Table.common M

example (M : CostModel) :
    (∀ d, Exterior.Tapes M d (fun _ => True) (Probe.budget d)) ∧
      Exterior.Reports M (fun _ => True) :=
  Table.discovery M

#eval show IO Unit from do
  let rows := [[true,true],[false,true,true]]
  unless Elim.contains (0,[],[true]) && Elim.contains (2,[[true]],[true,false,true]) &&
      Elim.contains (3,rows,[true,false,true]) && !Elim.contains (3,rows,[true]) do
    throw (IO.userError "zero width, ragged rows or binary elimination")
  let p := Parts.chain 4
  unless Table.minimum (Parts.chain 0,[],[]) == 0 &&
      Table.minimum (p,[0,3],[0]) == 1 && Table.minimum (p,[0,1,2,3],[0,2]) == 2 do
    throw (IO.userError "empty, partial or prescribed rank")
  -- Height two, with undirected path 0,2,1,3. A direct addition gets stuck.
  let path : Poset := {
    code := ⟨4,fun x y => decide (x.val < 2 ∧ 2 ≤ y.val ∧ y.val ≤ x.val + 2)⟩
    isPoset := by
      change IsStrictOrder (Fin 4)
        (fun x y => decide (x.val < 2 ∧ 2 ≤ y.val ∧ y.val ≤ x.val + 2) = true)
      refine { irrefl := ?_, trans := ?_ }
      · intro i h
        obtain ⟨a,b,_⟩ := of_decide_eq_true h
        exact (Nat.not_lt_of_ge b) a
      · intro i j k h g
        exact ((Nat.not_lt_of_ge (of_decide_eq_true h).2.1) (of_decide_eq_true g).1).elim }
  unless Table.finish Table.check (path,[0,3],[0]) == [(0,false),(0,true),(1,true),(2,true)] do
    throw (IO.userError "exchange before adding the last tag")

example (f : Numeric.Service) (ok : Numeric.Returns f) :
    (Numeric.final f (Exterior.Matching.diagram 2)).2 = [0,1,2,3] :=
  Table.pairs_order ok

example (M : CostModel) (d : Bool) :
    Exterior.Fast M d (fun _ => True) (Table.improved d) :=
  Table.improved_time M d

example (d : Bool) (p : Poset) (small : Profiles.width d p ≤ 2) :
    (Table.improved d p).1 = Profiles.width d p :=
  Table.improved_exact d p (.inl small)

example (d : Bool) :
    let p := Exterior.Matching.diagram 2
    Profiles.width d p = 2 ∧ (Table.improved d p).1 = 2 ∧
      Exterior.winner d (Exterior.ordered p (Table.permutation p)) = 3 :=
  ⟨(Table.gap d).1,Table.repaired d⟩

#eval show IO Unit from do
  let p := Exterior.Matching.diagram 2
  unless Numeric.chooseCut Table.service (p,[0,1]) == ([0,2],[],[]) &&
      Table.permutation p == [0,1,2,3] do
    throw (IO.userError "tied zero cuts on two separated pairs")

end ProbeMachineAudit

#check HasseJump.Frontier.Exact.Incidence.Coded.serial
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.serial
#check HasseJump.Frontier.Exact.Incidence.Coded.serial_injective
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.serial_injective
#check HasseJump.Frontier.Exact.Incidence.Coded.numbering
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.numbering
#check HasseJump.Frontier.Exact.Incidence.Coded.relation
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.relation
#check HasseJump.Frontier.Exact.Incidence.Coded.cell
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.cell
#check HasseJump.Frontier.Exact.Incidence.Coded.code
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.code
#check HasseJump.Frontier.Exact.Incidence.Coded.cell_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.cell_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.read
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.read
#check HasseJump.Frontier.Exact.Incidence.Coded.lower
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.lower
#check HasseJump.Frontier.Exact.Incidence.Coded.lower_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.lower_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_lower
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_lower
#check HasseJump.Frontier.Exact.Incidence.Coded.target
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.target
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_target
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_target
#check HasseJump.Frontier.Exact.Incidence.Coded.target_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.target_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_local
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_local
#check HasseJump.Frontier.Exact.Incidence.Coded.ticks
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.ticks
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_ticks
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_ticks
#check HasseJump.Frontier.Exact.Incidence.Coded.Question
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Question
#check HasseJump.Frontier.Exact.Incidence.Coded.Correct
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Correct
#check HasseJump.Frontier.Exact.Incidence.Coded.test
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.test
#check HasseJump.Frontier.Exact.Incidence.Coded.excess
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.excess
#check HasseJump.Frontier.Exact.Incidence.Coded.value
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.value
#check HasseJump.Frontier.Exact.Incidence.Coded.test_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.test_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.success
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.success
#check HasseJump.Frontier.Exact.Incidence.Coded.excess_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.excess_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.value_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.value_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.step_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.step_time
#check HasseJump.Frontier.Exact.Incidence.Coded.value_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.value_time

#check HasseJump.PairProjection.Intrinsic.pack
#print axioms HasseJump.PairProjection.Intrinsic.pack
#check HasseJump.PairProjection.Intrinsic.pack_hits
#print axioms HasseJump.PairProjection.Intrinsic.pack_hits
#check HasseJump.PairProjection.Intrinsic.pack_bound
#print axioms HasseJump.PairProjection.Intrinsic.pack_bound
#check HasseJump.PairProjection.Intrinsic.pts_pack
#print axioms HasseJump.PairProjection.Intrinsic.pts_pack
#check HasseJump.PairProjection.Intrinsic.Fits
#print axioms HasseJump.PairProjection.Intrinsic.Fits
#check HasseJump.PairProjection.Intrinsic.fits_iff
#print axioms HasseJump.PairProjection.Intrinsic.fits_iff
#check HasseJump.PairProjection.Intrinsic.distance
#print axioms HasseJump.PairProjection.Intrinsic.distance
#check HasseJump.PairProjection.Intrinsic.attained
#print axioms HasseJump.PairProjection.Intrinsic.attained
#check HasseJump.PairProjection.Intrinsic.distance_le
#print axioms HasseJump.PairProjection.Intrinsic.distance_le
#check HasseJump.PairProjection.Intrinsic.patterns
#print axioms HasseJump.PairProjection.Intrinsic.patterns
#check HasseJump.PairProjection.Intrinsic.pattern_size
#print axioms HasseJump.PairProjection.Intrinsic.pattern_size
#check HasseJump.PairProjection.Intrinsic.hits_iff
#print axioms HasseJump.PairProjection.Intrinsic.hits_iff
#check HasseJump.PairProjection.Intrinsic.pts_patterns
#print axioms HasseJump.PairProjection.Intrinsic.pts_patterns
#check HasseJump.PairProjection.Intrinsic.selection
#print axioms HasseJump.PairProjection.Intrinsic.selection
#check HasseJump.PairProjection.Intrinsic.valid
#print axioms HasseJump.PairProjection.Intrinsic.valid
#check HasseJump.PairProjection.Intrinsic.fits_selection
#print axioms HasseJump.PairProjection.Intrinsic.fits_selection
#check HasseJump.PairProjection.Intrinsic.selection_bounds
#print axioms HasseJump.PairProjection.Intrinsic.selection_bounds
#check HasseJump.PairProjection.Intrinsic.pts_selection
#print axioms HasseJump.PairProjection.Intrinsic.pts_selection
#check HasseJump.PairProjection.Intrinsic.supply
#print axioms HasseJump.PairProjection.Intrinsic.supply
#check HasseJump.PairProjection.Intrinsic.strip
#print axioms HasseJump.PairProjection.Intrinsic.strip
#check HasseJump.PairProjection.Intrinsic.pts_supply
#print axioms HasseJump.PairProjection.Intrinsic.pts_supply
#check HasseJump.PairProjection.Intrinsic.pts_strip
#print axioms HasseJump.PairProjection.Intrinsic.pts_strip
#check HasseJump.PairProjection.Intrinsic.strip_le
#print axioms HasseJump.PairProjection.Intrinsic.strip_le
#check HasseJump.PairProjection.Intrinsic.orders
#print axioms HasseJump.PairProjection.Intrinsic.orders
#check HasseJump.PairProjection.Intrinsic.problem
#print axioms HasseJump.PairProjection.Intrinsic.problem
#check HasseJump.PairProjection.Intrinsic.provide
#print axioms HasseJump.PairProjection.Intrinsic.provide
#check HasseJump.PairProjection.Intrinsic.forget
#print axioms HasseJump.PairProjection.Intrinsic.forget
#check HasseJump.PairProjection.Intrinsic.counter_iff
#print axioms HasseJump.PairProjection.Intrinsic.counter_iff
#check HasseJump.PairProjection.Intrinsic.four_iff
#print axioms HasseJump.PairProjection.Intrinsic.four_iff

#check HasseJump.Clique.Search.LocalSupports.ready
#print axioms HasseJump.Clique.Search.LocalSupports.ready
#check HasseJump.Clique.Search.LocalSupports.quick
#print axioms HasseJump.Clique.Search.LocalSupports.quick
#check HasseJump.Clique.Search.LocalSupports.PresentsAt
#print axioms HasseJump.Clique.Search.LocalSupports.PresentsAt
#check HasseJump.Clique.Search.LocalSupports.quick_spec
#print axioms HasseJump.Clique.Search.LocalSupports.quick_spec
#check HasseJump.Clique.Search.LocalSupports.tail_ready
#print axioms HasseJump.Clique.Search.LocalSupports.tail_ready
#check HasseJump.Clique.Search.LocalSupports.empty
#print axioms HasseJump.Clique.Search.LocalSupports.empty
#check HasseJump.Clique.Search.LocalSupports.request
#print axioms HasseJump.Clique.Search.LocalSupports.request
#check HasseJump.Clique.Search.LocalSupports.request_size
#print axioms HasseJump.Clique.Search.LocalSupports.request_size
#check HasseJump.Clique.Search.LocalSupports.request_width
#print axioms HasseJump.Clique.Search.LocalSupports.request_width
#check HasseJump.Clique.Search.LocalSupports.pts_three
#print axioms HasseJump.Clique.Search.LocalSupports.pts_three
#check HasseJump.Clique.Search.LocalSupports.pts_ready
#print axioms HasseJump.Clique.Search.LocalSupports.pts_ready
#check HasseJump.Clique.Search.LocalSupports.pts_quick
#print axioms HasseJump.Clique.Search.LocalSupports.pts_quick
#check HasseJump.Clique.Search.LocalSupports.pts_request
#print axioms HasseJump.Clique.Search.LocalSupports.pts_request
#check HasseJump.Clique.Search.LocalSupports.solve
#print axioms HasseJump.Clique.Search.LocalSupports.solve
#check HasseJump.Clique.Search.LocalSupports.shortest
#print axioms HasseJump.Clique.Search.LocalSupports.shortest
#check HasseJump.Clique.Search.LocalSupports.solve_spec
#print axioms HasseJump.Clique.Search.LocalSupports.solve_spec
#check HasseJump.Clique.Search.LocalSupports.cost
#print axioms HasseJump.Clique.Search.LocalSupports.cost
#check HasseJump.Clique.Search.LocalSupports.solve_time
#print axioms HasseJump.Clique.Search.LocalSupports.solve_time
#check HasseJump.Clique.Search.LocalSupports.script
#print axioms HasseJump.Clique.Search.LocalSupports.script
#check HasseJump.Clique.Search.LocalSupports.scripts
#print axioms HasseJump.Clique.Search.LocalSupports.scripts
#check HasseJump.Clique.Search.LocalSupports.assemble
#print axioms HasseJump.Clique.Search.LocalSupports.assemble
#check HasseJump.Clique.Search.LocalSupports.palette
#print axioms HasseJump.Clique.Search.LocalSupports.palette
#check HasseJump.Clique.Search.LocalSupports.fragment
#print axioms HasseJump.Clique.Search.LocalSupports.fragment
#check HasseJump.Clique.Search.LocalSupports.spec
#print axioms HasseJump.Clique.Search.LocalSupports.spec
#check HasseJump.Clique.Search.LocalSupports.residual
#print axioms HasseJump.Clique.Search.LocalSupports.residual
#check HasseJump.Clique.Search.LocalSupports.budget
#print axioms HasseJump.Clique.Search.LocalSupports.budget
#check HasseJump.Clique.Search.LocalSupports.residual_le
#print axioms HasseJump.Clique.Search.LocalSupports.residual_le
#check HasseJump.Clique.Search.LocalSupports.pts_residual
#print axioms HasseJump.Clique.Search.LocalSupports.pts_residual
#check HasseJump.Clique.Search.LocalSupports.fee
#print axioms HasseJump.Clique.Search.LocalSupports.fee
#check HasseJump.Clique.Search.LocalSupports.cost_le
#print axioms HasseJump.Clique.Search.LocalSupports.cost_le
#check HasseJump.Clique.Search.LocalSupports.time
#print axioms HasseJump.Clique.Search.LocalSupports.time
#check HasseJump.Clique.Search.LocalSupports.by_palette
#print axioms HasseJump.Clique.Search.LocalSupports.by_palette

#check HasseJump.Frontier.Exact.Incidence.Coded.Saved
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Saved
#check HasseJump.Frontier.Exact.Incidence.Coded.pending
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pending
#check HasseJump.Frontier.Exact.Incidence.Coded.jobs
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.jobs
#check HasseJump.Frontier.Exact.Incidence.Coded.matchesPair
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.matchesPair
#check HasseJump.Frontier.Exact.Incidence.Coded.edge
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.edge
#check HasseJump.Frontier.Exact.Incidence.Coded.current
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.current
#check HasseJump.Frontier.Exact.Incidence.Coded.attempt
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.attempt
#check HasseJump.Frontier.Exact.Incidence.Coded.insertIf
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.insertIf
#check HasseJump.Frontier.Exact.Incidence.Coded.complete
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.complete
#check HasseJump.Frontier.Exact.Incidence.Coded.result
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.result
#check HasseJump.Frontier.Exact.Incidence.Coded.pending_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pending_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.current_nil
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.current_nil
#check HasseJump.Frontier.Exact.Incidence.Coded.current_cons
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.current_cons
#check HasseJump.Frontier.Exact.Incidence.Coded.simulate
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.simulate
#check HasseJump.Frontier.Exact.Incidence.Coded.complete_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.complete_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.tape_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.tape_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Trial
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Trial
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_jobs
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_jobs
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_edge
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_edge
#check HasseJump.Frontier.Exact.Incidence.Coded.pts_attempt
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.pts_attempt
#check HasseJump.Frontier.Exact.Incidence.Coded.insert_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.insert_time
#check HasseJump.Frontier.Exact.Incidence.Coded.saved_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.saved_size
#check HasseJump.Frontier.Exact.Incidence.Coded.complete_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.complete_time
#check HasseJump.Frontier.Exact.Incidence.Coded.result_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.result_time

#check HasseJump.PairProjection.Hidden.Input
#print axioms HasseJump.PairProjection.Hidden.Input
#check HasseJump.PairProjection.Hidden.instCodeInput
#print axioms HasseJump.PairProjection.Hidden.instCodeInput
#check HasseJump.PairProjection.Hidden.Admits
#print axioms HasseJump.PairProjection.Hidden.Admits
#check HasseJump.PairProjection.Hidden.distance
#print axioms HasseJump.PairProjection.Hidden.distance
#check HasseJump.PairProjection.Hidden.attained
#print axioms HasseJump.PairProjection.Hidden.attained
#check HasseJump.PairProjection.Hidden.halve
#print axioms HasseJump.PairProjection.Hidden.halve
#check HasseJump.PairProjection.Hidden.double
#print axioms HasseJump.PairProjection.Hidden.double
#check HasseJump.PairProjection.Hidden.halve_le
#print axioms HasseJump.PairProjection.Hidden.halve_le
#check HasseJump.PairProjection.Hidden.double_le
#print axioms HasseJump.PairProjection.Hidden.double_le
#check HasseJump.PairProjection.Hidden.double_bounds
#print axioms HasseJump.PairProjection.Hidden.double_bounds
#check HasseJump.PairProjection.Hidden.pts_halve
#print axioms HasseJump.PairProjection.Hidden.pts_halve
#check HasseJump.PairProjection.Hidden.pts_double
#print axioms HasseJump.PairProjection.Hidden.pts_double
#check HasseJump.PairProjection.Hidden.orders
#print axioms HasseJump.PairProjection.Hidden.orders
#check HasseJump.PairProjection.Hidden.count
#print axioms HasseJump.PairProjection.Hidden.count
#check HasseJump.PairProjection.Hidden.problem
#print axioms HasseJump.PairProjection.Hidden.problem
#check HasseJump.PairProjection.Hidden.toOrdinary
#print axioms HasseJump.PairProjection.Hidden.toOrdinary
#check HasseJump.PairProjection.Hidden.fromOrdinary
#print axioms HasseJump.PairProjection.Hidden.fromOrdinary
#check HasseJump.PairProjection.Hidden.counter_iff
#print axioms HasseJump.PairProjection.Hidden.counter_iff
#check HasseJump.PairProjection.Hidden.four_iff
#print axioms HasseJump.PairProjection.Hidden.four_iff


section IntrinsicAudit
open HasseTreedepth Param HasseJump.PairProjection

example (p : Poset) : Intrinsic.distance p ≤ Hidden.distance (Hidden.double p).val ∧
    Hidden.distance (Hidden.double p).val ≤ 2 * Intrinsic.distance p :=
  Hidden.double_bounds p

example (p : Poset) :
    Intrinsic.distance p ≤ (Intrinsic.selection p).length ∧
    (Intrinsic.selection p).length ≤ 4 * Intrinsic.distance p :=
  Intrinsic.selection_bounds p

#eval show IO Unit from do
  unless Intrinsic.pack [[0,1,2,2],[2,3,4,4],[3,4,5,6]] == [3,4,5,6,0,1,2,2] do
    throw (IO.userError "packing must skip the overlapping middle row")
  let path : Poset := {
    code := ⟨4,fun x y => decide (x.val < 2 ∧ 2 ≤ y.val ∧ y.val ≤ x.val + 2)⟩
    isPoset := by
      change IsStrictOrder (Fin 4)
        (fun x y => decide (x.val < 2 ∧ 2 ≤ y.val ∧ y.val ≤ x.val + 2) = true)
      refine { irrefl := ?_, trans := ?_ }
      · intro i h
        obtain ⟨a,b,_⟩ := of_decide_eq_true h
        exact (Nat.not_lt_of_ge b) a
      · intro i j k h g
        exact ((Nat.not_lt_of_ge (of_decide_eq_true h).2.1) (of_decide_eq_true g).1).elim }
  unless Intrinsic.selection path == [0,1,2,3] do
    throw (IO.userError "alternating four-vertex obstruction")

end IntrinsicAudit

#check HasseJump.Clique.Search.LocalSupports.Bundle
#print axioms HasseJump.Clique.Search.LocalSupports.Bundle
#check HasseJump.Clique.Search.LocalSupports.initial
#print axioms HasseJump.Clique.Search.LocalSupports.initial
#check HasseJump.Clique.Search.LocalSupports.allowed
#print axioms HasseJump.Clique.Search.LocalSupports.allowed
#check HasseJump.Clique.Search.LocalSupports.send
#print axioms HasseJump.Clique.Search.LocalSupports.send
#check HasseJump.Clique.Search.LocalSupports.select
#print axioms HasseJump.Clique.Search.LocalSupports.select
#check HasseJump.Clique.Search.LocalSupports.adaptive
#print axioms HasseJump.Clique.Search.LocalSupports.adaptive
#check HasseJump.Clique.Search.LocalSupports.allowed_iff
#print axioms HasseJump.Clique.Search.LocalSupports.allowed_iff
#check HasseJump.Clique.Search.LocalSupports.hit
#print axioms HasseJump.Clique.Search.LocalSupports.hit
#check HasseJump.Clique.Search.LocalSupports.miss
#print axioms HasseJump.Clique.Search.LocalSupports.miss
#check HasseJump.Clique.Search.LocalSupports.adaptive_spec
#print axioms HasseJump.Clique.Search.LocalSupports.adaptive_spec
#check HasseJump.Clique.Search.LocalSupports.exact_iff
#print axioms HasseJump.Clique.Search.LocalSupports.exact_iff
#check HasseJump.Clique.Search.LocalSupports.exact_of_size
#print axioms HasseJump.Clique.Search.LocalSupports.exact_of_size
#check HasseJump.Clique.Search.LocalSupports.exact_of_three
#print axioms HasseJump.Clique.Search.LocalSupports.exact_of_three
#check HasseJump.Clique.Search.LocalSupports.residual_size
#print axioms HasseJump.Clique.Search.LocalSupports.residual_size
#check HasseJump.Clique.Search.LocalSupports.exact_of_residual
#print axioms HasseJump.Clique.Search.LocalSupports.exact_of_residual
#check HasseJump.Clique.Search.LocalSupports.exact_sixteen
#print axioms HasseJump.Clique.Search.LocalSupports.exact_sixteen
#check HasseJump.Clique.Search.LocalSupports.exact_eligible
#print axioms HasseJump.Clique.Search.LocalSupports.exact_eligible
#check HasseJump.Clique.Search.LocalSupports.pts_allowed
#print axioms HasseJump.Clique.Search.LocalSupports.pts_allowed
#check HasseJump.Clique.Search.LocalSupports.pts_send
#print axioms HasseJump.Clique.Search.LocalSupports.pts_send
#check HasseJump.Clique.Search.LocalSupports.pts_select
#print axioms HasseJump.Clique.Search.LocalSupports.pts_select
#check HasseJump.Clique.Search.LocalSupports.redirected
#print axioms HasseJump.Clique.Search.LocalSupports.redirected
#check HasseJump.Clique.Search.LocalSupports.power_bound
#print axioms HasseJump.Clique.Search.LocalSupports.power_bound
#check HasseJump.Clique.Search.LocalSupports.charge
#print axioms HasseJump.Clique.Search.LocalSupports.charge
#check HasseJump.Clique.Search.LocalSupports.adaptive_time
#print axioms HasseJump.Clique.Search.LocalSupports.adaptive_time
#check HasseJump.Clique.Search.LocalSupports.cap
#print axioms HasseJump.Clique.Search.LocalSupports.cap
#check HasseJump.Clique.Search.LocalSupports.capped_tapes
#print axioms HasseJump.Clique.Search.LocalSupports.capped_tapes
#check HasseJump.Clique.Search.LocalSupports.capped_orders
#print axioms HasseJump.Clique.Search.LocalSupports.capped_orders
#check HasseJump.Clique.Search.LocalSupports.optimal_tapes
#print axioms HasseJump.Clique.Search.LocalSupports.optimal_tapes
#check HasseJump.Clique.Search.LocalSupports.optimal_orders
#print axioms HasseJump.Clique.Search.LocalSupports.optimal_orders
#check HasseJump.Clique.Search.Cores.Connected
#print axioms HasseJump.Clique.Search.Cores.Connected
#check HasseJump.Clique.Search.Cores.connected
#print axioms HasseJump.Clique.Search.Cores.connected
#check HasseJump.Clique.Search.Cores.Fits
#print axioms HasseJump.Clique.Search.Cores.Fits
#check HasseJump.Clique.Search.Cores.fits_bounds
#print axioms HasseJump.Clique.Search.Cores.fits_bounds
#check HasseJump.Clique.Search.Cores.expand
#print axioms HasseJump.Clique.Search.Cores.expand
#check HasseJump.Clique.Search.Cores.script
#print axioms HasseJump.Clique.Search.Cores.script
#check HasseJump.Clique.Search.Cores.scripts
#print axioms HasseJump.Clique.Search.Cores.scripts
#check HasseJump.Clique.Search.Cores.assemble
#print axioms HasseJump.Clique.Search.Cores.assemble
#check HasseJump.Clique.Search.Cores.assemble_spec
#print axioms HasseJump.Clique.Search.Cores.assemble_spec
#check HasseJump.Clique.Search.Cores.restrict_fast
#print axioms HasseJump.Clique.Search.Cores.restrict_fast
#check HasseJump.Clique.Search.Cores.call
#print axioms HasseJump.Clique.Search.Cores.call
#check HasseJump.Clique.Search.Cores.OnParts
#print axioms HasseJump.Clique.Search.Cores.OnParts
#check HasseJump.Clique.Search.Cores.assemble_fast
#print axioms HasseJump.Clique.Search.Cores.assemble_fast
#check HasseJump.Clique.Search.Cores.from_parts
#print axioms HasseJump.Clique.Search.Cores.from_parts
#check HasseJump.Clique.Search.Cores.Screen
#print axioms HasseJump.Clique.Search.Cores.Screen
#check HasseJump.Clique.Search.Cores.Sound
#print axioms HasseJump.Clique.Search.Cores.Sound
#check HasseJump.Clique.Search.Cores.Reduced
#print axioms HasseJump.Clique.Search.Cores.Reduced
#check HasseJump.Clique.Search.Cores.query
#print axioms HasseJump.Clique.Search.Cores.query
#check HasseJump.Clique.Search.Cores.restore
#print axioms HasseJump.Clique.Search.Cores.restore
#check HasseJump.Clique.Search.Cores.restore_fits
#print axioms HasseJump.Clique.Search.Cores.restore_fits
#check HasseJump.Clique.Search.Cores.restore_fast
#print axioms HasseJump.Clique.Search.Cores.restore_fast
#check HasseJump.Clique.Search.Cores.reduction
#print axioms HasseJump.Clique.Search.Cores.reduction
#check HasseJump.Clique.Search.Cores.differences
#print axioms HasseJump.Clique.Search.Cores.differences
#check HasseJump.Clique.Search.Cores.Far
#print axioms HasseJump.Clique.Search.Cores.Far
#check HasseJump.Clique.Search.Cores.support_bound
#print axioms HasseJump.Clique.Search.Cores.support_bound
#check HasseJump.Clique.Search.Cores.lower
#print axioms HasseJump.Clique.Search.Cores.lower
#check HasseJump.Clique.Search.Cores.exact_of_core
#print axioms HasseJump.Clique.Search.Cores.exact_of_core
#check HasseJump.Clique.Search.Cores.certified_tapes
#print axioms HasseJump.Clique.Search.Cores.certified_tapes
#check HasseJump.Clique.Search.Cores.screen
#print axioms HasseJump.Clique.Search.Cores.screen
#check HasseJump.Clique.Search.Cores.screen_sound
#print axioms HasseJump.Clique.Search.Cores.screen_sound
#check HasseJump.Clique.Search.Cores.screen_fast
#print axioms HasseJump.Clique.Search.Cores.screen_fast
#check HasseJump.Clique.Search.Cores.screen_miss
#print axioms HasseJump.Clique.Search.Cores.screen_miss
#check HasseJump.Clique.Search.Cores.remaining
#print axioms HasseJump.Clique.Search.Cores.remaining
#check HasseJump.Clique.Search.Cores.exact_iff
#print axioms HasseJump.Clique.Search.Cores.exact_iff
#check HasseJump.Clique.Search.Cores.affordable
#print axioms HasseJump.Clique.Search.Cores.affordable
#check HasseJump.Clique.Search.Cores.affordable_iff
#print axioms HasseJump.Clique.Search.Cores.affordable_iff
#check HasseJump.Clique.Search.Cores.fringe
#print axioms HasseJump.Clique.Search.Cores.fringe
#check HasseJump.Clique.Search.Cores.candidates
#print axioms HasseJump.Clique.Search.Cores.candidates
#check HasseJump.Clique.Search.Cores.prefixes
#print axioms HasseJump.Clique.Search.Cores.prefixes
#check HasseJump.Clique.Search.Cores.windows
#print axioms HasseJump.Clique.Search.Cores.windows
#check HasseJump.Clique.Search.Cores.Framed
#print axioms HasseJump.Clique.Search.Cores.Framed
#check HasseJump.Clique.Search.Cores.Near
#print axioms HasseJump.Clique.Search.Cores.Near
#check HasseJump.Clique.Search.Cores.framed_mem
#print axioms HasseJump.Clique.Search.Cores.framed_mem
#check HasseJump.Clique.Search.Cores.window_mem
#print axioms HasseJump.Clique.Search.Cores.window_mem
#check HasseJump.Clique.Search.Cores.guided
#print axioms HasseJump.Clique.Search.Cores.guided
#check HasseJump.Clique.Search.Cores.window_admits
#print axioms HasseJump.Clique.Search.Cores.window_admits
#check HasseJump.Clique.Search.Cores.fringe_bound
#print axioms HasseJump.Clique.Search.Cores.fringe_bound
#check HasseJump.Clique.Search.Cores.pts_candidates
#print axioms HasseJump.Clique.Search.Cores.pts_candidates
#check HasseJump.Clique.Search.Cores.pts_prefixes
#print axioms HasseJump.Clique.Search.Cores.pts_prefixes
#check HasseJump.Clique.Search.Cores.pts_windows
#print axioms HasseJump.Clique.Search.Cores.pts_windows
#check HasseJump.Clique.Search.Cores.square
#print axioms HasseJump.Clique.Search.Cores.square
#check HasseJump.Clique.Search.Cores.allowance
#print axioms HasseJump.Clique.Search.Cores.allowance
#check HasseJump.Clique.Search.Cores.square_time
#print axioms HasseJump.Clique.Search.Cores.square_time
#check HasseJump.Clique.Search.Cores.allowance_time
#print axioms HasseJump.Clique.Search.Cores.allowance_time
#check HasseJump.Clique.Search.Cores.patches
#print axioms HasseJump.Clique.Search.Cores.patches
#check HasseJump.Clique.Search.Cores.patches_time
#print axioms HasseJump.Clique.Search.Cores.patches_time
#check HasseJump.Clique.Search.Cores.Around
#print axioms HasseJump.Clique.Search.Cores.Around
#check HasseJump.Clique.Search.Cores.extra
#print axioms HasseJump.Clique.Search.Cores.extra
#check HasseJump.Clique.Search.Cores.search
#print axioms HasseJump.Clique.Search.Cores.search
#check HasseJump.Clique.Search.Cores.search_spec
#print axioms HasseJump.Clique.Search.Cores.search_spec
#check HasseJump.Clique.Search.Cores.search_le
#print axioms HasseJump.Clique.Search.Cores.search_le
#check HasseJump.Clique.Search.Cores.search_time
#print axioms HasseJump.Clique.Search.Cores.search_time
#check HasseJump.Clique.Search.Cores.exact_near
#print axioms HasseJump.Clique.Search.Cores.exact_near
#check HasseJump.Clique.Search.Cores.near_self
#print axioms HasseJump.Clique.Search.Cores.near_self
#check HasseJump.Clique.Search.Cores.NearOrders
#print axioms HasseJump.Clique.Search.Cores.NearOrders
#check HasseJump.Clique.Search.Cores.near_iff
#print axioms HasseJump.Clique.Search.Cores.near_iff
#check HasseJump.Clique.Search.Cores.Shift
#print axioms HasseJump.Clique.Search.Cores.Shift
#check HasseJump.Clique.Search.Cores.near_of_shift
#print axioms HasseJump.Clique.Search.Cores.near_of_shift
#check HasseJump.Clique.Search.Cores.Close
#print axioms HasseJump.Clique.Search.Cores.Close
#check HasseJump.Clique.Search.Cores.close_around
#print axioms HasseJump.Clique.Search.Cores.close_around
#check HasseJump.Clique.Search.Cores.exact_shift
#print axioms HasseJump.Clique.Search.Cores.exact_shift
#check HasseJump.Clique.Search.Cores.ApproxOrders
#print axioms HasseJump.Clique.Search.Cores.ApproxOrders
#check HasseJump.Clique.Search.Cores.displacement_iff
#print axioms HasseJump.Clique.Search.Cores.displacement_iff
#check HasseJump.Clique.Search.Cores.refineTest
#print axioms HasseJump.Clique.Search.Cores.refineTest
#check HasseJump.Clique.Search.Cores.refined
#print axioms HasseJump.Clique.Search.Cores.refined
#check HasseJump.Clique.Search.Cores.refined_sound
#print axioms HasseJump.Clique.Search.Cores.refined_sound
#check HasseJump.Clique.Search.Cores.refined_time
#print axioms HasseJump.Clique.Search.Cores.refined_time
#check HasseJump.Clique.Search.Cores.unresolved
#print axioms HasseJump.Clique.Search.Cores.unresolved
#check HasseJump.Clique.Search.Cores.unrestricted_iff
#print axioms HasseJump.Clique.Search.Cores.unrestricted_iff
#check HasseJump.Clique.Search.Cores.natural
#print axioms HasseJump.Clique.Search.Cores.natural
#check HasseJump.Clique.Search.Cores.natural_time
#print axioms HasseJump.Clique.Search.Cores.natural_time
#check HasseJump.Clique.Search.Cores.natural_iff
#print axioms HasseJump.Clique.Search.Cores.natural_iff
#check HasseJump.Clique.Search.Cores.pieces
#print axioms HasseJump.Clique.Search.Cores.pieces
#check HasseJump.Clique.Search.Cores.pieces_time
#print axioms HasseJump.Clique.Search.Cores.pieces_time
#check HasseJump.Clique.Search.Cores.LocalFit
#print axioms HasseJump.Clique.Search.Cores.LocalFit
#check HasseJump.Clique.Search.Cores.pieces_spec
#print axioms HasseJump.Clique.Search.Cores.pieces_spec
#check HasseJump.Clique.Search.Cores.local_sufficient
#print axioms HasseJump.Clique.Search.Cores.local_sufficient
#check HasseJump.Clique.Search.Cores.orderOf
#print axioms HasseJump.Clique.Search.Cores.orderOf
#check HasseJump.Clique.Search.Cores.guide
#print axioms HasseJump.Clique.Search.Cores.guide
#check HasseJump.Clique.Search.Cores.guide_ok
#print axioms HasseJump.Clique.Search.Cores.guide_ok
#check HasseJump.Clique.Search.Cores.both
#print axioms HasseJump.Clique.Search.Cores.both
#check HasseJump.Clique.Search.Cores.combined
#print axioms HasseJump.Clique.Search.Cores.combined
#check HasseJump.Clique.Search.Cores.combined_time
#print axioms HasseJump.Clique.Search.Cores.combined_time
#check HasseJump.Clique.Search.Cores.combined_spec
#print axioms HasseJump.Clique.Search.Cores.combined_spec
#check HasseJump.Clique.Search.Cores.dominates
#print axioms HasseJump.Clique.Search.Cores.dominates
#check HasseJump.Clique.Search.Cores.ExactCase
#print axioms HasseJump.Clique.Search.Cores.ExactCase
#check HasseJump.Clique.Search.Cores.combined_exact
#print axioms HasseJump.Clique.Search.Cores.combined_exact
#check HasseJump.Clique.Search.Cores.family
#print axioms HasseJump.Clique.Search.Cores.family
#check HasseJump.Clique.Search.Cores.natural_family
#print axioms HasseJump.Clique.Search.Cores.natural_family
#check HasseJump.Clique.Search.Cores.combined_of_distance
#print axioms HasseJump.Clique.Search.Cores.combined_of_distance
#check HasseJump.Clique.Search.Cores.column
#print axioms HasseJump.Clique.Search.Cores.column
#check HasseJump.Clique.Search.Cores.extension
#print axioms HasseJump.Clique.Search.Cores.extension
#check HasseJump.Clique.Search.Cores.extension_time
#print axioms HasseJump.Clique.Search.Cores.extension_time
#check HasseJump.Clique.Search.Cores.extension_perm
#print axioms HasseJump.Clique.Search.Cores.extension_perm
#check HasseJump.Clique.Search.Cores.extension_respects
#print axioms HasseJump.Clique.Search.Cores.extension_respects
#check HasseJump.Clique.Search.Cores.shift_of_long
#print axioms HasseJump.Clique.Search.Cores.shift_of_long
#check HasseJump.Clique.Search.Cores.Forward
#print axioms HasseJump.Clique.Search.Cores.Forward
#check HasseJump.Clique.Search.Cores.forward_shift
#print axioms HasseJump.Clique.Search.Cores.forward_shift
#check HasseJump.Clique.Search.Cores.ForwardFamily
#print axioms HasseJump.Clique.Search.Cores.ForwardFamily
#check HasseJump.Clique.Search.Cores.forward_case
#print axioms HasseJump.Clique.Search.Cores.forward_case
#check HasseJump.Clique.Search.Cores.forward_exact
#print axioms HasseJump.Clique.Search.Cores.forward_exact
#check HasseJump.Clique.Search.Cores.Renaming
#print axioms HasseJump.Clique.Search.Cores.Renaming
#check HasseJump.Clique.Search.Cores.same_edges
#print axioms HasseJump.Clique.Search.Cores.same_edges
#check HasseJump.Clique.Search.Cores.same_width
#print axioms HasseJump.Clique.Search.Cores.same_width
#check HasseJump.Clique.Search.Cores.transport
#print axioms HasseJump.Clique.Search.Cores.transport
#check HasseJump.Clique.Search.Cores.Tails
#print axioms HasseJump.Clique.Search.Cores.Tails
#check HasseJump.Clique.Search.Cores.tails_forward
#print axioms HasseJump.Clique.Search.Cores.tails_forward
#check HasseJump.Clique.Search.Cores.tails_exact
#print axioms HasseJump.Clique.Search.Cores.tails_exact
#check HasseJump.Clique.Search.Cores.forward_around
#print axioms HasseJump.Clique.Search.Cores.forward_around
#check HasseJump.Clique.Search.Cores.Mixed
#print axioms HasseJump.Clique.Search.Cores.Mixed
#check HasseJump.Clique.Search.Cores.mixed_case
#print axioms HasseJump.Clique.Search.Cores.mixed_case
#check HasseJump.Clique.Search.Cores.mixed_tails
#print axioms HasseJump.Clique.Search.Cores.mixed_tails
#check HasseJump.Clique.Search.Cores.mixed_exact
#print axioms HasseJump.Clique.Search.Cores.mixed_exact

section CoreSearchAudit
open HasseTreedepth Param HasseJump.Clique.Search

example (M : CostModel) (d : Bool) (e : ℕ) :
    Exterior.Tapes M d (fun _ => True) id ↔
      Cores.ApproxOrders d e M (Cores.Reduced (Cores.refined d e Cores.extension)) :=
  Cores.unrestricted_iff d e Cores.extension (Cores.extension_time M d)

example (M : CostModel) (d : Bool) :
    Exterior.Tapes M d (Cores.Mixed d 0) id := (Cores.mixed_exact M d 0).1

#eval show IO Unit from do
  let xs := List.range 5
  let a := Cores.windows 5 3 xs
  let b := Cores.windows 5 4 xs
  unless !a.contains [0,2] && b.contains [0,2] &&
      (Exterior.intervals 5 [0,2,1,3,4]).all b.contains &&
      (Cores.windows 0 1 []).contains [] do
    throw (IO.userError "prefix uncertainty or the empty window")
  IO.println "core prefix and displacement checks passed"

end CoreSearchAudit

section TraceSearchAudit
open HasseTreedepth Param HasseJump.Clique.Search Cores

example (M : CostModel) (d : Bool) (e l : ℕ) :
    Exterior.Tapes M d (fun _ => True) id ↔ Traces.Help d e l M (Traces.remains d e l) :=
  Traces.unrestricted d e l M

example (p : Poset) (d : Bool) (j D : ℕ) (h : Traces.Degree p D) :
    Traces.decideAt d j D p = true ↔ Profiles.width d p ≤ j :=
  Traces.decide_degree d j D p h

example (p : Poset) (d : Bool) (h : Prune.Ferrers p) :
    LocalSupports.PresentsAt d p (Prune.choose d p) (Profiles.width d p) :=
  Prune.ferrers_minimum d p h

#eval show IO Unit from do
  let p := Exterior.Matching.diagram 2
  unless (Traces.bank p 0 3).isEmpty && (Traces.bank p 0 4).length == 4 &&
      Prune.passes true p && Prune.passes false p do
    throw (IO.userError "zero-rank matching cuts or pruning")
  IO.println "rank and pruning checks passed"

end TraceSearchAudit

section GridTraceAudit
open HasseTreedepth Param HasseJump.Clique.Search Cores Traces

example (e l N : ℕ) :
    ∃ p : Poset, N ≤ p.code.N ∧ p.code.height = 2 ∧ Degree p 4 ∧
      ∀ d, Grid.scale e l ≤ Profiles.width d p ∧ Profiles.width d p ≤ 6*Grid.scale e l + 2 ∧
        Grid.Blocked d e l (Grid.scale e l) p ∧ remains d e l p :=
  Grid.unbounded e l N

example (d : Bool) (e l r : ℕ) :
    ¬ ∃ t, treeModel.Runs (optimalList d) t ∧ Parts.ByPalette d (Grid.Failures e l r) t :=
  Grid.no_writer d e l r

example (M : CostModel) (d : Bool) (e l b r : ℕ) :
    Exterior.Tapes M d (fun _ => True) id ↔
      Grid.SparseHelp d e l b r M (Grid.residual d e l b) :=
  Grid.reduced_iff d e l b r M

example (e l b r L N : ℕ) :
    ∃ p : Poset, N ≤ p.code.N ∧ p.code.height = 2 ∧ Degree p 4 ∧
      ∀ d, Profiles.width d p ≤ 6*(2^r * Grid.neededRank e l b L + 1) + 2 ∧
        Grid.residual d e l b p ∧
        ∀ H, Grid.Layer d e l b r p H → ∃ z ∈ H, L < z.1.length :=
  Grid.long_required e l b r L N

#eval show IO Unit from do
  let zero := Grid.expand 4 [] 0
  let once := Grid.expand 4 [] 1
  let twice := Grid.expand 4 [] 2
  unless zero.contains [] && !zero.contains [0,2] && once.contains [0,2] &&
      !once.contains [0,1,2] && twice.contains [0,1,2,3] &&
      Grid.cutoff 3 1 2 == 20 do
    throw (IO.userError "union rounds or trace cutoff")
  IO.println "grid union and cutoff checks passed"

end GridTraceAudit

#check HasseJump.Clique.Search.Cores.Traces.Grid.Adj
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Adj
#check HasseJump.Clique.Search.Cores.Traces.Grid.cells
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.cells
#check HasseJump.Clique.Search.Cores.Traces.Grid.Tail
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Tail
#check HasseJump.Clique.Search.Cores.Traces.Grid.completions
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.completions
#check HasseJump.Clique.Search.Cores.Traces.Grid.flip
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.flip
#check HasseJump.Clique.Search.Cores.Traces.Grid.hard_of_rank
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.hard_of_rank
#check HasseJump.Clique.Search.Cores.Traces.Grid.mass_large
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.mass_large
#check HasseJump.Clique.Search.Cores.Traces.Grid.cutoff
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.cutoff
#check HasseJump.Clique.Search.Cores.Traces.Grid.choose_large
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.choose_large
#check HasseJump.Clique.Search.Cores.Traces.Grid.guideCap
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.guideCap
#check HasseJump.Clique.Search.Cores.Traces.Grid.threshold
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.threshold
#check HasseJump.Clique.Search.Cores.Traces.Grid.cap
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.cap
#check HasseJump.Clique.Search.Cores.Traces.Grid.overflow
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.overflow
#check HasseJump.Clique.Search.Cores.Traces.Grid.rank_bound
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.rank_bound
#check HasseJump.Clique.Search.Cores.Traces.Grid.Occurs
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Occurs
#check HasseJump.Clique.Search.Cores.Traces.Grid.balanced
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.balanced
#check HasseJump.Clique.Search.Cores.Traces.Grid.Induced
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Induced
#check HasseJump.Clique.Search.Cores.Traces.Grid.witness
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.witness
#check HasseJump.Clique.Search.Cores.Traces.Grid.lower
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.lower
#check HasseJump.Clique.Search.Cores.Traces.Grid.forced
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.forced
#check HasseJump.Clique.Search.Cores.Traces.Grid.width_of_positions
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.width_of_positions
#check HasseJump.Clique.Search.Cores.Traces.Grid.position
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.position
#check HasseJump.Clique.Search.Cores.Traces.Grid.position_injective
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.position_injective
#check HasseJump.Clique.Search.Cores.Traces.Grid.position_span
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.position_span
#check HasseJump.Clique.Search.Cores.Traces.Grid.linear_palette
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.linear_palette
#check HasseJump.Clique.Search.Cores.Traces.Grid.palette
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.palette
#check HasseJump.Clique.Search.Cores.Traces.Grid.distinct_profiles
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.distinct_profiles
#check HasseJump.Clique.Search.Cores.Traces.Grid.connected_of_tail
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.connected_of_tail
#check HasseJump.Clique.Search.Cores.Traces.Grid.degree_of_tail
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.degree_of_tail
#check HasseJump.Clique.Search.Cores.Traces.Grid.family
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.family
#check HasseJump.Clique.Search.Cores.Traces.Grid.attained
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.attained
#check HasseJump.Clique.Search.Cores.Traces.Grid.full_family
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.full_family
#check HasseJump.Clique.Search.Cores.Traces.Grid.survives_any
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.survives_any
#check HasseJump.Clique.Search.Cores.Traces.Grid.survives
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.survives
#check HasseJump.Clique.Search.Cores.Traces.Grid.Light
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Light
#check HasseJump.Clique.Search.Cores.Traces.Grid.light_of_degree
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.light_of_degree
#check HasseJump.Clique.Search.Cores.Traces.Grid.light_fixed
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.light_fixed
#check HasseJump.Clique.Search.Cores.Traces.Grid.light_tail
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.light_tail
#check HasseJump.Clique.Search.Cores.Traces.Grid.Light.few
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Light.few
#check HasseJump.Clique.Search.Cores.Traces.Grid.certify
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.certify
#check HasseJump.Clique.Search.Cores.Traces.Grid.widen
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.widen
#check HasseJump.Clique.Search.Cores.Traces.Grid.widen_sound
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.widen_sound
#check HasseJump.Clique.Search.Cores.Traces.Grid.widen_time
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.widen_time
#check HasseJump.Clique.Search.Cores.Traces.Grid.widen_miss
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.widen_miss
#check HasseJump.Clique.Search.Cores.Traces.Grid.sharpened
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.sharpened
#check HasseJump.Clique.Search.Cores.Traces.Grid.Mixed
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Mixed
#check HasseJump.Clique.Search.Cores.Traces.Grid.mixed_exact
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.mixed_exact
#check HasseJump.Clique.Search.Cores.Traces.Grid.AllLight
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.AllLight
#check HasseJump.Clique.Search.Cores.Traces.Grid.all_light_width
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.all_light_width
#check HasseJump.Clique.Search.Cores.Traces.Grid.polynomial
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.polynomial
#check HasseJump.Clique.Search.Cores.Traces.Grid.all_light_of_degree
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.all_light_of_degree
#check HasseJump.Clique.Search.Cores.Traces.Grid.induced_tail
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.induced_tail
#check HasseJump.Clique.Search.Cores.Traces.Grid.Blocked
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Blocked
#check HasseJump.Clique.Search.Cores.Traces.Grid.blocks
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.blocks
#check HasseJump.Clique.Search.Cores.Traces.Grid.obstruction
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.obstruction
#check HasseJump.Clique.Search.Cores.Traces.Grid.scale
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.scale
#check HasseJump.Clique.Search.Cores.Traces.Grid.unbounded
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.unbounded
#check HasseJump.Clique.Search.Cores.Traces.Grid.size_necessary
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.size_necessary
#check HasseJump.Clique.Search.Cores.Traces.Grid.exponent_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.exponent_iff
#check HasseJump.Clique.Search.Cores.Traces.Grid.few_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.few_iff
#check HasseJump.Clique.Search.Cores.Traces.Grid.writer_size_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.writer_size_iff
#check HasseJump.Clique.Search.Cores.Traces.Grid.exact_of_size_bound
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.exact_of_size_bound
#check HasseJump.Clique.Search.Cores.Traces.Grid.Failures
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Failures
#check HasseJump.Clique.Search.Cores.Traces.Grid.exceeds
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.exceeds
#check HasseJump.Clique.Search.Cores.Traces.Grid.not_few
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.not_few
#check HasseJump.Clique.Search.Cores.Traces.Grid.no_writer
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.no_writer
#check HasseJump.Clique.Search.Cores.Traces.Grid.expand
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.expand
#check HasseJump.Clique.Search.Cores.Traces.Grid.pts_expand
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.pts_expand
#check HasseJump.Clique.Search.Cores.Traces.Grid.expand_mem
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.expand_mem
#check HasseJump.Clique.Search.Cores.Traces.Grid.expand_small
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.expand_small
#check HasseJump.Clique.Search.Cores.Traces.Grid.expand_union
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.expand_union
#check HasseJump.Clique.Search.Cores.Traces.Grid.advance
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.advance
#check HasseJump.Clique.Search.Cores.Traces.Grid.marks
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.marks
#check HasseJump.Clique.Search.Cores.Traces.Grid.marked
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.marked
#check HasseJump.Clique.Search.Cores.Traces.Grid.total
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.total
#check HasseJump.Clique.Search.Cores.Traces.Grid.sparse
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.sparse
#check HasseJump.Clique.Search.Cores.Traces.Grid.expand_le
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.expand_le
#check HasseJump.Clique.Search.Cores.Traces.Grid.rebuild
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.rebuild
#check HasseJump.Clique.Search.Cores.Traces.Grid.Needs
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Needs
#check HasseJump.Clique.Search.Cores.Traces.Grid.Layer
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.Layer
#check HasseJump.Clique.Search.Cores.Traces.Grid.SparseHelp
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.SparseHelp
#check HasseJump.Clique.Search.Cores.Traces.Grid.seeds
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.seeds
#check HasseJump.Clique.Search.Cores.Traces.Grid.fill
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.fill
#check HasseJump.Clique.Search.Cores.Traces.Grid.generated
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.generated
#check HasseJump.Clique.Search.Cores.Traces.Grid.sparse_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.sparse_iff
#check HasseJump.Clique.Search.Cores.Traces.Grid.residual
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.residual
#check HasseJump.Clique.Search.Cores.Traces.Grid.reduced_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.reduced_iff
#check HasseJump.Clique.Search.Cores.Traces.Grid.unassisted
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.unassisted
#check HasseJump.Clique.Search.Cores.Traces.Grid.subadditive
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.subadditive
#check HasseJump.Clique.Search.Cores.Traces.Grid.layers_low
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.layers_low
#check HasseJump.Clique.Search.Cores.Traces.Grid.high_mark
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.high_mark
#check HasseJump.Clique.Search.Cores.Traces.Grid.long_hint
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.long_hint
#check HasseJump.Clique.Search.Cores.Traces.Grid.neededRank
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.neededRank
#check HasseJump.Clique.Search.Cores.Traces.Grid.long_required
#print axioms HasseJump.Clique.Search.Cores.Traces.Grid.long_required

#check HasseJump.Clique.Search.Cores.row
#print axioms HasseJump.Clique.Search.Cores.row
#check HasseJump.Clique.Search.Cores.far_of_codegree
#print axioms HasseJump.Clique.Search.Cores.far_of_codegree
#check HasseJump.Clique.Search.Cores.append_fast
#print axioms HasseJump.Clique.Search.Cores.append_fast
#check HasseJump.Clique.Search.Cores.Traces.Hint
#print axioms HasseJump.Clique.Search.Cores.Traces.Hint
#check HasseJump.Clique.Search.Cores.Traces.State
#print axioms HasseJump.Clique.Search.Cores.Traces.State
#check HasseJump.Clique.Search.Cores.Traces.add
#print axioms HasseJump.Clique.Search.Cores.Traces.add
#check HasseJump.Clique.Search.Cores.Traces.test
#print axioms HasseJump.Clique.Search.Cores.Traces.test
#check HasseJump.Clique.Search.Cores.Traces.seed
#print axioms HasseJump.Clique.Search.Cores.Traces.seed
#check HasseJump.Clique.Search.Cores.Traces.branch
#print axioms HasseJump.Clique.Search.Cores.Traces.branch
#check HasseJump.Clique.Search.Cores.Traces.step
#print axioms HasseJump.Clique.Search.Cores.Traces.step
#check HasseJump.Clique.Search.Cores.Traces.enumerate
#print axioms HasseJump.Clique.Search.Cores.Traces.enumerate
#check HasseJump.Clique.Search.Cores.Traces.sides
#print axioms HasseJump.Clique.Search.Cores.Traces.sides
#check HasseJump.Clique.Search.Cores.Traces.mem_sides
#print axioms HasseJump.Clique.Search.Cores.Traces.mem_sides
#check HasseJump.Clique.Search.Cores.Traces.Exact
#print axioms HasseJump.Clique.Search.Cores.Traces.Exact
#check HasseJump.Clique.Search.Cores.Traces.test_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.test_iff
#check HasseJump.Clique.Search.Cores.Traces.initial
#print axioms HasseJump.Clique.Search.Cores.Traces.initial
#check HasseJump.Clique.Search.Cores.Traces.add_eq
#print axioms HasseJump.Clique.Search.Cores.Traces.add_eq
#check HasseJump.Clique.Search.Cores.Traces.advance_exact
#print axioms HasseJump.Clique.Search.Cores.Traces.advance_exact
#check HasseJump.Clique.Search.Cores.Traces.Exact.count
#print axioms HasseJump.Clique.Search.Cores.Traces.Exact.count
#check HasseJump.Clique.Search.Cores.Traces.Exact.full
#print axioms HasseJump.Clique.Search.Cores.Traces.Exact.full
#check HasseJump.Clique.Search.Cores.Traces.Exact.length
#print axioms HasseJump.Clique.Search.Cores.Traces.Exact.length
#check HasseJump.Clique.Search.Cores.Traces.complete
#print axioms HasseJump.Clique.Search.Cores.Traces.complete
#check HasseJump.Clique.Search.Cores.Traces.enumerate_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.enumerate_iff
#check HasseJump.Clique.Search.Cores.Traces.pts_test
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_test
#check HasseJump.Clique.Search.Cores.Traces.pts_add
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_add
#check HasseJump.Clique.Search.Cores.Traces.pts_seed
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_seed
#check HasseJump.Clique.Search.Cores.Traces.pts_step
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_step
#check HasseJump.Clique.Search.Cores.Traces.pts_enumerate
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_enumerate
#check HasseJump.Clique.Search.Cores.Traces.mass
#print axioms HasseJump.Clique.Search.Cores.Traces.mass
#check HasseJump.Clique.Search.Cores.Traces.bank
#print axioms HasseJump.Clique.Search.Cores.Traces.bank
#check HasseJump.Clique.Search.Cores.Traces.fits
#print axioms HasseJump.Clique.Search.Cores.Traces.fits
#check HasseJump.Clique.Search.Cores.Traces.exponent
#print axioms HasseJump.Clique.Search.Cores.Traces.exponent
#check HasseJump.Clique.Search.Cores.Traces.directory
#print axioms HasseJump.Clique.Search.Cores.Traces.directory
#check HasseJump.Clique.Search.Cores.Traces.mass_positive
#print axioms HasseJump.Clique.Search.Cores.Traces.mass_positive
#check HasseJump.Clique.Search.Cores.Traces.mass_le
#print axioms HasseJump.Clique.Search.Cores.Traces.mass_le
#check HasseJump.Clique.Search.Cores.Traces.mass_mono
#print axioms HasseJump.Clique.Search.Cores.Traces.mass_mono
#check HasseJump.Clique.Search.Cores.Traces.bank_spec
#print axioms HasseJump.Clique.Search.Cores.Traces.bank_spec
#check HasseJump.Clique.Search.Cores.Traces.bank_mem
#print axioms HasseJump.Clique.Search.Cores.Traces.bank_mem
#check HasseJump.Clique.Search.Cores.Traces.fits_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.fits_iff
#check HasseJump.Clique.Search.Cores.Traces.exponent_spec
#print axioms HasseJump.Clique.Search.Cores.Traces.exponent_spec
#check HasseJump.Clique.Search.Cores.Traces.directory_spec
#print axioms HasseJump.Clique.Search.Cores.Traces.directory_spec
#check HasseJump.Clique.Search.Cores.Traces.scan_time
#print axioms HasseJump.Clique.Search.Cores.Traces.scan_time
#check HasseJump.Clique.Search.Cores.Traces.Request
#print axioms HasseJump.Clique.Search.Cores.Traces.Request
#check HasseJump.Clique.Search.Cores.Traces.bank_time
#print axioms HasseJump.Clique.Search.Cores.Traces.bank_time
#check HasseJump.Clique.Search.Cores.Traces.fee
#print axioms HasseJump.Clique.Search.Cores.Traces.fee
#check HasseJump.Clique.Search.Cores.Traces.exponent_time
#print axioms HasseJump.Clique.Search.Cores.Traces.exponent_time
#check HasseJump.Clique.Search.Cores.Traces.directory_time
#print axioms HasseJump.Clique.Search.Cores.Traces.directory_time
#check HasseJump.Clique.Search.Cores.Traces.Low
#print axioms HasseJump.Clique.Search.Cores.Traces.Low
#check HasseJump.Clique.Search.Cores.Traces.context_low
#print axioms HasseJump.Clique.Search.Cores.Traces.context_low
#check HasseJump.Clique.Search.Cores.Traces.low
#print axioms HasseJump.Clique.Search.Cores.Traces.low
#check HasseJump.Clique.Search.Cores.Traces.all_guided
#print axioms HasseJump.Clique.Search.Cores.Traces.all_guided
#check HasseJump.Clique.Search.Cores.Traces.admits
#print axioms HasseJump.Clique.Search.Cores.Traces.admits
#check HasseJump.Clique.Search.Cores.Traces.succeeds
#print axioms HasseJump.Clique.Search.Cores.Traces.succeeds
#check HasseJump.Clique.Search.Cores.Traces.succeeds_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.succeeds_iff
#check HasseJump.Clique.Search.Cores.Traces.first
#print axioms HasseJump.Clique.Search.Cores.Traces.first
#check HasseJump.Clique.Search.Cores.Traces.first_eq
#print axioms HasseJump.Clique.Search.Cores.Traces.first_eq
#check HasseJump.Clique.Search.Cores.Traces.optimalList
#print axioms HasseJump.Clique.Search.Cores.Traces.optimalList
#check HasseJump.Clique.Search.Cores.Traces.optimal_length
#print axioms HasseJump.Clique.Search.Cores.Traces.optimal_length
#check HasseJump.Clique.Search.Cores.Traces.discover
#print axioms HasseJump.Clique.Search.Cores.Traces.discover
#check HasseJump.Clique.Search.Cores.Traces.discover_spec
#print axioms HasseJump.Clique.Search.Cores.Traces.discover_spec
#check HasseJump.Clique.Search.Cores.Traces.price
#print axioms HasseJump.Clique.Search.Cores.Traces.price
#check HasseJump.Clique.Search.Cores.Traces.budget
#print axioms HasseJump.Clique.Search.Cores.Traces.budget
#check HasseJump.Clique.Search.Cores.Traces.trial_time
#print axioms HasseJump.Clique.Search.Cores.Traces.trial_time
#check HasseJump.Clique.Search.Cores.Traces.first_time
#print axioms HasseJump.Clique.Search.Cores.Traces.first_time
#check HasseJump.Clique.Search.Cores.Traces.optimalList_time
#print axioms HasseJump.Clique.Search.Cores.Traces.optimalList_time
#check HasseJump.Clique.Search.Cores.Traces.discover_time
#print axioms HasseJump.Clique.Search.Cores.Traces.discover_time
#check HasseJump.Clique.Search.Cores.Traces.Few
#print axioms HasseJump.Clique.Search.Cores.Traces.Few
#check HasseJump.Clique.Search.Cores.Traces.affordable_budget
#print axioms HasseJump.Clique.Search.Cores.Traces.affordable_budget
#check HasseJump.Clique.Search.Cores.Traces.exact_of_few
#print axioms HasseJump.Clique.Search.Cores.Traces.exact_of_few
#check HasseJump.Clique.Search.Cores.Traces.writer_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.writer_iff
#check HasseJump.Clique.Search.Cores.Traces.neighbors
#print axioms HasseJump.Clique.Search.Cores.Traces.neighbors
#check HasseJump.Clique.Search.Cores.Traces.vicinity
#print axioms HasseJump.Clique.Search.Cores.Traces.vicinity
#check HasseJump.Clique.Search.Cores.Traces.vicinity_size
#print axioms HasseJump.Clique.Search.Cores.Traces.vicinity_size
#check HasseJump.Clique.Search.Cores.Traces.centers
#print axioms HasseJump.Clique.Search.Cores.Traces.centers
#check HasseJump.Clique.Search.Cores.Traces.Confined
#print axioms HasseJump.Clique.Search.Cores.Traces.Confined
#check HasseJump.Clique.Search.Cores.Traces.zone
#print axioms HasseJump.Clique.Search.Cores.Traces.zone
#check HasseJump.Clique.Search.Cores.Traces.cover
#print axioms HasseJump.Clique.Search.Cores.Traces.cover
#check HasseJump.Clique.Search.Cores.Traces.confined_eq
#print axioms HasseJump.Clique.Search.Cores.Traces.confined_eq
#check HasseJump.Clique.Search.Cores.Traces.Radius
#print axioms HasseJump.Clique.Search.Cores.Traces.Radius
#check HasseJump.Clique.Search.Cores.Traces.Degree
#print axioms HasseJump.Clique.Search.Cores.Traces.Degree
#check HasseJump.Clique.Search.Cores.Traces.Degree.radius
#print axioms HasseJump.Clique.Search.Cores.Traces.Degree.radius
#check HasseJump.Clique.Search.Cores.Traces.mass_bound
#print axioms HasseJump.Clique.Search.Cores.Traces.mass_bound
#check HasseJump.Clique.Search.Cores.Traces.degree_bound
#print axioms HasseJump.Clique.Search.Cores.Traces.degree_bound
#check HasseJump.Clique.Search.Cores.Traces.limit
#print axioms HasseJump.Clique.Search.Cores.Traces.limit
#check HasseJump.Clique.Search.Cores.Traces.localBit
#print axioms HasseJump.Clique.Search.Cores.Traces.localBit
#check HasseJump.Clique.Search.Cores.Traces.decideAt
#print axioms HasseJump.Clique.Search.Cores.Traces.decideAt
#check HasseJump.Clique.Search.Cores.Traces.local_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.local_iff
#check HasseJump.Clique.Search.Cores.Traces.decide_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.decide_iff
#check HasseJump.Clique.Search.Cores.Traces.degree_part
#print axioms HasseJump.Clique.Search.Cores.Traces.degree_part
#check HasseJump.Clique.Search.Cores.Traces.decide_degree
#print axioms HasseJump.Clique.Search.Cores.Traces.decide_degree
#check HasseJump.Clique.Search.Cores.Traces.pts_localBit
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_localBit
#check HasseJump.Clique.Search.Cores.Traces.pts_decideAt
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_decideAt
#check HasseJump.Clique.Search.Cores.Prune.Same
#print axioms HasseJump.Clique.Search.Cores.Prune.Same
#check HasseJump.Clique.Search.Cores.Prune.Removable
#print axioms HasseJump.Clique.Search.Cores.Prune.Removable
#check HasseJump.Clique.Search.Cores.Prune.Hereditary
#print axioms HasseJump.Clique.Search.Cores.Prune.Hereditary
#check HasseJump.Clique.Search.Cores.Prune.Thin
#print axioms HasseJump.Clique.Search.Cores.Prune.Thin
#check HasseJump.Clique.Search.Cores.Prune.arc
#print axioms HasseJump.Clique.Search.Cores.Prune.arc
#check HasseJump.Clique.Search.Cores.Prune.agrees
#print axioms HasseJump.Clique.Search.Cores.Prune.agrees
#check HasseJump.Clique.Search.Cores.Prune.equalPair
#print axioms HasseJump.Clique.Search.Cores.Prune.equalPair
#check HasseJump.Clique.Search.Cores.Prune.mates
#print axioms HasseJump.Clique.Search.Cores.Prune.mates
#check HasseJump.Clique.Search.Cores.Prune.choices
#print axioms HasseJump.Clique.Search.Cores.Prune.choices
#check HasseJump.Clique.Search.Cores.Prune.advance
#print axioms HasseJump.Clique.Search.Cores.Prune.advance
#check HasseJump.Clique.Search.Cores.Prune.order
#print axioms HasseJump.Clique.Search.Cores.Prune.order
#check HasseJump.Clique.Search.Cores.Prune.passes
#print axioms HasseJump.Clique.Search.Cores.Prune.passes
#check HasseJump.Clique.Search.Cores.Prune.remaining
#print axioms HasseJump.Clique.Search.Cores.Prune.remaining
#check HasseJump.Clique.Search.Cores.Prune.mem_remaining
#print axioms HasseJump.Clique.Search.Cores.Prune.mem_remaining
#check HasseJump.Clique.Search.Cores.Prune.agrees_iff
#print axioms HasseJump.Clique.Search.Cores.Prune.agrees_iff
#check HasseJump.Clique.Search.Cores.Prune.mem_mates
#print axioms HasseJump.Clique.Search.Cores.Prune.mem_mates
#check HasseJump.Clique.Search.Cores.Prune.mem_choices
#print axioms HasseJump.Clique.Search.Cores.Prune.mem_choices
#check HasseJump.Clique.Search.Cores.Prune.obstructed
#print axioms HasseJump.Clique.Search.Cores.Prune.obstructed
#check HasseJump.Clique.Search.Cores.Prune.suffix
#print axioms HasseJump.Clique.Search.Cores.Prune.suffix
#check HasseJump.Clique.Search.Cores.Prune.listed
#print axioms HasseJump.Clique.Search.Cores.Prune.listed
#check HasseJump.Clique.Search.Cores.Prune.failure
#print axioms HasseJump.Clique.Search.Cores.Prune.failure
#check HasseJump.Clique.Search.Cores.Prune.replace
#print axioms HasseJump.Clique.Search.Cores.Prune.replace
#check HasseJump.Clique.Search.Cores.Prune.replace_eq
#print axioms HasseJump.Clique.Search.Cores.Prune.replace_eq
#check HasseJump.Clique.Search.Cores.Prune.passes_iff
#print axioms HasseJump.Clique.Search.Cores.Prune.passes_iff
#check HasseJump.Clique.Search.Cores.Prune.double
#print axioms HasseJump.Clique.Search.Cores.Prune.double
#check HasseJump.Clique.Search.Cores.Prune.duplicate
#print axioms HasseJump.Clique.Search.Cores.Prune.duplicate
#check HasseJump.Clique.Search.Cores.Prune.duplicate_eq
#print axioms HasseJump.Clique.Search.Cores.Prune.duplicate_eq
#check HasseJump.Clique.Search.Cores.Prune.double_quiet
#print axioms HasseJump.Clique.Search.Cores.Prune.double_quiet
#check HasseJump.Clique.Search.Cores.Prune.double_size
#print axioms HasseJump.Clique.Search.Cores.Prune.double_size
#check HasseJump.Clique.Search.Cores.Prune.double_pull
#print axioms HasseJump.Clique.Search.Cores.Prune.double_pull
#check HasseJump.Clique.Search.Cores.Prune.put
#print axioms HasseJump.Clique.Search.Cores.Prune.put
#check HasseJump.Clique.Search.Cores.Prune.build
#print axioms HasseJump.Clique.Search.Cores.Prune.build
#check HasseJump.Clique.Search.Cores.Prune.Built
#print axioms HasseJump.Clique.Search.Cores.Prune.Built
#check HasseJump.Clique.Search.Cores.Prune.Built.twin
#print axioms HasseJump.Clique.Search.Cores.Prune.Built.twin
#check HasseJump.Clique.Search.Cores.Prune.Built.isolate
#print axioms HasseJump.Clique.Search.Cores.Prune.Built.isolate
#check HasseJump.Clique.Search.Cores.Prune.Built.attach
#print axioms HasseJump.Clique.Search.Cores.Prune.Built.attach
#check HasseJump.Clique.Search.Cores.Prune.rebuild
#print axioms HasseJump.Clique.Search.Cores.Prune.rebuild
#check HasseJump.Clique.Search.Cores.Prune.pts_mates
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_mates
#check HasseJump.Clique.Search.Cores.Prune.pts_choices
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_choices
#check HasseJump.Clique.Search.Cores.Prune.pts_advance
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_advance
#check HasseJump.Clique.Search.Cores.Prune.space
#print axioms HasseJump.Clique.Search.Cores.Prune.space
#check HasseJump.Clique.Search.Cores.Prune.pts_order
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_order
#check HasseJump.Clique.Search.Cores.Prune.pts_passes
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_passes
#check HasseJump.Clique.Search.Cores.Prune.plan
#print axioms HasseJump.Clique.Search.Cores.Prune.plan
#check HasseJump.Clique.Search.Cores.Prune.pts_plan
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_plan
#check HasseJump.Clique.Search.Cores.Prune.pts_put
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_put
#check HasseJump.Clique.Search.Cores.Prune.build_size
#print axioms HasseJump.Clique.Search.Cores.Prune.build_size
#check HasseJump.Clique.Search.Cores.Prune.pts_build
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_build
#check HasseJump.Clique.Search.Cores.Prune.raw
#print axioms HasseJump.Clique.Search.Cores.Prune.raw
#check HasseJump.Clique.Search.Cores.Prune.raw_spec
#print axioms HasseJump.Clique.Search.Cores.Prune.raw_spec
#check HasseJump.Clique.Search.Cores.Prune.three
#print axioms HasseJump.Clique.Search.Cores.Prune.three
#check HasseJump.Clique.Search.Cores.Prune.choose
#print axioms HasseJump.Clique.Search.Cores.Prune.choose
#check HasseJump.Clique.Search.Cores.Prune.screen
#print axioms HasseJump.Clique.Search.Cores.Prune.screen
#check HasseJump.Clique.Search.Cores.Prune.minimum
#print axioms HasseJump.Clique.Search.Cores.Prune.minimum
#check HasseJump.Clique.Search.Cores.Prune.sound
#print axioms HasseJump.Clique.Search.Cores.Prune.sound
#check HasseJump.Clique.Search.Cores.Prune.pts_raw
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_raw
#check HasseJump.Clique.Search.Cores.Prune.pts_screen
#print axioms HasseJump.Clique.Search.Cores.Prune.pts_screen
#check HasseJump.Clique.Search.Cores.Prune.forget
#print axioms HasseJump.Clique.Search.Cores.Prune.forget
#check HasseJump.Clique.Search.Cores.Prune.Ferrers
#print axioms HasseJump.Clique.Search.Cores.Prune.Ferrers
#check HasseJump.Clique.Search.Cores.Prune.ferrers
#print axioms HasseJump.Clique.Search.Cores.Prune.ferrers
#check HasseJump.Clique.Search.Cores.Prune.ferrers_minimum
#print axioms HasseJump.Clique.Search.Cores.Prune.ferrers_minimum
#check HasseJump.Clique.Search.Cores.Traces.Hints
#print axioms HasseJump.Clique.Search.Cores.Traces.Hints
#check HasseJump.Clique.Search.Cores.Traces.completeHints
#print axioms HasseJump.Clique.Search.Cores.Traces.completeHints
#check HasseJump.Clique.Search.Cores.Traces.Identifies
#print axioms HasseJump.Clique.Search.Cores.Traces.Identifies
#check HasseJump.Clique.Search.Cores.Traces.recover
#print axioms HasseJump.Clique.Search.Cores.Traces.recover
#check HasseJump.Clique.Search.Cores.Traces.no_hint
#print axioms HasseJump.Clique.Search.Cores.Traces.no_hint
#check HasseJump.Clique.Search.Cores.Traces.pins
#print axioms HasseJump.Clique.Search.Cores.Traces.pins
#check HasseJump.Clique.Search.Cores.Traces.pts_completeHints
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_completeHints
#check HasseJump.Clique.Search.Cores.Traces.positive
#print axioms HasseJump.Clique.Search.Cores.Traces.positive
#check HasseJump.Clique.Search.Cores.Traces.partialGuide
#print axioms HasseJump.Clique.Search.Cores.Traces.partialGuide
#check HasseJump.Clique.Search.Cores.Traces.partial_time
#print axioms HasseJump.Clique.Search.Cores.Traces.partial_time
#check HasseJump.Clique.Search.Cores.Traces.CoversTerm
#print axioms HasseJump.Clique.Search.Cores.Traces.CoversTerm
#check HasseJump.Clique.Search.Cores.Traces.hinted
#print axioms HasseJump.Clique.Search.Cores.Traces.hinted
#check HasseJump.Clique.Search.Cores.Traces.TraceProblem
#print axioms HasseJump.Clique.Search.Cores.Traces.TraceProblem
#check HasseJump.Clique.Search.Cores.Traces.trace_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.trace_iff
#check HasseJump.Clique.Search.Cores.Traces.extras
#print axioms HasseJump.Clique.Search.Cores.Traces.extras
#check HasseJump.Clique.Search.Cores.Traces.enhanced
#print axioms HasseJump.Clique.Search.Cores.Traces.enhanced
#check HasseJump.Clique.Search.Cores.Traces.enhanced_spec
#print axioms HasseJump.Clique.Search.Cores.Traces.enhanced_spec
#check HasseJump.Clique.Search.Cores.Traces.enhanced_le
#print axioms HasseJump.Clique.Search.Cores.Traces.enhanced_le
#check HasseJump.Clique.Search.Cores.Traces.compete
#print axioms HasseJump.Clique.Search.Cores.Traces.compete
#check HasseJump.Clique.Search.Cores.Traces.small_exact
#print axioms HasseJump.Clique.Search.Cores.Traces.small_exact
#check HasseJump.Clique.Search.Cores.Traces.rank_exact
#print axioms HasseJump.Clique.Search.Cores.Traces.rank_exact
#check HasseJump.Clique.Search.Cores.Traces.below_exact
#print axioms HasseJump.Clique.Search.Cores.Traces.below_exact
#check HasseJump.Clique.Search.Cores.Traces.enhanced_exact
#print axioms HasseJump.Clique.Search.Cores.Traces.enhanced_exact
#check HasseJump.Clique.Search.Cores.Traces.cert
#print axioms HasseJump.Clique.Search.Cores.Traces.cert
#check HasseJump.Clique.Search.Cores.Traces.inspect
#print axioms HasseJump.Clique.Search.Cores.Traces.inspect
#check HasseJump.Clique.Search.Cores.Traces.inspect_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.inspect_iff
#check HasseJump.Clique.Search.Cores.Traces.inspect_sound
#print axioms HasseJump.Clique.Search.Cores.Traces.inspect_sound
#check HasseJump.Clique.Search.Cores.Traces.enhanced_time
#print axioms HasseJump.Clique.Search.Cores.Traces.enhanced_time
#check HasseJump.Clique.Search.Cores.Traces.inspect_time
#print axioms HasseJump.Clique.Search.Cores.Traces.inspect_time
#check HasseJump.Clique.Search.Cores.Traces.pick
#print axioms HasseJump.Clique.Search.Cores.Traces.pick
#check HasseJump.Clique.Search.Cores.Traces.screen
#print axioms HasseJump.Clique.Search.Cores.Traces.screen
#check HasseJump.Clique.Search.Cores.Traces.screen_sound
#print axioms HasseJump.Clique.Search.Cores.Traces.screen_sound
#check HasseJump.Clique.Search.Cores.Traces.screen_time
#print axioms HasseJump.Clique.Search.Cores.Traces.screen_time
#check HasseJump.Clique.Search.Cores.Traces.survivor
#print axioms HasseJump.Clique.Search.Cores.Traces.survivor
#check HasseJump.Clique.Search.Cores.Traces.obstruction
#print axioms HasseJump.Clique.Search.Cores.Traces.obstruction
#check HasseJump.Clique.Search.Cores.Traces.unrestricted_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.unrestricted_iff
#check HasseJump.Clique.Search.Cores.Traces.bare_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.bare_iff
#check HasseJump.Clique.Search.Cores.Traces.Local
#print axioms HasseJump.Clique.Search.Cores.Traces.Local
#check HasseJump.Clique.Search.Cores.Traces.local_exact
#print axioms HasseJump.Clique.Search.Cores.Traces.local_exact
#check HasseJump.Clique.Search.Cores.Traces.local_of_hints
#print axioms HasseJump.Clique.Search.Cores.Traces.local_of_hints
#check HasseJump.Clique.Search.Cores.Traces.short
#print axioms HasseJump.Clique.Search.Cores.Traces.short
#check HasseJump.Clique.Search.Cores.Traces.automatic
#print axioms HasseJump.Clique.Search.Cores.Traces.automatic
#check HasseJump.Clique.Search.Cores.Traces.short_mem
#print axioms HasseJump.Clique.Search.Cores.Traces.short_mem
#check HasseJump.Clique.Search.Cores.Traces.pts_short
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_short
#check HasseJump.Clique.Search.Cores.Traces.pts_automatic
#print axioms HasseJump.Clique.Search.Cores.Traces.pts_automatic
#check HasseJump.Clique.Search.Cores.Traces.Hard
#print axioms HasseJump.Clique.Search.Cores.Traces.Hard
#check HasseJump.Clique.Search.Cores.Traces.easy
#print axioms HasseJump.Clique.Search.Cores.Traces.easy
#check HasseJump.Clique.Search.Cores.Traces.extend_hints
#print axioms HasseJump.Clique.Search.Cores.Traces.extend_hints
#check HasseJump.Clique.Search.Cores.Traces.Help
#print axioms HasseJump.Clique.Search.Cores.Traces.Help
#check HasseJump.Clique.Search.Cores.Traces.help_iff
#print axioms HasseJump.Clique.Search.Cores.Traces.help_iff
#check HasseJump.Clique.Search.Cores.Traces.remains
#print axioms HasseJump.Clique.Search.Cores.Traces.remains
#check HasseJump.Clique.Search.Cores.Traces.unrestricted
#print axioms HasseJump.Clique.Search.Cores.Traces.unrestricted
#check HasseJump.Clique.Search.Cores.Traces.no_easy_three
#print axioms HasseJump.Clique.Search.Cores.Traces.no_easy_three
#check HasseJump.Clique.Search.Cores.Traces.Easy
#print axioms HasseJump.Clique.Search.Cores.Traces.Easy
#check HasseJump.Clique.Search.Cores.Traces.easy_exact
#print axioms HasseJump.Clique.Search.Cores.Traces.easy_exact

section NumberedIncidenceAudit
open HasseJump HasseTreedepth Param HasseJump.Frontier.Exact

example (M : CostModel) : PTS M Incidence.Coded.target := Incidence.Coded.pts_target

example {d : Incidence.Coded.Question → Bool} (ok : Incidence.Coded.Correct d) (p : Poset) :
    Incidence.Coded.value d p = treewidth (HasseAdj p.code.rel) :=
  Incidence.Coded.value_eq ok p

#eval show IO Unit from do
  let off := fun _ _ : ℕ => false
  let bit := fun i j : ℕ => decide (i = 0 ∧ j = 1)
  unless Incidence.Coded.cell off 2 0 3 && !Incidence.Coded.cell off 2 1 3 &&
      Incidence.Coded.cell bit 2 1 3 && !Incidence.Coded.cell bit 2 2 3 &&
      !Incidence.Coded.cell bit 2 1 1 && !Incidence.Coded.cell bit 0 0 0 do
    throw (IO.userError "numbering of upper pairs or lower endpoint test")

example {d : Incidence.Coded.Question → Bool} (ok : Incidence.Coded.Correct d) (p : Poset) :
    HasseJump.Frontier.Transfer.Traversal.verdict p (Incidence.Coded.Writer.joint d p) =
      (true,true) := (Incidence.Coded.Writer.joint_spec ok p).1

#eval show IO Unit from do
  let p : Poset := ⟨PosetCode.empty, PosetCode.isPoset_empty⟩
  unless Incidence.Coded.Writer.writeTape p [] == [(true,[])] do
    throw (IO.userError "the empty graph must emit just one empty leaf")

end NumberedIncidenceAudit

section LocalSupportAudit
open HasseJump HasseTreedepth Param HasseJump.Clique.Search

example (M : CostModel) (d : Bool) (e : ℕ) :
    Exterior.Fast M d (fun _ => True) (LocalSupports.adaptive d e) :=
  LocalSupports.adaptive_time d e M

example (p : Poset) (d : Bool) (h : p.code.N ≤ 16) :
    (LocalSupports.adaptive d 0 p).1 = Profiles.width d p :=
  LocalSupports.exact_sixteen d 0 p ((LocalSupports.residual_size d p).trans h)

example (p : Poset) (d : Bool) (h : p.code.N ≤ 20) :
    (LocalSupports.adaptive d 1 p).1 = Profiles.width d p :=
  LocalSupports.exact_twenty d p ((LocalSupports.residual_size d p).trans h)

example (M : CostModel) (d : Bool) (A : Poset → Prop)
    (h : Parts.ByPalette d A (fun p => 2^LocalSupports.residual d p)) :
    Exterior.Orders M d A id :=
  LocalSupports.optimal_orders d M h

#eval show IO Unit from do
  unless Frontier.Exact.District.shrink 1 2 (16-4*4) == 1 &&
      Frontier.Exact.District.shrink 1 2 (17-4*4) == 0 &&
      Frontier.Exact.District.shrink 21 2 (20-4*4) == 1 &&
      Frontier.Exact.District.shrink 22 2 (21-4*4) == 0 do
    throw (IO.userError "support cutoff at degrees zero and one")

end LocalSupportAudit

#check HasseJump.Clique.Search.LocalSupports.exact_of_gap
#print axioms HasseJump.Clique.Search.LocalSupports.exact_of_gap
#check HasseJump.Clique.Search.LocalSupports.exact_twenty
#print axioms HasseJump.Clique.Search.LocalSupports.exact_twenty

#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.least
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.least
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.clean
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.clean
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.difference
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.difference
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.extend
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.extend
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.region
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.region
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.boundary
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.boundary
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.clique
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.clique
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pivots
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pivots
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.names_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.names_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.all_names
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.all_names
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.any_names
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.any_names
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.least_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.least_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.clean_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.clean_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.difference_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.difference_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.erase_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.erase_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.extend_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.extend_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.region_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.region_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.boundary_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.boundary_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pivots_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pivots_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.Job
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.Job
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.State
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.State
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.visit
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.visit
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.start
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.start
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.writeTape
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.writeTape
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.job
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.job
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick_cons
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick_cons
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.walk
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.walk
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_least
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_least
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_clean
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_clean
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_difference
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_difference
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_extend
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_extend
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_region
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_region
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_boundary
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_boundary
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_clique
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_clique
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_pivots
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_pivots
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_visit
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_visit
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_tick
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_tick
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.growth
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.growth
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.tick_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.stack_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.stack_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.Input
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.Input
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_writeTape
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_writeTape
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.write_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.write_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.finish
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.finish
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_finish
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.pts_finish
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.recover_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.joint_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.fpt_joint
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.fpt_joint
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.decision
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.decision
#check HasseJump.Frontier.Exact.Incidence.Coded.Writer.from_decision
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Writer.from_decision

#check HasseJump.Clique.Search.LocalSupports.rows
#print axioms HasseJump.Clique.Search.LocalSupports.rows
#check HasseJump.Clique.Search.LocalSupports.directory
#print axioms HasseJump.Clique.Search.LocalSupports.directory
#check HasseJump.Clique.Search.LocalSupports.directory_length
#print axioms HasseJump.Clique.Search.LocalSupports.directory_length
#check HasseJump.Clique.Search.LocalSupports.lower
#print axioms HasseJump.Clique.Search.LocalSupports.lower
#check HasseJump.Clique.Search.LocalSupports.rows_time
#print axioms HasseJump.Clique.Search.LocalSupports.rows_time
#check HasseJump.Clique.Search.LocalSupports.directory_time
#print axioms HasseJump.Clique.Search.LocalSupports.directory_time
#check HasseJump.Clique.Search.LocalSupports.Writer
#print axioms HasseJump.Clique.Search.LocalSupports.Writer
#check HasseJump.Clique.Search.LocalSupports.of_power
#print axioms HasseJump.Clique.Search.LocalSupports.of_power
#check HasseJump.Clique.Search.LocalSupports.writer_iff
#print axioms HasseJump.Clique.Search.LocalSupports.writer_iff
#check HasseJump.Clique.Search.LocalSupports.old_bound
#print axioms HasseJump.Clique.Search.LocalSupports.old_bound
#check HasseJump.Clique.Search.LocalSupports.of_saturated
#print axioms HasseJump.Clique.Search.LocalSupports.of_saturated
#check HasseJump.Clique.Search.LocalSupports.tail_zero
#print axioms HasseJump.Clique.Search.LocalSupports.tail_zero
#check HasseJump.Clique.Search.LocalSupports.strict
#print axioms HasseJump.Clique.Search.LocalSupports.strict

-- Tranche 88
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.star
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.star
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.exposed
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.exposed
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.graph
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.graph
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.lifted
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.lifted
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.actual
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.actual
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.score
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.score
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.actual_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.actual_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.graph_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.graph_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.score_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.score_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.initial_score
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.initial_score
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.full_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.full_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.monotone_score
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.monotone_score
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.step_bound
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.step_bound
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Input
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Input
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.problem
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.problem
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.window
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.window
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Raw
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Raw
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Cursor
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Cursor
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.start
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.start
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.probe
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.probe
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Answers
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Answers
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.updated
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.updated
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.commit
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.commit
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.updated_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.updated_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.tick
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.tick
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.tick_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.tick_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.progress
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.progress
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.steps
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.steps
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.scan
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.scan
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.finish
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.finish
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.check
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.check
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.scan_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.scan_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.correct
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.correct
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_start
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_start
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_raw
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_raw
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_source
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_source
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_steps
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_steps
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_finish
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_finish
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_probe
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_probe
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_commit
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_commit
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Step
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Step
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.tick_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.tick_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.size_le
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.size_le
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.cursor_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.cursor_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.visited
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.visited
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.scan_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.scan_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.check_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.check_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Passes
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Passes
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.compareWidth
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.compareWidth
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.checked
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.checked
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_question
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_question
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.comparison_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.comparison_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.budget_bound
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.budget_bound
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.problem_of_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.problem_of_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.ready
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.ready
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.ready_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.ready_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_ready
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_ready
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.localBit
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.localBit
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.local_passes
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.local_passes
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.local_correct
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.local_correct
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.local_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.local_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Covered
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Covered
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.coveredProblem
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.coveredProblem
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.covered_fpt
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.covered_fpt
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Hard
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Hard
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.tail
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.tail
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.hard_bounds
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.hard_bounds
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.consecutive
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.consecutive
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.requests
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.requests
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_requests
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.pts_requests
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.extend
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.extend
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.extend_correct
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.extend_correct
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.extend_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.extend_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.of_tail
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.of_tail
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.to_tail
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.to_tail
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.Joint
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.Joint
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.of_joint
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.of_joint
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.decideAll
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.decideAll
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.decideAll_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.decideAll_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.decision_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.decision_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.to_decision
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.to_decision
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.decision_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.decision_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Growth.joint_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Growth.joint_iff
#check HasseJump.Clique.Search.Pendant.choose
#print axioms HasseJump.Clique.Search.Pendant.choose
#check HasseJump.Clique.Search.Pendant.without
#print axioms HasseJump.Clique.Search.Pendant.without
#check HasseJump.Clique.Search.Pendant.kept
#print axioms HasseJump.Clique.Search.Pendant.kept
#check HasseJump.Clique.Search.Pendant.kept_color
#print axioms HasseJump.Clique.Search.Pendant.kept_color
#check HasseJump.Clique.Search.Pendant.kept_edge
#print axioms HasseJump.Clique.Search.Pendant.kept_edge
#check HasseJump.Clique.Search.Pendant.kept_valid
#print axioms HasseJump.Clique.Search.Pendant.kept_valid
#check HasseJump.Clique.Search.Pendant.kept_fits
#print axioms HasseJump.Clique.Search.Pendant.kept_fits
#check HasseJump.Clique.Search.Pendant.guided_subsets
#print axioms HasseJump.Clique.Search.Pendant.guided_subsets
#check HasseJump.Clique.Search.Pendant.Between
#print axioms HasseJump.Clique.Search.Pendant.Between
#check HasseJump.Clique.Search.Pendant.between
#print axioms HasseJump.Clique.Search.Pendant.between
#check HasseJump.Clique.Search.Pendant.combine
#print axioms HasseJump.Clique.Search.Pendant.combine
#check HasseJump.Clique.Search.Pendant.flip_fits
#print axioms HasseJump.Clique.Search.Pendant.flip_fits
#check HasseJump.Clique.Search.Pendant.flip_color
#print axioms HasseJump.Clique.Search.Pendant.flip_color
#check HasseJump.Clique.Search.Pendant.touches
#print axioms HasseJump.Clique.Search.Pendant.touches
#check HasseJump.Clique.Search.Pendant.Strip
#print axioms HasseJump.Clique.Search.Pendant.Strip
#check HasseJump.Clique.Search.Pendant.Strip.tip
#print axioms HasseJump.Clique.Search.Pendant.Strip.tip
#check HasseJump.Clique.Search.Pendant.Strip.Ready
#print axioms HasseJump.Clique.Search.Pendant.Strip.Ready
#check HasseJump.Clique.Search.Pendant.Strip.Grown
#print axioms HasseJump.Clique.Search.Pendant.Strip.Grown
#check HasseJump.Clique.Search.Pendant.Strip.Ready.flip
#print axioms HasseJump.Clique.Search.Pendant.Strip.Ready.flip
#check HasseJump.Clique.Search.Pendant.Strip.Grown.back
#print axioms HasseJump.Clique.Search.Pendant.Strip.Grown.back
#check HasseJump.Clique.Search.Pendant.Strip.Ready.left
#print axioms HasseJump.Clique.Search.Pendant.Strip.Ready.left
#check HasseJump.Clique.Search.Pendant.Strip.Grown.forkLeft
#print axioms HasseJump.Clique.Search.Pendant.Strip.Grown.forkLeft
#check HasseJump.Clique.Search.Pendant.Strip.Site
#print axioms HasseJump.Clique.Search.Pendant.Strip.Site
#check HasseJump.Clique.Search.Pendant.Strip.pair
#print axioms HasseJump.Clique.Search.Pendant.Strip.pair
#check HasseJump.Clique.Search.Pendant.Strip.locate
#print axioms HasseJump.Clique.Search.Pendant.Strip.locate
#check HasseJump.Clique.Search.Pendant.Strip.Repair
#print axioms HasseJump.Clique.Search.Pendant.Strip.Repair
#check HasseJump.Clique.Search.Pendant.Strip.grow
#print axioms HasseJump.Clique.Search.Pendant.Strip.grow
#check HasseJump.Clique.Search.Pendant.Strip.normalize
#print axioms HasseJump.Clique.Search.Pendant.Strip.normalize
#check HasseJump.Clique.Search.Pendant.Piece
#print axioms HasseJump.Clique.Search.Pendant.Piece
#check HasseJump.Clique.Search.Pendant.Strip.Socket
#print axioms HasseJump.Clique.Search.Pendant.Strip.Socket
#check HasseJump.Clique.Search.Pendant.Strip.splice
#print axioms HasseJump.Clique.Search.Pendant.Strip.splice
#check HasseJump.Clique.Search.Pendant.ListedTail
#print axioms HasseJump.Clique.Search.Pendant.ListedTail
#check HasseJump.Clique.Search.Pendant.Promise
#print axioms HasseJump.Clique.Search.Pendant.Promise
#check HasseJump.Clique.Search.Pendant.live_length
#print axioms HasseJump.Clique.Search.Pendant.live_length
#check HasseJump.Clique.Search.Pendant.cap
#print axioms HasseJump.Clique.Search.Pendant.cap
#check HasseJump.Clique.Search.Pendant.cap_bound
#print axioms HasseJump.Clique.Search.Pendant.cap_bound
#check HasseJump.Clique.Search.Pendant.tailRows
#print axioms HasseJump.Clique.Search.Pendant.tailRows
#check HasseJump.Clique.Search.Pendant.directory
#print axioms HasseJump.Clique.Search.Pendant.directory
#check HasseJump.Clique.Search.Pendant.listed
#print axioms HasseJump.Clique.Search.Pendant.listed
#check HasseJump.Clique.Search.Pendant.pts_tailRows
#print axioms HasseJump.Clique.Search.Pendant.pts_tailRows
#check HasseJump.Clique.Search.Pendant.pts_directory
#print axioms HasseJump.Clique.Search.Pendant.pts_directory
#check HasseJump.Clique.Search.Pendant.directory_time
#print axioms HasseJump.Clique.Search.Pendant.directory_time
#check HasseJump.Clique.Search.Pendant.tapes
#print axioms HasseJump.Clique.Search.Pendant.tapes
#check HasseJump.Clique.Search.Pendant.extras
#print axioms HasseJump.Clique.Search.Pendant.extras
#check HasseJump.Clique.Search.Pendant.extras_length
#print axioms HasseJump.Clique.Search.Pendant.extras_length
#check HasseJump.Clique.Search.Pendant.extras_iff
#print axioms HasseJump.Clique.Search.Pendant.extras_iff
#check HasseJump.Clique.Search.Pendant.extras_take_iff
#print axioms HasseJump.Clique.Search.Pendant.extras_take_iff
#check HasseJump.Clique.Search.Pendant.peel_path
#print axioms HasseJump.Clique.Search.Pendant.peel_path
#check HasseJump.Clique.Search.Pendant.peel
#print axioms HasseJump.Clique.Search.Pendant.peel
#check HasseJump.Clique.Search.Pendant.augmented
#print axioms HasseJump.Clique.Search.Pendant.augmented
#check HasseJump.Clique.Search.Pendant.candidate
#print axioms HasseJump.Clique.Search.Pendant.candidate
#check HasseJump.Clique.Search.Pendant.candidate_time
#print axioms HasseJump.Clique.Search.Pendant.candidate_time
#check HasseJump.Clique.Search.Pendant.candidate_spec
#print axioms HasseJump.Clique.Search.Pendant.candidate_spec
#check HasseJump.Clique.Search.Pendant.candidate_exact
#print axioms HasseJump.Clique.Search.Pendant.candidate_exact
#check HasseJump.Clique.Search.Pendant.Mixed
#print axioms HasseJump.Clique.Search.Pendant.Mixed
#check HasseJump.Clique.Search.Pendant.mixed_exact
#print axioms HasseJump.Clique.Search.Pendant.mixed_exact
#check HasseJump.Clique.Search.Pendant.third
#print axioms HasseJump.Clique.Search.Pendant.third
#check HasseJump.Clique.Search.Pendant.extend
#print axioms HasseJump.Clique.Search.Pendant.extend
#check HasseJump.Clique.Search.Pendant.suffixSet
#print axioms HasseJump.Clique.Search.Pendant.suffixSet
#check HasseJump.Clique.Search.Pendant.suffix_mem
#print axioms HasseJump.Clique.Search.Pendant.suffix_mem
#check HasseJump.Clique.Search.Pendant.suffix_guided
#print axioms HasseJump.Clique.Search.Pendant.suffix_guided
#check HasseJump.Clique.Search.Pendant.tail_adj
#print axioms HasseJump.Clique.Search.Pendant.tail_adj
#check HasseJump.Clique.Search.Pendant.asymmetric
#print axioms HasseJump.Clique.Search.Pendant.asymmetric
#check HasseJump.Clique.Search.Pendant.suffix_directed
#print axioms HasseJump.Clique.Search.Pendant.suffix_directed
#check HasseJump.Clique.Search.Pendant.suffix_piece
#print axioms HasseJump.Clique.Search.Pendant.suffix_piece
#check HasseJump.Clique.Search.Pendant.Ray
#print axioms HasseJump.Clique.Search.Pendant.Ray
#check HasseJump.Clique.Search.Pendant.Ray.names
#print axioms HasseJump.Clique.Search.Pendant.Ray.names
#check HasseJump.Clique.Search.Pendant.Ray.injective
#print axioms HasseJump.Clique.Search.Pendant.Ray.injective
#check HasseJump.Clique.Search.Pendant.Ray.path
#print axioms HasseJump.Clique.Search.Pendant.Ray.path
#check HasseJump.Clique.Search.Pendant.Ray.more
#print axioms HasseJump.Clique.Search.Pendant.Ray.more
#check HasseJump.Clique.Search.Pendant.Ray.more_iff
#print axioms HasseJump.Clique.Search.Pendant.Ray.more_iff
#check HasseJump.Clique.Search.Pendant.Ray.beyond
#print axioms HasseJump.Clique.Search.Pendant.Ray.beyond
#check HasseJump.Clique.Search.Pendant.Ray.stem_path
#print axioms HasseJump.Clique.Search.Pendant.Ray.stem_path
#check HasseJump.Clique.Search.Pendant.Ray.strip
#print axioms HasseJump.Clique.Search.Pendant.Ray.strip
#check HasseJump.Clique.Search.Pendant.Ray.socket
#print axioms HasseJump.Clique.Search.Pendant.Ray.socket
#check HasseJump.Clique.Search.Pendant.Ray.repair
#print axioms HasseJump.Clique.Search.Pendant.Ray.repair
#check HasseJump.Clique.Search.Pendant.Ray.guided
#print axioms HasseJump.Clique.Search.Pendant.Ray.guided
#check HasseJump.Clique.Search.Pendant.Ray.promise
#print axioms HasseJump.Clique.Search.Pendant.Ray.promise
#check HasseJump.Clique.Search.Pendant.ShortCore
#print axioms HasseJump.Clique.Search.Pendant.ShortCore
#check HasseJump.Clique.Search.Pendant.short_core
#print axioms HasseJump.Clique.Search.Pendant.short_core
#check HasseJump.Clique.Search.Pendant.corner_ray
#print axioms HasseJump.Clique.Search.Pendant.corner_ray
#check HasseJump.Clique.Search.Pendant.Corners
#print axioms HasseJump.Clique.Search.Pendant.Corners
#check HasseJump.Clique.Search.Pendant.corner_core
#print axioms HasseJump.Clique.Search.Pendant.corner_core
#check HasseJump.Clique.Search.Pendant.grid_exact
#print axioms HasseJump.Clique.Search.Pendant.grid_exact
#check HasseJump.Clique.Search.Pendant.no_directory
#print axioms HasseJump.Clique.Search.Pendant.no_directory
#check HasseJump.Clique.Search.Pendant.On
#print axioms HasseJump.Clique.Search.Pendant.On
#check HasseJump.Clique.Search.Pendant.on_full
#print axioms HasseJump.Clique.Search.Pendant.on_full
#check HasseJump.Clique.Search.Pendant.Ray.room
#print axioms HasseJump.Clique.Search.Pendant.Ray.room
#check HasseJump.Clique.Search.Pendant.Ray.shorten
#print axioms HasseJump.Clique.Search.Pendant.Ray.shorten
#check HasseJump.Clique.Search.Pendant.Shortens
#print axioms HasseJump.Clique.Search.Pendant.Shortens
#check HasseJump.Clique.Search.Pendant.shortens_preserves
#print axioms HasseJump.Clique.Search.Pendant.shortens_preserves
#check HasseJump.Clique.Search.Pendant.kernel_iff
#print axioms HasseJump.Clique.Search.Pendant.kernel_iff

open HasseJump.Clique.Search.Pendant in
example (M : HasseTreedepth.Param.CostModel) (d : Bool) :
    HasseJump.Clique.Search.Exterior.Tapes M d Corners id := (grid_exact M d).1

open HasseJump.Frontier.Exact.Incidence.Coded.Growth in
example (K : ℕ) {M : HasseTreedepth.Param.CostModel} (ok : HasseTreedepth.Param.FPT M (tail K)) :
    Joint M := (joint_iff K).mpr ok

open HasseJump.Clique.Search.Pendant in
#eval show IO Unit from do
  let w := fun i : Fin 7 => i
  unless extras w == [6,5,4] do throw (IO.userError "tail order")
  unless (suffixSet w 4).card == 3 do throw (IO.userError "shortened path")

-- Tranche 89
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.Action
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.Action
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.Program
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.Program
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.Config
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.Config
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.reject
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.reject
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.read
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.read
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.move
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.move
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.step
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.step
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.halted
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.halted
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_read
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_read
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_step
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_step
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.read_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.read_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.move_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.move_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.growth
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.growth
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.step_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.step_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.start
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.start
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.run
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.run
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.accepts
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.accepts
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.run_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.run_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.stable
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.stable
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_run
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_run
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_accepts
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_accepts
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.unary
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.unary
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.word
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.word
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.base
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.base
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.exponent
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.exponent
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.scale
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.scale
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.scale_mono
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.scale_mono
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.ticks
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.ticks
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.reply
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.reply
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_unary
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_unary
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_word
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_word
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_base
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_base
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_exponent
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_exponent
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.Space
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.Space
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_scale
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_scale
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_padded
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.pts_padded
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.reply_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.reply_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.Solves
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.Solves
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.answers
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.answers
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.consecutive_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.consecutive_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.consecutive_fpt
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.consecutive_fpt
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.residual_fpt
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.residual_fpt
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.decision_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.decision_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.decision_ok
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.decision_ok
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.report
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.report
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.report_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.report_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.jump_budget
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.jump_budget
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.report_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.report_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.joint
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.joint
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.unary_length
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.unary_length
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.unary_bit
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.unary_bit
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.word_length
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.word_length
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.word_budget
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.word_budget
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.word_size
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.word_size
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.word_cell
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.word_cell
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.Stream
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.Stream
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.View
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.View
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.cells
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.cells
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.put
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.put
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.view
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.view
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.shift
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.shift
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.transition
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.transition
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.cells_cons
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.cells_cons
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.cells_tail
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.cells_tail
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.view_move
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.view_move
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.view_step
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.view_step
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.view_run
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.view_run
#check HasseJump.Frontier.Exact.Incidence.Coded.Clock.solves_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Clock.solves_iff
#check HasseJump.Clique.Bipartite.rectangle
#print axioms HasseJump.Clique.Bipartite.rectangle
#check HasseJump.Clique.Bipartite.arrives
#print axioms HasseJump.Clique.Bipartite.arrives
#check HasseJump.Clique.Bipartite.same_operand
#print axioms HasseJump.Clique.Bipartite.same_operand
#check HasseJump.Clique.Bipartite.together
#print axioms HasseJump.Clique.Bipartite.together
#check HasseJump.Clique.Bipartite.split_bound
#print axioms HasseJump.Clique.Bipartite.split_bound
#check HasseJump.Clique.Bipartite.six_classes
#print axioms HasseJump.Clique.Bipartite.six_classes
#check HasseJump.Clique.Bipartite.distinct
#print axioms HasseJump.Clique.Bipartite.distinct
#check HasseJump.Clique.Bipartite.overlap
#print axioms HasseJump.Clique.Bipartite.overlap
#check HasseJump.Clique.Bipartite.guard
#print axioms HasseJump.Clique.Bipartite.guard
#check HasseJump.Clique.Bipartite.extras
#print axioms HasseJump.Clique.Bipartite.extras
#check HasseJump.Clique.Bipartite.capacity
#print axioms HasseJump.Clique.Bipartite.capacity
#check HasseJump.Clique.Bipartite.retained
#print axioms HasseJump.Clique.Bipartite.retained
#check HasseJump.Clique.Bipartite.appointment
#print axioms HasseJump.Clique.Bipartite.appointment
#check HasseJump.Clique.Bipartite.Partition
#print axioms HasseJump.Clique.Bipartite.Partition
#check HasseJump.Clique.Bipartite.Placement
#print axioms HasseJump.Clique.Bipartite.Placement
#check HasseJump.Clique.Bipartite.Placement.bin
#print axioms HasseJump.Clique.Bipartite.Placement.bin
#check HasseJump.Clique.Bipartite.Placement.constant
#print axioms HasseJump.Clique.Bipartite.Placement.constant
#check HasseJump.Clique.Bipartite.Placement.positions
#print axioms HasseJump.Clique.Bipartite.Placement.positions
#check HasseJump.Clique.Bipartite.Placement.size
#print axioms HasseJump.Clique.Bipartite.Placement.size
#check HasseJump.Clique.Bipartite.Placement.load
#print axioms HasseJump.Clique.Bipartite.Placement.load
#check HasseJump.Clique.Bipartite.three
#print axioms HasseJump.Clique.Bipartite.three
#check HasseJump.Clique.Bipartite.recover
#print axioms HasseJump.Clique.Bipartite.recover
#check HasseJump.Clique.Bipartite.Instance
#print axioms HasseJump.Clique.Bipartite.Instance
#check HasseJump.Clique.Bipartite.readings
#print axioms HasseJump.Clique.Bipartite.readings
#check HasseJump.Clique.Bipartite.gap
#print axioms HasseJump.Clique.Bipartite.gap
#check HasseJump.Clique.Bipartite.threshold
#print axioms HasseJump.Clique.Bipartite.threshold
#check HasseJump.Clique.Bipartite.fixed_time
#print axioms HasseJump.Clique.Bipartite.fixed_time
#check HasseJump.Clique.Bipartite.decide_gap
#print axioms HasseJump.Clique.Bipartite.decide_gap

open HasseJump.Frontier.Exact.Incidence.Coded in
example {M : HasseTreedepth.Param.CostModel} {p : Clock.Program} {d : ℕ}
    (ok : Clock.Solves true p d) : Growth.Joint M := Clock.joint ok

open HasseJump.Clique.Bipartite in
example {m b : ℕ} {a : Fin (3*m) → ℕ} {p : HasseTreedepth.Param.Poset}
    (h : Instance p a b) : HasseJump.Clique.Search.Profiles.width true p ≤ 151 ↔
      Partition a b := threshold h true

open HasseJump.Frontier.Exact.Incidence.Coded.Clock in
#eval show IO Unit from do
  let yes : Action := (1,true,true)
  let p : Program := [(reject,reject),(reject,reject),(reject,yes)]
  unless accepts p 2 [true] do throw (IO.userError "clock accepting halt")
  if accepts p 2 [] then throw (IO.userError "clock rejecting halt")
  unless (run p 1 [true]).2.1 == [true] do throw (IO.userError "written cell")
  unless scale false 2 == 64 && scale true 2 == 512 do throw (IO.userError "clock bases")

-- Tranche 90
#check HasseJump.Frontier.Profile.Below
#print axioms HasseJump.Frontier.Profile.Below
#check HasseJump.Frontier.Profile.Below.refl
#print axioms HasseJump.Frontier.Profile.Below.refl
#check HasseJump.Frontier.Profile.Below.append
#print axioms HasseJump.Frontier.Profile.Below.append
#check HasseJump.Frontier.Profile.Below.trans
#print axioms HasseJump.Frontier.Profile.Below.trans
#check HasseJump.Frontier.Profile.Below.shift
#print axioms HasseJump.Frontier.Profile.Below.shift
#check HasseJump.Frontier.Profile.Below.cap
#print axioms HasseJump.Frontier.Profile.Below.cap
#check HasseJump.Frontier.Profile.Same
#print axioms HasseJump.Frontier.Profile.Same
#check HasseJump.Frontier.Profile.Same.trans
#print axioms HasseJump.Frontier.Profile.Same.trans
#check HasseJump.Frontier.Profile.Same.context
#print axioms HasseJump.Frontier.Profile.Same.context
#check HasseJump.Frontier.Profile.Same.repeat_two
#print axioms HasseJump.Frontier.Profile.Same.repeat_two
#check HasseJump.Frontier.Profile.Same.shortcut
#print axioms HasseJump.Frontier.Profile.Same.shortcut
#check HasseJump.Frontier.Profile.SumPath
#print axioms HasseJump.Frontier.Profile.SumPath
#check HasseJump.Frontier.Profile.SumPath.swap
#print axioms HasseJump.Frontier.Profile.SumPath.swap
#check HasseJump.Frontier.Profile.SumPath.replaceLeft
#print axioms HasseJump.Frontier.Profile.SumPath.replaceLeft
#check HasseJump.Frontier.Profile.SumPath.replaceBoth
#print axioms HasseJump.Frontier.Profile.SumPath.replaceBoth
#check HasseJump.Frontier.Profile.generate
#print axioms HasseJump.Frontier.Profile.generate
#check HasseJump.Frontier.Profile.mem_generate
#print axioms HasseJump.Frontier.Profile.mem_generate
#check HasseJump.Frontier.Profile.sums
#print axioms HasseJump.Frontier.Profile.sums
#check HasseJump.Frontier.Profile.mem_sums
#print axioms HasseJump.Frontier.Profile.mem_sums
#check HasseJump.Frontier.Profile.sums_replace
#print axioms HasseJump.Frontier.Profile.sums_replace
#check HasseJump.Frontier.Profile.sums_iff
#print axioms HasseJump.Frontier.Profile.sums_iff
#check HasseJump.Frontier.Profile.Reduced
#print axioms HasseJump.Frontier.Profile.Reduced
#check HasseJump.Frontier.Profile.Reduced.rev
#print axioms HasseJump.Frontier.Profile.Reduced.rev
#check HasseJump.Frontier.Profile.Reduced.left_inj
#print axioms HasseJump.Frontier.Profile.Reduced.left_inj
#check HasseJump.Frontier.Profile.Reduced.length_le
#print axioms HasseJump.Frontier.Profile.Reduced.length_le
#check HasseJump.Frontier.Profile.Reduced.recover_left
#print axioms HasseJump.Frontier.Profile.Reduced.recover_left
#check HasseJump.Frontier.Profile.Typical
#print axioms HasseJump.Frontier.Profile.Typical
#check HasseJump.Frontier.Profile.Typical.length_le
#print axioms HasseJump.Frontier.Profile.Typical.length_le
#check HasseJump.Frontier.Profile.Typical.Minimum
#print axioms HasseJump.Frontier.Profile.Typical.Minimum
#check HasseJump.Frontier.Profile.Typical.summary
#print axioms HasseJump.Frontier.Profile.Typical.summary
#check HasseJump.Frontier.Profile.Typical.unique
#print axioms HasseJump.Frontier.Profile.Typical.unique
#check HasseJump.Frontier.Profile.Typical.card_le
#print axioms HasseJump.Frontier.Profile.Typical.card_le
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.Message
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.Message
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.Flags
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.Flags
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.Request
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.Request
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.budget
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.budget
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.prepare
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.prepare
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.finish
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.finish
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.useReply
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.useReply
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.check
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.check
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.budget_bound
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.budget_bound
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.first
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.first
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.width_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.width_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.both_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.both_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.dominates_iff
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.dominates_iff
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.joint_checked
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.joint_checked
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.exhaustive
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.exhaustive
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.exhaustive_ok
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.exhaustive_ok
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.exhaustive_joint
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.exhaustive_joint
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.pts_prepare
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.pts_prepare
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.pts_finish
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.pts_finish
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.useReply_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.useReply_time
#check HasseJump.Frontier.Exact.Incidence.Coded.Review.check_time
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Review.check_time
#check HasseJump.Frontier.Profile.bracket
#print axioms HasseJump.Frontier.Profile.bracket
#check HasseJump.Frontier.Profile.choices
#print axioms HasseJump.Frontier.Profile.choices
#check HasseJump.Frontier.Profile.shorten
#print axioms HasseJump.Frontier.Profile.shorten
#check HasseJump.Frontier.Profile.reduceAux
#print axioms HasseJump.Frontier.Profile.reduceAux
#check HasseJump.Frontier.Profile.reduce
#print axioms HasseJump.Frontier.Profile.reduce
#check HasseJump.Frontier.Profile.choice_iff
#print axioms HasseJump.Frontier.Profile.choice_iff
#check HasseJump.Frontier.Profile.typical_of_empty
#print axioms HasseJump.Frontier.Profile.typical_of_empty
#check HasseJump.Frontier.Profile.shorten_spec
#print axioms HasseJump.Frontier.Profile.shorten_spec
#check HasseJump.Frontier.Profile.reduceAux_spec
#print axioms HasseJump.Frontier.Profile.reduceAux_spec
#check HasseJump.Frontier.Profile.reduce_spec
#print axioms HasseJump.Frontier.Profile.reduce_spec
#check HasseJump.Frontier.Profile.reduce_length
#print axioms HasseJump.Frontier.Profile.reduce_length
#check HasseJump.Frontier.Profile.reduce_join
#print axioms HasseJump.Frontier.Profile.reduce_join
#check HasseJump.Frontier.Profile.together
#print axioms HasseJump.Frontier.Profile.together
#check HasseJump.Frontier.Profile.clique_bag
#print axioms HasseJump.Frontier.Profile.clique_bag
#check HasseJump.Frontier.Profile.clique_bound
#print axioms HasseJump.Frontier.Profile.clique_bound
#check HasseJump.Frontier.Profile.pivot
#print axioms HasseJump.Frontier.Profile.pivot
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.candidates
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.candidates
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.subtree
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.subtree
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.write_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.write_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.report
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.report
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.report_checked
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.report_checked
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.Family
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.Family
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.pairs
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.pairs
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.tape
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.tape
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.fromBags
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.fromBags
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.Realizes
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.Realizes
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.pair_mem
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.pair_mem
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.pairs_eq
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.pairs_eq
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.fromBags_spec
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.fromBags_spec
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.fromBags_checked
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.fromBags_checked
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.pts_pairs
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.pts_pairs
#check HasseJump.Frontier.Exact.Incidence.Coded.Direct.pts_tape
#print axioms HasseJump.Frontier.Exact.Incidence.Coded.Direct.pts_tape

open HasseJump.Frontier.Profile in
example : Same [1,3,2,4] [1,4] :=
  Same.shortcut 1 4 [3,2] (.inl (by simp))

open HasseJump.Frontier.Exact.Incidence.Coded in
example (P : HasseTreedepth.Param.Poset) :
    Review.check Review.exhaustive (P,Writer.joint Review.exhaustive P) =
      ((true,true),true) := Review.exhaustive_joint P

open HasseJump.Frontier.Profile in
#eval show IO Unit from do
  unless reduce [1,1,3,2,4,4] == [1,4] do throw (IO.userError "interval reduction")
  unless (sums 3 [1,2] [2,1]) == [[3,3],[3,2,3]] do
    throw (IO.userError "load alignments")
  unless (sums 2 [1,2] [2,1]).isEmpty do throw (IO.userError "initial overload")
  unless (sums 2 [0,2,0] [2,0,2]).isEmpty == false do
    throw (IO.userError "simultaneous advances")

open HasseJump.Frontier.Exact.Incidence.Coded.Review in
#eval show IO Unit from do
  unless budget 8 1 == 7 && budget 1000000 1 == 2 do throw (IO.userError "clamp")
  unless finish (true,(true,true),false,true) == ((true,true),false) do
    throw (IO.userError "wider certificate")
  unless finish (false,(true,false),false,true) == ((true,false),true) do
    throw (IO.userError "optimal width only")

-- Tranche 91
-- BagDetourSearch
#check HasseJump.Frontier.Detour.Area
#print axioms HasseJump.Frontier.Detour.Area
#check HasseJump.Frontier.Detour.Finder
#print axioms HasseJump.Frontier.Detour.Finder
#check HasseJump.Frontier.Detour.search
#print axioms HasseJump.Frontier.Detour.search
#check HasseJump.Frontier.Detour.visits
#print axioms HasseJump.Frontier.Detour.visits
#check HasseJump.Frontier.Detour.Target
#print axioms HasseJump.Frontier.Detour.Target
#check HasseJump.Frontier.Detour.Bounded
#print axioms HasseJump.Frontier.Detour.Bounded
#check HasseJump.Frontier.Detour.sound
#print axioms HasseJump.Frontier.Detour.sound
#check HasseJump.Frontier.Detour.Target.extend
#print axioms HasseJump.Frontier.Detour.Target.extend
#check HasseJump.Frontier.Detour.complete
#print axioms HasseJump.Frontier.Detour.complete
#check HasseJump.Frontier.Detour.card_search
#print axioms HasseJump.Frontier.Detour.card_search
#check HasseJump.Frontier.Detour.visits_le
#print axioms HasseJump.Frontier.Detour.visits_le

-- BagDetourSearchSpec
#check HasseJump.Frontier.Detour.Avoids
#print axioms HasseJump.Frontier.Detour.Avoids
#check HasseJump.Frontier.Detour.Separates
#print axioms HasseJump.Frontier.Detour.Separates
#check HasseJump.Frontier.Detour.Witnesses
#print axioms HasseJump.Frontier.Detour.Witnesses
#check HasseJump.Frontier.Detour.Finds
#print axioms HasseJump.Frontier.Detour.Finds
#check HasseJump.Frontier.Detour.Finds.bounded
#print axioms HasseJump.Frontier.Detour.Finds.bounded
#check HasseJump.Frontier.Detour.Finds.stop
#print axioms HasseJump.Frontier.Detour.Finds.stop
#check HasseJump.Frontier.Detour.Witnesses.visible
#print axioms HasseJump.Frontier.Detour.Witnesses.visible
#check HasseJump.Frontier.Detour.Witnesses.minimal
#print axioms HasseJump.Frontier.Detour.Witnesses.minimal
#check HasseJump.Frontier.Detour.Finds.witnesses_iff
#print axioms HasseJump.Frontier.Detour.Finds.witnesses_iff
#check HasseJump.Frontier.Detour.Finds.target_iff
#print axioms HasseJump.Frontier.Detour.Finds.target_iff
#check HasseJump.Frontier.Detour.kept
#print axioms HasseJump.Frontier.Detour.kept
#check HasseJump.Frontier.Detour.mem_kept
#print axioms HasseJump.Frontier.Detour.mem_kept
#check HasseJump.Frontier.Detour.card_kept
#print axioms HasseJump.Frontier.Detour.card_kept

-- BagDetourSearchPath
#check HasseJump.Frontier.Detour.Route
#print axioms HasseJump.Frontier.Detour.Route
#check HasseJump.Frontier.Detour.paths
#print axioms HasseJump.Frontier.Detour.paths
#check HasseJump.Frontier.Detour.Clear
#print axioms HasseJump.Frontier.Detour.Clear
#check HasseJump.Frontier.Detour.Optimal
#print axioms HasseJump.Frontier.Detour.Optimal
#check HasseJump.Frontier.Detour.Optimal.no_start
#print axioms HasseJump.Frontier.Detour.Optimal.no_start
#check HasseJump.Frontier.Detour.Optimal.simple
#print axioms HasseJump.Frontier.Detour.Optimal.simple
#check HasseJump.Frontier.Detour.Table
#print axioms HasseJump.Frontier.Detour.Table
#check HasseJump.Frontier.Detour.fetch
#print axioms HasseJump.Frontier.Detour.fetch
#check HasseJump.Frontier.Detour.successors
#print axioms HasseJump.Frontier.Detour.successors
#check HasseJump.Frontier.Detour.advance
#print axioms HasseJump.Frontier.Detour.advance
#check HasseJump.Frontier.Detour.layers
#print axioms HasseJump.Frontier.Detour.layers
#check HasseJump.Frontier.Detour.mem_successors
#print axioms HasseJump.Frontier.Detour.mem_successors
#check HasseJump.Frontier.Detour.seen
#print axioms HasseJump.Frontier.Detour.seen
#check HasseJump.Frontier.Detour.shortest
#print axioms HasseJump.Frontier.Detour.shortest
#check HasseJump.Frontier.Detour.Route.trim
#print axioms HasseJump.Frontier.Detour.Route.trim

-- BagDetourSearchPathCuts
#check HasseJump.Frontier.Detour.residual
#print axioms HasseJump.Frontier.Detour.residual
#check HasseJump.Frontier.Detour.finds_residual
#print axioms HasseJump.Frontier.Detour.finds_residual
#check HasseJump.Frontier.Detour.disconnected
#print axioms HasseJump.Frontier.Detour.disconnected
#check HasseJump.Frontier.Detour.disconnected_iff
#print axioms HasseJump.Frontier.Detour.disconnected_iff
#check HasseJump.Frontier.Detour.separators
#print axioms HasseJump.Frontier.Detour.separators
#check HasseJump.Frontier.Detour.mem_separators
#print axioms HasseJump.Frontier.Detour.mem_separators
#check HasseJump.Frontier.Detour.card_separators
#print axioms HasseJump.Frontier.Detour.card_separators
#check HasseJump.Frontier.Detour.minimal_separators
#print axioms HasseJump.Frontier.Detour.minimal_separators
#check HasseJump.Frontier.Detour.proper_separators
#print axioms HasseJump.Frontier.Detour.proper_separators

-- BagDetourCenter
#check HasseJump.Frontier.Detour.region_top
#print axioms HasseJump.Frontier.Detour.region_top
#check HasseJump.Frontier.Detour.region_cut
#print axioms HasseJump.Frontier.Detour.region_cut
#check HasseJump.Frontier.Detour.region_bag
#print axioms HasseJump.Frontier.Detour.region_bag

-- BagDetourCenterSide
#check HasseJump.Frontier.Detour.Short
#print axioms HasseJump.Frontier.Detour.Short
#check HasseJump.Frontier.Detour.Short.start
#print axioms HasseJump.Frontier.Detour.Short.start
#check HasseJump.Frontier.Detour.Short.mono
#print axioms HasseJump.Frontier.Detour.Short.mono
#check HasseJump.Frontier.Detour.Short.trans
#print axioms HasseJump.Frontier.Detour.Short.trans
#check HasseJump.Frontier.Detour.Short.flip
#print axioms HasseJump.Frontier.Detour.Short.flip
#check HasseJump.Frontier.Detour.Short.split
#print axioms HasseJump.Frontier.Detour.Short.split
#check HasseJump.Frontier.Detour.confined
#print axioms HasseJump.Frontier.Detour.confined
#check HasseJump.Frontier.Detour.contacts
#print axioms HasseJump.Frontier.Detour.contacts
#check HasseJump.Frontier.Detour.thick
#print axioms HasseJump.Frontier.Detour.thick
#check HasseJump.Frontier.Detour.mem_thick
#print axioms HasseJump.Frontier.Detour.mem_thick
#check HasseJump.Frontier.Detour.thick_connected
#print axioms HasseJump.Frontier.Detour.thick_connected
#check HasseJump.Frontier.Detour.thick_meet
#print axioms HasseJump.Frontier.Detour.thick_meet
#check HasseJump.Frontier.Detour.Side
#print axioms HasseJump.Frontier.Detour.Side
#check HasseJump.Frontier.Detour.Side.center
#print axioms HasseJump.Frontier.Detour.Side.center

-- BagDetourCenterPaths
#check HasseJump.Frontier.Detour.Short.to_contact
#print axioms HasseJump.Frontier.Detour.Short.to_contact
#check HasseJump.Frontier.Detour.Short.from_contact
#print axioms HasseJump.Frontier.Detour.Short.from_contact
#check HasseJump.Frontier.Detour.Route.via
#print axioms HasseJump.Frontier.Detour.Route.via
#check HasseJump.Frontier.Detour.Side.witnesses
#print axioms HasseJump.Frontier.Detour.Side.witnesses
#check HasseJump.Frontier.Detour.Side.retained
#print axioms HasseJump.Frontier.Detour.Side.retained

-- BagDetourLink
#check HasseJump.Frontier.Detour.Link
#print axioms HasseJump.Frontier.Detour.Link
#check HasseJump.Frontier.Detour.Link.edge
#print axioms HasseJump.Frontier.Detour.Link.edge
#check HasseJump.Frontier.Detour.Link.mono
#print axioms HasseJump.Frontier.Detour.Link.mono
#check HasseJump.Frontier.Detour.Link.prepend
#print axioms HasseJump.Frontier.Detour.Link.prepend
#check HasseJump.Frontier.Detour.Link.trans
#print axioms HasseJump.Frontier.Detour.Link.trans
#check HasseJump.Frontier.Detour.Link.flip
#print axioms HasseJump.Frontier.Detour.Link.flip
#check HasseJump.Frontier.Detour.link_iff
#print axioms HasseJump.Frontier.Detour.link_iff
#check HasseJump.Frontier.Detour.linkBit
#print axioms HasseJump.Frontier.Detour.linkBit
#check HasseJump.Frontier.Detour.linkBit_iff
#print axioms HasseJump.Frontier.Detour.linkBit_iff
#check HasseJump.Frontier.Detour.Link.insert_cases
#print axioms HasseJump.Frontier.Detour.Link.insert_cases
#check HasseJump.Frontier.Detour.Link.split
#print axioms HasseJump.Frontier.Detour.Link.split
#check HasseJump.Frontier.Detour.Link.exit
#print axioms HasseJump.Frontier.Detour.Link.exit

-- BagDetourCuts
#check HasseJump.Frontier.Detour.Minimal
#print axioms HasseJump.Frontier.Detour.Minimal
#check HasseJump.Frontier.Detour.induced
#print axioms HasseJump.Frontier.Detour.induced
#check HasseJump.Frontier.Detour.sideOf
#print axioms HasseJump.Frontier.Detour.sideOf
#check HasseJump.Frontier.Detour.FullSides
#print axioms HasseJump.Frontier.Detour.FullSides
#check HasseJump.Frontier.Detour.cuts
#print axioms HasseJump.Frontier.Detour.cuts
#check HasseJump.Frontier.Detour.card_cuts
#print axioms HasseJump.Frontier.Detour.card_cuts
#check HasseJump.Frontier.Detour.induced_iff
#print axioms HasseJump.Frontier.Detour.induced_iff
#check HasseJump.Frontier.Detour.induced_sym
#print axioms HasseJump.Frontier.Detour.induced_sym
#check HasseJump.Frontier.Detour.mem_sideOf
#print axioms HasseJump.Frontier.Detour.mem_sideOf
#check HasseJump.Frontier.Detour.prefix_separates
#print axioms HasseJump.Frontier.Detour.prefix_separates
#check HasseJump.Frontier.Detour.side_pair
#print axioms HasseJump.Frontier.Detour.side_pair
#check HasseJump.Frontier.Detour.mem_cuts
#print axioms HasseJump.Frontier.Detour.mem_cuts
#check HasseJump.Frontier.Detour.minimal_of_mem_cuts
#print axioms HasseJump.Frontier.Detour.minimal_of_mem_cuts

-- BagDetourCandidate
#check HasseJump.Frontier.Detour.Candidate
#print axioms HasseJump.Frontier.Detour.Candidate
#check HasseJump.Frontier.Detour.shore
#print axioms HasseJump.Frontier.Detour.shore
#check HasseJump.Frontier.Detour.mem_shore
#print axioms HasseJump.Frontier.Detour.mem_shore
#check HasseJump.Frontier.Detour.Candidate.proper
#print axioms HasseJump.Frontier.Detour.Candidate.proper
#check HasseJump.Frontier.Detour.Candidate.minimal
#print axioms HasseJump.Frontier.Detour.Candidate.minimal
#check HasseJump.Frontier.Detour.shrink
#print axioms HasseJump.Frontier.Detour.shrink

-- BagDetourPanel
#check HasseJump.Frontier.Exact.Corridor.Directory
#print axioms HasseJump.Frontier.Exact.Corridor.Directory
#check HasseJump.Frontier.Exact.Corridor.Covers
#print axioms HasseJump.Frontier.Exact.Corridor.Covers
#check HasseJump.Frontier.Exact.Corridor.listed
#print axioms HasseJump.Frontier.Exact.Corridor.listed
#check HasseJump.Frontier.Exact.Corridor.Frame
#print axioms HasseJump.Frontier.Exact.Corridor.Frame
#check HasseJump.Frontier.Exact.Corridor.root
#print axioms HasseJump.Frontier.Exact.Corridor.root
#check HasseJump.Frontier.Exact.Corridor.Frame.key_mem
#print axioms HasseJump.Frontier.Exact.Corridor.Frame.key_mem
#check HasseJump.Frontier.Exact.Corridor.split
#print axioms HasseJump.Frontier.Exact.Corridor.split

-- BagDetourTable
#check HasseJump.Frontier.Exact.Corridor.table
#print axioms HasseJump.Frontier.Exact.Corridor.table
#check HasseJump.Frontier.Exact.Corridor.run
#print axioms HasseJump.Frontier.Exact.Corridor.run
#check HasseJump.Frontier.Exact.Corridor.accepts
#print axioms HasseJump.Frontier.Exact.Corridor.accepts
#check HasseJump.Frontier.Exact.Corridor.present
#print axioms HasseJump.Frontier.Exact.Corridor.present
#check HasseJump.Frontier.Exact.Corridor.sound
#print axioms HasseJump.Frontier.Exact.Corridor.sound
#check HasseJump.Frontier.Exact.Corridor.complete
#print axioms HasseJump.Frontier.Exact.Corridor.complete
#check HasseJump.Frontier.Exact.Corridor.decision
#print axioms HasseJump.Frontier.Exact.Corridor.decision
#check HasseJump.Frontier.Exact.Corridor.report
#print axioms HasseJump.Frontier.Exact.Corridor.report
#check HasseJump.Frontier.Exact.Corridor.checked
#print axioms HasseJump.Frontier.Exact.Corridor.checked

-- BagDetourCost
#check HasseJump.Frontier.Exact.Corridor.table_length
#print axioms HasseJump.Frontier.Exact.Corridor.table_length
#check HasseJump.Frontier.Exact.Corridor.table_size
#print axioms HasseJump.Frontier.Exact.Corridor.table_size
#check HasseJump.Frontier.Exact.Corridor.pts_table
#print axioms HasseJump.Frontier.Exact.Corridor.pts_table
#check HasseJump.Frontier.Exact.Corridor.pts_run
#print axioms HasseJump.Frontier.Exact.Corridor.pts_run
#check HasseJump.Frontier.Exact.Corridor.pts_accepts
#print axioms HasseJump.Frontier.Exact.Corridor.pts_accepts

-- BagDetourPrefix
#check HasseJump.Frontier.Detour.heir
#print axioms HasseJump.Frontier.Detour.heir
#check HasseJump.Frontier.Detour.heir_add
#print axioms HasseJump.Frontier.Detour.heir_add
#check HasseJump.Frontier.Detour.heir_keep
#print axioms HasseJump.Frontier.Detour.heir_keep
#check HasseJump.Frontier.Detour.Candidate.inside
#print axioms HasseJump.Frontier.Detour.Candidate.inside
#check HasseJump.Frontier.Detour.Candidate.outside
#print axioms HasseJump.Frontier.Detour.Candidate.outside

-- BagDetourWide
#check HasseJump.Frontier.Detour.mem_cuts_wide
#print axioms HasseJump.Frontier.Detour.mem_cuts_wide

-- BagDetourDirectory
#check HasseJump.Frontier.Detour.grow
#print axioms HasseJump.Frontier.Detour.grow
#check HasseJump.Frontier.Detour.build
#print axioms HasseJump.Frontier.Detour.build
#check HasseJump.Frontier.Detour.quota
#print axioms HasseJump.Frontier.Detour.quota
#check HasseJump.Frontier.Detour.grow_card
#print axioms HasseJump.Frontier.Detour.grow_card
#check HasseJump.Frontier.Detour.build_card
#print axioms HasseJump.Frontier.Detour.build_card
#check HasseJump.Frontier.Detour.build_small
#print axioms HasseJump.Frontier.Detour.build_small
#check HasseJump.Frontier.Detour.Geometry
#print axioms HasseJump.Frontier.Detour.Geometry
#check HasseJump.Frontier.Detour.build_mem
#print axioms HasseJump.Frontier.Detour.build_mem
#check HasseJump.Frontier.Detour.boundaries
#print axioms HasseJump.Frontier.Detour.boundaries
#check HasseJump.Frontier.Detour.boundaries_card
#print axioms HasseJump.Frontier.Detour.boundaries_card
#check HasseJump.Frontier.Detour.boundaries_mem
#print axioms HasseJump.Frontier.Detour.boundaries_mem

-- BagDetourDecision
#check HasseJump.Frontier.Exact.Corridor.graph
#print axioms HasseJump.Frontier.Exact.Corridor.graph
#check HasseJump.Frontier.Exact.Corridor.graph_iff
#print axioms HasseJump.Frontier.Exact.Corridor.graph_iff
#check HasseJump.Frontier.Exact.Corridor.graph_sym
#print axioms HasseJump.Frontier.Exact.Corridor.graph_sym
#check HasseJump.Frontier.Exact.Corridor.directory
#print axioms HasseJump.Frontier.Exact.Corridor.directory
#check HasseJump.Frontier.Exact.Corridor.rowLimit
#print axioms HasseJump.Frontier.Exact.Corridor.rowLimit
#check HasseJump.Frontier.Exact.Corridor.directory_length
#print axioms HasseJump.Frontier.Exact.Corridor.directory_length
#check HasseJump.Frontier.Exact.Corridor.directory_size
#print axioms HasseJump.Frontier.Exact.Corridor.directory_size
#check HasseJump.Frontier.Exact.Corridor.Supported
#print axioms HasseJump.Frontier.Exact.Corridor.Supported
#check HasseJump.Frontier.Exact.Corridor.supported_of_candidate
#print axioms HasseJump.Frontier.Exact.Corridor.supported_of_candidate
#check HasseJump.Frontier.Exact.Corridor.directory_covers
#print axioms HasseJump.Frontier.Exact.Corridor.directory_covers
#check HasseJump.Frontier.Exact.Corridor.trial
#print axioms HasseJump.Frontier.Exact.Corridor.trial
#check HasseJump.Frontier.Exact.Corridor.trial_sound
#print axioms HasseJump.Frontier.Exact.Corridor.trial_sound
#check HasseJump.Frontier.Exact.Corridor.trial_complete
#print axioms HasseJump.Frontier.Exact.Corridor.trial_complete
#check HasseJump.Frontier.Exact.Corridor.trial_iff
#print axioms HasseJump.Frontier.Exact.Corridor.trial_iff
#check HasseJump.Frontier.Exact.Corridor.pts_trial
#print axioms HasseJump.Frontier.Exact.Corridor.pts_trial
#check HasseJump.Frontier.Exact.Corridor.firstWidth
#print axioms HasseJump.Frontier.Exact.Corridor.firstWidth
#check HasseJump.Frontier.Exact.Corridor.firstWidth_eq
#print axioms HasseJump.Frontier.Exact.Corridor.firstWidth_eq
#check HasseJump.Frontier.Exact.Corridor.joint
#print axioms HasseJump.Frontier.Exact.Corridor.joint
#check HasseJump.Frontier.Exact.Corridor.joint_checked
#print axioms HasseJump.Frontier.Exact.Corridor.joint_checked
#check HasseJump.Frontier.Exact.Corridor.wide_checked
#print axioms HasseJump.Frontier.Exact.Corridor.wide_checked

-- BagDetourEnvelope
#check HasseJump.Frontier.Detour.Envelope
#print axioms HasseJump.Frontier.Detour.Envelope
#check HasseJump.Frontier.Detour.Rigid
#print axioms HasseJump.Frontier.Detour.Rigid
#check HasseJump.Frontier.Detour.Stable
#print axioms HasseJump.Frontier.Detour.Stable

-- BagDetourSplit
#check HasseJump.Frontier.Detour.divide
#print axioms HasseJump.Frontier.Detour.divide
#check HasseJump.Frontier.Detour.half
#print axioms HasseJump.Frontier.Detour.half
#check HasseJump.Frontier.Detour.half_step
#print axioms HasseJump.Frontier.Detour.half_step
#check HasseJump.Frontier.Detour.half_connected
#print axioms HasseJump.Frontier.Detour.half_connected
#check HasseJump.Frontier.Detour.half_touches
#print axioms HasseJump.Frontier.Detour.half_touches
#check HasseJump.Frontier.Detour.Envelope.divide_ok
#print axioms HasseJump.Frontier.Detour.Envelope.divide_ok

-- BagDetourStable
#check HasseJump.Frontier.Detour.envelope_of_bags
#print axioms HasseJump.Frontier.Detour.envelope_of_bags
#check HasseJump.Frontier.Detour.Envelope.stabilize
#print axioms HasseJump.Frontier.Detour.Envelope.stabilize
#check HasseJump.Frontier.Detour.stable_exists
#print axioms HasseJump.Frontier.Detour.stable_exists

-- BagDetourMaximal
#check HasseJump.Frontier.Detour.Stable.pair
#print axioms HasseJump.Frontier.Detour.Stable.pair
#check HasseJump.Frontier.Detour.Envelope.connected_side
#print axioms HasseJump.Frontier.Detour.Envelope.connected_side
#check HasseJump.Frontier.Detour.Envelope.extend
#print axioms HasseJump.Frontier.Detour.Envelope.extend

-- BagDetourRebuild
#check HasseJump.Frontier.Exact.Corridor.rebuild
#print axioms HasseJump.Frontier.Exact.Corridor.rebuild

-- BagDetourExact
#check HasseJump.Frontier.Exact.Corridor.supported
#print axioms HasseJump.Frontier.Exact.Corridor.supported
#check HasseJump.Frontier.Exact.Corridor.exact_trial
#print axioms HasseJump.Frontier.Exact.Corridor.exact_trial
#check HasseJump.Frontier.Exact.Corridor.wide_trial
#print axioms HasseJump.Frontier.Exact.Corridor.wide_trial
#check HasseJump.Frontier.Exact.Corridor.measured_width
#print axioms HasseJump.Frontier.Exact.Corridor.measured_width
#check HasseJump.Frontier.Exact.Corridor.wide_width
#print axioms HasseJump.Frontier.Exact.Corridor.wide_width
#check HasseJump.Frontier.Exact.Corridor.exact_joint
#print axioms HasseJump.Frontier.Exact.Corridor.exact_joint
#check HasseJump.Frontier.Exact.Corridor.wide_joint
#print axioms HasseJump.Frontier.Exact.Corridor.wide_joint

-- BagProfileMarkCut
#check HasseJump.Frontier.Profile.Mark.Copies
#print axioms HasseJump.Frontier.Profile.Mark.Copies
#check HasseJump.Frontier.Profile.Mark.Cut
#print axioms HasseJump.Frontier.Profile.Mark.Cut
#check HasseJump.Frontier.Profile.Mark.cuts
#print axioms HasseJump.Frontier.Profile.Mark.cuts
#check HasseJump.Frontier.Profile.Mark.Copies.refl
#print axioms HasseJump.Frontier.Profile.Mark.Copies.refl
#check HasseJump.Frontier.Profile.Mark.Copies.toBelow
#print axioms HasseJump.Frontier.Profile.Mark.Copies.toBelow
#check HasseJump.Frontier.Profile.Mark.Cut.extend
#print axioms HasseJump.Frontier.Profile.Mark.Cut.extend
#check HasseJump.Frontier.Profile.Mark.Cut.bounds
#print axioms HasseJump.Frontier.Profile.Mark.Cut.bounds
#check HasseJump.Frontier.Profile.Mark.Cut.split
#print axioms HasseJump.Frontier.Profile.Mark.Cut.split
#check HasseJump.Frontier.Profile.Mark.mem_cuts
#print axioms HasseJump.Frontier.Profile.Mark.mem_cuts
#check HasseJump.Frontier.Profile.Mark.cuts_length
#print axioms HasseJump.Frontier.Profile.Mark.cuts_length
#check HasseJump.Frontier.Profile.Mark.Cut.replace
#print axioms HasseJump.Frontier.Profile.Mark.Cut.replace
#check HasseJump.Frontier.Profile.Mark.Cut.lift
#print axioms HasseJump.Frontier.Profile.Mark.Cut.lift

-- BagProfileBlock
#check HasseJump.Frontier.Profile.Mark.Copies.mem_iff
#print axioms HasseJump.Frontier.Profile.Mark.Copies.mem_iff
#check HasseJump.Frontier.Profile.Mark.Copies.map
#print axioms HasseJump.Frontier.Profile.Mark.Copies.map
#check HasseJump.Frontier.Profile.Block.initial
#print axioms HasseJump.Frontier.Profile.Block.initial
#check HasseJump.Frontier.Profile.Block.interval
#print axioms HasseJump.Frontier.Profile.Block.interval
#check HasseJump.Frontier.Profile.Mark.Copies.initial
#print axioms HasseJump.Frontier.Profile.Mark.Copies.initial
#check HasseJump.Frontier.Profile.Mark.Copies.interval
#print axioms HasseJump.Frontier.Profile.Mark.Copies.interval
#check HasseJump.Frontier.Profile.Block.Grid
#print axioms HasseJump.Frontier.Profile.Block.Grid
#check HasseJump.Frontier.Profile.Block.Grid.mem
#print axioms HasseJump.Frontier.Profile.Block.Grid.mem
#check HasseJump.Frontier.Profile.Block.Grid.left
#print axioms HasseJump.Frontier.Profile.Block.Grid.left
#check HasseJump.Frontier.Profile.Block.Grid.right
#print axioms HasseJump.Frontier.Profile.Block.Grid.right
#check HasseJump.Frontier.Profile.Block.loads
#print axioms HasseJump.Frontier.Profile.Block.loads
#check HasseJump.Frontier.Profile.Block.grid_of_path
#print axioms HasseJump.Frontier.Profile.Block.grid_of_path
#check HasseJump.Frontier.Profile.Block.lift_sums
#print axioms HasseJump.Frontier.Profile.Block.lift_sums

-- BagProfileBlockCell
#check HasseJump.Frontier.Profile.Block.Fits
#print axioms HasseJump.Frontier.Profile.Block.Fits
#check HasseJump.Frontier.Profile.Block.Fits.cases
#print axioms HasseJump.Frontier.Profile.Block.Fits.cases
#check HasseJump.Frontier.Profile.Block.Valid
#print axioms HasseJump.Frontier.Profile.Block.Valid
#check HasseJump.Frontier.Profile.Block.pick
#print axioms HasseJump.Frontier.Profile.Block.pick
#check HasseJump.Frontier.Profile.Block.Choice
#print axioms HasseJump.Frontier.Profile.Block.Choice
#check HasseJump.Frontier.Profile.Block.Choice.pick
#print axioms HasseJump.Frontier.Profile.Block.Choice.pick
#check HasseJump.Frontier.Profile.Block.Choice.map
#print axioms HasseJump.Frontier.Profile.Block.Choice.map
#check HasseJump.Frontier.Profile.Block.Spec
#print axioms HasseJump.Frontier.Profile.Block.Spec
#check HasseJump.Frontier.Profile.Block.Reader
#print axioms HasseJump.Frontier.Profile.Block.Reader
#check HasseJump.Frontier.Profile.Block.cell
#print axioms HasseJump.Frontier.Profile.Block.cell
#check HasseJump.Frontier.Profile.Block.cell_cons
#print axioms HasseJump.Frontier.Profile.Block.cell_cons

-- BagProfileBlockJoin
#check HasseJump.Frontier.Profile.Block.Shared
#print axioms HasseJump.Frontier.Profile.Block.Shared
#check HasseJump.Frontier.Profile.Block.Connected
#print axioms HasseJump.Frontier.Profile.Block.Connected
#check HasseJump.Frontier.Profile.Block.Contains
#print axioms HasseJump.Frontier.Profile.Block.Contains
#check HasseJump.Frontier.Profile.Block.bags
#print axioms HasseJump.Frontier.Profile.Block.bags
#check HasseJump.Frontier.Profile.Block.load
#print axioms HasseJump.Frontier.Profile.Block.load
#check HasseJump.Frontier.Profile.Block.Grid.contains
#print axioms HasseJump.Frontier.Profile.Block.Grid.contains
#check HasseJump.Frontier.Profile.Block.Contains.pair
#print axioms HasseJump.Frontier.Profile.Block.Contains.pair
#check HasseJump.Frontier.Profile.Block.Grid.connected
#print axioms HasseJump.Frontier.Profile.Block.Grid.connected
#check HasseJump.Frontier.Profile.Block.Grid.mask
#print axioms HasseJump.Frontier.Profile.Block.Grid.mask
#check HasseJump.Frontier.Profile.Block.Grid.loads_eq
#print axioms HasseJump.Frontier.Profile.Block.Grid.loads_eq
#check HasseJump.Frontier.Profile.Block.Witness
#print axioms HasseJump.Frontier.Profile.Block.Witness
#check HasseJump.Frontier.Profile.Block.realize
#print axioms HasseJump.Frontier.Profile.Block.realize

-- BagProfileBlockTable
#check HasseJump.Frontier.Profile.Block.suffixes
#print axioms HasseJump.Frontier.Profile.Block.suffixes
#check HasseJump.Frontier.Profile.Block.suffixes_length
#print axioms HasseJump.Frontier.Profile.Block.suffixes_length
#check HasseJump.Frontier.Profile.Block.suffixes_self
#print axioms HasseJump.Frontier.Profile.Block.suffixes_self
#check HasseJump.Frontier.Profile.Block.suffixes_tail
#print axioms HasseJump.Frontier.Profile.Block.suffixes_tail
#check HasseJump.Frontier.Profile.Block.Key
#print axioms HasseJump.Frontier.Profile.Block.Key
#check HasseJump.Frontier.Profile.Block.Table
#print axioms HasseJump.Frontier.Profile.Block.Table
#check HasseJump.Frontier.Profile.Block.keys
#print axioms HasseJump.Frontier.Profile.Block.keys
#check HasseJump.Frontier.Profile.Block.keys_length
#print axioms HasseJump.Frontier.Profile.Block.keys_length
#check HasseJump.Frontier.Profile.Block.seek
#print axioms HasseJump.Frontier.Profile.Block.seek
#check HasseJump.Frontier.Profile.Block.read
#print axioms HasseJump.Frontier.Profile.Block.read
#check HasseJump.Frontier.Profile.Block.sweep
#print axioms HasseJump.Frontier.Profile.Block.sweep
#check HasseJump.Frontier.Profile.Block.tabulate
#print axioms HasseJump.Frontier.Profile.Block.tabulate
#check HasseJump.Frontier.Profile.Block.sweep_read
#print axioms HasseJump.Frontier.Profile.Block.sweep_read
#check HasseJump.Frontier.Profile.Block.tabulate_spec
#print axioms HasseJump.Frontier.Profile.Block.tabulate_spec
#check HasseJump.Frontier.Profile.Block.solve
#print axioms HasseJump.Frontier.Profile.Block.solve
#check HasseJump.Frontier.Profile.Block.solve_spec
#print axioms HasseJump.Frontier.Profile.Block.solve_spec
#check HasseJump.Frontier.Profile.Block.solve_iff
#print axioms HasseJump.Frontier.Profile.Block.solve_iff
#check HasseJump.Frontier.Profile.Block.reconstruct
#print axioms HasseJump.Frontier.Profile.Block.reconstruct

-- BagProfileMark
#check HasseJump.Frontier.Profile.Mark.pairs
#print axioms HasseJump.Frontier.Profile.Mark.pairs
#check HasseJump.Frontier.Profile.Mark.Fits
#print axioms HasseJump.Frontier.Profile.Mark.Fits
#check HasseJump.Frontier.Profile.Mark.options
#print axioms HasseJump.Frontier.Profile.Mark.options
#check HasseJump.Frontier.Profile.Mark.mem_pairs
#print axioms HasseJump.Frontier.Profile.Mark.mem_pairs
#check HasseJump.Frontier.Profile.Mark.mem_options
#print axioms HasseJump.Frontier.Profile.Mark.mem_options
#check HasseJump.Frontier.Profile.Mark.expand
#print axioms HasseJump.Frontier.Profile.Mark.expand
#check HasseJump.Frontier.Profile.Mark.options_length
#print axioms HasseJump.Frontier.Profile.Mark.options_length
#check HasseJump.Frontier.Profile.Mark.contact
#print axioms HasseJump.Frontier.Profile.Mark.contact
#check HasseJump.Frontier.Profile.Mark.Fits.replace
#print axioms HasseJump.Frontier.Profile.Mark.Fits.replace
#check HasseJump.Frontier.Profile.Mark.options_replace
#print axioms HasseJump.Frontier.Profile.Mark.options_replace
#check HasseJump.Frontier.Profile.Mark.realize
#print axioms HasseJump.Frontier.Profile.Mark.realize
#check HasseJump.Frontier.Profile.Mark.pull
#print axioms HasseJump.Frontier.Profile.Mark.pull
#check HasseJump.Frontier.Profile.Mark.Feasible
#print axioms HasseJump.Frontier.Profile.Mark.Feasible
#check HasseJump.Frontier.Profile.Mark.feasible_iff
#print axioms HasseJump.Frontier.Profile.Mark.feasible_iff
#check HasseJump.Frontier.Profile.Mark.Feasible.replace
#print axioms HasseJump.Frontier.Profile.Mark.Feasible.replace
#check HasseJump.Frontier.Profile.Mark.reduce_iff
#print axioms HasseJump.Frontier.Profile.Mark.reduce_iff

open HasseJump HasseTreedepth Param HasseJump.Frontier.Exact.Corridor in
example (P : Poset) (k : ℕ) :
    trial P k (P.code.N+1) = true ↔ treewidth (HasseAdj P.code.rel) ≤ k :=
  wide_trial P k

open HasseJump HasseTreedepth Param HasseJump.Frontier.Exact.Corridor in
example (P : Poset) : firstWidth P (P.code.N+1) = treewidth (HasseAdj P.code.rel) :=
  wide_width P

open HasseJump.Frontier.Detour in
example {n : ℕ} (G : Fin n → Fin n → Bool) (U : Area n) (k h : ℕ) :
    (cuts G U k h).card ≤ n^2 * (max 1 (2*h-1))^k :=
  card_cuts G U k h

open HasseJump.Frontier.Profile in
#eval show IO Unit from do
  unless (Mark.options 2 [1]).length == 4 do throw (IO.userError "split both ends")
  unless (Mark.options 1 [1]).isEmpty do throw (IO.userError "no spare place")
  unless Block.solve id id [1,0,1] [0,1,0] [1] == some [(1,0),(0,1),(1,0)] do
    throw (IO.userError "reconstruct a path below a singleton")
  unless (Block.solve id id [1] [1] [1]).isNone do throw (IO.userError "sum too large")

open HasseJump.Frontier.Detour in
#eval show IO Unit from do
  let G : Fin 3 → Fin 3 → Bool := fun x y =>
    decide (x.val+1 = y.val ∨ y.val+1 = x.val)
  unless linkBit G {1} 0 2 do throw (IO.userError "link via middle")
  if linkBit G ∅ 0 2 then throw (IO.userError "no direct edge")
  let middle : Area 3 := {1}
  unless decide (cuts G Finset.univ 1 3 = {middle}) do throw (IO.userError "unique cut")
  unless decide (cuts G Finset.univ 0 3 = ∅) do throw (IO.userError "cut over budget")
  let W := boundaries G 1 3
  unless decide (({0,1} : Area 3) ∈ W ∧ ({1,2} : Area 3) ∈ W) do
    throw (IO.userError "prefix inheritance")

-- Tranche 92
-- BagPatchPath
#check HasseJump.Frontier.Detour.Patch.PairsOf
#print axioms HasseJump.Frontier.Detour.Patch.PairsOf
#check HasseJump.Frontier.Detour.Patch.pairs
#print axioms HasseJump.Frontier.Detour.Patch.pairs
#check HasseJump.Frontier.Detour.Patch.mem_pairs
#print axioms HasseJump.Frontier.Detour.Patch.mem_pairs
#check HasseJump.Frontier.Detour.Patch.family
#print axioms HasseJump.Frontier.Detour.Patch.family
#check HasseJump.Frontier.Detour.Patch.probe
#print axioms HasseJump.Frontier.Detour.Patch.probe
#check HasseJump.Frontier.Detour.Patch.finds
#print axioms HasseJump.Frontier.Detour.Patch.finds
#check HasseJump.Frontier.Detour.Patch.leaves
#print axioms HasseJump.Frontier.Detour.Patch.leaves
#check HasseJump.Frontier.Detour.Patch.leaves_card
#print axioms HasseJump.Frontier.Detour.Patch.leaves_card
#check HasseJump.Frontier.Detour.Patch.probe_visits
#print axioms HasseJump.Frontier.Detour.Patch.probe_visits
#check HasseJump.Frontier.Detour.Patch.leaves_complete
#print axioms HasseJump.Frontier.Detour.Patch.leaves_complete
-- BagPatchNet
#check HasseJump.Frontier.Detour.Patch.rim
#print axioms HasseJump.Frontier.Detour.Patch.rim
#check HasseJump.Frontier.Detour.Patch.Far
#print axioms HasseJump.Frontier.Detour.Patch.Far
#check HasseJump.Frontier.Detour.Patch.Packed
#print axioms HasseJump.Frontier.Detour.Patch.Packed
#check HasseJump.Frontier.Detour.Patch.Net
#print axioms HasseJump.Frontier.Detour.Patch.Net
#check HasseJump.Frontier.Detour.Patch.Packed.cover
#print axioms HasseJump.Frontier.Detour.Patch.Packed.cover
#check HasseJump.Frontier.Detour.Patch.last_contact
#print axioms HasseJump.Frontier.Detour.Patch.last_contact
#check HasseJump.Frontier.Detour.Patch.Net.restores
#print axioms HasseJump.Frontier.Detour.Patch.Net.restores
-- BagPatchCuts
#check HasseJump.Frontier.Detour.Patch.options
#print axioms HasseJump.Frontier.Detour.Patch.options
#check HasseJump.Frontier.Detour.Patch.options_card
#print axioms HasseJump.Frontier.Detour.Patch.options_card
#check HasseJump.Frontier.Detour.Patch.option_mem
#print axioms HasseJump.Frontier.Detour.Patch.option_mem
#check HasseJump.Frontier.Detour.Patch.proposals
#print axioms HasseJump.Frontier.Detour.Patch.proposals
#check HasseJump.Frontier.Detour.Patch.cap
#print axioms HasseJump.Frontier.Detour.Patch.cap
#check HasseJump.Frontier.Detour.Patch.proposals_card
#print axioms HasseJump.Frontier.Detour.Patch.proposals_card
#check HasseJump.Frontier.Detour.Patch.Local
#print axioms HasseJump.Frontier.Detour.Patch.Local
#check HasseJump.Frontier.Detour.Patch.proposal_mem
#print axioms HasseJump.Frontier.Detour.Patch.proposal_mem
#check HasseJump.Frontier.Detour.Patch.local_wide
#print axioms HasseJump.Frontier.Detour.Patch.local_wide
-- BagPatchPrefix
#check HasseJump.Frontier.Detour.Patch.Source
#print axioms HasseJump.Frontier.Detour.Patch.Source
#check HasseJump.Frontier.Detour.Patch.Along
#print axioms HasseJump.Frontier.Detour.Patch.Along
#check HasseJump.Frontier.Detour.Patch.Enough
#print axioms HasseJump.Frontier.Detour.Patch.Enough
#check HasseJump.Frontier.Detour.Patch.extend
#print axioms HasseJump.Frontier.Detour.Patch.extend
#check HasseJump.Frontier.Detour.Patch.rows
#print axioms HasseJump.Frontier.Detour.Patch.rows
#check HasseJump.Frontier.Detour.Patch.bank
#print axioms HasseJump.Frontier.Detour.Patch.bank
#check HasseJump.Frontier.Detour.Patch.Along.here
#print axioms HasseJump.Frontier.Detour.Patch.Along.here
#check HasseJump.Frontier.Detour.Patch.Along.imp
#print axioms HasseJump.Frontier.Detour.Patch.Along.imp
#check HasseJump.Frontier.Detour.Patch.includes
#print axioms HasseJump.Frontier.Detour.Patch.includes
#check HasseJump.Frontier.Detour.Patch.bank_mem
#print axioms HasseJump.Frontier.Detour.Patch.bank_mem
#check HasseJump.Frontier.Detour.Patch.Packing
#print axioms HasseJump.Frontier.Detour.Patch.Packing
#check HasseJump.Frontier.Detour.Patch.enough
#print axioms HasseJump.Frontier.Detour.Patch.enough
#check HasseJump.Frontier.Detour.Patch.fallback
#print axioms HasseJump.Frontier.Detour.Patch.fallback
#check HasseJump.Frontier.Detour.Patch.rows_small
#print axioms HasseJump.Frontier.Detour.Patch.rows_small
#check HasseJump.Frontier.Detour.Patch.rows_card
#print axioms HasseJump.Frontier.Detour.Patch.rows_card
#check HasseJump.Frontier.Detour.Patch.bank_card
#print axioms HasseJump.Frontier.Detour.Patch.bank_card
#check HasseJump.Frontier.Detour.Patch.patch_card
#print axioms HasseJump.Frontier.Detour.Patch.patch_card
-- BagPatchRank
#check HasseJump.Frontier.Detour.Patch.Tests
#print axioms HasseJump.Frontier.Detour.Patch.Tests
#check HasseJump.Frontier.Detour.Patch.Tests.packed
#print axioms HasseJump.Frontier.Detour.Patch.Tests.packed
#check HasseJump.Frontier.Detour.Patch.Trace
#print axioms HasseJump.Frontier.Detour.Patch.Trace
#check HasseJump.Frontier.Detour.Patch.Trace.factor
#print axioms HasseJump.Frontier.Detour.Patch.Trace.factor
#check HasseJump.Frontier.Detour.Patch.Trace.tests
#print axioms HasseJump.Frontier.Detour.Patch.Trace.tests
#check HasseJump.Frontier.Detour.Patch.RankBound
#print axioms HasseJump.Frontier.Detour.Patch.RankBound
#check HasseJump.Frontier.Detour.Patch.RankBound.packing
#print axioms HasseJump.Frontier.Detour.Patch.RankBound.packing
-- BagPatchDecision
#check HasseJump.Frontier.Exact.Corridor.panel
#print axioms HasseJump.Frontier.Exact.Corridor.panel
#check HasseJump.Frontier.Exact.Corridor.panel_length
#print axioms HasseJump.Frontier.Exact.Corridor.panel_length
#check HasseJump.Frontier.Exact.Corridor.panel_covers
#print axioms HasseJump.Frontier.Exact.Corridor.panel_covers
#check HasseJump.Frontier.Exact.Corridor.panel_iff
#print axioms HasseJump.Frontier.Exact.Corridor.panel_iff
#check HasseJump.Frontier.Exact.Corridor.patch_iff
#print axioms HasseJump.Frontier.Exact.Corridor.patch_iff
#check HasseJump.Frontier.Exact.Corridor.scan
#print axioms HasseJump.Frontier.Exact.Corridor.scan
#check HasseJump.Frontier.Exact.Corridor.recover
#print axioms HasseJump.Frontier.Exact.Corridor.recover
#check HasseJump.Frontier.Exact.Corridor.scan_eq
#print axioms HasseJump.Frontier.Exact.Corridor.scan_eq
#check HasseJump.Frontier.Exact.Corridor.recover_checked
#print axioms HasseJump.Frontier.Exact.Corridor.recover_checked
#check HasseJump.Frontier.Exact.Corridor.fromNets
#print axioms HasseJump.Frontier.Exact.Corridor.fromNets
#check HasseJump.Frontier.Exact.Corridor.rank_joint
#print axioms HasseJump.Frontier.Exact.Corridor.rank_joint
#check HasseJump.Frontier.Exact.Corridor.fallback_joint
#print axioms HasseJump.Frontier.Exact.Corridor.fallback_joint
-- BagPatchCensus
#check HasseJump.Frontier.Detour.Patch.sides
#print axioms HasseJump.Frontier.Detour.Patch.sides
#check HasseJump.Frontier.Detour.Patch.weight
#print axioms HasseJump.Frontier.Detour.Patch.weight
#check HasseJump.Frontier.Detour.Patch.total
#print axioms HasseJump.Frontier.Detour.Patch.total
#check HasseJump.Frontier.Detour.Patch.reference
#print axioms HasseJump.Frontier.Detour.Patch.reference
#check HasseJump.Frontier.Detour.Patch.Certified
#print axioms HasseJump.Frontier.Detour.Patch.Certified
#check HasseJump.Frontier.Detour.Patch.two_sides
#print axioms HasseJump.Frontier.Detour.Patch.two_sides
#check HasseJump.Frontier.Detour.Patch.weight_bounds
#print axioms HasseJump.Frontier.Detour.Patch.weight_bounds
#check HasseJump.Frontier.Detour.Patch.Certified.enough
#print axioms HasseJump.Frontier.Detour.Patch.Certified.enough
#check HasseJump.Frontier.Detour.Patch.certified_iff
#print axioms HasseJump.Frontier.Detour.Patch.certified_iff
#check HasseJump.Frontier.Exact.Corridor.census_joint
#print axioms HasseJump.Frontier.Exact.Corridor.census_joint

open HasseJump.Frontier.Detour.Patch in
example {n : ℕ} (G : Fin n → Fin n → Bool) (U : Finset (Fin n)) (k r d : ℕ) :
    (proposals G k r d U).card ≤ (n+1)^r * ((n+1)^r * (2*d+1)^k) :=
  proposals_card G k r d U

open HasseJump.Frontier.Exact.Corridor in
example (P : Poset) :
    let w := fromNets P (List.finRange P.code.N) P.code.N 0
    w.2.2.2.length = 2*P.code.N+1 :=
  (fallback_joint P).2

open HasseJump.Frontier.Detour.Patch in
#eval show IO Unit from do
  let G : Fin 4 → Fin 4 → Bool := fun u v => decide (u.val % 2 ≠ v.val % 2)
  let U := (Finset.univ : Finset (Fin 4))
  unless decide ((options 4 2).card = 11) do throw (IO.userError "terminal sets")
  unless decide (reference G 2 U = 4) do throw (IO.userError "two ordered pairs per cut")
  unless decide (reference G 1 U = 0) do throw (IO.userError "no small cut")
  unless decide (({0,2} : Finset (Fin 4)) ∈ proposals G 2 1 0 U) do
    throw (IO.userError "opposite contacts")

-- Tranche 93

-- BagSelectPrefix
#check HasseJump.Frontier.Detour.Select.Hereditary
#print axioms HasseJump.Frontier.Detour.Select.Hereditary
#check HasseJump.Frontier.Detour.Select.Supplies
#print axioms HasseJump.Frontier.Detour.Select.Supplies
#check HasseJump.Frontier.Detour.Select.selected_rows
#print axioms HasseJump.Frontier.Detour.Select.selected_rows
#check HasseJump.Frontier.Detour.Select.selected_bank
#print axioms HasseJump.Frontier.Detour.Select.selected_bank

-- BagSelectBags
#check HasseJump.Frontier.Detour.Select.within_bag
#print axioms HasseJump.Frontier.Detour.Select.within_bag
#check HasseJump.Frontier.Detour.Select.maximal_kept
#print axioms HasseJump.Frontier.Detour.Select.maximal_kept

-- BagSelectDecision
#check HasseJump.Frontier.Exact.Corridor.Compatible
#print axioms HasseJump.Frontier.Exact.Corridor.Compatible
#check HasseJump.Frontier.Exact.Corridor.selected_cover
#print axioms HasseJump.Frontier.Exact.Corridor.selected_cover
#check HasseJump.Frontier.Exact.Corridor.selected_iff
#print axioms HasseJump.Frontier.Exact.Corridor.selected_iff
#check HasseJump.Frontier.Exact.Corridor.selected_joint
#print axioms HasseJump.Frontier.Exact.Corridor.selected_joint

-- BagSelectLayout
#check HasseJump.Frontier.Detour.Select.Guards
#print axioms HasseJump.Frontier.Detour.Select.Guards
#check HasseJump.Frontier.Detour.Select.Thin
#print axioms HasseJump.Frontier.Detour.Select.Thin
#check HasseJump.Frontier.Detour.Select.Linked
#print axioms HasseJump.Frontier.Detour.Select.Linked
#check HasseJump.Frontier.Detour.Select.linked_empty
#print axioms HasseJump.Frontier.Detour.Select.linked_empty
#check HasseJump.Frontier.Detour.Select.linked_down
#print axioms HasseJump.Frontier.Detour.Select.linked_down
#check HasseJump.Frontier.Detour.Select.Linked.cross
#print axioms HasseJump.Frontier.Detour.Select.Linked.cross
#check HasseJump.Frontier.Detour.Select.Layout
#print axioms HasseJump.Frontier.Detour.Select.Layout
#check HasseJump.Frontier.Detour.Select.Near
#print axioms HasseJump.Frontier.Detour.Select.Near
#check HasseJump.Frontier.Detour.Select.Layout.descend
#print axioms HasseJump.Frontier.Detour.Select.Layout.descend
#check HasseJump.Frontier.Detour.Select.Layout.near
#print axioms HasseJump.Frontier.Detour.Select.Layout.near

-- BagSelectLists
#check HasseJump.Frontier.Detour.Select.localSets
#print axioms HasseJump.Frontier.Detour.Select.localSets
#check HasseJump.Frontier.Detour.Select.local_mem
#print axioms HasseJump.Frontier.Detour.Select.local_mem
#check HasseJump.Frontier.Detour.Select.local_card
#print axioms HasseJump.Frontier.Detour.Select.local_card
#check HasseJump.Frontier.Detour.Select.offers
#print axioms HasseJump.Frontier.Detour.Select.offers
#check HasseJump.Frontier.Detour.Select.listBound
#print axioms HasseJump.Frontier.Detour.Select.listBound
#check HasseJump.Frontier.Detour.Select.offers_card
#print axioms HasseJump.Frontier.Detour.Select.offers_card
#check HasseJump.Frontier.Detour.Select.offers_mem
#print axioms HasseJump.Frontier.Detour.Select.offers_mem
#check HasseJump.Frontier.Detour.Select.Layout.supplies
#print axioms HasseJump.Frontier.Detour.Select.Layout.supplies

-- BagSelectCensus
#check HasseJump.Frontier.Detour.Select.nearBit
#print axioms HasseJump.Frontier.Detour.Select.nearBit
#check HasseJump.Frontier.Detour.Select.near_iff
#print axioms HasseJump.Frontier.Detour.Select.near_iff
#check HasseJump.Frontier.Detour.Select.retained
#print axioms HasseJump.Frontier.Detour.Select.retained
#check HasseJump.Frontier.Detour.Select.Counted
#print axioms HasseJump.Frontier.Detour.Select.Counted
#check HasseJump.Frontier.Detour.Select.Counted.supplies
#print axioms HasseJump.Frontier.Detour.Select.Counted.supplies
#check HasseJump.Frontier.Detour.Select.counted_iff
#print axioms HasseJump.Frontier.Detour.Select.counted_iff
#check HasseJump.Frontier.Detour.Select.Layout.counted
#print axioms HasseJump.Frontier.Detour.Select.Layout.counted

-- BagSelectRecovery
#check HasseJump.Frontier.Exact.Corridor.layout_length
#print axioms HasseJump.Frontier.Exact.Corridor.layout_length
#check HasseJump.Frontier.Exact.Corridor.layout_iff
#print axioms HasseJump.Frontier.Exact.Corridor.layout_iff
#check HasseJump.Frontier.Exact.Corridor.layout_joint
#print axioms HasseJump.Frontier.Exact.Corridor.layout_joint
#check HasseJump.Frontier.Exact.Corridor.counted_joint
#print axioms HasseJump.Frontier.Exact.Corridor.counted_joint

-- BagProfileArrow
#check HasseJump.Frontier.Profile.Arrow.Metric
#print axioms HasseJump.Frontier.Profile.Arrow.Metric
#check HasseJump.Frontier.Profile.Arrow.Local
#print axioms HasseJump.Frontier.Profile.Arrow.Local
#check HasseJump.Frontier.Profile.Arrow.Local.fixed
#print axioms HasseJump.Frontier.Profile.Arrow.Local.fixed
#check HasseJump.Frontier.Profile.Arrow.Local.closer
#print axioms HasseJump.Frontier.Profile.Arrow.Local.closer
#check HasseJump.Frontier.Profile.Arrow.Local.convex
#print axioms HasseJump.Frontier.Profile.Arrow.Local.convex
#check HasseJump.Frontier.Profile.Arrow.Local.uniform
#print axioms HasseJump.Frontier.Profile.Arrow.Local.uniform
#check HasseJump.Frontier.Profile.Arrow.Local.meet
#print axioms HasseJump.Frontier.Profile.Arrow.Local.meet

open HasseJump.Frontier.Detour.Select in
example {n b : ℕ} {G : Fin n → Fin n → Bool} {L : Finset (Finset (Fin n))}
    (tree : Layout G b L Finset.univ) (W : Finset (Fin n))
    (good : Linked G W) (big : 3*b < W.card) :
    ∃ C ∈ L, (W \ C).card ≤ b :=
  (tree.near good).resolve_left (not_le.mpr big)

open HasseJump.Frontier.Profile.Arrow in
example {I : Type} [Fintype I] [Nonempty I] {d : I → I → ℕ} {f g : I → I}
    (metric : Metric d) (a : Local d f) (b : Local d g)
    (edges : ∀ x y, d x y = 1 → g x = y → f y ≠ x) :
    ∃ x, f x = x ∧ g x = x :=
  a.meet b metric edges

open HasseJump.Frontier.Detour.Select in
#eval show IO Unit from do
  let L : Finset (Finset (Fin 8)) := {{0,1,2,3},{4,5,6,7}}
  let S : Finset (Fin 8) := {0,1,2,5}
  let T : Finset (Fin 8) := {0,1,5,6}
  unless nearBit L 1 S do throw (IO.userError "one outside")
  if nearBit L 1 T then throw (IO.userError "two on each side")
  unless decide (S ∈ offers L 1 4 Finset.univ) do throw (IO.userError "missing proposal")
  if decide (T ∈ offers L 1 4 Finset.univ) then throw (IO.userError "unwanted proposal")

-- Tranche 94

-- BagSelectDisjoint
#check HasseJump.Frontier.Detour.Select.Apart
#print axioms HasseJump.Frontier.Detour.Select.Apart
#check HasseJump.Frontier.Detour.Select.Small
#print axioms HasseJump.Frontier.Detour.Select.Small
#check HasseJump.Frontier.Detour.Select.Charged
#print axioms HasseJump.Frontier.Detour.Select.Charged
#check HasseJump.Frontier.Detour.Select.Near.unique
#print axioms HasseJump.Frontier.Detour.Select.Near.unique
#check HasseJump.Frontier.Detour.Select.near_iff_split
#print axioms HasseJump.Frontier.Detour.Select.near_iff_split
#check HasseJump.Frontier.Detour.Select.smalls
#print axioms HasseJump.Frontier.Detour.Select.smalls
#check HasseJump.Frontier.Detour.Select.charged
#print axioms HasseJump.Frontier.Detour.Select.charged
#check HasseJump.Frontier.Detour.Select.charged_apart
#print axioms HasseJump.Frontier.Detour.Select.charged_apart
#check HasseJump.Frontier.Detour.Select.smalls_apart
#print axioms HasseJump.Frontier.Detour.Select.smalls_apart
#check HasseJump.Frontier.Detour.Select.filter_near
#print axioms HasseJump.Frontier.Detour.Select.filter_near
#check HasseJump.Frontier.Detour.Select.sum_filter_near
#print axioms HasseJump.Frontier.Detour.Select.sum_filter_near
#check HasseJump.Frontier.Detour.Select.card_filter_near
#print axioms HasseJump.Frontier.Detour.Select.card_filter_near
#check HasseJump.Frontier.Detour.Select.total_split
#print axioms HasseJump.Frontier.Detour.Select.total_split

open HasseJump.Frontier.Detour.Select in
example : Near ({{0,1,2,3},{4,5,6,7}} : Finset (Finset (Fin 8))) 1 {0,1,2,3,4} ∧
    ∀ C ∈ ({{0,1,2,3},{4,5,6,7}} : Finset (Finset (Fin 8))),
      Charged 1 C {0,1,2,3,4} → C = {0,1,2,3} := by
  have apart : Apart ({{0,1,2,3},{4,5,6,7}} : Finset (Finset (Fin 8))) := by
    intro C mC C' mC' ne
    rcases Finset.mem_insert.mp mC with e | e <;> rcases Finset.mem_insert.mp mC' with e' | e'
    · exact absurd (e.trans e'.symm) ne
    · rw [e, Finset.mem_singleton.mp e']; exact Finset.disjoint_left.mpr (by decide)
    · rw [Finset.mem_singleton.mp e, e']; exact Finset.disjoint_left.mpr (by decide)
    · exact absurd ((Finset.mem_singleton.mp e).trans (Finset.mem_singleton.mp e').symm) ne
  refine ⟨Or.inr ⟨{0,1,2,3},by decide,by decide⟩,fun C mC h => ?_⟩
  exact Near.unique apart (C' := {0,1,2,3}) (by decide) mC (by decide) h.2 (by decide)

open HasseJump.Frontier.Detour.Select in
open HasseJump.Frontier.Detour.Patch in
#eval show IO Unit from do
  let L : Finset (Finset (Fin 8)) := {{0,1,2,3},{4,5,6,7}}
  let F := options 8 4
  let w : Finset (Fin 8) → ℕ := fun S => S.card * S.card
  let total := ∑ S ∈ F.filter (fun S => decide (Near L 1 S)), w S
  let split := (∑ S ∈ smalls F 1, w S) + ∑ C ∈ L, ∑ S ∈ charged F 1 C, w S
  unless total == split do throw (IO.userError "selected census")
  unless F.filter (fun S => decide (Near L 1 S)) == smalls F 1 ∪ L.biUnion (charged F 1) do
    throw (IO.userError "selected family")
  IO.println s!"selected census {total} = {split}"

-- Tranche 95

-- BagGuideCentroid
#check HasseJump.Frontier.Detour.Guide.Tree
#print axioms HasseJump.Frontier.Detour.Guide.Tree
#check HasseJump.Frontier.Detour.Guide.region
#print axioms HasseJump.Frontier.Detour.Guide.region
#check HasseJump.Frontier.Detour.Guide.node
#print axioms HasseJump.Frontier.Detour.Guide.node
#check HasseJump.Frontier.Detour.Guide.Half
#print axioms HasseJump.Frontier.Detour.Guide.Half
#check HasseJump.Frontier.Detour.Guide.Above
#print axioms HasseJump.Frontier.Detour.Guide.Above
#check HasseJump.Frontier.Detour.Guide.Balanced
#print axioms HasseJump.Frontier.Detour.Guide.Balanced
#check HasseJump.Frontier.Detour.Guide.Centroid
#print axioms HasseJump.Frontier.Detour.Guide.Centroid
#check HasseJump.Frontier.Detour.Guide.Above.of_not_half
#print axioms HasseJump.Frontier.Detour.Guide.Above.of_not_half
#check HasseJump.Frontier.Detour.Guide.Tree.centroid
#print axioms HasseJump.Frontier.Detour.Guide.Tree.centroid
#check HasseJump.Frontier.Detour.Guide.Half.two_thirds
#print axioms HasseJump.Frontier.Detour.Guide.Half.two_thirds
#check HasseJump.Frontier.Detour.Guide.Above.two_thirds
#print axioms HasseJump.Frontier.Detour.Guide.Above.two_thirds
#check HasseJump.Frontier.Detour.Guide.Centroid.edge
#print axioms HasseJump.Frontier.Detour.Guide.Centroid.edge
#check HasseJump.Frontier.Detour.Guide.Centroid.fork_not_root
#print axioms HasseJump.Frontier.Detour.Guide.Centroid.fork_not_root
#check HasseJump.Frontier.Detour.Guide.Centroid.leaf_marks
#print axioms HasseJump.Frontier.Detour.Guide.Centroid.leaf_marks
#check HasseJump.Frontier.Detour.Guide.Centroid.leaf_choice
#print axioms HasseJump.Frontier.Detour.Guide.Centroid.leaf_choice
#check HasseJump.Frontier.Detour.Guide.Realizes
#print axioms HasseJump.Frontier.Detour.Guide.Realizes
#check HasseJump.Frontier.Detour.Guide.Layout.tree
#print axioms HasseJump.Frontier.Detour.Guide.Layout.tree
#check HasseJump.Frontier.Detour.Guide.node_region
#print axioms HasseJump.Frontier.Detour.Guide.node_region

-- BagGuideCover
#check HasseJump.Frontier.Detour.Guide.Route.covered
#print axioms HasseJump.Frontier.Detour.Guide.Route.covered
#check HasseJump.Frontier.Detour.Guide.Guards.separate
#print axioms HasseJump.Frontier.Detour.Guide.Guards.separate
#check HasseJump.Frontier.Detour.Guide.Guards.classes
#print axioms HasseJump.Frontier.Detour.Guide.Guards.classes
#check HasseJump.Frontier.Detour.Guide.Guards.classes_off
#print axioms HasseJump.Frontier.Detour.Guide.Guards.classes_off

-- BagGuideBranch
#check HasseJump.Frontier.Detour.Guide.Spread
#print axioms HasseJump.Frontier.Detour.Guide.Spread
#check HasseJump.Frontier.Detour.Guide.Solution
#print axioms HasseJump.Frontier.Detour.Guide.Solution
#check HasseJump.Frontier.Detour.Guide.mem_sideOf
#print axioms HasseJump.Frontier.Detour.Guide.mem_sideOf
#check HasseJump.Frontier.Detour.Guide.Spread.must_delete
#print axioms HasseJump.Frontier.Detour.Guide.Spread.must_delete

open HasseJump.Frontier.Detour.Guide in
example : Centroid ({0,1,2,3,4} : Finset (Fin 5))
    (Tree.fork (Tree.fork (Tree.leaf {0,1}) (Tree.leaf {2})) (Tree.leaf {3,4})) [false] :=
  ⟨Tree.fork (Tree.leaf {0,1}) (Tree.leaf {2}), by simp [node], by unfold Above; decide,
    by unfold HasseJump.Frontier.Detour.Guide.Balanced Half; decide⟩

open HasseJump.Frontier.Detour in
open HasseJump.Frontier.Detour.Guide in
open HasseJump.Frontier.Detour.Select in
example : ¬ Link (fun i j : Fin 4 => i.val + 1 == j.val || j.val + 1 == i.val)
    (Finset.univ \ {1}) 0 2 :=
  Guards.separate (G := fun i j : Fin 4 => i.val + 1 == j.val || j.val + 1 == i.val)
    (L := ({0,1} : Finset (Fin 4))) (X := {1}) (a := 0) (b := 2) (by
      unfold Guards
      intro u hu v hv e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      fin_cases u <;> fin_cases v <;> simp_all) (by decide) (by decide) (by decide) (by decide)

open HasseJump.Frontier.Detour in
open HasseJump.Frontier.Detour.Guide in
example : ∃ w ∈ ({0,1} : Finset (Fin 4)), w ∉ ({0} : Finset (Fin 4)) ∧
    w ∈ ({1} : Finset (Fin 4)) :=
  Spread.must_delete (G := fun i j : Fin 4 => i.val + 1 == j.val || j.val + 1 == i.val || i = j)
    (Y := {0}) (S := {1}) (Z := {0,1}) (y := 0) (p := 1) (by
      unfold Spread
      refine ⟨by decide, ?_⟩
      intro z hz
      fin_cases z <;> simp_all <;> exact Link.edge (by decide))
    (by decide) (by unfold Solution; exact ⟨by decide, by decide⟩) (by decide)

open HasseJump.Frontier.Detour.Guide in
open HasseJump.Frontier.Detour in
#eval show IO Unit from do
  let tr : Tree 5 :=
    Tree.fork (Tree.fork (Tree.leaf {0,1}) (Tree.leaf {2})) (Tree.leaf {3,4})
  unless (node tr []).map region == some {0,1,2,3,4} &&
      (node tr [false]).map region == some {0,1,2} &&
      (node tr [false,false]).map region == some {0,1} &&
      (node tr [false,true]).map region == some {2} && (node tr [true,true]).isNone do
    throw (IO.userError "positions of the marked tree")
  let G : Fin 4 → Fin 4 → Bool := fun i j => i.val + 1 == j.val || j.val + 1 == i.val || i = j
  unless linkBit G (Finset.univ \ {1}) 0 2 == false && linkBit G (Finset.univ \ {1}) 0 3 == false &&
      linkBit G Finset.univ 0 3 == true && linkBit G (Finset.univ \ {1}) 2 3 == true do
    throw (IO.userError "covered cut")
  unless sideOf G Finset.univ {1} 0 == {0} && sideOf G Finset.univ ∅ 0 == Finset.univ &&
      sideOf G Finset.univ {1} 3 == {2,3} do
    throw (IO.userError "residual components")
  IO.println "tranche 95 positions, covered cut and residual components checked"

-- Tranche 96

-- BagGuideTests
#check HasseJump.Frontier.Detour.Guide.First
#print axioms HasseJump.Frontier.Detour.Guide.First
#check HasseJump.Frontier.Detour.Guide.Second
#print axioms HasseJump.Frontier.Detour.Guide.Second
#check HasseJump.Frontier.Detour.Guide.first_of_cover
#print axioms HasseJump.Frontier.Detour.Guide.first_of_cover
#check HasseJump.Frontier.Detour.Guide.Guards.induced
#print axioms HasseJump.Frontier.Detour.Guide.Guards.induced
#check HasseJump.Frontier.Detour.Guide.Thin.induced
#print axioms HasseJump.Frontier.Detour.Guide.Thin.induced
#check HasseJump.Frontier.Detour.Guide.Guards.confine
#print axioms HasseJump.Frontier.Detour.Guide.Guards.confine
#check HasseJump.Frontier.Detour.Guide.leaf_tests
#print axioms HasseJump.Frontier.Detour.Guide.leaf_tests
#check HasseJump.Frontier.Detour.Guide.Realizes.node
#print axioms HasseJump.Frontier.Detour.Guide.Realizes.node
#check HasseJump.Frontier.Detour.Guide.Realizes.parent_thin
#print axioms HasseJump.Frontier.Detour.Guide.Realizes.parent_thin
#check HasseJump.Frontier.Detour.Guide.Layout.tests
#print axioms HasseJump.Frontier.Detour.Guide.Layout.tests

-- BagGuideDelete
#check HasseJump.Frontier.Detour.Guide.Route.prefix
#print axioms HasseJump.Frontier.Detour.Guide.Route.prefix
#check HasseJump.Frontier.Detour.Guide.Route.exit
#print axioms HasseJump.Frontier.Detour.Guide.Route.exit
#check HasseJump.Frontier.Detour.Guide.Grown
#print axioms HasseJump.Frontier.Detour.Guide.Grown
#check HasseJump.Frontier.Detour.Guide.Grown.step
#print axioms HasseJump.Frontier.Detour.Guide.Grown.step
#check HasseJump.Frontier.Detour.Guide.Grown.exists
#print axioms HasseJump.Frontier.Detour.Guide.Grown.exists
#check HasseJump.Frontier.Detour.Guide.Grown.spread
#print axioms HasseJump.Frontier.Detour.Guide.Grown.spread
#check HasseJump.Frontier.Detour.Guide.Grows
#print axioms HasseJump.Frontier.Detour.Guide.Grows
#check HasseJump.Frontier.Detour.Guide.deleteFind
#print axioms HasseJump.Frontier.Detour.Guide.deleteFind
#check HasseJump.Frontier.Detour.Guide.deleteFind_grows
#print axioms HasseJump.Frontier.Detour.Guide.deleteFind_grows
#check HasseJump.Frontier.Detour.Guide.Grows.bounded
#print axioms HasseJump.Frontier.Detour.Guide.Grows.bounded
#check HasseJump.Frontier.Detour.Guide.Grows.avoids
#print axioms HasseJump.Frontier.Detour.Guide.Grows.avoids
#check HasseJump.Frontier.Detour.Guide.Grows.sound
#print axioms HasseJump.Frontier.Detour.Guide.Grows.sound
#check HasseJump.Frontier.Detour.Guide.Grows.complete
#print axioms HasseJump.Frontier.Detour.Guide.Grows.complete
#check HasseJump.Frontier.Detour.Guide.Grows.visits
#print axioms HasseJump.Frontier.Detour.Guide.Grows.visits
#check HasseJump.Frontier.Detour.Guide.Grows.card_search
#print axioms HasseJump.Frontier.Detour.Guide.Grows.card_search
#check HasseJump.Frontier.Detour.Guide.Solution.zero
#print axioms HasseJump.Frontier.Detour.Guide.Solution.zero

-- BagGuideBudget
#check HasseJump.Frontier.Detour.Guide.sideOf.link
#print axioms HasseJump.Frontier.Detour.Guide.sideOf.link
#check HasseJump.Frontier.Detour.Guide.sideOf.same
#print axioms HasseJump.Frontier.Detour.Guide.sideOf.same
#check HasseJump.Frontier.Detour.Guide.sideOf_subset
#print axioms HasseJump.Frontier.Detour.Guide.sideOf_subset
#check HasseJump.Frontier.Detour.Guide.Route.induced_ends
#print axioms HasseJump.Frontier.Detour.Guide.Route.induced_ends
#check HasseJump.Frontier.Detour.Guide.sideOf_induced_subset
#print axioms HasseJump.Frontier.Detour.Guide.sideOf_induced_subset
#check HasseJump.Frontier.Detour.Guide.First.set_budget
#print axioms HasseJump.Frontier.Detour.Guide.First.set_budget
#check HasseJump.Frontier.Detour.Guide.First.budget
#print axioms HasseJump.Frontier.Detour.Guide.First.budget
#check HasseJump.Frontier.Detour.Guide.bag_size
#print axioms HasseJump.Frontier.Detour.Guide.bag_size
#check HasseJump.Frontier.Detour.Guide.First.child
#print axioms HasseJump.Frontier.Detour.Guide.First.child
#check HasseJump.Frontier.Detour.Guide.Solution.set_budget
#print axioms HasseJump.Frontier.Detour.Guide.Solution.set_budget
#check HasseJump.Frontier.Detour.Guide.Second.budget
#print axioms HasseJump.Frontier.Detour.Guide.Second.budget
#check HasseJump.Frontier.Detour.Guide.Second.child
#print axioms HasseJump.Frontier.Detour.Guide.Second.child
#check HasseJump.Frontier.Detour.Guide.tests_budget
#print axioms HasseJump.Frontier.Detour.Guide.tests_budget

-- BagGuideCalls
#check HasseJump.Frontier.Detour.Guide.Guards.restrict
#print axioms HasseJump.Frontier.Detour.Guide.Guards.restrict
#check HasseJump.Frontier.Detour.Guide.Thin.restrict
#print axioms HasseJump.Frontier.Detour.Guide.Thin.restrict
#check HasseJump.Frontier.Detour.Guide.Layout.mono
#print axioms HasseJump.Frontier.Detour.Guide.Layout.mono
#check HasseJump.Frontier.Detour.Guide.Layout.restrict
#print axioms HasseJump.Frontier.Detour.Guide.Layout.restrict
#check HasseJump.Frontier.Detour.Guide.Call
#print axioms HasseJump.Frontier.Detour.Guide.Call
#check HasseJump.Frontier.Detour.Guide.Call.count
#print axioms HasseJump.Frontier.Detour.Guide.Call.count
#check HasseJump.Frontier.Detour.Guide.Call.children
#print axioms HasseJump.Frontier.Detour.Guide.Call.children
#check HasseJump.Frontier.Detour.Guide.child_interior
#print axioms HasseJump.Frontier.Detour.Guide.child_interior
#check HasseJump.Frontier.Detour.Guide.sum_card_biUnion
#print axioms HasseJump.Frontier.Detour.Guide.sum_card_biUnion
#check HasseJump.Frontier.Detour.Guide.Call.bound
#print axioms HasseJump.Frontier.Detour.Guide.Call.bound
#check HasseJump.Frontier.Detour.Guide.Call.children_bound
#print axioms HasseJump.Frontier.Detour.Guide.Call.children_bound

-- BagGuideSearch
#check HasseJump.Frontier.Detour.Guide.Route.induced_interior
#print axioms HasseJump.Frontier.Detour.Guide.Route.induced_interior
#check HasseJump.Frontier.Detour.Guide.Link.induced_interior
#print axioms HasseJump.Frontier.Detour.Guide.Link.induced_interior
#check HasseJump.Frontier.Detour.Guide.sideOf_congr
#print axioms HasseJump.Frontier.Detour.Guide.sideOf_congr
#check HasseJump.Frontier.Detour.Guide.Solution.interior
#print axioms HasseJump.Frontier.Detour.Guide.Solution.interior
#check HasseJump.Frontier.Detour.Guide.exists_pad
#print axioms HasseJump.Frontier.Detour.Guide.exists_pad
#check HasseJump.Frontier.Detour.Guide.induced_induced
#print axioms HasseJump.Frontier.Detour.Guide.induced_induced
#check HasseJump.Frontier.Detour.Guide.induced_univ
#print axioms HasseJump.Frontier.Detour.Guide.induced_univ
#check HasseJump.Frontier.Detour.Guide.sideOf_apart
#print axioms HasseJump.Frontier.Detour.Guide.sideOf_apart
#check HasseJump.Frontier.Detour.Guide.components
#print axioms HasseJump.Frontier.Detour.Guide.components
#check HasseJump.Frontier.Detour.Guide.Call.exists_aux
#print axioms HasseJump.Frontier.Detour.Guide.Call.exists_aux
#check HasseJump.Frontier.Detour.Guide.Call.exists
#print axioms HasseJump.Frontier.Detour.Guide.Call.exists

open HasseJump.Frontier.Detour in
open HasseJump.Frontier.Detour.Guide in
open HasseJump.Frontier.Detour.Select in
example : First (fun i j : Fin 4 => i.val + 1 == j.val || j.val + 1 == i.val)
    ({0,1,2,3} : Finset (Fin 4)) 1 :=
  first_of_cover (G := fun i j : Fin 4 => i.val + 1 == j.val || j.val + 1 == i.val)
    (E := ({0,1} : Finset (Fin 4))) (X := {1}) (W := ({0,1,2,3} : Finset (Fin 4))) (by
      unfold Guards
      intro u hu v hv e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      fin_cases u <;> fin_cases v <;> simp_all) (by decide) (by decide) (by decide)

open HasseJump.Frontier.Detour in
example : HasseJump.Frontier.Detour.Guide.Solution
    (fun i j : Fin 3 => i.val + 1 == j.val || j.val + 1 == i.val) {1} ({0,2} : Finset (Fin 3)) 1 := by
  unfold HasseJump.Frontier.Detour.Guide.Solution
  decide

section Tranche96
open HasseJump.Frontier.Detour
open HasseJump.Frontier.Detour.Guide
open HasseJump.Frontier.Detour.Select

private def path5 : Fin 5 → Fin 5 → Bool := fun i j => i.val + 1 == j.val || j.val + 1 == i.val

private theorem path5_sym : ∀ i j, path5 i j = path5 j i := by
  intro i j
  simp [path5, Bool.or_comm]

private def blocks5 : Finset (Finset (Fin 5)) := {{0},{1},{2},{3},{4}}

private theorem blocks5_small : ∀ C ∈ blocks5, C.card ≤ 1 := by
  intro C hC
  simp only [blocks5, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with h | h | h | h | h <;> rw [h] <;> decide

/-- The path on five names with single blocks: every fork has a one-name cover. -/
private theorem layout5 : Layout path5 1 blocks5 Finset.univ :=
  Layout.fork (A := {0,1}) (B := {2,3,4}) ⟨{1}, by unfold Guards; decide⟩ ⟨{2}, by unfold Guards; decide⟩
    (Layout.fork (A := {0}) (B := {1}) ⟨{0}, by unfold Guards; decide⟩ ⟨{1}, by unfold Guards; decide⟩
      (Layout.leaf (by decide)) (Layout.leaf (by decide)))
    (Layout.fork (A := {2}) (B := {3,4}) ⟨{2}, by unfold Guards; decide⟩ ⟨{3}, by unfold Guards; decide⟩ (Layout.leaf (by decide))
      (Layout.fork (A := {3}) (B := {4}) ⟨{3}, by unfold Guards; decide⟩ ⟨{4}, by unfold Guards; decide⟩
        (Layout.leaf (by decide)) (Layout.leaf (by decide))))

example : Nonempty (Call 1 1 path5 Finset.univ ∅) := Call.exists path5_sym layout5 blocks5_small

example : (Classical.choice (Call.exists path5_sym layout5 blocks5_small)).count ≤ 5 := by
  have bound := Call.bound (Classical.choice (Call.exists path5_sym layout5 blocks5_small))
    (Finset.empty_subset _) (by simp)
  simpa using bound

#eval show IO Unit from do
  let G : Fin 5 → Fin 5 → Bool := fun i j => i.val + 1 == j.val || j.val + 1 == i.val
  unless sideOf G Finset.univ {2} 0 == ({0,1} : Finset (Fin 5)) &&
      sideOf G Finset.univ {2} 4 == ({3,4} : Finset (Fin 5)) do
    throw (IO.userError "residual components of the path")
  unless components G Finset.univ {2} ({2} : Finset (Fin 5)) == ({{0,1},{3,4}} : Finset (Finset (Fin 5))) do
    throw (IO.userError "components off the protected mark")
  unless components G Finset.univ {2} (∅ : Finset (Fin 5)) == ({{0,1},{3,4}} : Finset (Finset (Fin 5))) do
    throw (IO.userError "all components")
  let find : Finder 5 := fun X =>
    if 1 < (sideOf G Finset.univ X 1).card then some ({if 0 ∈ X then (2 : Fin 5) else 0}) else none
  unless search find 3 ∅ == ({{0,2}} : Finset (Finset (Fin 5))) do
    throw (IO.userError "deletion tree candidates")
  unless visits find 3 ∅ == 3 do
    throw (IO.userError "deletion tree visits")
  unless visits find 3 ∅ ≤ (3+1)*(1+1)^3 do
    throw (IO.userError "deletion tree bound")
  IO.println "tranche 96 residual components, components and deletion tree checked"

end Tranche96

-- Tranche 97

-- BagGuideTree
#check HasseJump.Frontier.Detour.Guide.GuideTree
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree
#check HasseJump.Frontier.Detour.Guide.GuideTree.tip
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.tip
#check HasseJump.Frontier.Detour.Guide.GuideTree.fork
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.fork
#check HasseJump.Frontier.Detour.Guide.GuideTree.bag
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.bag
#check HasseJump.Frontier.Detour.Guide.GuideTree.names
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.names
#check HasseJump.Frontier.Detour.Guide.GuideTree.bags
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.bags
#check HasseJump.Frontier.Detour.Guide.GuideTree.at
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.at
#check HasseJump.Frontier.Detour.Guide.GuideTree.at_nil
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.at_nil
#check HasseJump.Frontier.Detour.Guide.GuideTree.at_tip
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.at_tip
#check HasseJump.Frontier.Detour.Guide.GuideTree.at_left
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.at_left
#check HasseJump.Frontier.Detour.Guide.GuideTree.at_right
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.at_right
#check HasseJump.Frontier.Detour.Guide.GuideTree.bag_subset_names
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.bag_subset_names
#check HasseJump.Frontier.Detour.Guide.GuideTree.at_names
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.at_names
#check HasseJump.Frontier.Detour.Guide.GuideTree.at_bags
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.at_bags
#check HasseJump.Frontier.Detour.Guide.GuideTree.Connected
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Connected
#check HasseJump.Frontier.Detour.Guide.GuideTree.Linked
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Linked
#check HasseJump.Frontier.Detour.Guide.linked_step
#print axioms HasseJump.Frontier.Detour.Guide.linked_step
#check HasseJump.Frontier.Detour.Guide.GuideTree.linked_connected
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.linked_connected
#check HasseJump.Frontier.Detour.Guide.GuideTree.occurs
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.occurs
#check HasseJump.Frontier.Detour.Guide.GuideTree.highest
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.highest
#check HasseJump.Frontier.Detour.Guide.GuideTree.Covers
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Covers
#check HasseJump.Frontier.Detour.Guide.GuideTree.Covers.mono
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Covers.mono
#check HasseJump.Frontier.Detour.Guide.GuideTree.Covers.induced
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Covers.induced
#check HasseJump.Frontier.Detour.Guide.GuideTree.Sized
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Sized
#check HasseJump.Frontier.Detour.Guide.GuideTree.Sized.root
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Sized.root
#check HasseJump.Frontier.Detour.Guide.GuideTree.Usable
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Usable
#check HasseJump.Frontier.Detour.Guide.GuideTree.Usable.connected
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Usable.connected
#check HasseJump.Frontier.Detour.Guide.GuideTree.Usable.highest
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Usable.highest
-- BagGuideRecover
#check HasseJump.Frontier.Detour.Guide.residual
#print axioms HasseJump.Frontier.Detour.Guide.residual
#check HasseJump.Frontier.Detour.Guide.residual_mem
#print axioms HasseJump.Frontier.Detour.Guide.residual_mem
#check HasseJump.Frontier.Detour.Guide.mem_residual
#print axioms HasseJump.Frontier.Detour.Guide.mem_residual
#check HasseJump.Frontier.Detour.Guide.residual_comp
#print axioms HasseJump.Frontier.Detour.Guide.residual_comp
#check HasseJump.Frontier.Detour.Guide.mem_sideOf_self
#print axioms HasseJump.Frontier.Detour.Guide.mem_sideOf_self
#check HasseJump.Frontier.Detour.Guide.sideOf_edge
#print axioms HasseJump.Frontier.Detour.Guide.sideOf_edge
#check HasseJump.Frontier.Detour.Guide.sideOf_eq_of_mem
#print axioms HasseJump.Frontier.Detour.Guide.sideOf_eq_of_mem
#check HasseJump.Frontier.Detour.Guide.exists_spine
#print axioms HasseJump.Frontier.Detour.Guide.exists_spine
#check HasseJump.Frontier.Detour.Guide.Call.recover
#print axioms HasseJump.Frontier.Detour.Guide.Call.recover
#check HasseJump.Frontier.Detour.Guide.GuideTree.exists_of_layout
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.exists_of_layout
-- BagGuideCalls
#check HasseJump.Frontier.Detour.Guide.Call.Confined
#print axioms HasseJump.Frontier.Detour.Guide.Call.Confined
-- BagGuideSearch
#check HasseJump.Frontier.Detour.Guide.Call.exists_confined
#print axioms HasseJump.Frontier.Detour.Guide.Call.exists_confined

section Tranche97
open HasseJump.Frontier.Detour
open HasseJump.Frontier.Detour.Guide
open HasseJump.Frontier.Detour.Select

private def path7 : Fin 7 → Fin 7 → Bool := fun i j => i.val + 1 == j.val || j.val + 1 == i.val

private theorem path7_sym : ∀ i j, path7 i j = path7 j i := by
  intro i j
  simp [path7, Bool.or_comm]

/-- A guide tree of the path on seven names: the bag of the first call, then the single
call on one component and the second call on the other. -/
private def guide7 : GuideTree 7 :=
  .fork {0,1,2,3,4} (.tip {0,1,2})
    (.fork {0,1,2,3,4} (.tip {2,3})
      (.fork {0,1,2,3,4} (.tip {3,4,5,6}) (.tip {0,1,2,3,4})))

private theorem guide7_linked : guide7.Linked := by
  simp [guide7, GuideTree.Linked, GuideTree.names, GuideTree.bag]
  decide

private theorem guide7_covers : guide7.Covers path7 := by
  show ∀ u ∈ guide7.names, ∀ v ∈ guide7.names, path7 u v = true →
    ∃ q ∈ guide7.bags, u ∈ q ∧ v ∈ q
  decide

private theorem guide7_sized : guide7.Sized 1 1 guide7.bag :=
  ⟨by decide, Or.inl (by decide),
    ⟨by decide, Or.inl (by decide), ⟨by decide, Or.inl (by decide), Or.inl (by decide)⟩⟩⟩

example : guide7.Usable path7 1 1 :=
  ⟨by decide, guide7_covers, guide7_linked, guide7_sized⟩

example : guide7.Connected := guide7.linked_connected guide7_linked

/-- The name `5` has its highest occurrence at the leaf `{3,4,5,6}`: its parent, the bag
of the second call, lacks the name, so every occurrence lies below that leaf. -/
example (q μ) (hq : guide7.at q = some μ) (h5 : (5 : Fin 7) ∈ μ.bag) :
    [true, true, false] <+: q := by
  rcases guide7.linked_connected guide7_linked 5 [true, true, false] _ rfl (by decide) with
    ⟨ρ, hρ, h5ρ⟩ | below
  · have eq : ρ = GuideTree.fork ({0,1,2,3,4} : Finset (Fin 7)) (.tip {3,4,5,6})
        (.tip {0,1,2,3,4}) :=
      Option.some.inj (hρ.symm.trans
        (show guide7.at ([true, true, false] : List Bool).dropLast = some _ from rfl))
    subst eq
    exact absurd h5ρ (by decide)
  · exact below q μ hq h5

/-- The search from a layout of the path gives a usable guide tree on all names. -/
example : ∃ g : GuideTree 7, g.Usable path7 1 1 ∧ g.names = Finset.univ :=
  GuideTree.exists_of_layout path7_sym (L := {{0},{1},{2},{3},{4},{5},{6}})
    (Layout.fork (A := {0,1,2}) (B := {3,4,5,6}) ⟨{2}, by unfold Guards; decide⟩ ⟨{3}, by unfold Guards; decide⟩
      (Layout.fork (A := {0,1}) (B := {2}) ⟨{1}, by unfold Guards; decide⟩ ⟨{2}, by unfold Guards; decide⟩
        (Layout.fork (A := {0}) (B := {1}) ⟨{0}, by unfold Guards; decide⟩ ⟨{1}, by unfold Guards; decide⟩
          (Layout.leaf (by decide)) (Layout.leaf (by decide)))
        (Layout.leaf (by decide)))
      (Layout.fork (A := {3}) (B := {4,5,6}) ⟨{3}, by unfold Guards; decide⟩ ⟨{4}, by unfold Guards; decide⟩
        (Layout.leaf (by decide))
        (Layout.fork (A := {4}) (B := {5,6}) ⟨{4}, by unfold Guards; decide⟩ ⟨{5}, by unfold Guards; decide⟩
          (Layout.leaf (by decide))
          (Layout.fork (A := {5}) (B := {6}) ⟨{5}, by unfold Guards; decide⟩ ⟨{6}, by unfold Guards; decide⟩
            (Layout.leaf (by decide)) (Layout.leaf (by decide))))))
    (by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with h | h | h | h | h | h | h <;> rw [h] <;> decide)

#eval show IO Unit from do
  let G : Fin 7 → Fin 7 → Bool := fun i j => i.val + 1 == j.val || j.val + 1 == i.val
  let g : GuideTree 7 := guide7
  let all : Finset (Fin 7) := Finset.univ
  let bags : Finset (Finset (Fin 7)) := {{0,1,2,3,4}, {0,1,2}, {2,3}, {3,4,5,6}}
  let comps : Finset (Finset (Fin 7)) := {{0,1},{3,4,5,6}}
  let far : Finset (Fin 7) := {3,4,5,6}
  unless g.names == all do
    throw (IO.userError "names of the guide")
  unless g.bags == bags do
    throw (IO.userError "bags of the guide")
  unless residual G Finset.univ {2} == comps do
    throw (IO.userError "residual components")
  unless sideOf G Finset.univ {2} 5 == far do
    throw (IO.userError "component of the far end")
  IO.println "tranche 97 guide tree names, bags and residual components checked"

end Tranche97

-- BagGuideLayout
#check HasseJump.Frontier.Detour.Guide.Tree.Proper
#print axioms HasseJump.Frontier.Detour.Guide.Tree.Proper
#check HasseJump.Frontier.Detour.Guide.Tree.blocks
#print axioms HasseJump.Frontier.Detour.Guide.Tree.blocks
#check HasseJump.Frontier.Detour.Guide.Tree.Proper.select
#print axioms HasseJump.Frontier.Detour.Guide.Tree.Proper.select
#check HasseJump.Frontier.Detour.Guide.Packs
#print axioms HasseJump.Frontier.Detour.Guide.Packs
#check HasseJump.Frontier.Detour.Guide.Packs.block
#print axioms HasseJump.Frontier.Detour.Guide.Packs.block
#check HasseJump.Frontier.Detour.Guide.Packs.join
#print axioms HasseJump.Frontier.Detour.Guide.Packs.join
#check HasseJump.Frontier.Detour.Guide.thin_of_small
#print axioms HasseJump.Frontier.Detour.Guide.thin_of_small
#check HasseJump.Frontier.Detour.Guide.Packs.ordinary
#print axioms HasseJump.Frontier.Detour.Guide.Packs.ordinary
#check HasseJump.Frontier.Detour.Guide.GuideTree.subset_names_of_bag
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.subset_names_of_bag
#check HasseJump.Frontier.Detour.Guide.GuideTree.Inside
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Inside
#check HasseJump.Frontier.Detour.Guide.GuideTree.Inside.guard
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Inside.guard
#check HasseJump.Frontier.Detour.Guide.GuideTree.Inside.child
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Inside.child
#check HasseJump.Frontier.Detour.Guide.GuideTree.packs
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.packs
#check HasseJump.Frontier.Detour.Guide.GuideTree.Usable.packs
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Usable.packs
#check HasseJump.Frontier.Detour.Guide.GuideTree.Usable.layout
#print axioms HasseJump.Frontier.Detour.Guide.GuideTree.Usable.layout

-- BagGuideFirst
#check HasseJump.Frontier.Detour.Guide.colours
#print axioms HasseJump.Frontier.Detour.Guide.colours
#check HasseJump.Frontier.Detour.Guide.mem_colours
#print axioms HasseJump.Frontier.Detour.Guide.mem_colours
#check HasseJump.Frontier.Detour.Guide.card_colours
#print axioms HasseJump.Frontier.Detour.Guide.card_colours
#check HasseJump.Frontier.Detour.Guide.queries
#print axioms HasseJump.Frontier.Detour.Guide.queries
#check HasseJump.Frontier.Detour.Guide.mem_queries
#print axioms HasseJump.Frontier.Detour.Guide.mem_queries
#check HasseJump.Frontier.Detour.Guide.queries_le
#print axioms HasseJump.Frontier.Detour.Guide.queries_le
#check HasseJump.Frontier.Detour.Guide.query_split
#print axioms HasseJump.Frontier.Detour.Guide.query_split
#check HasseJump.Frontier.Detour.Guide.Cuts
#print axioms HasseJump.Frontier.Detour.Guide.Cuts
#check HasseJump.Frontier.Detour.Guide.Cuts.first
#print axioms HasseJump.Frontier.Detour.Guide.Cuts.first
#check HasseJump.Frontier.Detour.Guide.First.normal
#print axioms HasseJump.Frontier.Detour.Guide.First.normal
#check HasseJump.Frontier.Detour.Guide.extras
#print axioms HasseJump.Frontier.Detour.Guide.extras
#check HasseJump.Frontier.Detour.Guide.mem_extras
#print axioms HasseJump.Frontier.Detour.Guide.mem_extras
#check HasseJump.Frontier.Detour.Guide.card_extras
#print axioms HasseJump.Frontier.Detour.Guide.card_extras
#check HasseJump.Frontier.Detour.Guide.cutList
#print axioms HasseJump.Frontier.Detour.Guide.cutList
#check HasseJump.Frontier.Detour.Guide.mem_cutList
#print axioms HasseJump.Frontier.Detour.Guide.mem_cutList
#check HasseJump.Frontier.Detour.Guide.firstSets
#print axioms HasseJump.Frontier.Detour.Guide.firstSets
#check HasseJump.Frontier.Detour.Guide.firstSets_iff
#print axioms HasseJump.Frontier.Detour.Guide.firstSets_iff

-- BagGuideSplit
#check HasseJump.Frontier.Detour.Guide.Shore
#print axioms HasseJump.Frontier.Detour.Guide.Shore
#check HasseJump.Frontier.Detour.Guide.Shore.cut
#print axioms HasseJump.Frontier.Detour.Guide.Shore.cut
#check HasseJump.Frontier.Detour.Guide.Cuts.shore
#print axioms HasseJump.Frontier.Detour.Guide.Cuts.shore
#check HasseJump.Frontier.Detour.Guide.first_iff_shore
#print axioms HasseJump.Frontier.Detour.Guide.first_iff_shore

-- BagGuideWork
#check HasseJump.Frontier.Detour.Guide.guesses
#print axioms HasseJump.Frontier.Detour.Guide.guesses
#check HasseJump.Frontier.Detour.Guide.guesses_le
#print axioms HasseJump.Frontier.Detour.Guide.guesses_le
#check HasseJump.Frontier.Detour.Guide.secondSets
#print axioms HasseJump.Frontier.Detour.Guide.secondSets
#check HasseJump.Frontier.Detour.Guide.secondSets_iff
#print axioms HasseJump.Frontier.Detour.Guide.secondSets_iff
#check HasseJump.Frontier.Detour.Guide.firstSets_budget
#print axioms HasseJump.Frontier.Detour.Guide.firstSets_budget
#check HasseJump.Frontier.Detour.Guide.secondSets_budget
#print axioms HasseJump.Frontier.Detour.Guide.secondSets_budget
#check HasseJump.Frontier.Detour.Guide.sets_of_layout
#print axioms HasseJump.Frontier.Detour.Guide.sets_of_layout
#check HasseJump.Frontier.Detour.Guide.trials
#print axioms HasseJump.Frontier.Detour.Guide.trials
#check HasseJump.Frontier.Detour.Guide.trials_le
#print axioms HasseJump.Frontier.Detour.Guide.trials_le
#check HasseJump.Frontier.Detour.Guide.forestVisits
#print axioms HasseJump.Frontier.Detour.Guide.forestVisits
#check HasseJump.Frontier.Detour.Guide.forestVisits_le
#print axioms HasseJump.Frontier.Detour.Guide.forestVisits_le
#check HasseJump.Frontier.Detour.Guide.perSplit
#print axioms HasseJump.Frontier.Detour.Guide.perSplit
#check HasseJump.Frontier.Detour.Guide.Call.work
#print axioms HasseJump.Frontier.Detour.Guide.Call.work
#check HasseJump.Frontier.Detour.Guide.Call.work_le
#print axioms HasseJump.Frontier.Detour.Guide.Call.work_le
#check HasseJump.Frontier.Detour.Guide.Call.work_root
#print axioms HasseJump.Frontier.Detour.Guide.Call.work_root

-- BagGuideSelect
#check HasseJump.Frontier.Detour.Select.OpenLinked
#print axioms HasseJump.Frontier.Detour.Select.OpenLinked
#check HasseJump.Frontier.Detour.Select.fill_separator
#print axioms HasseJump.Frontier.Detour.Select.fill_separator
#check HasseJump.Frontier.Detour.Select.OpenLinked.linked
#print axioms HasseJump.Frontier.Detour.Select.OpenLinked.linked
#check HasseJump.Frontier.Detour.Guide.Tree.block_subset
#print axioms HasseJump.Frontier.Detour.Guide.Tree.block_subset
#check HasseJump.Frontier.Detour.Guide.Tree.Proper.apart
#print axioms HasseJump.Frontier.Detour.Guide.Tree.Proper.apart
#check HasseJump.Frontier.Detour.Guide.Call.selection
#print axioms HasseJump.Frontier.Detour.Guide.Call.selection

-- BagSelectFatness
#check HasseJump.Frontier.Detour.Select.Fatness.Bounds
#print axioms HasseJump.Frontier.Detour.Select.Fatness.Bounds
#check HasseJump.Frontier.Detour.Select.Fatness.Bounds.sizes
#print axioms HasseJump.Frontier.Detour.Select.Fatness.Bounds.sizes
#check HasseJump.Frontier.Detour.Select.Fatness.root_shrinks
#print axioms HasseJump.Frontier.Detour.Select.Fatness.root_shrinks
#check HasseJump.Frontier.Detour.Select.Fatness.count
#print axioms HasseJump.Frontier.Detour.Select.Fatness.count
#check HasseJump.Frontier.Detour.Select.Fatness.descent
#print axioms HasseJump.Frontier.Detour.Select.Fatness.descent
#check HasseJump.Frontier.Detour.Select.Fatness.split_profile
#print axioms HasseJump.Frontier.Detour.Select.Fatness.split_profile

namespace Tranche97
open HasseJump.Frontier.Detour HasseJump.Frontier.Detour.Guide Finset

example {n t p : ℕ} {G : Fin n → Fin n → Bool} {g : GuideTree n}
    (h : g.Usable G t p) (all : g.names = univ) (pos : 1 ≤ p) :
    ∃ L, Select.Layout G (5*t+1) L univ ∧ ∀ C ∈ L, C.card ≤ p :=
  h.layout all pos

example {n t : ℕ} {G : Fin n → Fin n → Bool} {U W : Area n} (sub : W ⊆ U) :
    (firstSets G U W t).Nonempty ↔
      ∃ c ∈ queries W t, ∃ I O, Shore G U W t c.1 c.2 I O :=
  firstSets_iff.trans (first_iff_shore sub)

example {n t p : ℕ} {G : Fin n → Fin n → Bool} (sym : ∀ x y, G x y = G y x)
    (c : Call t p G univ ∅) (pos : 0 < p) : c.work ≤ n * perSplit t p :=
  c.work_root sym pos

#eval show IO Unit from do
  let W : Area 7 := {0,1,2,3,4}
  let U : Area 7 := insert 5 W
  let G : Fin 7 → Fin 7 → Bool := fun i j => decide (i.val < 5) != decide (j.val < 5)
  unless (colours W).card == 243 && (queries W 1).card == 90 do
    throw (IO.userError "ternary guesses")
  unless (guesses W 1).card == 10 && trials W 1 == 110 do
    throw (IO.userError "guess budgets")
  unless (extras (univ \ W) 1).card == 3 do
    throw (IO.userError "extra cuts")
  let answer : Finset (Area 7) := {{5}}
  unless firstSets G U W 1 == answer do
    throw (IO.userError "one unmarked centre in the region")
  unless (firstSets G univ W 1).card == 0 do
    throw (IO.userError "two unmarked centres")
  unless (firstSets G U {0} 0).card == 0 do
    throw (IO.userError "no admissible colouring")
  IO.println "tranche 97 colourings, cut enumeration and budgets checked"

end Tranche97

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
  if mods != 1303 || decls == 0 then throwError "Expected 1303 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
