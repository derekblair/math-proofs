import Lean.Util.CollectAxioms
import MathProofs.HasseTreedepth

/-! Check the headline with equitable coloring and the prime window written out, check the
definitions of linear extensions, treedepth, Hasse diagrams and height, check the reduction of
Fellows et al., the reduction from Clique, the reduction from depth-two circuits to Clique with
its running time, the reduction from the circuits of every depth to Clique with its running time,
and the corollary with their definitions written out, check the tree machine with the law of the
fold, run the explicit constructions on small inputs, then inspect every declaration of every
imported project module, including private ones. -/

open HasseTreedepth Finset

universe u

example {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r d : ℕ) (hr : 0 < r) (hd : TreedepthLE G.Adj d) :
    ((∃ c : V → Fin r, (∀ v w, G.Adj v w → c v ≠ c w) ∧
        ∀ i j, (univ.filter fun v => c v = i).card ≤ (univ.filter fun v => c v = j).card + 1) ↔
      ∃ p : ℕ, p.Prime ∧ redBase G r < p ∧ p ≤ (32 * (redBase G r + 1)) ^ 4 ∧
        ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p))) ∧
    redBase G r ≤ (Fintype.card V + r + 1) ^ 4 ∧
    ∀ p : ℕ, IsStrictOrder (RedPoset G r p) (redLt G r p) ∧
      TreedepthLE (HasseAdj (redLt G r p)) (r * max d (r - 1) + 2 * r + 6) ∧
      HeightLE (redLt G r p) (3 * r + 9) ∧
      Fintype.card (RedPoset G r p) ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1) :=
  hasseTreedepth_reduction G r hr hd

/-- Linear extensions of `S`: duplicate-free lists with the elements of `S` that never place `b`
before `a` when `a < b`. -/
example {X : Type u} [DecidableEq X] (lt : X → X → Prop) (S : Finset X) (w : List X) :
    w ∈ exts lt S ↔ w.Nodup ∧ (∀ x, x ∈ w ↔ x ∈ S) ∧ w.Pairwise fun a b => ¬ lt b a :=
  mem_exts

example {X : Type u} [DecidableEq X] (lt : X → X → Prop) (S : Finset X) :
    extCount lt S = (exts lt S).card := rfl

example {X : Type u} (adj : X → X → Prop) (d : ℕ) :
    TreedepthLE adj d ↔ Nonempty (ElimForest X adj d) := Iff.rfl

example {X : Type u} (parent : X → Option X) (x y : X) :
    Anc parent x y ↔ Relation.ReflTransGen (fun a b => parent a = some b) x y := Iff.rfl

example {X : Type u} (lt : X → X → Prop) (x y : X) :
    HasseAdj lt x y ↔ (lt x y ∧ ∀ z, lt x z → ¬ lt z y) ∨ (lt y x ∧ ∀ z, lt y z → ¬ lt z x) :=
  Iff.rfl

example {X : Type u} (lt : X → X → Prop) (h : ℕ) :
    HeightLE lt h ↔
      ∀ S : Finset X, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → lt a b ∨ lt b a) → S.card ≤ h := Iff.rfl

/-- Treedepth is not vacuous: a graph without edges has treedepth at most one. -/
example (n : ℕ) : TreedepthLE (⊥ : SimpleGraph (Fin n)).Adj 1 :=
  ⟨{ parent := fun _ => none
     depth := fun _ => 1
     depth_root := fun _ _ => rfl
     depth_parent := fun _ y h => absurd h.symm (Option.some_ne_none y)
     depth_le := fun _ => le_rfl
     comparable := fun _ _ h => h.elim }⟩

/-! ### The reduction of Fellows et al. -/

/-- Multicolored Clique to Equitable Coloring, with `r = 2 k^3 + 4 k^2` colors written out:
correctness for `k ≠ 1`, agreement with the at-most-`r` question, treedepth at most `r + 3`, and
the size bound. -/
example {W : Type u} [Fintype W] [LinearOrder W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {k : ℕ} (col : W → Fin k) (hk : k ≠ 1) :
    (MultiClique G col ↔ ∃ c : Fellows.EVert G col → Fin (2 * k ^ 3 + 4 * k ^ 2),
        Equitable (Fellows.eqGraph G col) c) ∧
      ((∃ c : Fellows.EVert G col → Fin (2 * k ^ 3 + 4 * k ^ 2),
          Equitable (Fellows.eqGraph G col) c) ↔
        EquitableAtMost (Fellows.eqGraph G col) (2 * k ^ 3 + 4 * k ^ 2)) ∧
      TreedepthLE (Fellows.eqGraph G col).Adj (2 * k ^ 3 + 4 * k ^ 2 + 3) ∧
      Fintype.card (Fellows.EVert G col) ≤ 35 * (Fintype.card W + k + 1) ^ 11 :=
  ⟨Fellows.multiClique_iff_equitable G col hk, Fellows.equitable_iff_equitableAtMost G col,
    Fellows.treedepthLE_eqGraph G col, Fellows.card_eVert_le G col⟩

example {V : Type u} {k : ℕ} (G : SimpleGraph V) (col : V → Fin k) :
    MultiClique G col ↔ ∃ x : Fin k → V, (∀ i, col (x i) = i) ∧ ∀ i j, i ≠ j → G.Adj (x i) (x j) :=
  Iff.rfl

example {V : Type u} [Fintype V] (H : SimpleGraph V) (r : ℕ) :
    EquitableAtMost H r ↔ ∃ c : V → Fin r, (∀ v w, H.Adj v w → c v ≠ c w) ∧
      ∀ i j, (∃ v, c v = i) → (∃ v, c v = j) →
        (univ.filter fun v => c v = i).card ≤ (univ.filter fun v => c v = j).card + 1 :=
  Iff.rfl

/-! ### The corollary relative to a cost model -/

example (M : Param.CostModel) (P : Param.ParamProblem) :
    Param.FPT M P ↔ ∃ A : P.I → Bool, (∀ x, A x = true ↔ P.Yes x) ∧
      ∃ t, M.Runs A t ∧ ∃ (f : ℕ → ℕ) (e : ℕ), ∀ x, t x ≤ f (P.param x) * (P.size x + 1) ^ e :=
  Iff.rfl

example (x : Param.MCCCode) :
    (Param.mcc.Yes x ↔ MultiClique x.graph x.col) ∧ Param.mcc.param x = x.k ∧
      Param.mcc.size x = x.n + x.k :=
  ⟨Iff.rfl, rfl, rfl⟩

example (P : Param.PosetCode) (i j : Fin P.N) :
    (P.rel i j ↔ P.lt i j = true) ∧ (P.IsPoset ↔ IsStrictOrder (Fin P.N) P.rel) ∧
      P.count = extCount P.rel univ ∧ P.td = sInf {d | TreedepthLE (HasseAdj P.rel) d} ∧
      P.height = sInf {h | HeightLE P.rel h} :=
  ⟨Iff.rfl, Iff.rfl, rfl, rfl, rfl⟩

/-- The two matrices are built in time polynomial in the size of the code, in every cost
model. -/
example (M : Param.CostModel) :
    (∃ t, M.Runs Param.fellowsCode t ∧ ∃ C e, ∀ x, t x ≤ C * (Param.csize x + 1) ^ e) ∧
    (∃ t, M.Runs (fun q : Param.GraphCode × ℕ × ℕ => Param.gadgetCode q.1 q.2.1 q.2.2) t ∧
      ∃ C e, ∀ q, t q ≤ C * (Param.csize q + 1) ^ e) :=
  ⟨Param.pt_fellowsCode, Param.pt_gadgetCode⟩

/-- The two matrices, written out: the instance of Fellows et al. and the gadget poset, their
elements numbered by an explicit enumeration. -/
example (x : Param.MCCCode) (g : Param.GraphCode) (r p : ℕ) :
    Param.fellowsCode x = ⟨FinEnum.card (Fellows.EVert x.graph x.col), fun i j =>
      decide ((Fellows.eqGraph x.graph x.col).Adj (FinEnum.equiv.symm i) (FinEnum.equiv.symm j))⟩ ∧
    Param.gadgetCode g r p = ⟨FinEnum.card (RedPoset g.graph r p), fun i j =>
      decide (redLt g.graph r p (FinEnum.equiv.symm i) (FinEnum.equiv.symm j))⟩ :=
  ⟨rfl, rfl⟩

/-! ### W[1] -/

/-- W[1] and W[1]-hardness, written out: FPT reductions to weighted satisfiability of the
well-formed circuits of weft at most one and depth at most `d`. -/
example (M : Param.CostModel) (P Q : Param.ParamProblem) :
    (Param.W1 M P ↔ ∃ d, Nonempty (Param.FPTReduction M P (Param.wcs d))) ∧
    (Param.W1Hard M Q ↔ ∀ P, Param.W1 M P → Nonempty (Param.FPTReduction M P Q)) :=
  ⟨Iff.rfl, Iff.rfl⟩

example (d k : ℕ) (C : Param.Circuit) :
    ((Param.wcs d).Yes (C, k) ↔ C.WellFormed ∧ C.weft ≤ 1 ∧ C.depth ≤ d ∧
      ∃ x : Fin C.n → Bool, (univ.filter fun i => x i = true).card = k ∧ C.output x = true) ∧
    (Param.wcs d).param (C, k) = k :=
  ⟨Iff.rfl, rfl⟩

/-- The circuit definitions on small circuits: one input read by an and gate is satisfied with
weight one and not with weight zero; a circuit without gates is rejected; two large or gates under
a large and gate have weft two and depth two, so they are rejected for weft one. -/
example :
    let c1 : Param.Circuit := ⟨1, [⟨.and, [0]⟩]⟩
    let c2 : Param.Circuit := ⟨3, [⟨.or, [0, 1, 2]⟩, ⟨.or, [0, 1, 2]⟩, ⟨.and, [3, 4, 0]⟩]⟩
    (Param.wcs 1).Yes (c1, 1) ∧ ¬ (Param.wcs 1).Yes (c1, 0) ∧
      ¬ (Param.wcs 1).Yes ((⟨1, []⟩ : Param.Circuit), 0) ∧
      c2.WellFormed ∧ c2.weft = 2 ∧ c2.depth = 2 ∧ ∀ k, ¬ (Param.wcs 2).Yes (c2, k) := by
  intro c1 c2
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide,
    fun k h => absurd h.2.1 (by show ¬ c2.weft ≤ 1; decide)⟩ <;>
  simp only [Param.wcs] <;> decide

/-- Clique, written out, and the instance of Multicolored Clique built from it: the copy of `v` in
class `i` is vertex `k v + i`. -/
example (g : Param.GraphCode) (k : ℕ) :
    (Param.clique.Yes (g, k) ↔ ∃ s : Finset (Fin g.m), g.graph.IsNClique k s) ∧
      Param.clique.param (g, k) = k ∧ Param.clique.size (g, k) = g.m + k ∧
      Param.cliqueMCC (g, k) = ⟨g.m * k, k,
        fun a b => decide (a.modNat ≠ b.modNat ∧ g.graph.Adj a.divNat b.divNat),
        fun a => a.modNat⟩ :=
  ⟨Iff.rfl, rfl, rfl, rfl⟩

/-- Clique reduces to Multicolored Clique in every cost model, so the W[1]-hardness of Clique
gives that of Multicolored Clique. -/
example (M : Param.CostModel) (h : Param.W1Hard M Param.clique) :
    Nonempty (Param.FPTReduction M Param.clique Param.mcc) ∧ Param.W1Hard M Param.mcc :=
  ⟨⟨Param.cliqueReduction M⟩, Param.w1Hard_mcc h⟩

/-- **Corollary 1.2** with the hypothesis on counting written out. The only input is the counting
algorithm: Clique is W[1]-hard in every cost model (`Param.w1Hard_clique`). -/
example (M : Param.CostModel)
    (hcount : ∃ t : Param.Poset → ℕ, M.Runs (fun P : Param.Poset => P.code.count) t ∧
      ∃ (f : ℕ → ℕ) (e : ℕ), ∀ P : Param.Poset,
        t P ≤ f (P.code.td + P.code.height) * (P.code.N + 1) ^ e) :
    ∀ P, Param.W1 M P → Param.FPT M P :=
  Param.fpt_of_w1 M hcount

/-- The laws of a cost model are consistent: the model in which every function runs in any time
satisfies them. That model makes every problem FPT; the corollary is meant for machine models
such as the tree machine. -/
example : Param.CostModel where
  Runs _ _ := True
  mono _ _ := trivial
  recode _ _ := trivial
  ident := ⟨0, trivial⟩
  const _ := ⟨0, trivial⟩
  comp _ _ := trivial
  pair _ _ := trivial
  fst := ⟨0, trivial⟩
  snd := ⟨0, trivial⟩
  branch _ _ _ := trivial
  map _ := trivial
  filter _ := trivial
  any := ⟨0, trivial⟩
  range := ⟨0, 0, trivial⟩
  length := ⟨0, 0, trivial⟩
  flatten := ⟨0, trivial⟩
  getD _ := ⟨0, 0, trivial⟩
  foldl _ := trivial
  arith _ := trivial

/-! ### The reduction from depth-two circuits to Clique -/

/-- The map of the reduction from the circuits of depth at most two, written out: the graph of
the normal form when the circuit is well formed and the profile of its output has flag true, and
the graph without vertices otherwise. -/
example (d : ℕ) (C : Param.Circuit) (k : ℕ) :
    Param.wcsMap d (C, k) =
      (bif Param.wcsOKN d C then
        (Param.wcGraph k (Param.nfOf d C) C.n (Param.nfOf d C).length 4 (Param.nfR C),
          Param.wcsK (Param.nfOf d C).length k)
        else (Param.noGraph, 1)) ∧
      Param.nfOf d C = (Param.prof d C (C.n + C.gates.length - 1)).1.cnf ∧
      Param.nfR C = max 1 (4 * Param.maxIn C) ∧ Param.noGraph.m = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Correctness**: for `d ≤ 2`, the circuit and the weight are a yes-instance of weighted
satisfiability at depth `d` iff the map gives a yes-instance of Clique. -/
example (d : ℕ) (hd : d ≤ 2) (q : Param.Circuit × ℕ) :
    (Param.wcs d).Yes q ↔ Param.clique.Yes (Param.wcsMap d q) :=
  Param.wcsMap_correct hd q

/-- The graph of a narrow normal form has a clique of `k + m (1 + k² + k + 1)` vertices iff some
assignment with exactly `k` true variables satisfies the clauses. -/
example (k n W R : ℕ) (hR : 1 ≤ R) (cnf : List (List Param.Leaf))
    (hW : ∀ cl ∈ cnf, cl.length ≤ W) (hRw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hnarrow : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ 2)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n) :
    (∃ x : Fin n → Bool, (univ.filter fun i => x i = true).card = k ∧
        Param.cnfEval (fun a => (List.ofFn x).getD a false) cnf = true) ↔
    ∃ s : Finset (Fin (Param.wcGraph k cnf n cnf.length W R).m),
      (Param.wcGraph k cnf n cnf.length W R).graph.IsNClique
        (k + cnf.length * (1 + k * k + (k + 1))) s :=
  Param.wcGraph_iff hR hW hRw hnarrow hbelow

/-- **The running time of the map.** For every budget `d`, the map of the reduction from the
circuits of depth at most two to Clique is computable in FPT time: some function runs within
`t (C, k)` steps on `(C, k)`, with `t (C, k) ≤ f k * (csize (C, k) + 1)^e`, the size of the code of `(C, k)`.
So the reduction is an
FPT reduction for every budget `d ≤ 2`, in every cost model, without any hypothesis. -/
example (M : Param.CostModel) (d : ℕ) :
    (∃ t, M.Runs (Param.wcsMap d) t ∧
      ∃ (f : ℕ → ℕ) (e : ℕ), ∀ q : Param.Circuit × ℕ, t q ≤ f q.2 * (Param.csize q + 1) ^ e) ∧
      ∀ d, d ≤ 2 → Nonempty (Param.FPTReduction M (Param.wcs d) Param.clique) :=
  ⟨Param.fptComputable_wcsMap d, fun _d hd => ⟨Param.wcsReduction M hd⟩⟩

/-- **Clique is W[1]-hard as soon as every circuit problem of depth at least three reduces to
it**: the circuits of depth at most two reduce to Clique in every cost model. -/
example (M : Param.CostModel)
    (h3 : ∀ d, 3 ≤ d → Nonempty (Param.FPTReduction M (Param.wcs d) Param.clique)) :
    Param.W1Hard M Param.clique :=
  Param.w1Hard_clique_of_three M h3

/-! ### The reduction from the circuits of every depth to Clique -/

/-- The map of the reduction from the circuits of depth `d` to Clique, written out: the graph
of the normal form at budget `d`, whose rows have at most `2 ^ d` literals, when the circuit is
well formed and the profile of its output has flag true, and the graph without vertices
otherwise. -/
example (d : ℕ) (C : Param.Circuit) (k : ℕ) :
    Param.wcsMapW d (C, k) =
      (bif Param.wcsOKN d C then
        (Param.wGraph k (Param.nfOf d C) C.n (Param.nfOf d C).length (2 ^ d)
          (Param.nfRows (Param.nfOf d C)) (2 ^ d),
          Param.wcsKW (Param.nfOf d C).length k (2 ^ d))
        else (Param.noGraph, 1)) ∧
      Param.wcsKW (Param.nfOf d C).length k (2 ^ d) = k + (Param.nfOf d C).length * (1 + (2 * k + 1) ^ 2 ^ d) :=
  ⟨rfl, rfl⟩

/-- **Correctness**: for every `d`, the circuit and the weight are a yes-instance of weighted
satisfiability at depth `d` iff the map gives a yes-instance of Clique. -/
example (d : ℕ) (q : Param.Circuit × ℕ) :
    (Param.wcs d).Yes q ↔ Param.clique.Yes (Param.wcsMapW d q) :=
  Param.wcsMapW_correct d q

/-- The graph of a normal form whose rows have at most `w` literals has a clique of
`k + m (1 + (2k+1)^w)` vertices iff some assignment with exactly `k` true variables satisfies
the clauses. -/
example (k n W R w : ℕ) (hR : 1 ≤ R) (hw : 1 ≤ w) (cnf : List (List Param.Leaf))
    (hW : ∀ cl ∈ cnf, cl.length ≤ W) (hRw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hwide : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ w)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n) :
    (∃ x : Fin n → Bool, (univ.filter fun i => x i = true).card = k ∧
        Param.cnfEval (fun a => (List.ofFn x).getD a false) cnf = true) ↔
    ∃ s : Finset (Fin (Param.wGraph k cnf n cnf.length W R w).m),
      (Param.wGraph k cnf n cnf.length W R w).graph.IsNClique
        (k + cnf.length * (1 + (2 * k + 1) ^ w)) s :=
  Param.wGraph_iff hR hw hW hRw hwide hbelow

/-- **The running time of the map.** For every budget `d`, the map of the reduction from the
circuits of depth `d` to Clique is computable in FPT time: some function runs within `t (C, k)`
steps on `(C, k)`, with `t (C, k) ≤ f k * (csize (C, k) + 1)^e`, the size of the code of `(C, k)`.
So the reduction is an FPT reduction for every budget `d`, in every cost model, without any
hypothesis. -/
example (M : Param.CostModel) (d : ℕ) :
    (∃ t, M.Runs (Param.wcsMapW d) t ∧
      ∃ (f : ℕ → ℕ) (e : ℕ), ∀ q : Param.Circuit × ℕ, t q ≤ f q.2 * (Param.csize q + 1) ^ e) ∧
      Nonempty (Param.FPTReduction M (Param.wcs d) Param.clique) :=
  ⟨Param.fptComputable_wcsMapW d, ⟨Param.wcsReductionW M d⟩⟩

/-- **Clique is W[1]-hard in every cost model**, with W[1] defined by the weighted satisfiability
of the circuits of weft at most one: every circuit problem of weft at most one reduces to Clique
in FPT time. -/
example (M : Param.CostModel) : Param.W1Hard M Param.clique :=
  Param.w1Hard_clique M

/-! ### The tree machine -/

/-- In the tree machine, `Runs f t` means: one program maps the code of every `a` to the code of
`f a` within `c * (t a + 1)` steps. -/
example {α β : Type} [Param.Code α] [Param.Code β] (f : α → β) (t : α → ℕ) :
    Param.treeModel.Runs f t ↔ ∃ (P : Param.Prog) (c : ℕ), ∀ a,
      ∃ n, Param.Eval P (Param.enc a) (Param.enc (f a)) n ∧ n ≤ c * (t a + 1) :=
  Iff.rfl

/-- Unit costs, and arithmetic charged by bit length. -/
example (o : Param.Op) (a b : ℕ) :
    Param.Eval (.op o) (.node (.leaf a) (.leaf b)) (.leaf (o.eval a b)) ((a.size + b.size + 1) ^ 2) ∧
    Param.Eval .hd (.node (.leaf a) (.leaf b)) (.leaf a) 1 :=
  ⟨.op o _, .hd _⟩

/-- Corollary 1.2 on the tree machine. -/
example (hcount : Param.FPTComputable Param.treeModel Param.posetsTd
      fun P : Param.Poset => P.code.count) :
    ∀ P, Param.W1 Param.treeModel P → Param.FPT Param.treeModel P :=
  Param.fpt_of_w1_tree hcount

#print Param.CostModel
#print Param.FPTReduction
#print Param.TTReduction
#print Param.Circuit
#print Param.Gate
#print Param.Gate.eval
#print Param.Circuit.levels
#print Param.Circuit.WellFormed
#print Param.wcs
#print Param.W1
#print Param.W1Hard
#print Param.clique
#print Param.cliqueMCC
#print Param.mccQueries
#print Param.queriesOf
#print Param.window
#print Param.isPrimeB
#print Param.Prog
#print Param.Eval
#print Param.TRuns
#check Param.pt_fellowsCode
#check Param.pt_gadgetCode
#check Param.cliqueReduction
#check Param.w1Hard_iff
#check Param.fpt_of_w1
#check Param.fpt_of_w1_td
#check Param.fpt_of_w1_tree
#check Fellows.multiClique_iff_numberList
#check numberList_iff_listEquitable
#check listEquitable_iff_equitable
#print axioms Fellows.multiClique_iff_numberList
#print axioms numberList_iff_listEquitable
#print axioms listEquitable_iff_equitable
#print axioms Fellows.multiClique_iff_equitable
#print axioms Fellows.equitable_iff_equitableAtMost
#print axioms Fellows.treedepthLE_eqGraph
#print axioms Fellows.card_eVert_le
#print axioms Param.TTReduction.fpt
#print axioms Param.FPTReduction.fpt
#print axioms Param.divExt_fpt
#print axioms Param.isPrimeB_iff
#print axioms Param.queriesOf_correct
#print axioms Param.multiClique_iff
#print axioms Param.mccQueries_correct
#print axioms Param.sizePoly_fellowsCode
#print axioms Param.sizePoly_gadgetCode
#print axioms Param.pt_fellowsCode
#print axioms Param.pt_gadgetCode
#print axioms Param.clique_iff_mcc
#print axioms Param.pt_cliqueMCC
#print axioms Param.cliqueReduction
#print axioms Param.FPTReduction.trans
#print axioms Param.W1Hard.trans
#print axioms Param.w1Hard_iff
#print axioms Param.w1Hard_mcc
#print axioms Param.pts_mccQueries
#print axioms Param.fptComputable_mccQueries
#print axioms Param.mccReduction
#print axioms Param.fpt_of_w1_mcc
#print axioms Param.fpt_of_w1
#print axioms Param.fpt_of_w1_td
#print axioms Param.Eval.det
#print axioms Param.foldProg_eval
#print axioms Param.treeModel
#print axioms Param.fpt_of_w1_tree
#print axioms Param.w1_wcs
#print axioms Param.prof_ok
#print axioms Param.prof_total
#print axioms Param.prof_output
#print axioms Param.profGate_nodeOK
#print axioms Param.prof_one_big
#print axioms Param.prof_two_big
#print axioms Param.prof_le_two_output
#print axioms Param.clique_of_cnfEval
#print axioms Param.cnfEval_of_clique
#print axioms Param.wcGraph_iff
#print axioms Param.wcsMap_correct
#print axioms Param.wcsMap_param_le
#print axioms Param.wcsMap_size_le
#print axioms Param.wcsReduction
#print axioms Param.w1Hard_clique_of_three
#print axioms Param.w1Hard_clique
#print axioms Param.wcsReductionW
#print axioms Param.fptComputable_wcsMapW
#print axioms Param.pts_wcsMapW
#print axioms Param.wcsMapW_correct
#print axioms Param.wcsMapW_param_le
#print axioms Param.wcsMapW_size_le
#print axioms Param.wGraph_iff
#print axioms Param.clique_of_cnfEval_w
#print axioms Param.cnfEval_of_clique_w
#print axioms Param.digits_getD_eq_digit
#print axioms Param.pts_digits
#print axioms Param.pts_certFalseL
#print axioms Param.pts_WCertValidL
#print axioms Param.pts_slotCertL
#print axioms Param.pts_wAdjL
#print axioms Param.wAdjL_numD
#print axioms Param.pts_nfRows
#print axioms Param.map_wnumD_toList
#print axioms Param.toData_wGraph
#print axioms Param.pts_graphW
#print axioms Param.fptComputable_wcsMap
#print axioms Param.wcsReduction
#print axioms Param.pts_wcsMap
#print axioms Param.pts_profsAt
#print axioms Param.pts_ndescL
#print axioms Param.pt_adjD
#print axioms Param.toData_wcGraph
#print axioms Param.map_numD_toList
#print axioms Param.tRuns_foldl
#print axioms Param.PT.foldl
#check Param.wcsMap
#check Param.wcsMap_correct
#check Param.wcsReduction
#check Param.w1Hard_clique_of_three
#check Param.w1Hard_clique
#check Param.wcsReductionW
#check Param.wcsMapW
#check Param.wcsMapW_correct
#check Param.fptComputable_wcsMapW
#check Param.pts_wcsMapW
#check Param.fptComputable_wcsMap
#check Param.CostModel.foldl

#print HasseTreedepth.ElimForest
#check HasseTreedepth.hasseTreedepth_reduction
#check HasseTreedepth.exists_equitable_iff_exists_prime
#check HasseTreedepth.treedepthLE_redLt
#check HasseTreedepth.exists_equitable_iff
#check HasseTreedepth.treedepthLE_hasse
#check HasseTreedepth.extCount_residue
#print axioms HasseTreedepth.prime_dvd_extCount_of_stick
#print axioms HasseTreedepth.extCount_blocks_mod
#print axioms HasseTreedepth.color_level
#print axioms HasseTreedepth.vertex_level
#print axioms HasseTreedepth.edge_level
#print axioms HasseTreedepth.extCount_residue
#print axioms HasseTreedepth.exists_prime_not_dvd
#print axioms HasseTreedepth.exists_coloring_iff_exists_prime
#print axioms HasseTreedepth.exists_coloring_iff_exists_prime_of_le
#print axioms HasseTreedepth.gen_of_covers
#print axioms HasseTreedepth.treedepthLE_hasse
#print axioms HasseTreedepth.heightLE_gadget
#print axioms HasseTreedepth.exists_equitable_iff
#print axioms HasseTreedepth.treedepthLE_pad
#print axioms HasseTreedepth.exists_equitable_iff_exists_prime
#print axioms HasseTreedepth.exists_equitable_iff_exists_prime_of_le
#print axioms HasseTreedepth.treedepthLE_redLt
#print axioms HasseTreedepth.redBase_le
#print axioms HasseTreedepth.card_redPoset_le
#print axioms HasseTreedepth.hasseTreedepth_reduction

/-! The construction is computable: the gadget poset of one edge for `r = 1` and `p = 5` has as
many elements as its type, trial division agrees with `Nat.Prime` below 200, a Multicolored
Clique instance with `k = 1` and one vertex gives one query, and the Multicolored Clique instance
of one edge with `k = 2` has four vertices and four true entries. -/
#eval show IO Unit from do
  let g : Param.GraphCode := ⟨2, fun i j => decide (i ≠ j)⟩
  let N := (Param.gadgetCode g 1 5).N
  let card := Fintype.card (RedPoset g.graph 1 5)
  let pairs := ((Param.rowsOf (Param.gadgetCode g 1 5).lt).map fun l => (l.filter id).length).sum
  unless N == 42 && card == 42 do throw (IO.userError s!"gadget size {N} {card}")
  unless (List.range 200).all (fun p => Param.isPrimeB p == decide p.Prime) do
    throw (IO.userError "trial division")
  let x : Param.MCCCode := ⟨1, 1, fun _ _ => false, fun _ => 0⟩
  unless (Param.mccQueries x).length == 1 do throw (IO.userError "k = 1 queries")
  let y := Param.cliqueMCC (g, 2)
  let yEdges := ((Param.rowsOf y.adj).map fun l => (l.filter id).length).sum
  unless y.n == 4 && yEdges == 4 do throw (IO.userError s!"clique instance {y.n} {yEdges}")
  -- the reduction from depth-two circuits: one input read by an and gate, with weight one, gives
  -- a graph of six vertices with a clique of five; with weight zero, one vertex and no such
  -- clique; a circuit without gates gives the graph without vertices
  let c1 : Param.Circuit := ⟨1, [⟨.and, [0]⟩]⟩
  let e1 := Param.wcsMap 2 (c1, 1)
  let e0 := Param.wcsMap 2 (c1, 0)
  let bad := Param.wcsMap 2 ((⟨1, []⟩ : Param.Circuit), 1)
  unless e1.1.m == 6 && e1.2 == 5 && e0.1.m == 1 && e0.2 == 2 && bad.1.m == 0 && bad.2 == 1 do
    throw (IO.userError s!"depth-two instances {e1.1.m} {e1.2} {e0.1.m} {e0.2} {bad.1.m} {bad.2}")
  unless (Param.nfOf 2 c1).length == 1 && Param.nfR c1 == 4 && !Param.wcsOKN 2
      ⟨3, [⟨.or, [0, 1, 2]⟩, ⟨.or, [0, 1, 2]⟩, ⟨.and, [3, 4, 0]⟩]⟩ do
    throw (IO.userError "depth-two normal form")
  -- the reduction from the circuits of every depth: the same circuit at budget three passes the
  -- check, its normal form has one clause and one row bound, and the clique has one slot and, for
  -- the clause, a selection level and `3 ^ 8` certificate levels; the circuit without gates
  -- fails the check and gives the graph without vertices
  -- (the graph itself has too many vertices to be evaluated here; only its clique size is)
  let kw := Param.wcsKW (Param.nfOf 3 c1).length 1 (2 ^ 3)
  let wbad := Param.wcsMapW 3 ((⟨1, []⟩ : Param.Circuit), 1)
  unless Param.wcsOKN 3 c1 && (Param.nfOf 3 c1).length == 1 && Param.nfRows (Param.nfOf 3 c1) == 1 &&
      kw == 1 + (1 + 3 ^ 8) && wbad.1.m == 0 && wbad.2 == 1 do
    throw (IO.userError s!"every-depth instances {kw} {wbad.1.m} {wbad.2}")
  IO.println s!"gadget poset of one edge, r = 1, p = 5: {N} elements, {pairs} order relations; depth-two instance of one positive literal, k = 1: {e1.1.m} vertices, clique size {e1.2}; the same circuit at budget three, k = 1: clique size {kw}"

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
      IO.println s!"checked {name} {data.constNames.size} {thms - before}"
  if mods != 44 || decls == 0 then throwError "Expected 44 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
