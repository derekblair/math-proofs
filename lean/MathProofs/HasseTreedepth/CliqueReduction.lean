import MathProofs.HasseTreedepth.Circuits
import MathProofs.HasseTreedepth.Matrices

/-!
# Clique reduces to Multicolored Clique

* `clique`: given the code of a graph and `k`, does the graph have a clique of `k` vertices? The
  parameter is `k`.
* `cliqueMCC`: the instance of Multicolored Clique with a copy `(v, i)` of every vertex `v` in
  every class `i < k`, numbered `k v + i` (`Fin.mkDivMod`); `(v, i)` and `(w, j)` are adjacent when
  `i ≠ j` and `v`, `w` are adjacent.
* `clique_iff_mcc`: the graph of `g` has a clique of `k` vertices iff `cliqueMCC (g, k)` has a
  multicolored clique.
* `pt_cliqueMCC`: the instance is built in polynomial time, in every cost model.
* `cliqueReduction M`: the FPT reduction from Clique to Multicolored Clique, in every cost model.
* `w1Hard_mcc`: if Clique is W[1]-hard, so is Multicolored Clique.

The W[1]-hardness of Clique, for W[1] defined by the circuits of weft one (`Circuits.lean`), is the
theorem of Downey and Fellows; it is not proved here.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### The problem and the instance -/

/-- **Clique**, parameterized by the size of the clique. -/
def clique : ParamProblem where
  I := GraphCode × ℕ
  size q := q.1.m + q.2
  param q := q.2
  Yes q := ∃ s : Finset (Fin q.1.m), q.1.graph.IsNClique q.2 s

/-- The codes of Clique instances have size polynomial in `m + k`. -/
theorem polyIn_csize_clique : PolyIn (fun q : clique.I => csize q) clique.size := by
  refine ⟨8, 2, fun q => ?_⟩
  obtain ⟨g, k⟩ := q
  have h := g.csize_le
  show csize (g, k) ≤ 8 * (g.m + k + 1) ^ 2
  rw [csize_prod, csize_nat]
  nlinarith

/-- **The instance of Multicolored Clique**: vertex `k v + i` is the copy of `v` in class `i`. -/
def cliqueMCC (q : GraphCode × ℕ) : MCCCode where
  n := q.1.m * q.2
  k := q.2
  adj a b := decide (a.modNat ≠ b.modNat ∧ q.1.graph.Adj a.divNat b.divNat)
  col a := a.modNat

theorem adj_cliqueMCC (q : GraphCode × ℕ) (a b : Fin (q.1.m * q.2)) :
    (cliqueMCC q).graph.Adj a b ↔ a.modNat ≠ b.modNat ∧ q.1.graph.Adj a.divNat b.divNat := by
  simp only [MCCCode.graph, SimpleGraph.fromRel_adj, cliqueMCC, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨Ne.symm h.1, h.2.symm⟩
  · intro h
    exact ⟨fun hab => h.1 (by rw [hab]), Or.inl h⟩

/-- **Correctness.** The graph of `g` has a clique of `k` vertices iff `cliqueMCC (g, k)` has a
multicolored clique. -/
theorem clique_iff_mcc (q : GraphCode × ℕ) : clique.Yes q ↔ mcc.Yes (cliqueMCC q) := by
  show (∃ s : Finset (Fin q.1.m), q.1.graph.IsNClique q.2 s) ↔
    MultiClique (cliqueMCC q).graph (cliqueMCC q).col
  constructor
  · rintro ⟨s, hs⟩
    set v := s.orderEmbOfFin hs.card_eq
    have hmem : ∀ i, v i ∈ s := s.orderEmbOfFin_mem hs.card_eq
    refine ⟨fun i : Fin q.2 => Fin.mkDivMod (v i) i, fun i => Fin.modNat_mkDivMod _ _,
      fun (i j : Fin q.2) hij => ?_⟩
    have h := (adj_cliqueMCC q (Fin.mkDivMod (v i) i) (Fin.mkDivMod (v j) j)).2
    rw [Fin.modNat_mkDivMod, Fin.modNat_mkDivMod, Fin.divNat_mkDivMod, Fin.divNat_mkDivMod] at h
    exact h ⟨hij, hs.isClique (hmem i) (hmem j) fun h => hij (v.injective h)⟩
  · rintro ⟨x, -, hx⟩
    have hv : ∀ i j, i ≠ j → q.1.graph.Adj (x i).divNat (x j).divNat := fun i j hij =>
      ((adj_cliqueMCC q _ _).1 (hx i j hij)).2
    have hinj : Function.Injective fun i => (x i).divNat := fun i j h => by
      by_contra hij
      exact (hv i j hij).ne h
    refine ⟨univ.map ⟨_, hinj⟩, (SimpleGraph.isNClique_iff _).2 ⟨?_, by simp; rfl⟩⟩
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact hv i j fun h => hab (by rw [h])

/-! ### The code of the instance -/

/-- The entry `(i, j)` of a matrix given by its rows. -/
def entryN (rows : List (List Bool)) (i j : ℕ) : Bool := (rows.getD i []).getD j false

/-- Adjacency in the graph of a matrix given by its rows. -/
def gadjN (rows : List (List Bool)) (i j : ℕ) : Bool :=
  !decide (i = j) && (entryN rows i j || entryN rows j i)

/-- The rows of the matrix of `cliqueMCC`. -/
def cliqueRowsN (m k : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  (List.range (m * k)).map fun a => (List.range (m * k)).map fun b =>
    !decide (a % k = b % k) && gadjN rows (a / k) (b / k)

/-- The classes of the vertices of `cliqueMCC`. -/
def cliqueColsN (m k : ℕ) : List ℕ := (List.range (m * k)).map fun a => a % k

theorem gadjN_rowsOf (g : GraphCode) (i j : Fin g.m) :
    gadjN (rowsOf g.adj) i j = decide (g.graph.Adj i j) := by
  simp only [gadjN, entryN, getD_rowsOf]
  rw [Bool.eq_iff_iff]
  simp [GraphCode.graph, SimpleGraph.fromRel_adj, Fin.val_inj]

theorem toData_cliqueMCC (q : GraphCode × ℕ) :
    (cliqueMCC q).toData =
      (q.1.m * q.2, q.2, cliqueRowsN q.1.m q.2 (rowsOf q.1.adj), cliqueColsN q.1.m q.2) := by
  have hrows : rowsOf (cliqueMCC q).adj = cliqueRowsN q.1.m q.2 (rowsOf q.1.adj) := by
    refine rowsOf_eq_range (N := q.1.m * q.2) _ _ fun a b => ?_
    show decide (a.modNat ≠ b.modNat ∧ q.1.graph.Adj a.divNat b.divNat) =
      (!decide ((a : ℕ) % q.2 = b % q.2) && gadjN (rowsOf q.1.adj) (a.divNat : ℕ) b.divNat)
    rw [gadjN_rowsOf]
    simp [Fin.ext_iff]
  have hcols : (List.finRange (q.1.m * q.2)).map (fun a => ((cliqueMCC q).col a).val) =
      cliqueColsN q.1.m q.2 := by
    rw [cliqueColsN, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [MCCCode.toData, hrows]
  exact congrArg (fun l => (q.1.m * q.2, q.2, cliqueRowsN q.1.m q.2 (rowsOf q.1.adj), l)) hcols

/-! ### In polynomial time -/

variable {M : CostModel}

/-- **The instance is built in polynomial time.** -/
theorem pt_cliqueMCC : PT M cliqueMCC := by
  have hd : PTS M fun q : GraphCode × ℕ => q.1.toData :=
    PTS.fst.comp (PTS.ident.recode fun _ => rfl)
  have hp : PTS M fun t : ℕ × List (List Bool) × ℕ =>
      (t.1 * t.2.2, t.2.2, cliqueRowsN t.1 t.2.2 t.2.1, cliqueColsN t.1 t.2.2) := by
    unfold cliqueRowsN cliqueColsN gadjN entryN
    pts
  exact ((hd.fst'.pair (hd.snd'.pair PTS.snd)).comp hp).1.recode fun q =>
    congrArg enc (toData_cliqueMCC q)

/-- **Clique reduces to Multicolored Clique**, in every cost model. -/
def cliqueReduction (M : CostModel) : FPTReduction M clique mcc where
  map := cliqueMCC
  correct := clique_iff_mcc
  computable := FPTComputable.of_pt pt_cliqueMCC polyIn_csize_clique
  paramBound k := k
  param_le _ := le_rfl
  size_le := ⟨fun k => k + 1, 1, fun q => by
    show q.1.m * q.2 + q.2 ≤ (q.2 + 1) * (q.1.m + q.2 + 1) ^ 1
    rw [pow_one]
    nlinarith⟩

/-- If Clique is W[1]-hard, so is Multicolored Clique. -/
theorem w1Hard_mcc (h : W1Hard M clique) : W1Hard M mcc := h.trans (cliqueReduction M)

end Param

end HasseTreedepth
