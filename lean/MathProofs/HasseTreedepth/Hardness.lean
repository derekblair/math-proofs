import MathProofs.HasseTreedepth.BuildFellows
import MathProofs.HasseTreedepth.BuildGadget
import MathProofs.HasseTreedepth.CliqueReduction
import MathProofs.HasseTreedepth.TreeMachine
import MathProofs.HasseTreedepth.WeftReduction

/-!
# The corollary: Hasse-treedepth hardness relative to a cost model

The queries of the reduction (`Queries.lean`) are explicit functions, and their running time is
proved from the laws of the cost model alone. The two matrices are built in polynomial time
(`pt_fellowsCode` in `BuildFellows.lean`, `pt_gadgetCode` in `BuildGadget.lean`), and their sizes
are polynomial (`sizePoly_fellowsCode`, `sizePoly_gadgetCode`). The rest is projections and
arithmetic on the codes, the number of colors and the base of the window, trial division and the
window of primes, building one query per prime, and the case split on `k` (`pts_mccQueries`).

* `mccReduction M`: an FPT truth-table reduction from `mcc` to `divExt`, in every cost model.
* `fpt_of_w1_mcc`: if Multicolored Clique is W[1]-hard and `e(P)` is computable in FPT time for
  posets, every problem of W[1] is FPT.
* `fpt_of_w1` and `fpt_of_w1_td` (**Corollary 1.2**): in every cost model, if Clique is W[1]-hard
  (`W1Hard M clique`, with W[1] defined in `Circuits.lean`; this is the cited theorem of Downey and
  Fellows) and if `e(P)` is computable for posets in time `f(t) * (N + 1)^c`, with `t` the
  Hasse-diagram treedepth plus the height or the treedepth alone, then every problem of W[1] is
  FPT. Multicolored Clique is W[1]-hard by the reduction from Clique (`w1Hard_mcc`,
  `CliqueReduction.lean`).
* `fpt_of_w1_tree`: the same in the tree machine `treeModel` (`TreeMachine.lean`).
* `fpt_of_w1_three`: the same with the cited input narrowed to the circuits of depth at least
  three. The reduction from the circuits of depth at most two to Clique is proved
  (`WeftReduction.lean`, `w1Hard_clique_of_three`), given that its maps are computable in FPT
  time; that running time is not proved.
-/

namespace HasseTreedepth

namespace Param

variable {M : CostModel}

/-! ### The two matrices -/

/-- The matrix of Fellows et al. has size polynomial in the size of the code of the instance. -/
theorem sizePoly_fellowsCode : SizePoly fellowsCode := by
  refine ⟨5221, 22, fun x => ?_⟩
  set s := csize x
  have hm := m_fellowsCode_le x
  have hnk := MCCCode.n_add_k_le_csize x
  have hc := GraphCode.csize_le (fellowsCode x)
  have hA : 1 ≤ (s + 1) ^ 11 := one_le_succ_pow s 11
  have hmA : (fellowsCode x).m ≤ 35 * (s + 1) ^ 11 :=
    hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 11))
  have hA2 : (s + 1) ^ 22 = (s + 1) ^ 11 * (s + 1) ^ 11 := by
    rw [show 22 = 11 + 11 from rfl, pow_add]
  show csize (fellowsCode x) ≤ 5221 * (s + 1) ^ 22
  rw [hA2]
  nlinarith

/-- The gadget matrix has size polynomial in the size of the code of `(g, r, p)`. -/
theorem sizePoly_gadgetCode :
    SizePoly fun q : GraphCode × ℕ × ℕ => gadgetCode q.1 q.2.1 q.2.2 := by
  refine ⟨19, 10, fun q => ?_⟩
  obtain ⟨g, r, p⟩ := q
  set s := csize (g, r, p)
  have hs : s = csize g + (r + 1 + (p + 1) + 1) + 1 := by
    simp only [s, csize_prod, csize_nat]
  have hm := g.m_le_csize
  have hN := N_gadgetCode_le g r p
  have hc := PosetCode.csize_le (gadgetCode g r p)
  have hB1 : (g.m + r + 2) ^ 4 ≤ (s + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hB : (gadgetCode g r p).N ≤ (s + 1) ^ 5 := by
    rw [pow_succ]
    exact hN.trans (Nat.mul_le_mul hB1 (by omega))
  have hB0 : 1 ≤ (s + 1) ^ 5 := one_le_succ_pow s 5
  have hB2 : (s + 1) ^ 10 = (s + 1) ^ 5 * (s + 1) ^ 5 := by
    rw [show 10 = 5 + 5 from rfl, pow_add]
  show csize (gadgetCode g r p) ≤ 19 * (s + 1) ^ 10
  rw [hB2]
  nlinarith

theorem pts_fellowsCode : PTS M fellowsCode := ⟨pt_fellowsCode, sizePoly_fellowsCode⟩

theorem pts_gadgetCode : PTS M fun q : GraphCode × ℕ × ℕ => gadgetCode q.1 q.2.1 q.2.2 :=
  ⟨pt_gadgetCode, sizePoly_gadgetCode⟩

/-! ### The queries -/

theorem pts_mccData : PTS M MCCCode.toData := PTS.ident.recode fun _ => rfl

theorem pts_n : PTS M fun x : MCCCode => x.n := (pts_mccData.comp PTS.fst).of_eq fun _ => rfl

theorem pts_k : PTS M fun x : MCCCode => x.k :=
  ((pts_mccData.comp PTS.snd).comp PTS.fst).of_eq fun _ => rfl

theorem pts_m : PTS M fun g : GraphCode => g.m :=
  ((PTS.ident.recode (g := GraphCode.toData) fun _ => rfl).comp PTS.fst).of_eq fun _ => rfl

/-- The number of colors `2 k^3 + 4 k^2`. -/
theorem pts_r : PTS M fun x : MCCCode => x.r :=
  (((PTS.const 2).mul (pts_k.pow 3)).add ((PTS.const 4).mul (pts_k.pow 2))).of_eq fun _ => rfl

/-- The base `(m + r + 1)^4` of the window. -/
theorem pts_queryBase : PTS M fun q : GraphCode × ℕ => queryBase q.1 q.2 :=
  ((((PTS.fst.comp pts_m).add PTS.snd).add (PTS.const 1)).pow 4).of_eq fun _ => rfl

/-- Trial division. -/
theorem pt_isPrimeB : PT M isPrimeB := by
  have hf : PTS M fun q : ℕ × ℕ => decide (2 ≤ q.2) && decide (q.1 % q.2 = 0) :=
    PTS.of_bool (PT.and (PTS.le (PTS.const 2) PTS.snd)
      (PTS.beq (PTS.arith₂ Op.mod PTS.fst PTS.snd) (PTS.const 0)))
  have hmap : PTS M fun p : ℕ =>
      (List.range p).map fun d => decide (2 ≤ d) && decide (p % d = 0) :=
    ((PTS.ident.pair PTS.range).comp (PTS.map hf)).of_eq fun _ => rfl
  exact (PT.and (PTS.le (PTS.const 2) PTS.ident) (PT.not (hmap.comp PTS.any).1)).of_eq
    fun _ => rfl

/-- The window of primes. -/
theorem pts_window : PTS M window := by
  have hp : PT M fun q : ℕ × ℕ => isPrimeB q.2 && decide (q.1 < q.2) :=
    PT.and (PTS.snd.comp (PTS.of_bool pt_isPrimeB)).1 (PTS.lt PTS.fst PTS.snd)
  have hcut : PTS M fun D : ℕ => cutoff D + 1 :=
    ((((PTS.const 32).mul (PTS.ident.add (PTS.const 1))).pow 4).add (PTS.const 1)).of_eq
      fun _ => rfl
  exact ((PTS.ident.pair (hcut.comp PTS.range)).comp (PTS.filter hp)).of_eq fun _ => rfl

/-- One query per prime of the window. -/
theorem pts_queriesOf : PTS M fun q : GraphCode × ℕ => queriesOf q.1 q.2 := by
  have hgad : PTS M fun z : (GraphCode × ℕ) × ℕ => (gadgetPoset z.1.1 z.1.2 z.2, z.2) :=
    ((((PTS.fst.comp PTS.fst).pair ((PTS.fst.comp PTS.snd).pair PTS.snd)).comp
      pts_gadgetCode).recode (g := fun z : (GraphCode × ℕ) × ℕ => gadgetPoset z.1.1 z.1.2 z.2)
        fun _ => rfl).pair PTS.snd
  exact ((PTS.ident.pair (pts_queryBase.comp pts_window)).comp (PTS.map hgad)).of_eq
    fun _ => rfl

/-- **The queries are built in polynomial time.** -/
theorem pts_mccQueries : PTS M mccQueries := by
  have h2 := ((pts_fellowsCode (M := M)).pair pts_r).comp pts_queriesOf
  have hc : PT M fun x : MCCCode => decide (x.k = 0 ∨ 0 < x.n) :=
    (PT.or (PTS.beq pts_k (PTS.const 0)) (PTS.lt (PTS.const 0) pts_n)).of_eq fun x => by
      simp only [Bool.decide_or]
  have h01 : PTS M fun x : MCCCode => if x.k = 0 ∨ 0 < x.n then [(emptyPoset, 2)] else [] :=
    PTS.ite hc (PTS.const _) (PTS.const _)
  exact (PTS.ite (PTS.le (PTS.const 2) pts_k) h2 h01).of_eq fun _ => rfl

/-- **The queries are built in FPT time.** -/
theorem fptComputable_mccQueries : FPTComputable M mcc.toParameterized mccQueries :=
  FPTComputable.of_pt pts_mccQueries.1 polyIn_csize_mcc

theorem combineAnyFalse_runs (M : CostModel) :
    ∃ C e, M.Runs combineAnyFalse fun l => C * (l.length + 1) ^ e := by
  obtain ⟨c1, h1⟩ := M.not
  obtain ⟨cm, hm⟩ := M.mapList h1
  obtain ⟨c2, h2⟩ := M.any
  have h := M.comp hm h2
  refine ⟨cm * (c1 + 1) + c2, 1, M.mono h fun l => ?_⟩
  have hs : (l.map fun _ => c1).sum = c1 * l.length := by simp [mul_comm]
  have hl : (l.map fun b => !b).length = l.length := List.length_map _
  show cm * ((l.map fun _ => c1).sum + l.length + 1) + c2 * ((l.map fun b => !b).length + 1) ≤
    (cm * (c1 + 1) + c2) * (l.length + 1) ^ 1
  rw [hs, hl, pow_one]
  nlinarith [Nat.zero_le cm, Nat.zero_le c1, Nat.zero_le c2]

/-! ### The reduction and the corollary -/

/-- **The reduction from Multicolored Clique** to divisibility of extension counts, in every cost
model. -/
def mccReduction (M : CostModel) : TTReduction M mcc divExt where
  queries := mccQueries
  combine := combineAnyFalse
  correct := mccQueries_correct
  computable := fptComputable_mccQueries
  combine_runs := combineAnyFalse_runs M
  paramBound := mccParamBound
  param_le := mccQueries_param
  size_le := by
    obtain ⟨C, e, hC⟩ := polyBounded_sizeQ
    exact ⟨fun _ => C, e, fun x q hq => (mccQueries_size x q hq).trans (hC _)⟩
  length_le := FPTBound.of_poly (polyBounded_sizeP.add (PolyBounded.const 1)) mccQueries_length

/-- If `e(P)` is computable in FPT time for posets, Multicolored Clique is FPT. -/
theorem mcc_fpt (hcount : FPTComputable M posets fun P : Poset => P.code.count) : FPT M mcc :=
  (mccReduction M).fpt (divExt_fpt hcount)

/-- If Multicolored Clique is W[1]-hard in `M` and `e(P)` is computable in FPT time for posets,
every problem of W[1] is FPT. -/
theorem fpt_of_w1_mcc (M : CostModel) (hW1 : W1Hard M mcc)
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) :
    ∀ P, W1 M P → FPT M P := fun P hP =>
  let ⟨R⟩ := hW1 P hP
  R.fpt (mcc_fpt hcount)

/-- **Corollary 1.2.** Let `M` be any cost model. Suppose that Clique is W[1]-hard in `M` (the
cited theorem of Downey and Fellows). If the number of linear extensions of a poset `P` is
computable in time `f(t) * (|P| + 1)^c`, where `t` is the treedepth of the Hasse diagram of `P` plus
its height, then every problem of W[1] is FPT. -/
theorem fpt_of_w1 (M : CostModel) (hW1 : W1Hard M clique)
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) :
    ∀ P, W1 M P → FPT M P :=
  fpt_of_w1_mcc M (w1Hard_mcc hW1) hcount

/-- **Corollary 1.2, treedepth alone.** The same with `t` the treedepth of the Hasse diagram. -/
theorem fpt_of_w1_td (M : CostModel) (hW1 : W1Hard M clique)
    (hcount : FPTComputable M posetsTd fun P : Poset => P.code.count) :
    ∀ P, W1 M P → FPT M P := by
  have h : FPTComputable M (posetsTd.withParam fun P : Poset => P.code.td + P.code.height)
      fun P : Poset => P.code.count :=
    FPTComputable.withParam (g := fun m => m) hcount fun P =>
      show P.code.td ≤ P.code.td + P.code.height from Nat.le_add_right _ _
  exact fpt_of_w1 M hW1 h

/-- **Corollary 1.2, the cited input narrowed.** Let `M` be any cost model. Suppose that the maps
`wcsMap d` of the reduction from the circuits of depth at most two to Clique are computable in FPT
time for `d ≤ 2` (`WeftReduction.lean`; not proved here), and that every `wcs d` with `d ≥ 3` has
an FPT reduction to Clique (the cited theorem of Downey and Fellows, for the circuits of depth at
least three). If `e(P)` is computable as above, every problem of W[1] is FPT. -/
theorem fpt_of_w1_three (M : CostModel)
    (hmap : ∀ d ≤ 2, FPTComputable M (wcs d).toParameterized (wcsMap d))
    (h3 : ∀ d, 3 ≤ d → Nonempty (FPTReduction M (wcs d) clique))
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) :
    ∀ P, W1 M P → FPT M P :=
  fpt_of_w1 M (w1Hard_clique_of_three hmap h3) hcount

/-- **Corollary 1.2 on the tree machine.** The cost model is the concrete machine of
`TreeMachine.lean`, whose laws are proved; W[1] and its reductions are taken in that machine. The
remaining inputs are the W[1]-hardness of Clique and the counting algorithm, both on that
machine. -/
theorem fpt_of_w1_tree (hW1 : W1Hard treeModel clique)
    (hcount : FPTComputable treeModel posetsTd fun P : Poset => P.code.count) :
    ∀ P, W1 treeModel P → FPT treeModel P :=
  fpt_of_w1_td treeModel hW1 hcount

end Param

end HasseTreedepth
