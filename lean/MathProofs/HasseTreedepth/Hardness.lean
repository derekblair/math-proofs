import MathProofs.HasseTreedepth.Circuits
import MathProofs.HasseTreedepth.Queries
import MathProofs.HasseTreedepth.TreeMachine

/-!
# The corollary: Hasse-treedepth hardness relative to a cost model

The queries of the reduction (`Queries.lean`) are explicit functions. Their running time is
proved from the laws of the cost model, except for two named assumptions: that two explicit
matrices are built in polynomial time.

* `BuildsFellows M`: the adjacency matrix `fellowsCode x` of the instance of Fellows et al. is
  built in time polynomial in the size of the code of `x`.
* `BuildsGadget M`: the order matrix `gadgetCode g r p` of the gadget poset is built in time
  polynomial in the size of the code of `(g, r, p)`.

The sizes of both matrices are proved polynomial (`sizePoly_fellowsCode`, `sizePoly_gadgetCode`).
Everything else is proved from the laws: projections and arithmetic on the codes, the number of
colors and the base of the window, trial division and the window of primes, building one query
per prime, and the case split on `k` (`pts_mccQueries`).

* `mccReduction`: an FPT truth-table reduction from `mcc` to `divExt`, from `BuildsFellows M` and
  `BuildsGadget M`.
* `fpt_of_w1` and `fpt_of_w1_td` (**Corollary 1.2**): in every cost model, if Multicolored Clique
  is W[1]-hard (`W1Hard M mcc`, with W[1] defined in `Circuits.lean`; this is the cited theorem of
  Fellows, Hermelin, Rosamond and Vialette), if the two matrices are built in polynomial time, and
  if `e(P)` is computable for posets in time `f(t) * (N + 1)^c`, with `t` the Hasse-diagram
  treedepth plus the height or the treedepth alone, then every problem of W[1] is FPT.
* `fpt_of_w1_tree`: the same in the tree machine `treeModel` (`TreeMachine.lean`).
-/

namespace HasseTreedepth

namespace Param

variable {M : CostModel}

/-! ### The two assumptions -/

/-- **Assumption (F)**: the adjacency matrix of the instance of Fellows et al. is built in
polynomial time. -/
def BuildsFellows (M : CostModel) : Prop := PT M fellowsCode

/-- **Assumption (G)**: the order matrix of the gadget poset is built in polynomial time. -/
def BuildsGadget (M : CostModel) : Prop :=
  PT M fun q : GraphCode × ℕ × ℕ => gadgetCode q.1 q.2.1 q.2.2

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

theorem pts_fellowsCode (hF : BuildsFellows M) : PTS M fellowsCode := ⟨hF, sizePoly_fellowsCode⟩

theorem pts_gadgetCode (hG : BuildsGadget M) :
    PTS M fun q : GraphCode × ℕ × ℕ => gadgetCode q.1 q.2.1 q.2.2 :=
  ⟨hG, sizePoly_gadgetCode⟩

/-! ### Everything else, from the laws -/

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
theorem pts_queriesOf (hG : BuildsGadget M) :
    PTS M fun q : GraphCode × ℕ => queriesOf q.1 q.2 := by
  have hgad : PTS M fun z : (GraphCode × ℕ) × ℕ => (gadgetPoset z.1.1 z.1.2 z.2, z.2) :=
    ((((PTS.fst.comp PTS.fst).pair ((PTS.fst.comp PTS.snd).pair PTS.snd)).comp
      (pts_gadgetCode hG)).recode (g := fun z : (GraphCode × ℕ) × ℕ => gadgetPoset z.1.1 z.1.2 z.2)
        fun _ => rfl).pair PTS.snd
  exact ((PTS.ident.pair (pts_queryBase.comp pts_window)).comp (PTS.map hgad)).of_eq
    fun _ => rfl

/-- **The queries are built in polynomial time**, given the two assumptions. -/
theorem pts_mccQueries (hF : BuildsFellows M) (hG : BuildsGadget M) : PTS M mccQueries := by
  have h2 := ((pts_fellowsCode hF).pair pts_r).comp (pts_queriesOf hG)
  have hc : PT M fun x : MCCCode => decide (x.k = 0 ∨ 0 < x.n) :=
    (PT.or (PTS.beq pts_k (PTS.const 0)) (PTS.lt (PTS.const 0) pts_n)).of_eq fun x => by
      simp only [Bool.decide_or]
  have h01 : PTS M fun x : MCCCode => if x.k = 0 ∨ 0 < x.n then [(emptyPoset, 2)] else [] :=
    PTS.ite hc (PTS.const _) (PTS.const _)
  exact (PTS.ite (PTS.le (PTS.const 2) pts_k) h2 h01).of_eq fun _ => rfl

/-- **The queries are built in FPT time**, given the two assumptions. -/
theorem fptComputable_mccQueries (hF : BuildsFellows M) (hG : BuildsGadget M) :
    FPTComputable M mcc.toParameterized mccQueries :=
  FPTComputable.of_pt (pts_mccQueries hF hG).1 polyIn_csize_mcc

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

/-- **The reduction from Multicolored Clique** to divisibility of extension counts, given the
two assumptions. -/
def mccReduction (M : CostModel) (hF : BuildsFellows M) (hG : BuildsGadget M) :
    TTReduction M mcc divExt where
  queries := mccQueries
  combine := combineAnyFalse
  correct := mccQueries_correct
  computable := fptComputable_mccQueries hF hG
  combine_runs := combineAnyFalse_runs M
  paramBound := mccParamBound
  param_le := mccQueries_param
  size_le := by
    obtain ⟨C, e, hC⟩ := polyBounded_sizeQ
    exact ⟨fun _ => C, e, fun x q hq => (mccQueries_size x q hq).trans (hC _)⟩
  length_le := FPTBound.of_poly (polyBounded_sizeP.add (PolyBounded.const 1)) mccQueries_length

/-- If `e(P)` is computable in FPT time for posets and the two matrices are built in polynomial
time, Multicolored Clique is FPT. -/
theorem mcc_fpt (hF : BuildsFellows M) (hG : BuildsGadget M)
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) : FPT M mcc :=
  (mccReduction M hF hG).fpt (divExt_fpt hcount)

/-- **Corollary 1.2.** Let `M` be any cost model. Suppose that Multicolored Clique is W[1]-hard
in `M` (the cited theorem of Fellows, Hermelin, Rosamond and Vialette) and that the matrix of
Fellows et al. and the gadget matrices are built in polynomial time (`BuildsFellows M`,
`BuildsGadget M`). If the number of linear extensions of a poset `P` is computable in time
`f(t) * (|P| + 1)^c`, where `t` is the treedepth of the Hasse diagram of `P` plus its height, then
every problem of W[1] is FPT. -/
theorem fpt_of_w1 (M : CostModel) (hW1 : W1Hard M mcc) (hF : BuildsFellows M)
    (hG : BuildsGadget M) (hcount : FPTComputable M posets fun P : Poset => P.code.count) :
    ∀ P, W1 M P → FPT M P := fun P hP =>
  let ⟨R⟩ := hW1 P hP
  R.fpt (mcc_fpt hF hG hcount)

/-- **Corollary 1.2, treedepth alone.** The same with `t` the treedepth of the Hasse diagram. -/
theorem fpt_of_w1_td (M : CostModel) (hW1 : W1Hard M mcc) (hF : BuildsFellows M)
    (hG : BuildsGadget M) (hcount : FPTComputable M posetsTd fun P : Poset => P.code.count) :
    ∀ P, W1 M P → FPT M P := by
  have h : FPTComputable M (posetsTd.withParam fun P : Poset => P.code.td + P.code.height)
      fun P : Poset => P.code.count :=
    FPTComputable.withParam (g := fun m => m) hcount fun P =>
      show P.code.td ≤ P.code.td + P.code.height from Nat.le_add_right _ _
  exact fpt_of_w1 M hW1 hF hG h

/-- **Corollary 1.2 on the tree machine.** The cost model is the concrete machine of
`TreeMachine.lean`, whose laws are proved; W[1] and its reductions are taken in that machine. The
remaining inputs are the W[1]-hardness of Multicolored Clique, the two matrix constructions and the
counting algorithm, all on that machine. -/
theorem fpt_of_w1_tree (hW1 : W1Hard treeModel mcc) (hF : BuildsFellows treeModel)
    (hG : BuildsGadget treeModel)
    (hcount : FPTComputable treeModel posetsTd fun P : Poset => P.code.count) :
    ∀ P, W1 treeModel P → FPT treeModel P :=
  fpt_of_w1_td treeModel hW1 hF hG hcount

end Param

end HasseTreedepth
