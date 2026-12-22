import MathProofs.HasseTreedepth.Enumerate
import MathProofs.HasseTreedepth.Problems

/-!
# The queries of the reduction, built explicitly

From a Multicolored Clique instance `x` with `k ≥ 2` classes, the reduction asks polynomially
many divisibility questions about posets. Every step below is an explicit, choice-free function:
elements are numbered by the enumerations of `Enumerate.lean`, and primes are found by trial
division.

* `fellowsCode x`: the adjacency matrix of the instance of Fellows et al. (`Fellows.eqGraph`), with
  at most `35 (n + k + 1)^11` vertices; it has an equitable coloring with `r = 2 k^3 + 4 k^2` colors
  iff `x` has a multicolored clique (`multiClique_iff`), and treedepth at most `r + 3`.
* `gadgetCode g r p`: the order matrix of the gadget poset `RedPoset` of the graph `g` for `r`
  colors and the prime `p`: a strict order with `e(P) = extCount`, Hasse treedepth at most
  `r * max d (r - 1) + 2 r + 6` when `g` has treedepth at most `d`, height at most `3 r + 9`, and
  at most `(m + r + 2)^4 (p + 1)` elements.
* `isPrimeB`, `window D`: the primes of `(D, cutoff D]`, by trial division.
* `queriesOf g r`: for every prime `p` of the window of base `(m + r + 1)^4`, the query
  `(gadgetCode g r p, p)`; `queriesOf_correct`: `g` has an equitable `r`-coloring iff some query
  has answer "no".
* `mccQueries x`: `queriesOf (fellowsCode x) r` for `k ≥ 2`; for `k ≤ 1` the answer is known.
  `mccQueries_correct`, `mccQueries_param`, `mccQueries_size`, `mccQueries_length`: the answers
  decide `x`, and the parameters, sizes and number of the queries are bounded by a function of
  `k`, a polynomial in `n + k` and a polynomial in `n + k`.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### The instance of Fellows et al. as a matrix -/

namespace MCCCode

/-- The number of colors of the Equitable Coloring instance. -/
abbrev r (x : MCCCode) : ℕ := Fellows.numColors x.k

/-- The Equitable Coloring instance of Fellows et al. -/
abbrev eqG (x : MCCCode) : SimpleGraph (Fellows.EVert x.graph x.col) :=
  Fellows.eqGraph x.graph x.col

end MCCCode

/-- **The adjacency matrix of the instance of Fellows et al.**, its vertices numbered by their
enumeration. -/
def fellowsCode (x : MCCCode) : GraphCode := GraphCode.ofGraph x.eqG

theorem adj_fellowsCode (x : MCCCode) (i j : Fin (fellowsCode x).m) :
    (fellowsCode x).graph.Adj i j ↔ x.eqG.Adj (FinEnum.equiv.symm i) (FinEnum.equiv.symm j) :=
  GraphCode.adj_ofGraph _ i j

theorem m_fellowsCode_le (x : MCCCode) : (fellowsCode x).m ≤ 35 * (x.n + x.k + 1) ^ 11 := by
  rw [fellowsCode, GraphCode.m_ofGraph]
  exact (Fellows.card_eVert_le x.graph x.col).trans (le_of_eq (by rw [Fintype.card_fin]))

theorem treedepthLE_fellowsCode (x : MCCCode) :
    TreedepthLE (fellowsCode x).graph.Adj (x.r + 3) :=
  treedepthLE_comap FinEnum.equiv.symm (fun a b h => (adj_fellowsCode x a b).1 h)
    (Fellows.treedepthLE_eqGraph x.graph x.col)

/-- **Fellows et al.** on the matrix: for `k ≠ 1`, a multicolored clique exists iff the matrix
graph has an equitable coloring with `r` colors. -/
theorem multiClique_iff (x : MCCCode) (hk : x.k ≠ 1) :
    MultiClique x.graph x.col ↔ ∃ c : Fin (fellowsCode x).m → Fin x.r,
      Equitable (fellowsCode x).graph c := by
  rw [Fellows.multiClique_iff_equitable x.graph x.col hk]
  exact exists_equitable_congr FinEnum.equiv.symm (adj_fellowsCode x)

/-! ### The gadget poset as a matrix -/

/-- **The order matrix of the gadget poset** of the graph `g` for `r` colors and the prime `p`,
its elements numbered by their enumeration. -/
def gadgetCode (g : GraphCode) (r p : ℕ) : PosetCode := PosetCode.ofEnum (redLt g.graph r p)

/-- The gadget poset. -/
def gadgetPoset (g : GraphCode) (r p : ℕ) : Poset :=
  ⟨gadgetCode g r p, PosetCode.isPoset_ofEnum _⟩

section Gadget

variable (g : GraphCode) (r p : ℕ)

theorem count_gadgetCode :
    (gadgetCode g r p).count = extCount (redLt g.graph r p) (univ : Finset (RedPoset g.graph r p)) :=
  PosetCode.count_ofEnum _

theorem N_gadgetCode_le : (gadgetCode g r p).N ≤ (g.m + r + 2) ^ 4 * (p + 1) := by
  rw [gadgetCode, PosetCode.N_ofEnum]
  exact (card_redPoset_le g.graph r p).trans (le_of_eq (by rw [Fintype.card_fin]))

theorem td_gadgetCode_le (hr : 0 < r) {d : ℕ} (hd : TreedepthLE g.graph.Adj d) :
    (gadgetCode g r p).td ≤ r * max d (r - 1) + 2 * r + 6 :=
  PosetCode.td_ofEnum_le (treedepthLE_redLt g.graph r hr hd p)

theorem height_gadgetCode_le : (gadgetCode g r p).height ≤ 3 * r + 9 :=
  PosetCode.height_ofEnum_le (heightLE_redLt g.graph r p)

end Gadget

/-! ### Primes by trial division -/

/-- Primality by trial division. -/
def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && !(((List.range p).map fun d => decide (2 ≤ d) && decide (p % d = 0)).any id)

theorem isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_false, List.mem_map, List.mem_range, id_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmp hdvd => h true ⟨m, hmp, by simp [hm, hdvd]⟩ rfl⟩
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun b ⟨m, hmp, hb⟩ hbt => ?_⟩
    subst hbt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact h m hb.1 hmp hb.2

/-- The primes of the window `(D, cutoff D]`. -/
def window (D : ℕ) : List ℕ :=
  (List.range (cutoff D + 1)).filter fun p => isPrimeB p && decide (D < p)

theorem mem_window {D p : ℕ} : p ∈ window D ↔ p.Prime ∧ D < p ∧ p ≤ cutoff D := by
  simp only [window, List.mem_filter, List.mem_range, Bool.and_eq_true, isPrimeB_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h2⟩

theorem length_window_le (D : ℕ) : (window D).length ≤ cutoff D + 1 :=
  (List.length_filter_le _ _).trans (List.length_range ▸ le_rfl)

/-! ### The queries -/

/-- The base of the window for the graph `g` and `r` colors: `(m + r + 1)^4 ≥ redBase`. -/
def queryBase (g : GraphCode) (r : ℕ) : ℕ := (g.m + r + 1) ^ 4

/-- The queries for the graph `g` and `r` colors: one for every prime of the window. -/
def queriesOf (g : GraphCode) (r : ℕ) : List (Poset × ℕ) :=
  (window (queryBase g r)).map fun p => (gadgetPoset g r p, p)

/-- **The queries decide equitable colorability.** -/
theorem queriesOf_correct (g : GraphCode) {r : ℕ} (hr : 0 < r) :
    (∃ c : Fin g.m → Fin r, Equitable g.graph c) ↔
      ∃ q ∈ queriesOf g r, ¬ q.2 ∣ q.1.code.count := by
  have hD : redBase g.graph r ≤ queryBase g r :=
    (redBase_le g.graph r).trans (le_of_eq (by rw [Fintype.card_fin]; rfl))
  rw [exists_equitable_iff_exists_prime_of_le g.graph r hr hD]
  simp only [queriesOf, List.mem_map]
  constructor
  · rintro ⟨p, hp, h1, h2, h3⟩
    refine ⟨_, ⟨p, mem_window.2 ⟨hp, h1, h2⟩, rfl⟩, ?_⟩
    show ¬ p ∣ (gadgetCode g r p).count
    rwa [count_gadgetCode]
  · rintro ⟨_, ⟨p, hp, rfl⟩, hn⟩
    obtain ⟨h1, h2, h3⟩ := mem_window.1 hp
    refine ⟨p, h1, h2, h3, ?_⟩
    have hn' : ¬ p ∣ (gadgetCode g r p).count := hn
    rwa [count_gadgetCode] at hn'

/-- The empty poset. -/
def emptyPoset : Poset := ⟨PosetCode.empty, PosetCode.isPoset_empty⟩

/-- **The queries.** For `k ≥ 2`, the queries of the matrix of Fellows et al. with `r` colors.
For `k ≤ 1` the answer is known: `k = 0`, or `k = 1` with a vertex, gives one query with answer
"no" (`2 ∤ e(∅) = 1`), and `k = 1` without vertices gives none. -/
def mccQueries (x : MCCCode) : List (Poset × ℕ) :=
  if 2 ≤ x.k then queriesOf (fellowsCode x) x.r
  else if x.k = 0 ∨ 0 < x.n then [(emptyPoset, 2)] else []

/-- The combining function: some answer is "no". -/
def combineAnyFalse (l : List Bool) : Bool := (l.map not).any id

theorem combineAnyFalse_eq_true {l : List Bool} :
    combineAnyFalse l = true ↔ ∃ b ∈ l, b = false := by
  simp [combineAnyFalse]

/-- The combined answers are "yes" iff some query has answer "no". -/
theorem combineAnyFalse_map_answer {Q : ParamProblem} (l : List Q.I) :
    combineAnyFalse (l.map Q.answer) = true ↔ ∃ q ∈ l, ¬ Q.Yes q := by
  rw [combineAnyFalse_eq_true]
  constructor
  · rintro ⟨b, hb, hbf⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    refine ⟨q, hq, fun h => ?_⟩
    rw [(Q.answer_eq_true q).2 h] at hbf
    exact Bool.noConfusion hbf
  · rintro ⟨q, hq, hn⟩
    refine ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, ?_⟩
    cases h : Q.answer q
    · rfl
    · exact absurd ((Q.answer_eq_true q).1 h) hn

/-- **The answers to the queries decide Multicolored Clique.** -/
theorem mccQueries_correct (x : MCCCode) :
    mcc.Yes x ↔ combineAnyFalse ((mccQueries x).map divExt.answer) = true := by
  refine Iff.trans ?_ (combineAnyFalse_map_answer (Q := divExt) (mccQueries x)).symm
  show MultiClique x.graph x.col ↔
    ∃ q : Poset × ℕ, q ∈ mccQueries x ∧ ¬ q.2 ∣ q.1.code.count
  unfold mccQueries
  split_ifs with hk h0
  · have hr : 0 < x.r := by unfold MCCCode.r Fellows.numColors; positivity
    rw [multiClique_iff x (by omega), queriesOf_correct _ hr]
  · have hyes : MultiClique x.graph x.col := by
      rcases h0 with h0 | h0
      · obtain ⟨n, k, adj, col⟩ := x
        simp only at h0
        subst h0
        exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      · have hc := (x.col ⟨0, h0⟩).isLt
        refine ⟨fun _ => ⟨0, h0⟩, fun i => ?_, fun i j hij => ?_⟩
        · have hi := i.isLt
          exact Fin.ext (by omega)
        · have hi := i.isLt
          have hj := j.isLt
          exact absurd (Fin.ext (by omega)) hij
    simp only [hyes, List.mem_singleton, true_iff]
    exact ⟨_, rfl, by
      show ¬ 2 ∣ PosetCode.empty.count
      rw [PosetCode.count_empty]; norm_num⟩
  · simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨y, -, -⟩
    have := (y ⟨0, by omega⟩).isLt
    omega

/-! ### Bounds -/

/-- The parameter bound of the queries: Hasse-diagram treedepth plus height. -/
def mccParamBound (k : ℕ) : ℕ :=
  Fellows.numColors k * max (Fellows.numColors k + 3) (Fellows.numColors k - 1) +
    2 * Fellows.numColors k + 6 + (3 * Fellows.numColors k + 9)

theorem mccQueries_param (x : MCCCode) :
    ∀ q ∈ mccQueries x, divExt.param q ≤ mccParamBound (mcc.param x) := by
  intro q hq
  show q.1.code.td + q.1.code.height ≤ mccParamBound x.k
  unfold mccQueries at hq
  split_ifs at hq with hk h0
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    have hr : 0 < x.r := by unfold MCCCode.r Fellows.numColors; positivity
    exact Nat.add_le_add (td_gadgetCode_le _ _ p hr (treedepthLE_fellowsCode x))
      (height_gadgetCode_le _ _ p)
  · rw [List.mem_singleton] at hq
    subst hq
    simp [emptyPoset, PosetCode.td_empty, PosetCode.height_empty]
  · simp at hq

/-- `35 (s + 1)^11 + 6 (s + 1)^3 + 2`, a bound on the vertices of the instance of Fellows et al.
plus the colors plus two. -/
def sizeA (s : ℕ) : ℕ := 35 * (s + 1) ^ 11 + 6 * (s + 1) ^ 3 + 2

/-- A bound on the primes of the window. -/
def sizeP (s : ℕ) : ℕ := cutoff (sizeA s ^ 4)

/-- A bound on the sizes of the queries. -/
def sizeQ (s : ℕ) : ℕ := sizeA s ^ 4 * (sizeP s + 1) + sizeP s + 2

theorem polyBounded_cutoff : PolyBounded cutoff :=
  (((PolyBounded.const 32).mul (PolyBounded.id.add (PolyBounded.const 1))).pow 4).mono
    fun _ => le_of_eq rfl

theorem polyBounded_sizeA : PolyBounded sizeA :=
  ((((PolyBounded.const 35).mul (PolyBounded.succ_pow 11)).add
    ((PolyBounded.const 6).mul (PolyBounded.succ_pow 3))).add (PolyBounded.const 2)).mono
    fun _ => le_of_eq rfl

theorem polyBounded_sizeP : PolyBounded sizeP :=
  (polyBounded_cutoff.comp (polyBounded_sizeA.pow 4)).mono fun _ => le_of_eq rfl

theorem polyBounded_sizeQ : PolyBounded sizeQ :=
  ((((polyBounded_sizeA.pow 4).mul (polyBounded_sizeP.add (PolyBounded.const 1))).add
    polyBounded_sizeP).add (PolyBounded.const 2)).mono fun _ => le_of_eq rfl

theorem cutoff_mono {a b : ℕ} (h : a ≤ b) : cutoff a ≤ cutoff b :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 4

theorem r_le (x : MCCCode) : x.r ≤ 6 * (x.n + x.k + 1) ^ 3 := by
  unfold MCCCode.r Fellows.numColors
  have e1 : x.k ^ 3 ≤ (x.n + x.k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have e2 : x.k ^ 2 ≤ (x.n + x.k + 1) ^ 3 :=
    (Nat.pow_le_pow_left (by omega : x.k ≤ x.n + x.k + 1) 2).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  omega

/-- The matrix of Fellows et al. plus its colors plus two stays below `sizeA`. -/
theorem m_add_r_le (x : MCCCode) : (fellowsCode x).m + x.r + 2 ≤ sizeA (x.n + x.k) := by
  have h1 := m_fellowsCode_le x
  have h2 := r_le x
  unfold sizeA
  omega

theorem queryBase_le (x : MCCCode) : queryBase (fellowsCode x) x.r ≤ sizeA (x.n + x.k) ^ 4 :=
  Nat.pow_le_pow_left (by have := m_add_r_le x; omega) 4

theorem mccQueries_size (x : MCCCode) :
    ∀ q ∈ mccQueries x, divExt.size q ≤ sizeQ (mcc.size x) := by
  intro q hq
  show q.1.code.N + q.2 ≤ sizeQ (x.n + x.k)
  unfold mccQueries at hq
  split_ifs at hq with hk h0
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨-, -, hpc⟩ := mem_window.1 hp
    have hpP : p ≤ sizeP (x.n + x.k) := hpc.trans (cutoff_mono (queryBase_le x))
    have hN := N_gadgetCode_le (fellowsCode x) x.r p
    have hA := m_add_r_le x
    show (gadgetCode (fellowsCode x) x.r p).N + p ≤ sizeQ (x.n + x.k)
    have : (gadgetCode (fellowsCode x) x.r p).N ≤ sizeA (x.n + x.k) ^ 4 * (sizeP (x.n + x.k) + 1) :=
      hN.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (by omega))
    unfold sizeQ
    omega
  · rw [List.mem_singleton] at hq
    subst hq
    show 0 + 2 ≤ _
    unfold sizeQ
    omega
  · simp at hq

theorem mccQueries_length (x : MCCCode) : (mccQueries x).length ≤ sizeP (mcc.size x) + 1 := by
  show _ ≤ sizeP (x.n + x.k) + 1
  unfold mccQueries
  split_ifs with hk h0
  · rw [queriesOf, List.length_map]
    exact (length_window_le _).trans
      (by have := cutoff_mono (queryBase_le x); unfold sizeP; omega)
  · simp
  · simp

end Param

end HasseTreedepth
