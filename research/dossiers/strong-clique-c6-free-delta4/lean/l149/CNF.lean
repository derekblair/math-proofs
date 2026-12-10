/-
  Erdős Problem #149 — Computable SAT Encoding and Generic Cardinality / Lex Lemmas (M2)

  Defines:
  - Standard DIMACS literal / clause / CNF semantics (`evalLit`, `evalClause`, `evalCNF`),
    100% computable on `List (List ℤ)` and `σ : ℕ → Bool`.
  - Sinz sequential counter `atMostSeq` with iff correctness:
      `(∃ σ', (∀ v < base, σ' v = σ v) ∧ evalCNF σ' (atMostSeq lits k base).1 = true)
         ↔ countTrue σ lits ≤ k`.
  - Dual sequential counter `atLeastSeq` with iff correctness:
      `(∃ σ', (∀ v < base, σ' v = σ v) ∧ evalCNF σ' (atLeastSeq lits k base).1 = true)
         ↔ k ≤ countTrue σ lits`.
  - Prefix-equality lexicographic encoding `lexGeEnc` (for SB2) with iff correctness:
      `(∃ σ', (∀ v < base, σ' v = σ v) ∧ evalCNF σ' (lexGeEnc xs ys base).1 = true)
         ↔ lexGeBool (xs.map (evalLit σ)) (ys.map (evalLit σ))`.
  - Modular block chaining `chainBlocks` with `ValidCNF` and extension soundness lemma.
  - The explicit 78-case list `cases5` and the computable CNF `cnf n r0 : List (List ℤ)`
    (parameterized via `cnfGen n r0 D T`), matching `my149.py` (clauses (a)–(h), degree
    bounds, clique lower bound, SB1, SB2) plus B2 (vertex-incidence on S).
-/

import Mathlib.Tactic.Ring

namespace Erdos149

/-! ### DIMACS CNF Semantics -/

abbrev Lit := ℤ
abbrev Clause := List Lit
abbrev CNF := List Clause

/-- Evaluate a DIMACS literal: positive `v` evaluates to `σ v`, negative `-v` to `!(σ v)`, `0` to `false`. -/
def evalLit (σ : ℕ → Bool) (l : ℤ) : Bool :=
  if (0 : ℤ) < l then σ l.toNat
  else if l < (0 : ℤ) then !(σ (-l).toNat)
  else false

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (σ : ℕ → Bool) (c : Clause) : Bool :=
  c.any (evalLit σ)

/-- Evaluate a CNF formula (conjunction of clauses). -/
def evalCNF (σ : ℕ → Bool) (f : CNF) : Bool :=
  f.all (evalClause σ)

/-- A literal is valid below `bound` if its variable index lies in `[1, bound)`. -/
def ValidLit (bound : ℕ) (l : Lit) : Prop :=
  0 < l.natAbs ∧ l.natAbs < bound

/-- A CNF formula is valid below `bound` if all its literals are valid below `bound`. -/
def ValidCNF (bound : ℕ) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, ValidLit bound l

lemma ValidLit.mono {b₁ b₂ : ℕ} {l : Lit} (h : b₁ ≤ b₂) (hl : ValidLit b₁ l) :
    ValidLit b₂ l :=
  ⟨hl.1, lt_of_lt_of_le hl.2 h⟩

lemma ValidLit.ne_zero {b : ℕ} {l : Lit} (hl : ValidLit b l) : l ≠ 0 := by
  intro h0
  subst h0
  exact Nat.lt_irrefl 0 hl.1

lemma ValidLit.neg {b : ℕ} {l : Lit} (hl : ValidLit b l) : ValidLit b (-l) := by
  simpa [ValidLit] using hl

lemma ValidLit.of_nat {b v : ℕ} (h1 : 0 < v) (h2 : v < b) : ValidLit b (v : ℤ) := by
  simpa [ValidLit] using And.intro h1 h2

lemma ValidCNF.mono {b₁ b₂ : ℕ} {f : CNF} (h : b₁ ≤ b₂) (hf : ValidCNF b₁ f) :
    ValidCNF b₂ f :=
  fun c hc l hl => (hf c hc l hl).mono h

lemma ValidCNF.append {b : ℕ} {f₁ f₂ : CNF} (h1 : ValidCNF b f₁) (h2 : ValidCNF b f₂) :
    ValidCNF b (f₁ ++ f₂) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hc | hc
  · exact h1 c hc l hl
  · exact h2 c hc l hl

lemma evalLit_pos (σ : ℕ → Bool) {v : ℕ} (hv : 0 < v) :
    evalLit σ (v : ℤ) = σ v := by
  have h1 : (0 : ℤ) < (v : ℤ) := by omega
  unfold evalLit
  rw [if_pos h1]
  simp

lemma evalLit_neg_nat (σ : ℕ → Bool) {v : ℕ} (hv : 0 < v) :
    evalLit σ (-(v : ℤ)) = !(σ v) := by
  have h1 : ¬ ((0 : ℤ) < -(v : ℤ)) := by omega
  have h2 : -(v : ℤ) < (0 : ℤ) := by omega
  unfold evalLit
  rw [if_neg h1, if_pos h2]
  simp

lemma evalLit_neg (σ : ℕ → Bool) {l : ℤ} (hl : l ≠ 0) :
    evalLit σ (-l) = !(evalLit σ l) := by
  unfold evalLit
  rcases lt_trichotomy l 0 with hlt | rfl | hgt
  · have h1 : (0 : ℤ) < -l := by omega
    have h2 : ¬ ((0 : ℤ) < l) := by omega
    rw [if_pos h1, if_neg h2, if_pos hlt]
    simp
  · exact absurd rfl hl
  · have h1 : ¬ ((0 : ℤ) < -l) := by omega
    have h2 : -l < (0 : ℤ) := by omega
    rw [if_neg h1, if_pos h2, if_pos hgt]
    simp

lemma evalLit_congr {σ₁ σ₂ : ℕ → Bool} {l : ℤ} (h : σ₁ l.natAbs = σ₂ l.natAbs) :
    evalLit σ₁ l = evalLit σ₂ l := by
  unfold evalLit
  split_ifs with h1 h2
  · have heq : l.toNat = l.natAbs := by omega
    rw [heq, h]
  · have heq : (-l).toNat = l.natAbs := by omega
    rw [heq, h]
  · rfl

lemma evalClause_iff (σ : ℕ → Bool) (c : Clause) :
    evalClause σ c = true ↔ ∃ l ∈ c, evalLit σ l = true := by
  simp [evalClause]

lemma evalCNF_iff (σ : ℕ → Bool) (f : CNF) :
    evalCNF σ f = true ↔ ∀ c ∈ f, evalClause σ c = true := by
  simp [evalCNF]

lemma evalCNF_append (σ : ℕ → Bool) (f₁ f₂ : CNF) :
    evalCNF σ (f₁ ++ f₂) = (evalCNF σ f₁ && evalCNF σ f₂) := by
  simp [evalCNF]

lemma evalCNF_congr_lt {f : CNF} {bound : ℕ} {σ₁ σ₂ : ℕ → Bool}
    (hf : ValidCNF bound f) (heq : ∀ v < bound, σ₁ v = σ₂ v) :
    evalCNF σ₁ f = evalCNF σ₂ f := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCNF_iff, evalClause_iff]
  constructor
  · intro h c hc
    rcases h c hc with ⟨l, hl, hval⟩
    refine ⟨l, hl, ?_⟩
    rw [← evalLit_congr (heq l.natAbs (hf c hc l hl).2)]
    exact hval
  · intro h c hc
    rcases h c hc with ⟨l, hl, hval⟩
    refine ⟨l, hl, ?_⟩
    rw [evalLit_congr (heq l.natAbs (hf c hc l hl).2)]
    exact hval

/-! ### Counting True Literals -/

/-- Number of literals in `lits` satisfied by `σ`. -/
def countTrue (σ : ℕ → Bool) (lits : List Lit) : ℕ :=
  (lits.filter (evalLit σ)).length

lemma countTrue_nil (σ : ℕ → Bool) : countTrue σ [] = 0 := rfl

lemma countTrue_cons (σ : ℕ → Bool) (l : Lit) (ls : List Lit) :
    countTrue σ (l :: ls) = (if evalLit σ l then 1 else 0) + countTrue σ ls := by
  unfold countTrue
  cases h : evalLit σ l <;> simp [h, Nat.add_comm]

lemma countTrue_append (σ : ℕ → Bool) (l₁ l₂ : List Lit) :
    countTrue σ (l₁ ++ l₂) = countTrue σ l₁ + countTrue σ l₂ := by
  simp [countTrue, List.filter_append]

lemma countTrue_le_length (σ : ℕ → Bool) (lits : List Lit) :
    countTrue σ lits ≤ lits.length :=
  List.length_filter_le _ _

lemma countTrue_take_zero (σ : ℕ → Bool) (lits : List Lit) :
    countTrue σ (lits.take 0) = 0 := rfl

lemma countTrue_take_length (σ : ℕ → Bool) (lits : List Lit) :
    countTrue σ (lits.take lits.length) = countTrue σ lits := by
  simp [countTrue]

lemma countTrue_take_succ (σ : ℕ → Bool) (lits : List Lit) {i : ℕ} (hi : i < lits.length) :
    countTrue σ (lits.take (i + 1)) =
      countTrue σ (lits.take i) + (if evalLit σ lits[i] then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, countTrue_append, countTrue_cons, countTrue_nil]
  omega

lemma countTrue_take_mono (σ : ℕ → Bool) (lits : List Lit) {i j : ℕ} (h : i ≤ j) :
    countTrue σ (lits.take i) ≤ countTrue σ (lits.take j) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact le_rfl
  | succ j ih =>
    by_cases hle : i ≤ j
    · refine le_trans (ih hle) ?_
      by_cases hj : j < lits.length
      · rw [countTrue_take_succ σ lits hj]; omega
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    · have hi : i = j + 1 := by omega
      subst hi; exact le_rfl

lemma countTrue_eq_zero_iff (σ : ℕ → Bool) (lits : List Lit) :
    countTrue σ lits = 0 ↔ ∀ l ∈ lits, evalLit σ l = false := by
  unfold countTrue
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp

lemma countTrue_congr {σ₁ σ₂ : ℕ → Bool} {lits : List Lit} {bound : ℕ}
    (hl : ∀ l ∈ lits, ValidLit bound l) (heq : ∀ v < bound, σ₁ v = σ₂ v) :
    countTrue σ₁ lits = countTrue σ₂ lits := by
  unfold countTrue
  congr 1
  refine List.filter_congr fun l hmem => ?_
  exact evalLit_congr (heq l.natAbs (hl l hmem).2)

/-! ### Helper Arithmetic for 2D Register Indexing -/

private lemma div_mod_reg {base i j k : ℕ} (hj : j < k) :
    (base + i * k + j - base) / k = i ∧ (base + i * k + j - base) % k = j := by
  have hsub : base + i * k + j - base = j + k * i := by ring_nf; omega
  rw [hsub]
  have hk : 0 < k := by omega
  constructor
  · rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private lemma lt_reg_bound {i j k m : ℕ} (hi : i < m) (hj : j < k) :
    i * k + j < m * k := by
  calc i * k + j < i * k + k := by omega
    _ = (i + 1) * k := by ring
    _ ≤ m * k := Nat.mul_le_mul_right k hi

/-! ### Sinz Sequential Counter: `atMostSeq` (`countTrue σ lits ≤ k`) -/

/-- Auxiliary Sinz sequential counter clauses for `0 < k < lits.length`. -/
def atMostSeqClauses (lits : List Lit) (k base : ℕ) : CNF :=
  let m := lits.length
  let s (i j : ℕ) : Lit := ((base + i * k + j : ℕ) : ℤ)
  (lits.zipIdx).flatMap fun (l, i) =>
    (if i + 1 < m then [[-l, s i 0]] else []) ++
    (if 0 < i ∧ i + 1 < m then
      (List.range k).map fun j => [-(s (i - 1) j), s i j]
     else []) ++
    (if 0 < i ∧ i + 1 < m then
      (List.range (k - 1)).map fun j => [-l, -(s (i - 1) j), s i (j + 1)]
     else []) ++
    (if 0 < i then [[-l, -(s (i - 1) (k - 1))]] else [])

/-- Sequential counter encoding of `countTrue σ lits ≤ k`, allocating fresh aux vars
    starting at `base` and returning `(clauses, nextBase)`. -/
def atMostSeq (lits : List Lit) (k base : ℕ) : CNF × ℕ :=
  if lits.length ≤ k then ([], base)
  else if k = 0 then (lits.map fun l => [-l], base)
  else (atMostSeqClauses lits k base, base + (lits.length - 1) * k)

lemma atMostSeq_base_le (lits : List Lit) (k base : ℕ) :
    base ≤ (atMostSeq lits k base).2 := by
  unfold atMostSeq
  split_ifs <;> omega

lemma atMostSeq_valid {lits : List Lit} {k base : ℕ}
    (hbase : 1 ≤ base) (hlits : ∀ l ∈ lits, ValidLit base l) :
    ValidCNF (atMostSeq lits k base).2 (atMostSeq lits k base).1 := by
  unfold atMostSeq
  split_ifs with h1 h2
  · intro c hc; simp at hc
  · intro c hc l hl
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    simp only [List.mem_singleton] at hl
    subst hl
    exact (hlits x hx).neg
  · have hk : 0 < k := by omega
    have hm : k < lits.length := by omega
    let next := base + (lits.length - 1) * k
    have hreg : ∀ i j, i < lits.length - 1 → j < k → ValidLit next ((base + i * k + j : ℕ) : ℤ) := by
      intro i j hi hj
      have hlt := lt_reg_bound hi hj
      exact ValidLit.of_nat (by omega) (by omega)
    intro c hc
    unfold atMostSeqClauses at hc
    rcases List.mem_flatMap.mp hc with ⟨⟨x, i⟩, hxi, hc⟩
    have hmem := List.mem_zipIdx hxi
    have hx_mem : x ∈ lits := by
      have hi_lt : i < lits.length := by omega
      have hget : lits[i] = x := by simpa using hmem.2.2.symm
      rw [← hget]
      exact List.getElem_mem hi_lt
    have hxv : ValidLit next x := (hlits x hx_mem).mono (by omega)
    simp only [List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc)
    · split_ifs at hc with hi1
      · simp only [List.mem_singleton] at hc; subst hc
        intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hxv.neg
        · exact hreg i 0 (by omega) hk
      · simp at hc
    · split_ifs at hc with hi1
      · rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
        have hj' : j < k := List.mem_range.mp hj
        intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact (hreg (i - 1) j (by omega) hj').neg
        · exact hreg i j (by omega) hj'
      · simp at hc
    · split_ifs at hc with hi1
      · rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
        have hj' : j < k - 1 := List.mem_range.mp hj
        intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact hxv.neg
        · exact (hreg (i - 1) j (by omega) (by omega)).neg
        · exact hreg i (j + 1) (by omega) (by omega)
      · simp at hc
    · split_ifs at hc with hi1
      · simp only [List.mem_singleton] at hc; subst hc
        intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hxv.neg
        · exact (hreg (i - 1) (k - 1) (by omega) (by omega)).neg
      · simp at hc

/-- Soundness direction of `atMostSeq`: if `countTrue σ lits ≤ k`, we can extend `σ` on `[base, ∞)`
    to satisfy `atMostSeq lits k base`. -/
theorem atMostSeq_sound {lits : List Lit} {k base : ℕ} {σ : ℕ → Bool}
    (hbase : 1 ≤ base) (hlits : ∀ l ∈ lits, ValidLit base l)
    (hcnt : countTrue σ lits ≤ k) :
    ∃ σ' : ℕ → Bool, (∀ v < base, σ' v = σ v) ∧
      evalCNF σ' (atMostSeq lits k base).1 = true := by
  unfold atMostSeq
  split_ifs with h1 h2
  · exact ⟨σ, fun _ _ => rfl, rfl⟩
  · subst h2
    refine ⟨σ, fun _ _ => rfl, ?_⟩
    rw [evalCNF_iff]
    intro c hc
    rcases List.mem_map.mp hc with ⟨l, hl, rfl⟩
    rw [evalClause_iff]
    have hzero : countTrue σ lits = 0 := by omega
    have hfl : evalLit σ l = false := (countTrue_eq_zero_iff σ lits).mp hzero l hl
    refine ⟨-l, by simp, ?_⟩
    rw [evalLit_neg σ (hlits l hl).ne_zero, hfl]
    rfl
  · have hk : 0 < k := by omega
    have hm : k < lits.length := by omega
    let σ' : ℕ → Bool := fun v =>
      if v < base then σ v
      else
        let idx := v - base
        decide (idx % k + 1 ≤ countTrue σ (lits.take (idx / k + 1)))
    have hagree : ∀ v < base, σ' v = σ v := fun v hv => if_pos hv
    have hreg : ∀ i j, j < k →
        σ' (base + i * k + j) = decide (j + 1 ≤ countTrue σ (lits.take (i + 1))) := by
      intro i j hj
      have hge : ¬ (base + i * k + j < base) := by omega
      simp only [σ', if_neg hge]
      obtain ⟨hdiv, hmod⟩ := div_mod_reg (base := base) (i := i) hj
      rw [hdiv, hmod]
    have hlit_eq : ∀ l ∈ lits, evalLit σ' l = evalLit σ l := fun l hl =>
      evalLit_congr (hagree l.natAbs (hlits l hl).2)
    refine ⟨σ', hagree, ?_⟩
    rw [evalCNF_iff]
    intro c hc
    unfold atMostSeqClauses at hc
    rcases List.mem_flatMap.mp hc with ⟨⟨x, i⟩, hxi, hc⟩
    have hmem := List.mem_zipIdx hxi
    have hi_lt : i < lits.length := by omega
    have hx_eq : lits[i] = x := by simpa using hmem.2.2.symm
    have hx_mem : x ∈ lits := hx_eq ▸ List.getElem_mem hi_lt
    have hx_ne : x ≠ 0 := (hlits x hx_mem).ne_zero
    have hx_eval : evalLit σ' x = evalLit σ x := hlit_eq x hx_mem
    have hstep : countTrue σ (lits.take (i + 1)) =
        countTrue σ (lits.take i) + (if evalLit σ x then 1 else 0) := by
      rw [← hx_eq]; exact countTrue_take_succ σ lits hi_lt
    simp only [List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc)
    · split_ifs at hc with hi1
      · simp only [List.mem_singleton] at hc; subst hc
        rw [evalClause_iff]
        cases hxv : evalLit σ x
        · exact ⟨-x, by simp, by rw [evalLit_neg σ' hx_ne, hx_eval, hxv]; rfl⟩
        · refine ⟨((base + i * k + 0 : ℕ) : ℤ), by simp, ?_⟩
          rw [evalLit_pos σ' (by omega), hreg i 0 hk]
          simp [hstep, hxv]
      · simp at hc
    · split_ifs at hc with hi1
      · rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
        have hj' : j < k := List.mem_range.mp hj
        rw [evalClause_iff]
        by_cases hprev : j + 1 ≤ countTrue σ (lits.take i)
        · refine ⟨((base + i * k + j : ℕ) : ℤ), by simp, ?_⟩
          rw [evalLit_pos σ' (by omega), hreg i j hj']
          have hle : j + 1 ≤ countTrue σ (lits.take (i + 1)) := by omega
          simp [hle]
        · refine ⟨-((base + (i - 1) * k + j : ℕ) : ℤ), by simp, ?_⟩
          rw [evalLit_neg_nat σ' (by omega), hreg (i - 1) j hj']
          have hi_sub : i - 1 + 1 = i := by omega
          rw [hi_sub]
          simp [hprev]
      · simp at hc
    · split_ifs at hc with hi1
      · rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
        have hj' : j < k - 1 := List.mem_range.mp hj
        rw [evalClause_iff]
        cases hxv : evalLit σ x
        · exact ⟨-x, by simp, by rw [evalLit_neg σ' hx_ne, hx_eval, hxv]; rfl⟩
        · by_cases hprev : j + 1 ≤ countTrue σ (lits.take i)
          · refine ⟨((base + i * k + (j + 1) : ℕ) : ℤ), by simp, ?_⟩
            rw [evalLit_pos σ' (by omega), hreg i (j + 1) (by omega)]
            have hle : j + 1 + 1 ≤ countTrue σ (lits.take (i + 1)) := by
              rw [hstep, hxv]; simp; omega
            simp [hle]
          · refine ⟨-((base + (i - 1) * k + j : ℕ) : ℤ), by simp, ?_⟩
            rw [evalLit_neg_nat σ' (by omega), hreg (i - 1) j (by omega)]
            have hi_sub : i - 1 + 1 = i := by omega
            rw [hi_sub]
            simp [hprev]
      · simp at hc
    · split_ifs at hc with hi1
      · simp only [List.mem_singleton] at hc; subst hc
        rw [evalClause_iff]
        cases hxv : evalLit σ x
        · exact ⟨-x, by simp, by rw [evalLit_neg σ' hx_ne, hx_eval, hxv]; rfl⟩
        · refine ⟨-((base + (i - 1) * k + (k - 1) : ℕ) : ℤ), by simp, ?_⟩
          rw [evalLit_neg_nat σ' (by omega), hreg (i - 1) (k - 1) (by omega)]
          have hi_sub : i - 1 + 1 = i := by omega
          rw [hi_sub]
          have hle_all : countTrue σ (lits.take (i + 1)) ≤ countTrue σ lits := by
            rw [← countTrue_take_length σ lits]
            exact countTrue_take_mono σ lits (by omega)
          have hlt_k : ¬ (k - 1 + 1 ≤ countTrue σ (lits.take i)) := by
            rw [hstep, hxv] at hle_all; simp at hle_all; omega
          simp [hlt_k]
      · simp at hc

/-- Completeness direction of `atMostSeq`: any extension satisfying `atMostSeq lits k base`
    forces `countTrue σ lits ≤ k`. -/
theorem atMostSeq_complete {lits : List Lit} {k base : ℕ} {σ σ' : ℕ → Bool}
    (hbase : 1 ≤ base) (hlits : ∀ l ∈ lits, ValidLit base l)
    (hagree : ∀ v < base, σ' v = σ v)
    (hsat : evalCNF σ' (atMostSeq lits k base).1 = true) :
    countTrue σ lits ≤ k := by
  unfold atMostSeq at hsat
  split_ifs at hsat with h1 h2
  · exact le_trans (countTrue_le_length σ lits) h1
  · subst h2
    have hzero : countTrue σ lits = 0 := by
      rw [countTrue_eq_zero_iff]
      intro l hl
      have hc : [-l] ∈ lits.map (fun l => [-l]) := List.mem_map.mpr ⟨l, hl, rfl⟩
      have hev := (evalCNF_iff σ' _).mp hsat [-l] hc
      rw [evalClause_iff] at hev
      rcases hev with ⟨l', hl', hval⟩
      simp only [List.mem_singleton] at hl'
      subst hl'
      rw [evalLit_neg σ' (hlits l hl).ne_zero, evalLit_congr (hagree l.natAbs (hlits l hl).2)] at hval
      cases h : evalLit σ l <;> simp [h] at hval ⊢
    omega
  · have hk : 0 < k := by omega
    have hm : k < lits.length := by omega
    have hmem_zip : ∀ (i : ℕ) (hi : i < lits.length), (lits[i], i) ∈ lits.zipIdx := by
      intro i hi
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi]
    have hlit_eq : ∀ (i : ℕ) (hi : i < lits.length), evalLit σ' lits[i] = evalLit σ lits[i] := by
      intro i hi
      exact evalLit_congr (hagree lits[i].natAbs (hlits lits[i] (List.getElem_mem hi)).2)
    have hcl_sat : ∀ c ∈ atMostSeqClauses lits k base, evalClause σ' c = true :=
      (evalCNF_iff σ' _).mp hsat
    -- Helper: extract each of the 4 clause groups
    have hC1 : ∀ (i : ℕ) (hi : i + 1 < lits.length),
        evalLit σ lits[i] = true → σ' (base + i * k + 0) = true := by
      intro i hi hxi
      have hmem : [-lits[i], ((base + i * k + 0 : ℕ) : ℤ)] ∈ atMostSeqClauses lits k base := by
        unfold atMostSeqClauses
        refine List.mem_flatMap.mpr ⟨(lits[i], i), hmem_zip i (by omega), ?_⟩
        simp [hi]
      have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
      rcases hev with ⟨l, hl, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [evalLit_neg σ' (hlits _ (List.getElem_mem (by omega))).ne_zero,
            hlit_eq i (by omega), hxi] at hval
        simp at hval
      · rw [evalLit_pos σ' (by omega)] at hval; exact hval
    have hC2 : ∀ (i j : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < lits.length) (hj : j < k),
        σ' (base + (i - 1) * k + j) = true → σ' (base + i * k + j) = true := by
      intro i j hi0 hi1 hj hprev
      have hmem : [-((base + (i - 1) * k + j : ℕ) : ℤ), ((base + i * k + j : ℕ) : ℤ)] ∈
          atMostSeqClauses lits k base := by
        unfold atMostSeqClauses
        refine List.mem_flatMap.mpr ⟨(lits[i], i), hmem_zip i (by omega), ?_⟩
        simp only [List.mem_append]
        left; left; right
        rw [if_pos ⟨hi0, hi1⟩]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
      rcases hev with ⟨l, hl, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [evalLit_neg_nat σ' (by omega), hprev] at hval; simp at hval
      · rw [evalLit_pos σ' (by omega)] at hval; exact hval
    have hC3 : ∀ (i j : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < lits.length) (hj : j < k - 1),
        evalLit σ lits[i] = true → σ' (base + (i - 1) * k + j) = true →
        σ' (base + i * k + (j + 1)) = true := by
      intro i j hi0 hi1 hj hxi hprev
      have hmem : [-lits[i], -((base + (i - 1) * k + j : ℕ) : ℤ),
          ((base + i * k + (j + 1) : ℕ) : ℤ)] ∈ atMostSeqClauses lits k base := by
        unfold atMostSeqClauses
        refine List.mem_flatMap.mpr ⟨(lits[i], i), hmem_zip i (by omega), ?_⟩
        simp only [List.mem_append]
        left; right
        rw [if_pos ⟨hi0, hi1⟩]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
      rcases hev with ⟨l, hl, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [evalLit_neg σ' (hlits _ (List.getElem_mem (by omega))).ne_zero,
            hlit_eq i (by omega), hxi] at hval
        simp at hval
      · rw [evalLit_neg_nat σ' (by omega), hprev] at hval; simp at hval
      · rw [evalLit_pos σ' (by omega)] at hval; exact hval
    have hC4 : ∀ (i : ℕ) (hi0 : 0 < i) (hi : i < lits.length),
        evalLit σ lits[i] = true → σ' (base + (i - 1) * k + (k - 1)) = true → False := by
      intro i hi0 hi hxi hprev
      have hmem : [-lits[i], -((base + (i - 1) * k + (k - 1) : ℕ) : ℤ)] ∈
          atMostSeqClauses lits k base := by
        unfold atMostSeqClauses
        refine List.mem_flatMap.mpr ⟨(lits[i], i), hmem_zip i hi, ?_⟩
        simp only [List.mem_append]
        right
        rw [if_pos hi0]
        simp
      have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
      rcases hev with ⟨l, hl, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [evalLit_neg σ' (hlits _ (List.getElem_mem hi)).ne_zero,
            hlit_eq i hi, hxi] at hval
        simp at hval
      · rw [evalLit_neg_nat σ' (by omega), hprev] at hval; simp at hval
    -- Induction on `i`: register invariant
    have hinv : ∀ i, i + 1 < lits.length → ∀ j < k,
        j + 1 ≤ countTrue σ (lits.take (i + 1)) → σ' (base + i * k + j) = true := by
      intro i
      induction i with
      | zero =>
        intro hi j hj hcnt
        have hstep := countTrue_take_succ σ lits (i := 0) (by omega)
        rw [countTrue_take_zero] at hstep
        rw [hstep] at hcnt
        cases hx0 : evalLit σ lits[0]
        · rw [hx0] at hcnt; simp at hcnt
        · rw [hx0] at hcnt; simp at hcnt
          have hj0 : j = 0 := by omega
          subst hj0
          exact hC1 0 hi hx0
      | succ i ih =>
        intro hi j hj hcnt
        have hstep := countTrue_take_succ σ lits (i := i + 1) (by omega)
        by_cases hprev : j + 1 ≤ countTrue σ (lits.take (i + 1))
        · exact hC2 (i + 1) j (by omega) hi hj (ih (by omega) j hj hprev)
        · cases hx : evalLit σ lits[i + 1]
          · rw [hx] at hstep; simp at hstep; omega
          · rcases j with _ | j'
            · exact hC1 (i + 1) hi hx
            · have hprev' : j' + 1 ≤ countTrue σ (lits.take (i + 1)) := by
                rw [hx] at hstep; simp at hstep; omega
              have hreg' := ih (by omega) j' (by omega) hprev'
              exact hC3 (i + 1) j' (by omega) hi (by omega) hx hreg'
    -- Induction on prefix length `t ≤ lits.length`: `countTrue σ (lits.take t) ≤ k`
    have hprefix : ∀ t, t ≤ lits.length → countTrue σ (lits.take t) ≤ k := by
      intro t
      induction t with
      | zero => intro _; rw [countTrue_take_zero]; omega
      | succ t ih =>
        intro ht
        have hih := ih (by omega)
        rw [countTrue_take_succ σ lits (by omega)]
        cases hx : evalLit σ lits[t]
        · simp; exact hih
        · simp
          by_cases hlt : countTrue σ (lits.take t) < k
          · omega
          · exfalso
            have heq : countTrue σ (lits.take t) = k := by omega
            have ht0 : 0 < t := by
              by_contra h0
              have : t = 0 := by omega
              subst this; rw [countTrue_take_zero] at heq; omega
            have hreg := hinv (t - 1) (by omega) (k - 1) (by omega) (by
              have : t - 1 + 1 = t := by omega
              rw [this]; omega)
            exact hC4 t ht0 (by omega) hx hreg
    simpa [countTrue_take_length] using hprefix lits.length le_rfl

/-- Exact iff correctness of `atMostSeq`. -/
theorem atMostSeq_iff {lits : List Lit} {k base : ℕ} {σ : ℕ → Bool}
    (hbase : 1 ≤ base) (hlits : ∀ l ∈ lits, ValidLit base l) :
    (∃ σ' : ℕ → Bool, (∀ v < base, σ' v = σ v) ∧
      evalCNF σ' (atMostSeq lits k base).1 = true) ↔ countTrue σ lits ≤ k :=
  ⟨fun ⟨_, ha, hs⟩ => atMostSeq_complete hbase hlits ha hs,
   atMostSeq_sound hbase hlits⟩

/-! ### Dual Sequential Counter: `atLeastSeq` (`k ≤ countTrue σ lits`) -/

/-- Dual sequential counter clauses for `0 < k ≤ lits.length` (`O(m * k)` size). -/
def atLeastSeqClauses (lits : List Lit) (k base : ℕ) : CNF :=
  let m := lits.length
  let s (i j : ℕ) : Lit := ((base + i * k + j : ℕ) : ℤ)
  ((lits.zipIdx).flatMap fun (l, i) =>
    if i = 0 then
      [-(s 0 0), l] :: (List.range (k - 1)).map fun j => [-(s 0 (j + 1))]
    else
      [-(s i 0), s (i - 1) 0, l] ::
      ((List.range (k - 1)).flatMap fun j =>
        [[-(s i (j + 1)), s (i - 1) j],
         [-(s i (j + 1)), s (i - 1) (j + 1), l]])) ++
  [[s (m - 1) (k - 1)]]

/-- Dual sequential counter encoding of `k ≤ countTrue σ lits`, returning `(clauses, nextBase)`. -/
def atLeastSeq (lits : List Lit) (k base : ℕ) : CNF × ℕ :=
  if k = 0 then ([], base)
  else if lits.length < k then ([[]], base)
  else (atLeastSeqClauses lits k base, base + lits.length * k)

lemma atLeastSeq_base_le (lits : List Lit) (k base : ℕ) :
    base ≤ (atLeastSeq lits k base).2 := by
  unfold atLeastSeq
  split_ifs <;> omega

lemma atLeastSeq_valid {lits : List Lit} {k base : ℕ}
    (hbase : 1 ≤ base) (hlits : ∀ l ∈ lits, ValidLit base l) :
    ValidCNF (atLeastSeq lits k base).2 (atLeastSeq lits k base).1 := by
  unfold atLeastSeq
  split_ifs with h1 h2
  · intro c hc; simp at hc
  · intro c hc l hl
    simp only [List.mem_singleton] at hc; subst hc; simp at hl
  · have hk : 0 < k := by omega
    have hm : k ≤ lits.length := by omega
    let next := base + lits.length * k
    have hreg : ∀ i j, i < lits.length → j < k → ValidLit next ((base + i * k + j : ℕ) : ℤ) := by
      intro i j hi hj
      have hlt := lt_reg_bound hi hj
      exact ValidLit.of_nat (by omega) (by omega)
    intro c hc
    unfold atLeastSeqClauses at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_flatMap.mp hc with ⟨⟨x, i⟩, hxi, hc⟩
      have hmem := List.mem_zipIdx hxi
      have hi_lt : i < lits.length := by omega
      have hx_mem : x ∈ lits := by
        have hget : lits[i] = x := by simpa using hmem.2.2.symm
        rw [← hget]; exact List.getElem_mem hi_lt
      have hxv : ValidLit next x := (hlits x hx_mem).mono (by omega)
      dsimp only at hc
      split_ifs at hc with hi0
      · subst hi0
        rcases List.mem_cons.mp hc with rfl | hc
        · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact (hreg 0 0 (by omega) hk).neg
          · exact hxv
        · rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
          have hj' : j < k - 1 := List.mem_range.mp hj
          intro l hl; simp only [List.mem_singleton] at hl; subst hl
          exact (hreg 0 (j + 1) (by omega) (by omega)).neg
      · rcases List.mem_cons.mp hc with rfl | hc
        · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact (hreg i 0 hi_lt hk).neg
          · exact hreg (i - 1) 0 (by omega) hk
          · exact hxv
        · rcases List.mem_flatMap.mp hc with ⟨j, hj, hc⟩
          have hj' : j < k - 1 := List.mem_range.mp hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact (hreg i (j + 1) hi_lt (by omega)).neg
            · exact hreg (i - 1) j (by omega) (by omega)
          · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · exact (hreg i (j + 1) hi_lt (by omega)).neg
            · exact hreg (i - 1) (j + 1) (by omega) (by omega)
            · exact hxv
    · simp only [List.mem_singleton] at hc; subst hc
      intro l hl; simp only [List.mem_singleton] at hl; subst hl
      exact hreg (lits.length - 1) (k - 1) (by omega) (by omega)

/-- Soundness direction of `atLeastSeq`. -/
theorem atLeastSeq_sound {lits : List Lit} {k base : ℕ} {σ : ℕ → Bool}
    (hbase : 1 ≤ base) (hlits : ∀ l ∈ lits, ValidLit base l)
    (hcnt : k ≤ countTrue σ lits) :
    ∃ σ' : ℕ → Bool, (∀ v < base, σ' v = σ v) ∧
      evalCNF σ' (atLeastSeq lits k base).1 = true := by
  unfold atLeastSeq
  split_ifs with h1 h2
  · exact ⟨σ, fun _ _ => rfl, rfl⟩
  · exfalso; have := countTrue_le_length σ lits; omega
  · have hk : 0 < k := by omega
    have hm : k ≤ lits.length := by omega
    let σ' : ℕ → Bool := fun v =>
      if v < base then σ v
      else
        let idx := v - base
        decide (idx % k + 1 ≤ countTrue σ (lits.take (idx / k + 1)))
    have hagree : ∀ v < base, σ' v = σ v := fun v hv => if_pos hv
    have hreg : ∀ i j, j < k →
        σ' (base + i * k + j) = decide (j + 1 ≤ countTrue σ (lits.take (i + 1))) := by
      intro i j hj
      have hge : ¬ (base + i * k + j < base) := by omega
      simp only [σ', if_neg hge]
      obtain ⟨hdiv, hmod⟩ := div_mod_reg (base := base) (i := i) hj
      rw [hdiv, hmod]
    have hlit_eq : ∀ l ∈ lits, evalLit σ' l = evalLit σ l := fun l hl =>
      evalLit_congr (hagree l.natAbs (hlits l hl).2)
    refine ⟨σ', hagree, ?_⟩
    rw [evalCNF_iff]
    intro c hc
    unfold atLeastSeqClauses at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_flatMap.mp hc with ⟨⟨x, i⟩, hxi, hc⟩
      have hmem := List.mem_zipIdx hxi
      have hi_lt : i < lits.length := by omega
      have hx_eq : lits[i] = x := by simpa using hmem.2.2.symm
      have hx_mem : x ∈ lits := hx_eq ▸ List.getElem_mem hi_lt
      have hx_eval : evalLit σ' x = evalLit σ x := hlit_eq x hx_mem
      have hstep : countTrue σ (lits.take (i + 1)) =
          countTrue σ (lits.take i) + (if evalLit σ x then 1 else 0) := by
        rw [← hx_eq]; exact countTrue_take_succ σ lits hi_lt
      dsimp only at hc
      split_ifs at hc with hi0
      · subst hi0
        rw [countTrue_take_zero] at hstep
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [evalClause_iff]
          cases hxv : evalLit σ x
          · refine ⟨-((base + 0 * k + 0 : ℕ) : ℤ), by simp, ?_⟩
            rw [evalLit_neg_nat σ' (by omega), hreg 0 0 hk]
            simp [hstep, hxv]
          · exact ⟨x, by simp, by rw [hx_eval, hxv]⟩
        · rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
          have hj' : j < k - 1 := List.mem_range.mp hj
          rw [evalClause_iff]
          refine ⟨-((base + 0 * k + (j + 1) : ℕ) : ℤ), by simp, ?_⟩
          rw [evalLit_neg_nat σ' (by omega), hreg 0 (j + 1) (by omega)]
          have hle1 : countTrue σ (lits.take 1) ≤ 1 := by
            rw [hstep]; split_ifs <;> omega
          have hnot : ¬ (j + 1 + 1 ≤ countTrue σ (lits.take 1)) := by omega
          simp [hnot]
      · have hi_sub : i - 1 + 1 = i := by omega
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [evalClause_iff]
          by_cases h1c : 1 ≤ countTrue σ (lits.take (i + 1))
          · by_cases hprev : 1 ≤ countTrue σ (lits.take i)
            · refine ⟨((base + (i - 1) * k + 0 : ℕ) : ℤ), by simp, ?_⟩
              rw [evalLit_pos σ' (by omega), hreg (i - 1) 0 hk, hi_sub]
              simp [hprev]
            · refine ⟨x, by simp, ?_⟩
              rw [hx_eval]
              cases hxv : evalLit σ x
              · rw [hxv] at hstep; simp at hstep; omega
              · rfl
          · refine ⟨-((base + i * k + 0 : ℕ) : ℤ), by simp, ?_⟩
            rw [evalLit_neg_nat σ' (by omega), hreg i 0 hk]
            simp [h1c]
        · rcases List.mem_flatMap.mp hc with ⟨j, hj, hc⟩
          have hj' : j < k - 1 := List.mem_range.mp hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · rw [evalClause_iff]
            by_cases hcur : j + 1 + 1 ≤ countTrue σ (lits.take (i + 1))
            · refine ⟨((base + (i - 1) * k + j : ℕ) : ℤ), by simp, ?_⟩
              rw [evalLit_pos σ' (by omega), hreg (i - 1) j (by omega), hi_sub]
              have hprev : j + 1 ≤ countTrue σ (lits.take i) := by
                rw [hstep] at hcur; split_ifs at hcur <;> omega
              simp [hprev]
            · refine ⟨-((base + i * k + (j + 1) : ℕ) : ℤ), by simp, ?_⟩
              rw [evalLit_neg_nat σ' (by omega), hreg i (j + 1) (by omega)]
              simp [hcur]
          · rw [evalClause_iff]
            by_cases hcur : j + 1 + 1 ≤ countTrue σ (lits.take (i + 1))
            · by_cases hprev : j + 1 + 1 ≤ countTrue σ (lits.take i)
              · refine ⟨((base + (i - 1) * k + (j + 1) : ℕ) : ℤ), by simp, ?_⟩
                rw [evalLit_pos σ' (by omega), hreg (i - 1) (j + 1) (by omega), hi_sub]
                simp [hprev]
              · refine ⟨x, by simp, ?_⟩
                rw [hx_eval]
                cases hxv : evalLit σ x
                · rw [hxv] at hstep; simp at hstep; omega
                · rfl
            · refine ⟨-((base + i * k + (j + 1) : ℕ) : ℤ), by simp, ?_⟩
              rw [evalLit_neg_nat σ' (by omega), hreg i (j + 1) (by omega)]
              simp [hcur]
    · simp only [List.mem_singleton] at hc; subst hc
      rw [evalClause_iff]
      refine ⟨((base + (lits.length - 1) * k + (k - 1) : ℕ) : ℤ), by simp, ?_⟩
      rw [evalLit_pos σ' (by omega), hreg (lits.length - 1) (k - 1) (by omega)]
      have hlen : lits.length - 1 + 1 = lits.length := by omega
      rw [hlen, countTrue_take_length]
      have hk' : k - 1 + 1 ≤ countTrue σ lits := by omega
      simp [hk']

/-- Completeness direction of `atLeastSeq`. -/
theorem atLeastSeq_complete {lits : List Lit} {k base : ℕ} {σ σ' : ℕ → Bool}
    (hbase : 1 ≤ base) (hlits : ∀ l ∈ lits, ValidLit base l)
    (hagree : ∀ v < base, σ' v = σ v)
    (hsat : evalCNF σ' (atLeastSeq lits k base).1 = true) :
    k ≤ countTrue σ lits := by
  unfold atLeastSeq at hsat
  split_ifs at hsat with h1 h2
  · omega
  · simp [evalCNF, evalClause] at hsat
  · have hk : 0 < k := by omega
    have hm : k ≤ lits.length := by omega
    have hmem_zip : ∀ (i : ℕ) (hi : i < lits.length), (lits[i], i) ∈ lits.zipIdx := by
      intro i hi
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi]
    have hlit_eq : ∀ (i : ℕ) (hi : i < lits.length), evalLit σ' lits[i] = evalLit σ lits[i] := by
      intro i hi
      exact evalLit_congr (hagree lits[i].natAbs (hlits lits[i] (List.getElem_mem hi)).2)
    have hcl_sat : ∀ c ∈ atLeastSeqClauses lits k base, evalClause σ' c = true :=
      (evalCNF_iff σ' _).mp hsat
    have hinv : ∀ i, i < lits.length → ∀ j < k,
        σ' (base + i * k + j) = true → j + 1 ≤ countTrue σ (lits.take (i + 1)) := by
      intro i
      induction i with
      | zero =>
        intro hi j hj hs0
        have hstep := countTrue_take_succ σ lits (i := 0) hi
        rw [countTrue_take_zero] at hstep
        rcases j with _ | j'
        · have hmem : [-((base + 0 * k + 0 : ℕ) : ℤ), lits[0]] ∈
              atLeastSeqClauses lits k base := by
            unfold atLeastSeqClauses
            refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(lits[0], 0), hmem_zip 0 hi, ?_⟩)
            simp
          have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
          rcases hev with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · rw [evalLit_neg_nat σ' (by omega), hs0] at hval; simp at hval
          · rw [hlit_eq 0 hi] at hval; rw [hstep, hval]; simp
        · exfalso
          have hmem : [-((base + 0 * k + (j' + 1) : ℕ) : ℤ)] ∈
              atLeastSeqClauses lits k base := by
            unfold atLeastSeqClauses
            refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(lits[0], 0), hmem_zip 0 hi, ?_⟩)
            simp only [if_true, List.mem_cons]
            right
            exact List.mem_map.mpr ⟨j', List.mem_range.mpr (by omega), rfl⟩
          have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
          rcases hev with ⟨l, hl, hval⟩
          simp only [List.mem_singleton] at hl; subst hl
          rw [evalLit_neg_nat σ' (by omega), hs0] at hval; simp at hval
      | succ i ih =>
        intro hi j hj hsi
        have hstep := countTrue_take_succ σ lits (i := i + 1) hi
        rcases j with _ | j'
        · have hmem : [-((base + (i + 1) * k + 0 : ℕ) : ℤ),
              ((base + i * k + 0 : ℕ) : ℤ), lits[i + 1]] ∈
              atLeastSeqClauses lits k base := by
            unfold atLeastSeqClauses
            refine List.mem_append_left _
              (List.mem_flatMap.mpr ⟨(lits[i + 1], i + 1), hmem_zip (i + 1) hi, ?_⟩)
            simp
          have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
          rcases hev with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · rw [evalLit_neg_nat σ' (by omega), hsi] at hval; simp at hval
          · rw [evalLit_pos σ' (by omega)] at hval
            have := ih (by omega) 0 hk hval
            rw [hstep]; omega
          · rw [hlit_eq (i + 1) hi] at hval
            rw [hstep, hval]; simp
        · have hmem1 : [-((base + (i + 1) * k + (j' + 1) : ℕ) : ℤ),
              ((base + i * k + j' : ℕ) : ℤ)] ∈ atLeastSeqClauses lits k base := by
            unfold atLeastSeqClauses
            refine List.mem_append_left _
              (List.mem_flatMap.mpr ⟨(lits[i + 1], i + 1), hmem_zip (i + 1) hi, ?_⟩)
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, List.mem_cons]
            right
            refine List.mem_flatMap.mpr ⟨j', List.mem_range.mpr (by omega), by simp⟩
          have hmem2 : [-((base + (i + 1) * k + (j' + 1) : ℕ) : ℤ),
              ((base + i * k + (j' + 1) : ℕ) : ℤ), lits[i + 1]] ∈
              atLeastSeqClauses lits k base := by
            unfold atLeastSeqClauses
            refine List.mem_append_left _
              (List.mem_flatMap.mpr ⟨(lits[i + 1], i + 1), hmem_zip (i + 1) hi, ?_⟩)
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, List.mem_cons]
            right
            refine List.mem_flatMap.mpr ⟨j', List.mem_range.mpr (by omega), by simp⟩
          have hprev_j : σ' (base + i * k + j') = true := by
            have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem1)
            rcases hev with ⟨l, hl, hval⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · rw [evalLit_neg_nat σ' (by omega), hsi] at hval; simp at hval
            · rw [evalLit_pos σ' (by omega)] at hval; exact hval
          have hev2 := (evalClause_iff σ' _).mp (hcl_sat _ hmem2)
          rcases hev2 with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · rw [evalLit_neg_nat σ' (by omega), hsi] at hval; simp at hval
          · rw [evalLit_pos σ' (by omega)] at hval
            have := ih (by omega) (j' + 1) hj hval
            rw [hstep]; omega
          · rw [hlit_eq (i + 1) hi] at hval
            have := ih (by omega) j' (by omega) hprev_j
            rw [hstep, hval]; simp; omega
    have hfin_mem : [((base + (lits.length - 1) * k + (k - 1) : ℕ) : ℤ)] ∈
        atLeastSeqClauses lits k base := by
      unfold atLeastSeqClauses
      exact List.mem_append_right _ (by simp)
    have hfin : σ' (base + (lits.length - 1) * k + (k - 1)) = true := by
      have hev := (evalClause_iff σ' _).mp (hcl_sat _ hfin_mem)
      rcases hev with ⟨l, hl, hval⟩
      simp only [List.mem_singleton] at hl; subst hl
      rw [evalLit_pos σ' (by omega)] at hval; exact hval
    have hres := hinv (lits.length - 1) (by omega) (k - 1) (by omega) hfin
    have hlen : lits.length - 1 + 1 = lits.length := by omega
    rw [hlen, countTrue_take_length] at hres
    omega

/-- Exact iff correctness of `atLeastSeq`. -/
theorem atLeastSeq_iff {lits : List Lit} {k base : ℕ} {σ : ℕ → Bool}
    (hbase : 1 ≤ base) (hlits : ∀ l ∈ lits, ValidLit base l) :
    (∃ σ' : ℕ → Bool, (∀ v < base, σ' v = σ v) ∧
      evalCNF σ' (atLeastSeq lits k base).1 = true) ↔ k ≤ countTrue σ lits :=
  ⟨fun ⟨_, ha, hs⟩ => atLeastSeq_complete hbase hlits ha hs,
   atLeastSeq_sound hbase hlits⟩

/-! ### Lexicographic Order Encoding: `lexGeEnc` (for SB2) -/

/-- Lexicographic `≥` on boolean lists (`true > false`). -/
def lexGeBool : List Bool → List Bool → Prop
  | [], _ => True
  | _, [] => True
  | a :: as, b :: bs => (b = true → a = true) ∧ (a = b → lexGeBool as bs)

lemma lexGeBool_iff_forall {xs ys : List Bool} (hlen : xs.length = ys.length) :
    lexGeBool xs ys ↔
      ∀ (k : ℕ) (hk : k < xs.length),
        xs.take k = ys.take k → ys[k]'(by omega) = true → xs[k] = true := by
  induction xs generalizing ys with
  | nil => simp [lexGeBool]
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      constructor
      · rintro ⟨h0, htail⟩ k hk htake hyk
        cases k with
        | zero => exact h0 hyk
        | succ k' =>
          have hab : a = b := by
            have := congrArg List.head? htake
            simpa using this
          have htake' : as.take k' = bs.take k' := by
            have := htake
            simp only [List.take_succ_cons, List.cons.injEq] at this
            exact this.2
          exact (ih hlen').mp (htail hab) k' (by simpa using hk) htake' (by simpa using hyk)
      · intro h
        constructor
        · intro hb
          exact h 0 (by simp) (by simp) (by simpa using hb)
        · intro hab
          refine (ih hlen').mpr fun k' hk' htake' hyk' => ?_
          have := h (k' + 1) (by simpa using hk') (by simp [List.take_succ_cons, hab, htake'])
            (by simpa using hyk')
          simpa using this

/-- Prefix-equality lexicographic clauses for `xs ≥_lex ys` (`xs.length = ys.length`). -/
def lexGeClauses (xs ys : List Lit) (base : ℕ) : CNF :=
  let m := xs.length
  let q (k : ℕ) : Lit := ((base + k : ℕ) : ℤ)
  ((xs.zip ys).zipIdx).flatMap fun ((x, y), k) =>
    (if k = 0 then [[x, -y]] else [[-(q (k - 1)), x, -y]]) ++
    (if k + 1 < m then
      if k = 0 then [[q 0, -x, -y], [q 0, x, y]]
      else [[q k, -(q (k - 1)), -x, -y], [q k, -(q (k - 1)), x, y]]
     else [])

/-- Encoding of `xs ≥_lex ys`, returning `(clauses, nextBase)`. -/
def lexGeEnc (xs ys : List Lit) (base : ℕ) : CNF × ℕ :=
  if xs.length = 0 then ([], base)
  else (lexGeClauses xs ys base, base + (xs.length - 1))

lemma lexGeEnc_base_le (xs ys : List Lit) (base : ℕ) :
    base ≤ (lexGeEnc xs ys base).2 := by
  unfold lexGeEnc
  split_ifs <;> omega

lemma lexGeEnc_valid {xs ys : List Lit} {base : ℕ}
    (hbase : 1 ≤ base) (hlen : xs.length = ys.length)
    (hxs : ∀ l ∈ xs, ValidLit base l) (hys : ∀ l ∈ ys, ValidLit base l) :
    ValidCNF (lexGeEnc xs ys base).2 (lexGeEnc xs ys base).1 := by
  unfold lexGeEnc
  split_ifs with h0
  · intro c hc; simp at hc
  · let next := base + (xs.length - 1)
    have hq : ∀ k, k < xs.length - 1 → ValidLit next ((base + k : ℕ) : ℤ) := fun k hk =>
      ValidLit.of_nat (by omega) (by omega)
    intro c hc
    unfold lexGeClauses at hc
    rcases List.mem_flatMap.mp hc with ⟨⟨⟨x, y⟩, k⟩, hmem, hc⟩
    have hzip := List.mem_zipIdx hmem
    have hk_lt : k < (xs.zip ys).length := by omega
    have hlen_zip : (xs.zip ys).length = xs.length := by simp [hlen]
    have hk_x : k < xs.length := by omega
    have hk_y : k < ys.length := by omega
    have hxy : (xs.zip ys)[k] = (x, y) := by simpa using hzip.2.2.symm
    have hx_eq : xs[k] = x := by
      have := congrArg Prod.fst hxy; simpa [List.getElem_zip] using this
    have hy_eq : ys[k] = y := by
      have := congrArg Prod.snd hxy; simpa [List.getElem_zip] using this
    have hxv : ValidLit next x := (hxs x (hx_eq ▸ List.getElem_mem hk_x)).mono (by omega)
    have hyv : ValidLit next y := (hys y (hy_eq ▸ List.getElem_mem hk_y)).mono (by omega)
    rcases List.mem_append.mp hc with hc | hc
    · split_ifs at hc with hk0
      · simp only [List.mem_singleton] at hc; subst hc
        intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hxv
        · exact hyv.neg
      · simp only [List.mem_singleton] at hc; subst hc
        intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact (hq (k - 1) (by omega)).neg
        · exact hxv
        · exact hyv.neg
    · split_ifs at hc with hkm hk0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact hq 0 (by omega)
          · exact hxv.neg
          · exact hyv.neg
        · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · exact hq 0 (by omega)
          · exact hxv
          · exact hyv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact hq k (by omega)
          · exact (hq (k - 1) (by omega)).neg
          · exact hxv.neg
          · exact hyv.neg
        · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact hq k (by omega)
          · exact (hq (k - 1) (by omega)).neg
          · exact hxv
          · exact hyv
      · simp at hc

/-- Soundness direction of `lexGeEnc`. -/
theorem lexGeEnc_sound {xs ys : List Lit} {base : ℕ} {σ : ℕ → Bool}
    (hbase : 1 ≤ base) (hlen : xs.length = ys.length)
    (hxs : ∀ l ∈ xs, ValidLit base l) (hys : ∀ l ∈ ys, ValidLit base l)
    (hlex : lexGeBool (xs.map (evalLit σ)) (ys.map (evalLit σ))) :
    ∃ σ' : ℕ → Bool, (∀ v < base, σ' v = σ v) ∧
      evalCNF σ' (lexGeEnc xs ys base).1 = true := by
  unfold lexGeEnc
  split_ifs with h0
  · exact ⟨σ, fun _ _ => rfl, rfl⟩
  · let bx := xs.map (evalLit σ)
    let by_ := ys.map (evalLit σ)
    have hblen : bx.length = by_.length := by simp [bx, by_, hlen]
    have hforall := (lexGeBool_iff_forall hblen).mp hlex
    let σ' : ℕ → Bool := fun v =>
      if v < base then σ v
      else decide (bx.take (v - base + 1) = by_.take (v - base + 1))
    have hagree : ∀ v < base, σ' v = σ v := fun v hv => if_pos hv
    have hq : ∀ k, σ' (base + k) = decide (bx.take (k + 1) = by_.take (k + 1)) := by
      intro k
      have hge : ¬ (base + k < base) := by omega
      simp [σ', if_neg hge]
    refine ⟨σ', hagree, ?_⟩
    rw [evalCNF_iff]
    intro c hc
    unfold lexGeClauses at hc
    rcases List.mem_flatMap.mp hc with ⟨⟨⟨x, y⟩, k⟩, hmem, hc⟩
    have hzip := List.mem_zipIdx hmem
    have hlen_zip : (xs.zip ys).length = xs.length := by simp [hlen]
    have hk_x : k < xs.length := by omega
    have hk_y : k < ys.length := by omega
    have hxy : (xs.zip ys)[k]'(by omega) = (x, y) := by simpa using hzip.2.2.symm
    have hx_eq : xs[k] = x := by
      have := congrArg Prod.fst hxy; simpa [List.getElem_zip] using this
    have hy_eq : ys[k] = y := by
      have := congrArg Prod.snd hxy; simpa [List.getElem_zip] using this
    have hx_ne : x ≠ 0 := (hxs x (hx_eq ▸ List.getElem_mem hk_x)).ne_zero
    have hy_ne : y ≠ 0 := (hys y (hy_eq ▸ List.getElem_mem hk_y)).ne_zero
    have hx_ev : evalLit σ' x = evalLit σ x :=
      evalLit_congr (hagree x.natAbs (hxs x (hx_eq ▸ List.getElem_mem hk_x)).2)
    have hy_ev : evalLit σ' y = evalLit σ y :=
      evalLit_congr (hagree y.natAbs (hys y (hy_eq ▸ List.getElem_mem hk_y)).2)
    have hbx_k : bx[k]'(by simp [bx]; omega) = evalLit σ x := by simp [bx, hx_eq]
    have hby_k : by_[k]'(by simp [by_]; omega) = evalLit σ y := by simp [by_, hy_eq]
    have htake_succ : bx.take (k + 1) = by_.take (k + 1) ↔
        bx.take k = by_.take k ∧ evalLit σ x = evalLit σ y := by
      rw [List.take_succ_eq_append_getElem (by simp [bx]; omega),
          List.take_succ_eq_append_getElem (by simp [by_]; omega), hbx_k, hby_k]
      have htl : (bx.take k).length = (by_.take k).length := by simp [bx, by_, hlen]
      constructor
      · intro h
        have h1 := List.append_inj_left h htl
        have h2 := List.append_inj_right h htl
        exact ⟨h1, by simpa using h2⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    rcases List.mem_append.mp hc with hc1 | hc2
    · split_ifs at hc1 with hk0
      · subst hk0
        simp only [List.mem_singleton] at hc1; subst hc1
        rw [evalClause_iff]
        cases hyv : evalLit σ y
        · exact ⟨-y, by simp, by rw [evalLit_neg σ' hy_ne, hy_ev, hyv]; rfl⟩
        · have hxv : evalLit σ x = true := by
            have := hforall 0 (by simp [bx]; omega) (by simp) (by rw [hby_k, hyv])
            rwa [hbx_k] at this
          exact ⟨x, by simp, by rw [hx_ev, hxv]⟩
      · simp only [List.mem_singleton] at hc1; subst hc1
        rw [evalClause_iff]
        have hksub : k - 1 + 1 = k := by omega
        by_cases hpre : bx.take k = by_.take k
        · cases hyv : evalLit σ y
          · exact ⟨-y, by simp, by rw [evalLit_neg σ' hy_ne, hy_ev, hyv]; rfl⟩
          · have hxv : evalLit σ x = true := by
              have := hforall k (by simp [bx]; omega) hpre (by rw [hby_k, hyv])
              rwa [hbx_k] at this
            exact ⟨x, by simp, by rw [hx_ev, hxv]⟩
        · refine ⟨-((base + (k - 1) : ℕ) : ℤ), by simp, ?_⟩
          rw [evalLit_neg_nat σ' (by omega), hq (k - 1), hksub]
          simp [hpre]
    · split_ifs at hc2 with hkm hk0
      · subst hk0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
        rcases hc2 with rfl | rfl
        · rw [evalClause_iff]
          cases hxv : evalLit σ x <;> cases hyv : evalLit σ y
          · exact ⟨-x, by simp, by rw [evalLit_neg σ' hx_ne, hx_ev, hxv]; rfl⟩
          · exact ⟨-x, by simp, by rw [evalLit_neg σ' hx_ne, hx_ev, hxv]; rfl⟩
          · exact ⟨-y, by simp, by rw [evalLit_neg σ' hy_ne, hy_ev, hyv]; rfl⟩
          · refine ⟨((base + 0 : ℕ) : ℤ), by simp, ?_⟩
            rw [evalLit_pos σ' (by omega), hq 0]
            have : bx.take 1 = by_.take 1 := htake_succ.mpr ⟨by simp, by rw [hxv, hyv]⟩
            simp [this]
        · rw [evalClause_iff]
          cases hxv : evalLit σ x <;> cases hyv : evalLit σ y
          · refine ⟨((base + 0 : ℕ) : ℤ), by simp, ?_⟩
            rw [evalLit_pos σ' (by omega), hq 0]
            have : bx.take 1 = by_.take 1 := htake_succ.mpr ⟨by simp, by rw [hxv, hyv]⟩
            simp [this]
          · exact ⟨y, by simp, by rw [hy_ev, hyv]⟩
          · exact ⟨x, by simp, by rw [hx_ev, hxv]⟩
          · exact ⟨x, by simp, by rw [hx_ev, hxv]⟩
      · have hksub : k - 1 + 1 = k := by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
        rcases hc2 with rfl | rfl
        · rw [evalClause_iff]
          by_cases hpre : bx.take k = by_.take k
          · cases hxv : evalLit σ x <;> cases hyv : evalLit σ y
            · exact ⟨-x, by simp, by rw [evalLit_neg σ' hx_ne, hx_ev, hxv]; rfl⟩
            · exact ⟨-x, by simp, by rw [evalLit_neg σ' hx_ne, hx_ev, hxv]; rfl⟩
            · exact ⟨-y, by simp, by rw [evalLit_neg σ' hy_ne, hy_ev, hyv]; rfl⟩
            · refine ⟨((base + k : ℕ) : ℤ), by simp, ?_⟩
              rw [evalLit_pos σ' (by omega), hq k]
              have : bx.take (k + 1) = by_.take (k + 1) :=
                htake_succ.mpr ⟨hpre, by rw [hxv, hyv]⟩
              simp [this]
          · refine ⟨-((base + (k - 1) : ℕ) : ℤ), by simp, ?_⟩
            rw [evalLit_neg_nat σ' (by omega), hq (k - 1), hksub]
            simp [hpre]
        · rw [evalClause_iff]
          by_cases hpre : bx.take k = by_.take k
          · cases hxv : evalLit σ x <;> cases hyv : evalLit σ y
            · refine ⟨((base + k : ℕ) : ℤ), by simp, ?_⟩
              rw [evalLit_pos σ' (by omega), hq k]
              have : bx.take (k + 1) = by_.take (k + 1) :=
                htake_succ.mpr ⟨hpre, by rw [hxv, hyv]⟩
              simp [this]
            · exact ⟨y, by simp, by rw [hy_ev, hyv]⟩
            · exact ⟨x, by simp, by rw [hx_ev, hxv]⟩
            · exact ⟨x, by simp, by rw [hx_ev, hxv]⟩
          · refine ⟨-((base + (k - 1) : ℕ) : ℤ), by simp, ?_⟩
            rw [evalLit_neg_nat σ' (by omega), hq (k - 1), hksub]
            simp [hpre]
      · simp at hc2

/-- Completeness direction of `lexGeEnc`. -/
theorem lexGeEnc_complete {xs ys : List Lit} {base : ℕ} {σ σ' : ℕ → Bool}
    (hbase : 1 ≤ base) (hlen : xs.length = ys.length)
    (hxs : ∀ l ∈ xs, ValidLit base l) (hys : ∀ l ∈ ys, ValidLit base l)
    (hagree : ∀ v < base, σ' v = σ v)
    (hsat : evalCNF σ' (lexGeEnc xs ys base).1 = true) :
    lexGeBool (xs.map (evalLit σ)) (ys.map (evalLit σ)) := by
  unfold lexGeEnc at hsat
  split_ifs at hsat with h0
  · cases xs with
    | nil => simp [lexGeBool]
    | cons _ _ => simp at h0
  · let bx := xs.map (evalLit σ)
    let by_ := ys.map (evalLit σ)
    have hblen : bx.length = by_.length := by simp [bx, by_, hlen]
    rw [lexGeBool_iff_forall hblen]
    have hmem_zip : ∀ (k : ℕ) (hk : k < xs.length),
        ((xs[k], ys[k]'(by omega)), k) ∈ (xs.zip ys).zipIdx := by
      intro k hk
      rw [List.mem_zipIdx_iff_getElem?]
      rw [List.getElem?_eq_getElem (by simp [hlen]; omega)]
      simp [List.getElem_zip]
    have hx_ev : ∀ (k : ℕ) (hk : k < xs.length), evalLit σ' xs[k] = evalLit σ xs[k] := fun k hk =>
      evalLit_congr (hagree _ (hxs _ (List.getElem_mem hk)).2)
    have hy_ev : ∀ (k : ℕ) (hk : k < ys.length), evalLit σ' ys[k] = evalLit σ ys[k] := fun k hk =>
      evalLit_congr (hagree _ (hys _ (List.getElem_mem hk)).2)
    have hcl_sat : ∀ c ∈ lexGeClauses xs ys base, evalClause σ' c = true :=
      (evalCNF_iff σ' _).mp hsat
    have hq_inv : ∀ k, k + 1 < xs.length →
        bx.take (k + 1) = by_.take (k + 1) → σ' (base + k) = true := by
      intro k
      induction k with
      | zero =>
        intro hk htake
        have h0eq : evalLit σ xs[0] = evalLit σ ys[0] := by
          have := congrArg (fun l => l[0]?) htake
          simp only [bx, by_, List.getElem?_take, (show 0 < 0 + 1 by omega), ↓reduceIte,
            List.getElem?_map, List.getElem?_eq_getElem (by omega : 0 < xs.length),
            List.getElem?_eq_getElem (by omega : 0 < ys.length), Option.map_some,
            Option.some.injEq] at this
          exact this
        cases hxv : evalLit σ xs[0]
        · have hyv : evalLit σ ys[0] = false := by rw [← h0eq, hxv]
          have hmem : [((base + 0 : ℕ) : ℤ), xs[0], ys[0]'(by omega)] ∈
              lexGeClauses xs ys base := by
            unfold lexGeClauses
            refine List.mem_flatMap.mpr ⟨((xs[0], ys[0]'(by omega)), 0), hmem_zip 0 (by omega), ?_⟩
            simp [hk]
          have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
          rcases hev with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · rw [evalLit_pos σ' (by omega)] at hval; exact hval
          · rw [hx_ev 0 (by omega), hxv] at hval; simp at hval
          · rw [hy_ev 0 (by omega), hyv] at hval; simp at hval
        · have hyv : evalLit σ ys[0] = true := by rw [← h0eq, hxv]
          have hmem : [((base + 0 : ℕ) : ℤ), -xs[0], -(ys[0]'(by omega))] ∈
              lexGeClauses xs ys base := by
            unfold lexGeClauses
            refine List.mem_flatMap.mpr ⟨((xs[0], ys[0]'(by omega)), 0), hmem_zip 0 (by omega), ?_⟩
            simp [hk]
          have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
          rcases hev with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · rw [evalLit_pos σ' (by omega)] at hval; exact hval
          · rw [evalLit_neg σ' (hxs _ (List.getElem_mem (by omega))).ne_zero,
                hx_ev 0 (by omega), hxv] at hval; simp at hval
          · rw [evalLit_neg σ' (hys _ (List.getElem_mem (by omega))).ne_zero,
                hy_ev 0 (by omega), hyv] at hval; simp at hval
      | succ k ih =>
        intro hk htake
        have hpre : bx.take (k + 1) = by_.take (k + 1) := by
          have := congrArg (List.take (k + 1)) htake
          simpa [List.take_take, Nat.min_eq_left (Nat.le_succ (k + 1))] using this
        have hprev_q : σ' (base + k) = true := ih (by omega) hpre
        have hkeq : evalLit σ xs[k + 1] = evalLit σ (ys[k + 1]'(by omega)) := by
          have := congrArg (fun l => l[k + 1]?) htake
          simp only [bx, by_, List.getElem?_take, (show k + 1 < k + 1 + 1 by omega), ↓reduceIte,
            List.getElem?_map, List.getElem?_eq_getElem (by omega : k + 1 < xs.length),
            List.getElem?_eq_getElem (by omega : k + 1 < ys.length), Option.map_some,
            Option.some.injEq] at this
          exact this
        cases hxv : evalLit σ xs[k + 1]
        · have hyv : evalLit σ (ys[k + 1]'(by omega)) = false := by rw [← hkeq, hxv]
          have hmem : [((base + (k + 1) : ℕ) : ℤ), -((base + k : ℕ) : ℤ),
              xs[k + 1], ys[k + 1]'(by omega)] ∈ lexGeClauses xs ys base := by
            unfold lexGeClauses
            refine List.mem_flatMap.mpr
              ⟨((xs[k + 1], ys[k + 1]'(by omega)), k + 1), hmem_zip (k + 1) (by omega), ?_⟩
            simp [hk]
          have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
          rcases hev with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · rw [evalLit_pos σ' (by omega)] at hval; exact hval
          · rw [evalLit_neg_nat σ' (by omega), hprev_q] at hval; simp at hval
          · rw [hx_ev (k + 1) (by omega), hxv] at hval; simp at hval
          · rw [hy_ev (k + 1) (by omega), hyv] at hval; simp at hval
        · have hyv : evalLit σ (ys[k + 1]'(by omega)) = true := by rw [← hkeq, hxv]
          have hmem : [((base + (k + 1) : ℕ) : ℤ), -((base + k : ℕ) : ℤ),
              -xs[k + 1], -(ys[k + 1]'(by omega))] ∈ lexGeClauses xs ys base := by
            unfold lexGeClauses
            refine List.mem_flatMap.mpr
              ⟨((xs[k + 1], ys[k + 1]'(by omega)), k + 1), hmem_zip (k + 1) (by omega), ?_⟩
            simp [hk]
          have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
          rcases hev with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · rw [evalLit_pos σ' (by omega)] at hval; exact hval
          · rw [evalLit_neg_nat σ' (by omega), hprev_q] at hval; simp at hval
          · rw [evalLit_neg σ' (hxs _ (List.getElem_mem (by omega))).ne_zero,
                hx_ev (k + 1) (by omega), hxv] at hval; simp at hval
          · rw [evalLit_neg σ' (hys _ (List.getElem_mem (by omega))).ne_zero,
                hy_ev (k + 1) (by omega), hyv] at hval; simp at hval
    intro k hk htake hyk
    have hk_x : k < xs.length := by simpa [bx] using hk
    have hyk' : evalLit σ (ys[k]'(by omega)) = true := by simpa [by_] using hyk
    have hgoal : evalLit σ xs[k] = true := by
      cases k with
      | zero =>
        have hmem : [xs[0], -(ys[0]'(by omega))] ∈ lexGeClauses xs ys base := by
          unfold lexGeClauses
          refine List.mem_flatMap.mpr ⟨((xs[0], ys[0]'(by omega)), 0), hmem_zip 0 hk_x, ?_⟩
          simp
        have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
        rcases hev with ⟨l, hl, hval⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · rwa [hx_ev 0 hk_x] at hval
        · rw [evalLit_neg σ' (hys _ (List.getElem_mem (by omega))).ne_zero,
              hy_ev 0 (by omega), hyk'] at hval; simp at hval
      | succ k' =>
        have hprev_q : σ' (base + k') = true := hq_inv k' (by omega) htake
        have hmem : [-((base + k' : ℕ) : ℤ), xs[k' + 1], -(ys[k' + 1]'(by omega))] ∈
            lexGeClauses xs ys base := by
          unfold lexGeClauses
          refine List.mem_flatMap.mpr
            ⟨((xs[k' + 1], ys[k' + 1]'(by omega)), k' + 1), hmem_zip (k' + 1) hk_x, ?_⟩
          simp
        have hev := (evalClause_iff σ' _).mp (hcl_sat _ hmem)
        rcases hev with ⟨l, hl, hval⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · rw [evalLit_neg_nat σ' (by omega), hprev_q] at hval; simp at hval
        · rwa [hx_ev (k' + 1) hk_x] at hval
        · rw [evalLit_neg σ' (hys _ (List.getElem_mem (by omega))).ne_zero,
              hy_ev (k' + 1) (by omega), hyk'] at hval; simp at hval
    simpa [bx] using hgoal

/-- Exact iff correctness of `lexGeEnc`. -/
theorem lexGeEnc_iff {xs ys : List Lit} {base : ℕ} {σ : ℕ → Bool}
    (hbase : 1 ≤ base) (hlen : xs.length = ys.length)
    (hxs : ∀ l ∈ xs, ValidLit base l) (hys : ∀ l ∈ ys, ValidLit base l) :
    (∃ σ' : ℕ → Bool, (∀ v < base, σ' v = σ v) ∧
      evalCNF σ' (lexGeEnc xs ys base).1 = true) ↔
      lexGeBool (xs.map (evalLit σ)) (ys.map (evalLit σ)) :=
  ⟨fun ⟨_, ha, hs⟩ => lexGeEnc_complete hbase hlen hxs hys ha hs,
   lexGeEnc_sound hbase hlen hxs hys⟩

/-! ### Modular CNF Block Chaining -/

/-- Sequentially allocate fresh auxiliary variables across a list of CNF blocks. -/
def chainBlocks (blocks : List (ℕ → CNF × ℕ)) (top : ℕ) : CNF × ℕ :=
  match blocks with
  | [] => ([], top)
  | b :: bs =>
    let (c1, t1) := b top
    let (c2, t2) := chainBlocks bs t1
    (c1 ++ c2, t2)

/-- Compositional validity and soundness for `chainBlocks`. -/
theorem chainBlocks_sound {blocks : List (ℕ → CNF × ℕ)} {base0 top : ℕ} {σ₀ : ℕ → Bool}
    (htop : base0 ≤ top)
    (hblocks : ∀ b ∈ blocks, ∀ (t : ℕ), base0 ≤ t →
      t ≤ (b t).2 ∧
      ValidCNF (b t).2 (b t).1 ∧
      ∀ (σ : ℕ → Bool), (∀ v < base0, σ v = σ₀ v) →
        ∃ σ' : ℕ → Bool, (∀ v < t, σ' v = σ v) ∧ evalCNF σ' (b t).1 = true) :
    top ≤ (chainBlocks blocks top).2 ∧
    ValidCNF (chainBlocks blocks top).2 (chainBlocks blocks top).1 ∧
    ∃ σ' : ℕ → Bool, (∀ v < top, σ' v = σ₀ v) ∧
      evalCNF σ' (chainBlocks blocks top).1 = true := by
  induction blocks generalizing top σ₀ with
  | nil =>
    exact ⟨le_rfl, fun c hc => by simp [chainBlocks] at hc, ⟨σ₀, fun _ _ => rfl, rfl⟩⟩
  | cons b bs ih =>
    have hb := hblocks b (by simp) top htop
    obtain ⟨ht1, hval1, hsat1⟩ := hb
    obtain ⟨σ₁, hagree1, heval1⟩ := hsat1 σ₀ (fun _ _ => rfl)
    have hblocks_tail : ∀ b' ∈ bs, ∀ (t : ℕ), base0 ≤ t →
        t ≤ (b' t).2 ∧
        ValidCNF (b' t).2 (b' t).1 ∧
        ∀ (σ : ℕ → Bool), (∀ v < base0, σ v = σ₁ v) →
          ∃ σ' : ℕ → Bool, (∀ v < t, σ' v = σ v) ∧ evalCNF σ' (b' t).1 = true := by
      intro b' hb' t ht
      obtain ⟨h1, h2, h3⟩ := hblocks b' (List.mem_cons_of_mem b hb') t ht
      refine ⟨h1, h2, fun σ hσ => h3 σ (fun v hv => ?_)⟩
      rw [hσ v hv, hagree1 v (lt_of_lt_of_le hv htop)]
    have hrec := ih (top := (b top).2) (σ₀ := σ₁) (le_trans htop ht1) hblocks_tail
    obtain ⟨ht2, hval2, σ₂, hagree2, heval2⟩ := hrec
    refine ⟨le_trans ht1 ht2, ?_, ⟨σ₂, ?_, ?_⟩⟩
    · simp only [chainBlocks]
      exact (hval1.mono ht2).append hval2
    · intro v hv
      rw [hagree2 v (lt_of_lt_of_le hv ht1), hagree1 v hv]
    · dsimp only [chainBlocks]
      rw [evalCNF_append]
      have heval1' : evalCNF σ₂ (b top).1 = true := by
        rw [evalCNF_congr_lt hval1 hagree2]
        exact heval1
      rw [heval1', heval2]
      rfl

/-! ### Problem-Specific SAT Encoding: `cnfGen n r0 D T`, `cnf n r0`, and `cases5` -/

/-- Symmetric edge variable ID in `[1, n * n]` for `u, v < n`. -/
def eVar (n u v : ℕ) : ℕ :=
  if u < v then u * n + v + 1 else v * n + u + 1

/-- Symmetric clique-edge variable ID in `[n * n + 1, 2 * n * n]` for `u, v < n`. -/
def cVar (n u v : ℕ) : ℕ :=
  n * n + (if u < v then u * n + v + 1 else v * n + u + 1)

def eLit (n u v : ℕ) : Lit := (eVar n u v : ℤ)
def cLit (n u v : ℕ) : Lit := (cVar n u v : ℤ)

/-- Upper bound (exclusive) on all base edge/clique variable IDs. -/
def baseTop (n : ℕ) : ℕ := 2 * n * n + 1

lemma eVar_symm (n u v : ℕ) : eVar n u v = eVar n v u := by
  unfold eVar
  rcases lt_trichotomy u v with h | rfl | h
  · have h' : ¬ (v < u) := by omega
    simp [h, h']
  · simp
  · have h' : ¬ (u < v) := by omega
    simp [h, h']

lemma cVar_symm (n u v : ℕ) : cVar n u v = cVar n v u := by
  unfold cVar
  rcases lt_trichotomy u v with h | rfl | h
  · have h' : ¬ (v < u) := by omega
    simp [h, h']
  · simp
  · have h' : ¬ (u < v) := by omega
    simp [h, h']

lemma eLit_symm (n u v : ℕ) : eLit n u v = eLit n v u := by
  simp [eLit, eVar_symm]

lemma cLit_symm (n u v : ℕ) : cLit n u v = cLit n v u := by
  simp [cLit, cVar_symm]

lemma eVar_pos (n u v : ℕ) : 0 < eVar n u v := by
  unfold eVar; split_ifs <;> omega

lemma cVar_pos (n u v : ℕ) : 0 < cVar n u v := by
  unfold cVar; split_ifs <;> omega

lemma eVar_le (n u v : ℕ) (hu : u < n) (hv : v < n) : eVar n u v ≤ n * n := by
  unfold eVar
  split_ifs with h
  · have h1 := lt_reg_bound hu hv
    omega
  · have h1 := lt_reg_bound hv hu
    omega

lemma cVar_le (n u v : ℕ) (hu : u < n) (hv : v < n) : cVar n u v ≤ 2 * n * n := by
  have h2 : 2 * n * n = n * n + n * n := by ring
  unfold cVar
  split_ifs with h
  · have h1 := lt_reg_bound hu hv
    omega
  · have h1 := lt_reg_bound hv hu
    omega

lemma eLit_valid {n u v : ℕ} (hu : u < n) (hv : v < n) : ValidLit (baseTop n) (eLit n u v) := by
  have h2 : 2 * n * n = n * n + n * n := by ring
  exact ValidLit.of_nat (eVar_pos n u v) (by have := eVar_le n u v hu hv; unfold baseTop; omega)

lemma cLit_valid {n u v : ℕ} (hu : u < n) (hv : v < n) : ValidLit (baseTop n) (cLit n u v) :=
  ValidLit.of_nat (cVar_pos n u v) (by have := cVar_le n u v hu hv; unfold baseTop; omega)

/-- Ordered clique-candidate pairs `(u, v)` with `u < r0` and `u < v < n`. -/
def cpairs (n r0 : ℕ) : List (ℕ × ℕ) :=
  (List.range r0).flatMap fun u =>
    (List.range (n - (u + 1))).map fun d => (u, u + 1 + d)

lemma mem_cpairs_iff {n r0 u v : ℕ} :
    (u, v) ∈ cpairs n r0 ↔ u < r0 ∧ u < v ∧ v < n := by
  unfold cpairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu', d, hd, rfl, rfl⟩
    omega
  · rintro ⟨hu, huv, hv⟩
    exact ⟨u, hu, v - (u + 1), by omega, rfl, by omega⟩

/-- All unordered pairs `(x, y)` with `x` strictly before `y` in `xs`. -/
def orderedPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

lemma mem_orderedPairs {α : Type*} {xs : List α} {p : α × α} (hp : p ∈ orderedPairs xs) :
    p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [orderedPairs] at hp
  | cons x xs ih =>
    simp only [orderedPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨y, hy, rfl⟩ | hp
    · exact ⟨by simp, List.mem_cons_of_mem x hy⟩
    · have ⟨h1, h2⟩ := ih hp
      exact ⟨List.mem_cons_of_mem x h1, List.mem_cons_of_mem x h2⟩

/-- Core non-auxiliary clauses:
    (a) anchor `e(0,1), c(0,1)`,
    (b) `s ∈ S` adjacent to 0 or 1,
    (c) `o ∈ O` not adjacent to 0 or 1,
    (d) `c(u,v) → e(u,v)`,
    (e) every `o ∈ O` has a clique edge to `S`,
    (e'/B2) every `s ∈ S` lies on a clique edge,
    (h) disjoint clique pairs are joined by an edge,
    (SB1) `S` sorted non-increasing by `(e(0,s), e(1,s))`. -/
def coreClauses (n r0 : ℕ) : CNF :=
  let cp := cpairs n r0
  -- (a) anchor edge
  [[eLit n 0 1], [cLit n 0 1]] ++
  -- (b) s ∈ S = {2 .. r0-1}: e(0,s) ∨ e(1,s)
  ((List.range (r0 - 2)).map fun s => [eLit n 0 (2 + s), eLit n 1 (2 + s)]) ++
  -- (c) o ∈ O = {r0 .. n-1}: ¬e(0,o), ¬e(1,o)
  ((List.range (n - r0)).flatMap fun o =>
    [[-(eLit n 0 (r0 + o))], [-(eLit n 1 (r0 + o))]]) ++
  -- (d) c(u,v) → e(u,v)
  (cp.map fun (u, v) => [-(cLit n u v), eLit n u v]) ++
  -- (e) o ∈ O: ∨_{s ∈ S} c(s, o)
  ((List.range (n - r0)).map fun o =>
    (List.range (r0 - 2)).map fun s => cLit n (2 + s) (r0 + o)) ++
  -- (e' / B2) s ∈ S: ∨_{w ≠ s} c(s, w)
  ((List.range (r0 - 2)).map fun s =>
    ((List.range n).filter fun w => w ≠ 2 + s).map fun w => cLit n (2 + s) w) ++
  -- (h) strong clique adjacency on disjoint pairs
  ((orderedPairs cp).flatMap fun ((a, b), (x, y)) =>
    if a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y then
      [[-(cLit n a b), -(cLit n x y),
        eLit n a x, eLit n a y, eLit n b x, eLit n b y]]
    else []) ++
  -- (SB1) sort S by (e(0,s), e(1,s)) non-increasing
  ((List.range (r0 - 3)).flatMap fun s =>
    [[eLit n 0 (2 + s), -(eLit n 0 (3 + s))],
     [-(eLit n 0 (2 + s)), -(eLit n 0 (3 + s)),
      eLit n 1 (2 + s), -(eLit n 1 (3 + s))]])

/-- Incident edge literals for vertex `u`, omitting edges between `{0, 1}` and `O` (forced false). -/
def degLits (n r0 u : ℕ) : List Lit :=
  ((List.range n).filter fun v =>
    v ≠ u ∧ !((u < 2 && r0 ≤ v) || (v < 2 && r0 ≤ u))).map fun v => eLit n u v

/-- Full parametric SAT encoding returning `(clauses, nextBase)`. -/
def cnfGen (n r0 D T : ℕ) : CNF × ℕ :=
  let core := coreClauses n r0
  let degBlocks : List (ℕ → CNF × ℕ) :=
    (List.range n).map fun u => fun top => atMostSeq (degLits n r0 u) D top
  let cliqueBlock : ℕ → CNF × ℕ :=
    fun top => atLeastSeq ((cpairs n r0).map fun (u, v) => cLit n u v) T top
  let sb2Blocks : List (ℕ → CNF × ℕ) :=
    (List.range (n - r0 - 1)).map fun o => fun top =>
      let xs := (List.range (r0 - 2)).map fun s => eLit n (2 + s) (r0 + o)
      let ys := (List.range (r0 - 2)).map fun s => eLit n (2 + s) (r0 + o + 1)
      lexGeEnc xs ys top
  let (auxClauses, nextTop) := chainBlocks (degBlocks ++ [cliqueBlock] ++ sb2Blocks) (baseTop n)
  (core ++ auxClauses, nextTop)

/-- The computable CNF for `Δ = 5, T = 30`. -/
def cnf (n r0 : ℕ) : CNF :=
  (cnfGen n r0 5 30).1

/-- Highest variable ID allocated by `cnf n r0` (for DIMACS header `p cnf <numVars> <numClauses>`). -/
def cnfNumVars (n r0 : ℕ) : ℕ :=
  (cnfGen n r0 5 30).2 - 1

/-- The explicit list of all 78 `(n, r0)` cases for `Δ = 5, T = 30`:
    `r0 ∈ {8, 9, 10}` and `12 ≤ n ≤ r0 + 4 * (r0 - 2)`. -/
def cases5 : List (ℕ × ℕ) :=
  ([8, 9, 10]).flatMap fun r0 =>
    (List.range (r0 + 4 * (r0 - 2) + 1 - 12)).map fun i => (12 + i, r0)

theorem cases5_length : cases5.length = 78 := rfl

theorem mem_cases5_iff (n r0 : ℕ) :
    (n, r0) ∈ cases5 ↔ (r0 = 8 ∨ r0 = 9 ∨ r0 = 10) ∧ 12 ≤ n ∧ n ≤ r0 + 4 * (r0 - 2) := by
  unfold cases5
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, i, hi, rfl, rfl⟩
    refine ⟨hr, by omega, ?_⟩
    rcases hr with rfl | rfl | rfl <;> omega
  · rintro ⟨hr, hlo, hhi⟩
    refine ⟨r0, hr, n - 12, ?_, by omega, rfl⟩
    rcases hr with rfl | rfl | rfl <;> omega

#print axioms atMostSeq_iff
#print axioms atLeastSeq_iff
#print axioms lexGeEnc_iff
#print axioms cases5_length
#print axioms mem_cases5_iff

end Erdos149
