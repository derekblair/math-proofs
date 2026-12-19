import MathProofs.HasseTreedepth.CliqueReduction
import MathProofs.HasseTreedepth.WeftBounds

/-!
# From a narrow normal form to a Clique instance

The second step of the reduction of Downey and Fellows from weighted weft-one satisfiability to
Clique is the construction of a graph from the normal form of `WeftOne.lean`. This file gives the
construction for a **narrow** normal form: a conjunction of clauses whose leaves are literals or
large gates with at most two literals in every row. The circuits of depth at most two have such a
normal form (`WeftBounds.lean`), and `WeftReduction.lean` assembles the reduction for them.

* **The assignment.** A clique has one vertex on each *level*. There are `k` levels of slots, one
  for each true variable, whose vertices are the pairs `(s, u)` of a slot and a variable.
* **The clauses.** A clause `i` has a *selection* level: a vertex `(i, j, r, p₁, p₂)` says that
  clause `i` is made true by its leaf `j`, by row `r` if that leaf is a sum of products, and that
  the positive variables that this requires are held by the slots `p₁ - 1` and `p₂ - 1`.
* **Products of sums.** A leaf that is a product of sums is true only if all its rows are, and a
  row of at most two literals is false only in three ways. A row of negative literals is false
  when its variables are all true: a *certificate* level for each pair `(s, s')` of slots holds
  `(i, j, r, u, u')` with the values of the two slots, and it exists only if no such row is false
  on them. A row of positive literals is false when its variables are all false: they lie in the
  gaps between consecutive slots. A *gap* level for each gap `g` holds the ends `(lo, hi)` of the
  gap, it exists only if no such row lies in it, and two gap vertices are adjacent only if no
  such row spans the two gaps. A row `x_a ∨ ¬x_b` is false when `b` is true and `a` is false: a
  gap vertex is adjacent to the slot holding `b` only if no such row has `a` in the gap.
* `wcGraph`: the graph; `wcGraph_iff`: it has a clique of `k + m (1 + k² + k + 1)` vertices, `m`
  the number of clauses, iff some assignment with exactly `k` true variables satisfies the
  clauses.

The vertices are described by eight numbers (`NDesc`) and the graph is defined through them, so
that a later module can prove that it is built in polynomial time from a list of descriptors; that
running time is not proved here.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### Leaves and rows -/

/-- The clause `i` of the normal form; `[]` beyond the end. -/
def clauseOf (cnf : List (List Leaf)) (i : ℕ) : List Leaf := cnf.getD i []

/-- The leaf `j` of clause `i`. -/
def leafOf (cnf : List (List Leaf)) (i j : ℕ) : Leaf := (clauseOf cnf i).getD j Leaf.dflt

/-- A product of sums: true only if all its rows are. -/
def Leaf.isPi (z : Leaf) : Bool := z.isBig && z.g.pos

/-- A sum of products: true if one of its rows is. -/
def Leaf.isSigma (z : Leaf) : Bool := z.isBig && !z.g.pos

/-- The rows of a product of sums; none for another leaf. -/
def Leaf.piRows (z : Leaf) : List (List Lit) := bif z.isPi then z.g.lits else []

/-- Row `r` of a leaf. -/
def Leaf.rowOf (z : Leaf) (r : ℕ) : List Lit := z.g.lits.getD r []

/-- The row `r` can be selected for the leaf: it is the row of a sum of products, or `r = 0` for
another leaf, which then has no empty row. -/
def Leaf.selRowOK (z : Leaf) (r : ℕ) : Bool :=
  bif z.isBig then
    (bif z.isSigma then decide (r < z.g.lits.length)
    else decide (r = 0) && !(z.g.lits.any fun ρ => decide (ρ.length = 0)))
  else decide (r = 0)

/-- The variables that the selected leaf, or its selected row, needs to be true: the variables of
its positive literals; none for a product of sums, which needs no variable to be true. -/
def Leaf.reqs (z : Leaf) (r : ℕ) : List ℕ :=
  bif z.isBig then
    (bif z.isSigma then (z.rowOf r).filter (fun l => l.pos) |>.map Lit.v else [])
  else bif z.l.pos then [z.l.v] else []

/-- The sets of variables that make the selected leaf, or its selected row, false when all of
them are true: the variable of a negative literal; those of the negative literals of a selected
row, one each; and the variables of each row of a product of sums that has no positive literal. -/
def Leaf.negSets (z : Leaf) (r : ℕ) : List (List ℕ) :=
  bif z.isBig then
    (bif z.isSigma then
      ((z.rowOf r).filter fun l => !l.pos).map fun l => [l.v]
    else z.piRows |>.filter (fun ρ => ρ.all fun l => !l.pos) |>.map (List.map Lit.v))
  else bif z.l.pos then [] else [[z.l.v]]

theorem Leaf.isPi_eq_true (z : Leaf) : z.isPi = true ↔ z.isBig = true ∧ z.g.pos = true := by
  simp [Leaf.isPi, Bool.and_eq_true]

theorem Leaf.isSigma_eq_true (z : Leaf) : z.isSigma = true ↔ z.isBig = true ∧ z.g.pos = false :=
  by simp [Leaf.isSigma, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]

theorem Leaf.isPi_or_isSigma_or_lit (z : Leaf) :
    z.isPi = true ∨ z.isSigma = true ∨ z.isBig = false := by
  by_cases h : z.isBig = true
  · cases hp : z.g.pos
    · exact Or.inr (Or.inl ((Leaf.isSigma_eq_true z).2 ⟨h, hp⟩))
    · exact Or.inl ((Leaf.isPi_eq_true z).2 ⟨h, hp⟩)
  · exact Or.inr (Or.inr (Bool.eq_false_iff.2 h))

theorem Leaf.piRows_of_isPi {z : Leaf} (h : z.isPi = true) : z.piRows = z.g.lits := by
  simp [Leaf.piRows, h]

theorem Leaf.piRows_of_not_isPi {z : Leaf} (h : z.isPi = false) : z.piRows = [] := by
  simp [Leaf.piRows, h]

theorem Leaf.rowOf_mem (z : Leaf) {r : ℕ} (hr : r < z.g.lits.length) : z.rowOf r ∈ z.g.lits :=
  List.mem_of_getD z.g.lits [] hr

/-! ### The values of the leaves -/

/-- A list has no true value iff all its values are false. -/
theorem list_any_eq_false {α : Type} {f : α → Bool} {l : List α} :
    l.any f = false ↔ ∀ a ∈ l, f a = false := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · by_contra hc
    cases hf : f a with
    | false => exact hc hf
    | true =>
      have : l.any f = true := List.any_eq_true.2 ⟨a, ha, hf⟩
      rw [this] at h
      exact Bool.noConfusion h
  · cases hh : l.any f with
    | true =>
      obtain ⟨a, ha, hfa⟩ := List.any_eq_true.1 hh
      rw [h a ha] at hfa
      exact Bool.noConfusion hfa
    | false => rfl

theorem Leaf.eval_of_lit {x : ℕ → Bool} {z : Leaf} (h : z.isBig = false) :
    z.eval x = z.l.eval x := by simp [Leaf.eval, h]

/-- A product of sums is the conjunction of its rows. -/
theorem Leaf.eval_of_isPi {x : ℕ → Bool} {z : Leaf} (h : z.isPi = true) :
    z.eval x = z.g.lits.all fun ρ => ρ.any (Lit.eval x) := by
  have hb := ((Leaf.isPi_eq_true z).1 h).1
  have hp := ((Leaf.isPi_eq_true z).1 h).2
  simp [Leaf.eval, hb, Big.eval, hp]

/-- A sum of products is the disjunction of its rows. -/
theorem Leaf.eval_of_isSigma {x : ℕ → Bool} {z : Leaf} (h : z.isSigma = true) :
    z.eval x = z.g.lits.any fun ρ => ρ.all (Lit.eval x) := by
  have hb := ((Leaf.isSigma_eq_true z).1 h).1
  have hp := ((Leaf.isSigma_eq_true z).1 h).2
  simp [Leaf.eval, hb, Big.eval, hp]

theorem Leaf.isSigma_eq_false_of_isPi {z : Leaf} (h : z.isPi = true) : z.isSigma = false := by
  simp [Leaf.isSigma, ((Leaf.isPi_eq_true z).1 h).2]

theorem Leaf.isPi_eq_false_of_isSigma {z : Leaf} (h : z.isSigma = true) : z.isPi = false := by
  simp [Leaf.isPi, ((Leaf.isSigma_eq_true z).1 h).2]

/-- A literal leaf has the value of its literal. -/
theorem Leaf.eval_lit_eq_true {x : ℕ → Bool} {z : Leaf} (h : z.isBig = false)
    (hv : x z.l.v = z.l.pos) : z.eval x = true := by
  rw [Leaf.eval_of_lit h, Lit.eval, hv]
  exact beq_self_eq_true z.l.pos

theorem Leaf.eval_lit_pos {x : ℕ → Bool} {z : Leaf} (h : z.isBig = false) (hp : z.l.pos = true)
    (hv : x z.l.v = true) : z.eval x = true := Leaf.eval_lit_eq_true h (by rw [hv, hp])

theorem Leaf.eval_lit_neg {x : ℕ → Bool} {z : Leaf} (h : z.isBig = false) (hp : z.l.pos = false)
    (hv : x z.l.v = false) : z.eval x = true := Leaf.eval_lit_eq_true h (by rw [hv, hp])

theorem Leaf.eval_pos_of_lit {x : ℕ → Bool} {z : Leaf} (h : z.isBig = false)
    (hz : z.eval x = true) : x z.l.v = z.l.pos := by
  rw [Leaf.eval_of_lit h, Lit.eval] at hz
  exact eq_of_beq hz

/-- A sum of products with a true row is true. -/
theorem Leaf.eval_sigma_of_row {x : ℕ → Bool} {z : Leaf} (h : z.isSigma = true) {r : ℕ}
    (hr : r < z.g.lits.length) (hrow : (z.rowOf r).all (Lit.eval x) = true) : z.eval x = true := by
  rw [Leaf.eval_of_isSigma h, List.any_eq_true]
  exact ⟨z.rowOf r, Leaf.rowOf_mem z hr, hrow⟩

/-- A product of sums with all rows true is true. -/
theorem Leaf.eval_pi_of_rows {x : ℕ → Bool} {z : Leaf} (h : z.isPi = true)
    (hrows : ∀ ρ ∈ z.g.lits, ρ.any (Lit.eval x) = true) : z.eval x = true := by
  rw [Leaf.eval_of_isPi h, List.all_eq_true]
  exact hrows

/-- A true product of sums has all its rows true. -/
theorem Leaf.rows_true_of_eval_isPi {x : ℕ → Bool} {z : Leaf} (h : z.isPi = true)
    (hz : z.eval x = true) {ρ : List Lit} (hρ : ρ ∈ z.g.lits) : ρ.any (Lit.eval x) = true := by
  have hall := hz
  rw [Leaf.eval_of_isPi h, List.all_eq_true] at hall
  exact hall ρ hρ

/-- A true sum of products has a true row. -/
theorem Leaf.exists_row_of_eval_isSigma {x : ℕ → Bool} {z : Leaf} (h : z.isSigma = true)
    (hz : z.eval x = true) : ∃ r, r < z.g.lits.length ∧ (z.rowOf r).all (Lit.eval x) = true := by
  rw [Leaf.eval_of_isSigma h, List.any_eq_true] at hz
  obtain ⟨ρ, hmem, hall⟩ := hz
  obtain ⟨r, hr, hρ⟩ := List.exists_getD_of_mem [] hmem
  exact ⟨r, hr, by have : z.rowOf r = ρ := hρ; rw [this]; exact hall⟩

/-- A true leaf has no empty row. -/
theorem Leaf.no_empty_row_of_eval_isPi {x : ℕ → Bool} {z : Leaf} (h : z.isPi = true)
    (hz : z.eval x = true) {ρ : List Lit} (hρ : ρ ∈ z.g.lits) : ρ ≠ [] := by
  intro he
  rw [he] at hρ
  have := Leaf.rows_true_of_eval_isPi h hz hρ
  simp at this

/-! ### Good selections -/

/-- The selection `r` is good for `z` under `x`: it can be selected, the leaf is true, and for a
sum of products the row is. -/
def Leaf.GoodSel (x : ℕ → Bool) (z : Leaf) (r : ℕ) : Prop :=
  z.selRowOK r = true ∧ z.eval x = true ∧ (z.isSigma = true → (z.rowOf r).all (Lit.eval x) = true)

namespace Leaf

theorem GoodSel.row_all {x : ℕ → Bool} {z : Leaf} {r : ℕ} (h : z.GoodSel x r)
    (hs : z.isSigma = true) : (z.rowOf r).all (Lit.eval x) = true := h.2.2 hs

theorem GoodSel.reqs_big {x : ℕ → Bool} {z : Leaf} {r : ℕ} (h : z.GoodSel x r) {a : ℕ}
    (hb : z.isBig = true) (ha : a ∈ z.reqs r) : x a = true := by
  have hs : z.isSigma = true := by
    by_contra hs
    have hs' : z.isSigma = false := Bool.eq_false_iff.2 hs
    unfold Leaf.reqs at ha
    simp only [hb, hs', Bool.cond_false] at ha
    cases ha
  unfold Leaf.reqs at ha
  simp only [hb, hs, Bool.cond_true] at ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  have hlp : l.pos = true := (List.mem_filter.1 hl).2
  have hlv : Lit.eval x l = true :=
    (List.all_eq_true.1 (h.2.2 hs)) l (List.mem_filter.1 hl).1
  rw [Lit.eval, hlp] at hlv
  exact eq_of_beq hlv

theorem GoodSel.reqs {x : ℕ → Bool} {z : Leaf} {r : ℕ} (h : z.GoodSel x r) {a : ℕ}
    (ha : a ∈ z.reqs r) : x a = true := by
  unfold Leaf.reqs at ha
  by_cases hb : z.isBig = true
  · exact Leaf.GoodSel.reqs_big h hb ha
  · simp only [hb, Bool.cond_false] at ha
    have hb' : z.isBig = false := Bool.eq_false_iff.2 hb
    by_cases hp : z.l.pos = true
    · rw [hp] at ha
      have : a = z.l.v := List.mem_singleton.1 ha
      rw [this]
      rw [Leaf.eval_pos_of_lit hb' h.2.1]
      exact hp
    · have : z.l.pos = false := Bool.eq_false_iff.2 hp
      rw [this] at ha
      cases ha

theorem GoodSel.negSets {x : ℕ → Bool} {z : Leaf} {r : ℕ} (h : z.GoodSel x r) {N : List ℕ}
    (hN : N ∈ z.negSets r) : ∃ a ∈ N, x a = false := by
  unfold Leaf.negSets at hN
  by_cases hb : z.isBig = true
  · rw [hb] at hN
    simp only [Bool.cond_true] at hN
    by_cases hs : z.isSigma = true
    · rw [hs] at hN
      simp only [Bool.cond_true] at hN
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hN
      have hln : l.pos = false := by
        simpa using (List.mem_filter.1 hl).2
      have hlv : Lit.eval x l = true :=
        (List.all_eq_true.1 (h.2.2 hs)) l (List.mem_filter.1 hl).1
      rw [Lit.eval, hln] at hlv
      exact ⟨l.v, List.mem_singleton.2 rfl, eq_of_beq hlv⟩
    · have hs' : z.isSigma = false := Bool.eq_false_iff.2 hs
      rw [hs'] at hN
      simp only [Bool.cond_false] at hN
      have hpi : z.isPi = true := by
        rcases Leaf.isPi_or_isSigma_or_lit z with hpi | hs2 | hl
        · exact hpi
        · exact absurd hs2 hs
        · rw [hl] at hb
          exact Bool.noConfusion hb
      obtain ⟨ρ, hρ1, rfl⟩ := List.mem_map.1 hN
      rw [Leaf.piRows_of_isPi hpi] at hρ1
      have hρ2 : ρ ∈ z.g.lits := (List.mem_filter.1 hρ1).1
      obtain ⟨l, hl, hlv⟩ :=
        List.any_eq_true.1 (Leaf.rows_true_of_eval_isPi hpi h.2.1 hρ2)
      have hln : l.pos = false := by
        have := (List.all_eq_true.1 (List.mem_filter.1 hρ1).2) l hl
        simpa using this
      rw [Lit.eval, hln] at hlv
      exact ⟨l.v, List.mem_map.2 ⟨l, hl, rfl⟩, eq_of_beq hlv⟩
  · simp only [hb, Bool.cond_false] at hN
    have hb' : z.isBig = false := Bool.eq_false_iff.2 hb
    by_cases hp : z.l.pos = true
    · rw [hp] at hN
      cases hN
    · have hpf : z.l.pos = false := Bool.eq_false_iff.2 hp
      rw [hpf] at hN
      simp only [Bool.cond_false] at hN
      have : N = [z.l.v] := List.mem_singleton.1 hN
      subst this
      exact ⟨z.l.v, List.mem_singleton.2 rfl, by rw [Leaf.eval_pos_of_lit hb' h.2.1, hpf]⟩

end Leaf

theorem Leaf.selRowOK_lit (z : Leaf) (r : ℕ) (h : z.isBig = false) : z.selRowOK r = decide (r = 0) := by
  simp [Leaf.selRowOK, h]

theorem Leaf.selRowOK_sigma (z : Leaf) (r : ℕ) (h : z.isSigma = true) :
    z.selRowOK r = decide (r < z.g.lits.length) := by
  simp [Leaf.selRowOK, ((Leaf.isSigma_eq_true z).1 h).1, h]

theorem Leaf.selRowOK_pi (z : Leaf) (r : ℕ) (h : z.isPi = true) :
    z.selRowOK r = (decide (r = 0) && !(z.g.lits.any fun ρ => decide (ρ.length = 0))) := by
  have hs : z.isSigma = false := Leaf.isSigma_eq_false_of_isPi h
  simp [Leaf.selRowOK, ((Leaf.isPi_eq_true z).1 h).1, hs]

/-- The row `r` can be selected iff `r = 0` for a literal, `r` is a row of a sum of products,
and `r = 0` with no empty row for a product of sums. -/
theorem Leaf.selRowOK_eq_true (z : Leaf) (r : ℕ) : z.selRowOK r = true ↔
    ((z.isBig = false → r = 0) ∧ (z.isSigma = true → r < z.g.lits.length) ∧
      (z.isPi = true → r = 0 ∧ ∀ ρ ∈ z.g.lits, ρ ≠ [])) := by
  rcases Leaf.isPi_or_isSigma_or_lit z with hpi | hs | hl
  · rw [Leaf.selRowOK_pi z r hpi]
    have hsig : z.isSigma = true → r < z.g.lits.length := fun h =>
      absurd h (Bool.eq_false_iff.1 (Leaf.isSigma_eq_false_of_isPi hpi))
    have hlit : z.isBig = false → r = 0 := fun h =>
      absurd ((Leaf.isPi_eq_true z).1 hpi).1 (Bool.eq_false_iff.1 h)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := h
      have h2' := list_any_eq_false.1 h2
      refine ⟨hlit, hsig, fun _ => ⟨h1, ?_⟩⟩
      intro ρ hρ hρ0
      have hc := h2' ρ hρ
      subst hρ0
      simp at hc
    · rintro ⟨_, _, h3⟩
      obtain ⟨h1, h2⟩ := h3 hpi
      refine ⟨h1, list_any_eq_false.2 fun ρ hρ => ?_⟩
      have h4 : ¬ decide (ρ.length = 0) = true := by
        rw [decide_eq_true_iff]
        intro hc
        exact h2 ρ hρ (List.length_eq_zero_iff.1 hc)
      cases hd : decide (ρ.length = 0) with
      | true => exact absurd hd h4
      | false => rfl
  · rw [Leaf.selRowOK_sigma z r hs]
    have hpi' : z.isPi = true → r = 0 ∧ ∀ ρ ∈ z.g.lits, ρ ≠ [] := fun h =>
      absurd h (Bool.eq_false_iff.1 (Leaf.isPi_eq_false_of_isSigma hs))
    have hlit : z.isBig = false → r = 0 := fun h =>
      absurd ((Leaf.isSigma_eq_true z).1 hs).1 (Bool.eq_false_iff.1 h)
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hlit, fun _ => h, hpi'⟩, fun ⟨_, h2, _⟩ => h2 hs⟩
  · rw [Leaf.selRowOK_lit z r hl]
    have hs2 : z.isSigma = true → r < z.g.lits.length := fun h =>
      absurd ((Leaf.isSigma_eq_true z).1 h).1 (Bool.eq_false_iff.1 hl)
    have hpi2 : z.isPi = true → r = 0 ∧ ∀ ρ ∈ z.g.lits, ρ ≠ [] := fun h =>
      absurd ((Leaf.isPi_eq_true z).1 h).1 (Bool.eq_false_iff.1 hl)
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨fun _ => h, hs2, hpi2⟩, fun ⟨h1, _, _⟩ => h1 hl⟩

/-! ### Descriptors -/

/-- A vertex of the graph, as eight numbers: a tag and seven data. A slot `0` has the slot and
the variable; a selection `1` the clause, the leaf, the row and two pointers; a certificate `2`
the clause, two slots, the leaf, the row and two values; a gap `3` the clause, the gap, the leaf
and two ends. -/
structure NDesc where
  /-- The kind of the vertex. -/
  tag : ℕ
  /-- Data. -/
  c1 : ℕ
  /-- Data. -/
  c2 : ℕ
  /-- Data. -/
  c3 : ℕ
  /-- Data. -/
  c4 : ℕ
  /-- Data. -/
  c5 : ℕ
  /-- Data. -/
  c6 : ℕ
  /-- Data. -/
  c7 : ℕ

/-- The data of a descriptor. -/
def NDesc.toData (a : NDesc) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (a.tag, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6, a.c7)

theorem NDesc.toData_injective : Function.Injective NDesc.toData := by
  rintro ⟨a, b, c, d, e, f, g, h⟩ ⟨a', b', c', d', e', f', g', h'⟩ h
  simp only [NDesc.toData, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

instance : Code NDesc := Code.via NDesc.toData NDesc.toData_injective

/-- `a` lies in the gap from `lo` to `hi`: above `lo - 1` and below `hi - 1`; an end `0` is open. -/
@[reducible] def InGap (lo hi a : ℕ) : Prop := (lo = 0 ∨ lo - 1 < a) ∧ (hi = 0 ∨ a < hi - 1)

/-- Whether `a` lies in the gap from `lo` to `hi`. -/
def inGap (lo hi a : ℕ) : Bool :=
  (!decide (0 < lo) || decide (lo - 1 < a)) && (!decide (0 < hi) || decide (a < hi - 1))

theorem inGap_eq_true (lo hi a : ℕ) : inGap lo hi a = true ↔ InGap lo hi a := by
  unfold inGap InGap
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · left
        intro hc
        rw [h1] at hc
        exact absurd hc (Nat.not_lt_zero 0)
      · exact Or.inr h1
    · rcases h2 with h2 | h2
      · left
        intro hc
        rw [h2] at hc
        exact absurd hc (Nat.not_lt_zero 0)
      · exact Or.inr h2

/-- A row of positive literals, with a positive literal, and all its variables in the gap. -/
@[reducible] def HIn (ρ : List Lit) (lo hi : ℕ) : Prop :=
  (∀ l ∈ ρ, l.pos = true) ∧ (∃ l ∈ ρ, l.pos = true) ∧ ∀ l ∈ ρ, InGap lo hi l.v

/-- A row of positive literals, with a variable in each of two gaps, and all in the two. -/
@[reducible] def HBetween (ρ : List Lit) (lo hi lo' hi' : ℕ) : Prop :=
  (∀ l ∈ ρ, l.pos = true) ∧ (∃ l ∈ ρ, InGap lo hi l.v) ∧ (∃ l ∈ ρ, InGap lo' hi' l.v) ∧
    ∀ l ∈ ρ, InGap lo hi l.v ∨ InGap lo' hi' l.v

/-- A row with all its positive variables in the gap `(lo, hi)` and all its negative literals on
`v`, with a positive literal and a negative one: false when `v` is true and every variable of the
gap is false. -/
@[reducible] def CRow (ρ : List Lit) (lo hi v : ℕ) : Prop :=
  (∀ l ∈ ρ, l.pos = true → InGap lo hi l.v) ∧ (∀ l ∈ ρ, l.pos = false → l.v = v) ∧
    (∃ l ∈ ρ, l.pos = true) ∧ ∃ l ∈ ρ, l.pos = false ∧ l.v = v

/-- A row of positive literals, with a positive literal, and all its variables in the gap. -/
def hInD (ρ : List Lit) (lo hi : ℕ) : Bool :=
  (ρ.all fun l => l.pos) && (ρ.any fun l => l.pos) && (ρ.all fun l => inGap lo hi l.v)

/-- A row of positive literals, with a variable in each of two gaps, and all in the two. -/
def hBetweenD (ρ : List Lit) (lo hi lo' hi' : ℕ) : Bool :=
  (ρ.all fun l => l.pos) && (ρ.any fun l => inGap lo hi l.v) && (ρ.any fun l => inGap lo' hi' l.v) &&
    (ρ.all fun l => inGap lo hi l.v || inGap lo' hi' l.v)

/-- A row with all its positive variables in the gap and all its negative literals on `v`. -/
def cRowD (ρ : List Lit) (lo hi v : ℕ) : Bool :=
  (ρ.all fun l => !l.pos || inGap lo hi l.v) && (ρ.all fun l => l.pos || decide (l.v = v)) &&
    (ρ.any fun l => l.pos) && (ρ.any fun l => !l.pos && decide (l.v = v))

theorem hInD_eq_true {ρ : List Lit} {lo hi : ℕ} : hInD ρ lo hi = true ↔ HIn ρ lo hi := by
  unfold hInD HIn
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, inGap_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨l, hl, hlp⟩ := h2
    exact ⟨h1, ⟨l, hl, hlp⟩, h3⟩
  · rintro ⟨h1, ⟨l, hl, hlp⟩, h3⟩
    exact ⟨⟨h1, ⟨l, hl, hlp⟩⟩, h3⟩

theorem hBetweenD_eq_true {ρ : List Lit} {lo hi lo' hi' : ℕ} :
    hBetweenD ρ lo hi lo' hi' = true ↔ HBetween ρ lo hi lo' hi' := by
  unfold hBetweenD HBetween
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, inGap_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨l, hl, hli⟩ := h2
    obtain ⟨l', hl', hli'⟩ := h3
    exact ⟨h1, ⟨l, hl, hli⟩, ⟨l', hl', hli'⟩, h4⟩
  · rintro ⟨h1, ⟨l, hl, hli⟩, ⟨l', hl', hli'⟩, h4⟩
    exact ⟨⟨⟨h1, ⟨l, hl, hli⟩⟩, ⟨l', hl', hli'⟩⟩, h4⟩

theorem cRowD_eq_true {ρ : List Lit} {lo hi v : ℕ} : cRowD ρ lo hi v = true ↔ CRow ρ lo hi v := by
  unfold cRowD CRow
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, inGap_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨l', hl', hlp'⟩⟩, ⟨l, hl, hln, hlv⟩⟩
    refine ⟨fun l₀ hl₀ hp => (h1 l₀ hl₀).resolve_left fun h => Bool.noConfusion (hp.symm.trans h),
      ?_, ⟨l', hl', hlp'⟩, ⟨l, hl, hln, hlv⟩⟩
    intro l₀ hl₀ hn
    have hv := (h2 l₀ hl₀).resolve_left fun h => Bool.noConfusion (hn.symm.trans h)
    exact hv
  · rintro ⟨h1, h2, ⟨l', hl', hlp'⟩, ⟨l, hl, hln, hlv⟩⟩
    refine ⟨⟨⟨fun l₀ hl₀ => ?_, fun l₀ hl₀ => ?_⟩, ⟨l', hl', by simpa using hlp'⟩⟩,
      ⟨l, hl, by simpa using hln, by simp [hlv]⟩⟩
    · by_cases hp : l₀.pos = true
      · exact Or.inr (h1 l₀ hl₀ hp)
      · exact Or.inl (Bool.eq_false_iff.2 hp)
    · by_cases hn : l₀.pos = false
      · exact Or.inr (h2 l₀ hl₀ hn)
      · exact Or.inl (by cases hb : l₀.pos; exact absurd hb hn; rfl)

/-! ### The rows of a leaf -/

/-- The required variable `t` of the selection `(i, j, r)`. -/
def reqAt (cnf : List (List Leaf)) (i j r t : ℕ) : ℕ := ((leafOf cnf i j).reqs r).getD t 0

/-- Some row of the leaf `(i, j)` is of the third kind for the gap `(lo, hi)` and `v`. -/
def cRowAny (cnf : List (List Leaf)) (i j lo hi v : ℕ) : Bool :=
  (leafOf cnf i j).piRows.any fun ρ => cRowD ρ lo hi v

/-- Some row of the leaf `(i, j)` is of the second kind for the gap `(lo, hi)`. -/
def hInAny (cnf : List (List Leaf)) (i j lo hi : ℕ) : Bool :=
  (leafOf cnf i j).piRows.any fun ρ => hInD ρ lo hi

/-- Some row of the leaf `(i, j)` is of the second kind for the gaps `(lo, hi)` and `(lo', hi')`. -/
def hBetweenAny (cnf : List (List Leaf)) (i j lo hi lo' hi' : ℕ) : Bool :=
  (leafOf cnf i j).piRows.any fun ρ => hBetweenD ρ lo hi lo' hi'

theorem cRowAny_eq_true (cnf : List (List Leaf)) (i j lo hi v : ℕ) :
    cRowAny cnf i j lo hi v = true ↔ ∃ ρ ∈ (leafOf cnf i j).piRows, CRow ρ lo hi v := by
  unfold cRowAny
  simp only [List.any_eq_true, cRowD_eq_true]

theorem hInAny_eq_true (cnf : List (List Leaf)) (i j lo hi : ℕ) :
    hInAny cnf i j lo hi = true ↔ ∃ ρ ∈ (leafOf cnf i j).piRows, HIn ρ lo hi := by
  unfold hInAny
  simp only [List.any_eq_true, hInD_eq_true]

theorem hBetweenAny_eq_true (cnf : List (List Leaf)) (i j lo hi lo' hi' : ℕ) :
    hBetweenAny cnf i j lo hi lo' hi' = true ↔
      ∃ ρ ∈ (leafOf cnf i j).piRows, HBetween ρ lo hi lo' hi' := by
  unfold hBetweenAny
  simp only [List.any_eq_true, hBetweenD_eq_true]

/-! ### Decided propositions -/

theorem decide_and' (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∧ q) = (decide p && decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem decide_or' (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem decide_imp' (p q : Prop) [Decidable p] [Decidable q] :
    decide (p → q) = (!decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem decide_iff' (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ↔ q) = (decide p == decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem decide_ne' (a b : ℕ) : decide (a ≠ b) = !decide (a = b) := by
  by_cases h : a = b <;> simp [h]

/-! ### Adjacency -/

/-- Adjacency of the slots `(s, u)` and `(s', u')`: different slots, in increasing order. -/
@[reducible] def slotSlotP (s u s' u' : ℕ) : Prop := (s < s' ∧ u < u') ∨ (s' < s ∧ u' < u)

/-- Whether two slots are adjacent. -/
def slotSlotD (s u s' u' : ℕ) : Bool := decide (slotSlotP s u s' u')

theorem slotSlotD_eq_true (s u s' u' : ℕ) : slotSlotD s u s' u' = true ↔ slotSlotP s u s' u' :=
  decide_eq_true_iff

/-- Adjacency of the slot `(t, v)` and the selection `(i, j, r, p₁, p₂)`: a pointer to the slot
holds a required variable. -/
@[reducible] def slotSelP (cnf : List (List Leaf)) (t v i j r p1 p2 : ℕ) : Prop :=
  (p1 = t + 1 → v = reqAt cnf i j r 0) ∧ (p2 = t + 1 → v = reqAt cnf i j r 1)

/-- Whether a slot and a selection are adjacent. -/
def slotSelD (cnf : List (List Leaf)) (t v i j r p1 p2 : ℕ) : Bool :=
  decide (slotSelP cnf t v i j r p1 p2)

theorem slotSelD_eq_true (cnf : List (List Leaf)) (t v i j r p1 p2 : ℕ) :
    slotSelD cnf t v i j r p1 p2 = true ↔ slotSelP cnf t v i j r p1 p2 := decide_eq_true_iff

/-- Adjacency of the slot `(t, v)` and the certificate `(i, s, s', j, r, u, u')`: the slot is one
of the two only if it holds that value. -/
@[reducible] def slotNegP (t v s s' u u' : ℕ) : Prop := (t = s → v = u) ∧ (t = s' → v = u')

/-- Whether a slot and a certificate are adjacent. -/
def slotNegD (t v s s' u u' : ℕ) : Bool := decide (slotNegP t v s s' u u')

theorem slotNegD_eq_true (t v s s' u u' : ℕ) :
    slotNegD t v s s' u u' = true ↔ slotNegP t v s s' u u' := decide_eq_true_iff

/-- A slot at an end of a gap holds that end. -/
@[reducible] def slotGapP (k t v g lo hi : ℕ) : Prop :=
  (0 < g → t + 1 = g → v + 1 = lo) ∧ (g < k → t = g → v + 1 = hi)

/-- Adjacency of the slot `(t, v)` and the gap `(i, g, j, lo, hi)`: a slot at an end of the gap
holds that end, and no row `x_a ∨ ¬x_v` of the leaf has `a` in the gap. -/
def slotGapD (k : ℕ) (cnf : List (List Leaf)) (t v i g j lo hi : ℕ) : Bool :=
  decide (slotGapP k t v g lo hi) && !cRowAny cnf i j lo hi v

theorem slotGapD_eq_true (k : ℕ) (cnf : List (List Leaf)) (t v i g j lo hi : ℕ) :
    slotGapD k cnf t v i g j lo hi = true ↔
      (slotGapP k t v g lo hi ∧ ¬ ∃ ρ ∈ (leafOf cnf i j).piRows, CRow ρ lo hi v) := by
  unfold slotGapD
  simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    ← cRowAny_eq_true]

/-- Adjacency of the selection `(i, j, r)` and the certificate `(i', s, s', j', r', u, u')`: the
same leaf and row in the same clause. -/
@[reducible] def selNegP (i j r i' j' r' : ℕ) : Prop := i = i' → j = j' ∧ r = r'

/-- Whether a selection and a certificate are adjacent. -/
def selNegD (i j r i' j' r' : ℕ) : Bool := decide (selNegP i j r i' j' r')

theorem selNegD_eq_true (i j r i' j' r' : ℕ) :
    selNegD i j r i' j' r' = true ↔ selNegP i j r i' j' r' := decide_eq_true_iff

/-- Adjacency of the selection `(i, j, r)` and the gap `(i', g, j')`: the same leaf in the same
clause. -/
@[reducible] def selGapP (i j i' j' : ℕ) : Prop := i = i' → j = j'

/-- Whether a selection and a gap are adjacent. -/
def selGapD (i j i' j' : ℕ) : Bool := decide (selGapP i j i' j')

theorem selGapD_eq_true (i j i' j' : ℕ) :
    selGapD i j i' j' = true ↔ selGapP i j i' j' := decide_eq_true_iff

/-- Adjacency of the gaps `(i, g, j, lo, hi)` and `(i', g', j', lo', hi')`: in one clause with
different gaps they select the same leaf, and no row of positive literals of either leaf spans the
two gaps. -/
@[reducible] def gapGapP (cnf : List (List Leaf)) (i g j lo hi i' g' j' lo' hi' : ℕ) : Prop :=
  ((i = i' ∧ g ≠ g') → j = j') ∧
    ((i = i' ∧ g ≠ g') →
      hBetweenAny cnf i j lo hi lo' hi' = false ∧ hBetweenAny cnf i' j' lo hi lo' hi' = false)

/-- Whether two gaps are adjacent. -/
def gapGapD (cnf : List (List Leaf)) (i g j lo hi i' g' j' lo' hi' : ℕ) : Bool :=
  decide (gapGapP cnf i g j lo hi i' g' j' lo' hi')

theorem gapGapD_eq_true (cnf : List (List Leaf)) (i g j lo hi i' g' j' lo' hi' : ℕ) :
    gapGapD cnf i g j lo hi i' g' j' lo' hi' = true ↔ gapGapP cnf i g j lo hi i' g' j' lo' hi' :=
  decide_eq_true_iff

theorem bool_eq_false_iff (b : Bool) : b = false ↔ ¬ b = true := by
  cases b <;> simp

theorem gapGapD_eq_true' (cnf : List (List Leaf)) (i g j lo hi i' g' j' lo' hi' : ℕ) :
    gapGapD cnf i g j lo hi i' g' j' lo' hi' = true ↔
      ((i = i' ∧ g ≠ g') → j = j' ∧ (¬ ∃ ρ ∈ (leafOf cnf i j).piRows, HBetween ρ lo hi lo' hi') ∧
        (¬ ∃ ρ ∈ (leafOf cnf i' j').piRows, HBetween ρ lo hi lo' hi')) := by
  have hA : hBetweenAny cnf i j lo hi lo' hi' = false ↔
      ¬ ∃ ρ ∈ (leafOf cnf i j).piRows, HBetween ρ lo hi lo' hi' :=
    (bool_eq_false_iff _).trans (not_congr (hBetweenAny_eq_true cnf i j lo hi lo' hi'))
  have hB : hBetweenAny cnf i' j' lo hi lo' hi' = false ↔
      ¬ ∃ ρ ∈ (leafOf cnf i' j').piRows, HBetween ρ lo hi lo' hi' :=
    (bool_eq_false_iff _).trans (not_congr (hBetweenAny_eq_true cnf i' j' lo hi lo' hi'))
  rw [gapGapD_eq_true]
  unfold gapGapP
  simp only [hA, hB]
  constructor
  · rintro ⟨h1, h2⟩ hc
    obtain ⟨h5, h6⟩ := h2 hc
    exact ⟨h1 hc, h5, h6⟩
  · intro h
    exact ⟨fun hc => (h hc).1, fun hc => ⟨(h hc).2.1, (h hc).2.2⟩⟩

/-- Slot adjacency is symmetric. -/
theorem slotSlotD_symm (s u s' u' : ℕ) : slotSlotD s u s' u' = slotSlotD s' u' s u := by
  unfold slotSlotD slotSlotP
  simp only [or_comm]

/-- The two gaps of `hBetweenD` can be exchanged. -/
theorem hBetweenD_symm (ρ : List Lit) (lo hi lo' hi' : ℕ) :
    hBetweenD ρ lo hi lo' hi' = hBetweenD ρ lo' hi' lo hi := by
  refine Bool.eq_iff_iff.2 ?_
  rw [hBetweenD_eq_true, hBetweenD_eq_true]
  constructor
  · rintro ⟨h1, ⟨l, hl, hli⟩, ⟨l', hl', hli'⟩, h4⟩
    exact ⟨h1, ⟨l', hl', hli'⟩, ⟨l, hl, hli⟩, fun l₀ hl₀ => (h4 l₀ hl₀).symm⟩
  · rintro ⟨h1, ⟨l, hl, hli⟩, ⟨l', hl', hli'⟩, h4⟩
    exact ⟨h1, ⟨l', hl', hli'⟩, ⟨l, hl, hli⟩, fun l₀ hl₀ => (h4 l₀ hl₀).symm⟩

/-- The two gaps of `hBetweenAny` can be exchanged. -/
theorem hBetweenAny_symm (cnf : List (List Leaf)) (i j lo hi lo' hi' : ℕ) :
    hBetweenAny cnf i j lo hi lo' hi' = hBetweenAny cnf i j lo' hi' lo hi := by
  unfold hBetweenAny
  simp only [hBetweenD_symm]

/-- Gap adjacency is symmetric. -/
theorem gapGapD_symm (cnf : List (List Leaf)) (i g j lo hi i' g' j' lo' hi' : ℕ) :
    gapGapD cnf i g j lo hi i' g' j' lo' hi' = gapGapD cnf i' g' j' lo' hi' i g j lo hi := by
  unfold gapGapD gapGapP
  rw [hBetweenAny_symm cnf i' j' lo' hi' lo hi, hBetweenAny_symm cnf i j lo' hi' lo hi]
  have hc : ∀ (hc : i = i' ∧ g ≠ g'), i' = i ∧ g' ≠ g := fun hc => ⟨hc.1.symm, fun e => hc.2 e.symm⟩
  have hc' : ∀ (hc : i' = i ∧ g' ≠ g), i = i' ∧ g ≠ g' := fun hc => ⟨hc.1.symm, fun e => hc.2 e.symm⟩
  have key : (((i = i' ∧ g ≠ g') → j = j') ∧
        ((i = i' ∧ g ≠ g') →
          hBetweenAny cnf i j lo hi lo' hi' = false ∧ hBetweenAny cnf i' j' lo hi lo' hi' = false)) =
      (((i' = i ∧ g' ≠ g) → j' = j) ∧
        ((i' = i ∧ g' ≠ g) →
          hBetweenAny cnf i' j' lo hi lo' hi' = false ∧ hBetweenAny cnf i j lo hi lo' hi' = false)) :=
    propext ⟨fun ⟨h1, h2⟩ => ⟨fun h' => (h1 (hc' h')).symm, fun h' => (h2 (hc' h')).symm⟩,
      fun ⟨h1, h2⟩ => ⟨fun h' => (h1 (hc h')).symm, fun h' => (h2 (hc h')).symm⟩⟩
  simp only [key]

/-! ### Valid vertices -/

/-- A selection vertex `(i, j, r, p₁, p₂)` is valid: its leaf exists, its row can be selected,
and each required variable has a pointer: the first pointer is nonzero if there is a first
required variable, the second if there is a second. -/
@[reducible] def selValidP (cnf : List (List Leaf)) (i j r p1 p2 : ℕ) : Prop :=
  j < (clauseOf cnf i).length ∧ (leafOf cnf i j).selRowOK r = true ∧
    (0 < ((leafOf cnf i j).reqs r).length → p1 ≠ 0) ∧ (1 < ((leafOf cnf i j).reqs r).length → p2 ≠ 0)

/-- Whether a selection vertex is valid. -/
def selValidD (cnf : List (List Leaf)) (i j r p1 p2 : ℕ) : Bool := decide (selValidP cnf i j r p1 p2)

theorem selValidD_eq_true (cnf : List (List Leaf)) (i j r p1 p2 : ℕ) :
    selValidD cnf i j r p1 p2 = true ↔ selValidP cnf i j r p1 p2 := decide_eq_true_iff

/-- A certificate vertex `(i, s, s', j, r, u, u')` is valid: its leaf exists, its row can be
selected, and no set of variables that falsifies it lies within the two values. -/
@[reducible] def negValidP (cnf : List (List Leaf)) (i j r u u' : ℕ) : Prop :=
  j < (clauseOf cnf i).length ∧ (leafOf cnf i j).selRowOK r = true ∧
    ∀ N ∈ (leafOf cnf i j).negSets r, ¬ ∀ a ∈ N, a = u ∨ a = u'

/-- Whether a certificate vertex is valid. -/
def negValidD (cnf : List (List Leaf)) (i _s _s' j r u u' : ℕ) : Bool :=
  decide (j < (clauseOf cnf i).length) && (leafOf cnf i j).selRowOK r &&
  ((leafOf cnf i j).negSets r).all fun N => !(N.all fun a => decide (a = u) || decide (a = u'))

theorem negValidD_eq_true (cnf : List (List Leaf)) (i s s' j r u u' : ℕ) :
    negValidD cnf i s s' j r u u' = true ↔ negValidP cnf i j r u u' := by
  unfold negValidD negValidP
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun N hN hc => ?_⟩
    have ht : (N.all fun a => decide (a = u) || decide (a = u')) = true :=
      List.all_eq_true.2 fun a ha => by
        rcases hc a ha with hc2 | hc2 <;> simp [hc2]
    rw [h3 N hN] at ht
    exact Bool.noConfusion ht
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun N hN => ?_⟩
    have ht : ¬ (N.all fun a => decide (a = u) || decide (a = u')) = true := fun ht =>
      h3 N hN fun a ha => by
        have := (List.all_eq_true.1 ht) a ha
        simpa using this
    cases hb : (N.all fun a => decide (a = u) || decide (a = u')) with
    | true => exact absurd hb ht
    | false => rfl

/-- The lower end of a gap vertex is open exactly for the first gap and its upper end for the
last. -/
@[reducible] def gapEndsP (k g lo hi : ℕ) : Prop := (g = 0 ↔ lo = 0) ∧ (g = k ↔ hi = 0)

/-- A gap vertex `(i, g, j, lo, hi)` is valid: its leaf exists, its ends are open as they should
be, and no row of positive literals lies in it. -/
@[reducible] def gapValidP (k : ℕ) (cnf : List (List Leaf)) (i g j lo hi : ℕ) : Prop :=
  j < (clauseOf cnf i).length ∧ gapEndsP k g lo hi ∧ ¬ ∃ ρ ∈ (leafOf cnf i j).piRows, HIn ρ lo hi

/-- Whether a gap vertex is valid. -/
def gapValidD (k : ℕ) (cnf : List (List Leaf)) (i g j lo hi : ℕ) : Bool :=
  (decide (j < (clauseOf cnf i).length) && decide (gapEndsP k g lo hi)) && !hInAny cnf i j lo hi

theorem gapValidD_eq_true (k : ℕ) (cnf : List (List Leaf)) (i g j lo hi : ℕ) :
    gapValidD k cnf i g j lo hi = true ↔ gapValidP k cnf i g j lo hi := by
  unfold gapValidD gapValidP
  simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    ← hInAny_eq_true, and_assoc]

/-! ### The adjacency of two descriptors -/

/-- Adjacency of descriptors of different kinds, the first of the smaller tag. -/
def adj0D (k : ℕ) (cnf : List (List Leaf)) (a b : NDesc) : Bool :=
  bif decide (a.tag = 0) then
    bif decide (b.tag = 1) then slotSelD cnf a.c1 a.c2 b.c1 b.c2 b.c3 b.c4 b.c5
    else bif decide (b.tag = 2) then slotNegD a.c1 a.c2 b.c2 b.c3 b.c6 b.c7
    else slotGapD k cnf a.c1 a.c2 b.c1 b.c2 b.c3 b.c4 b.c5
  else bif decide (a.tag = 1) then
    bif decide (b.tag = 2) then selNegD a.c1 a.c2 a.c3 b.c1 b.c4 b.c5
    else selGapD a.c1 a.c2 b.c1 b.c3
  else true

/-- Adjacency of descriptors of the same kind: slots are adjacent in increasing order; two
selections, or two certificates, are adjacent only on different levels; two gaps only on different
gaps, and then as above. -/
def adjEqD (cnf : List (List Leaf)) (a b : NDesc) : Bool :=
  bif decide (a.tag = 0) then slotSlotD a.c1 a.c2 b.c1 b.c2
  else bif decide (a.tag = 1) then decide (a.c1 ≠ b.c1)
  else bif decide (a.tag = 3) then
    (decide (a.c1 ≠ b.c1 ∨ a.c2 ≠ b.c2) &&
      gapGapD cnf a.c1 a.c2 a.c3 a.c4 a.c5 b.c1 b.c2 b.c3 b.c4 b.c5)
  else decide (a.c1 ≠ b.c1 ∨ (a.c2 ≠ b.c2 ∨ a.c3 ≠ b.c3))

/-- Adjacency of two descriptors: of different kinds by the smaller tag, of the same kind alike. -/
def adjD (k : ℕ) (cnf : List (List Leaf)) (a b : NDesc) : Bool :=
  bif decide (a.tag < b.tag) then adj0D k cnf a b
  else bif decide (b.tag < a.tag) then adj0D k cnf b a
  else adjEqD cnf a b

/-- Adjacency of descriptors of the same kind is symmetric. -/
theorem adjEqD_symm (cnf : List (List Leaf)) {a b : NDesc} (hab : a.tag = b.tag) :
    adjEqD cnf a b = adjEqD cnf b a := by
  unfold adjEqD
  simp only [hab]
  by_cases h0 : b.tag = 0
  · simp only [decide_eq_true h0, Bool.cond_true, slotSlotD_symm]
  · by_cases h1 : b.tag = 1
    · simp only [decide_eq_false h0, Bool.cond_false, decide_eq_true h1, Bool.cond_true]
      simp [ne_comm]
    · by_cases h3 : b.tag = 3
      · simp only [decide_eq_false h0, decide_eq_false h1, Bool.cond_false, decide_eq_true h3,
        Bool.cond_true, gapGapD_symm, ne_comm]
      · simp only [decide_eq_false h0, decide_eq_false h1, decide_eq_false h3, Bool.cond_false]
        simp [ne_comm]

/-- Adjacency is symmetric. -/
theorem adjD_symm (k : ℕ) (cnf : List (List Leaf)) (a b : NDesc) :
    adjD k cnf a b = adjD k cnf b a := by
  unfold adjD
  by_cases h1 : a.tag < b.tag
  · have h2 : ¬ b.tag < a.tag := by omega
    simp only [decide_eq_true h1, Bool.cond_true, decide_eq_false h2, Bool.cond_false]
  · by_cases h2 : b.tag < a.tag
    · simp only [decide_eq_false h1, Bool.cond_false, decide_eq_true h2, Bool.cond_true]
    · have hb : a.tag = b.tag := by omega
      simp only [decide_eq_false h1, decide_eq_false h2, Bool.cond_false, adjEqD_symm cnf hb]

/-! ### The graph -/

section Graph

variable (k n m W R : ℕ) (cnf : List (List Leaf))

/-- A slot: the slot `s` holds the variable `u`. -/
structure SlotR (k n : ℕ) where
  /-- The slot. -/
  s : Fin k
  /-- The variable. -/
  u : Fin n

/-- A selection: clause `i` is made true by its leaf `j`, by row `r`, with pointers to the slots
holding the required variables; `0` is no pointer. -/
structure SelR (m W R k : ℕ) where
  /-- The clause. -/
  i : Fin m
  /-- The leaf. -/
  j : Fin W
  /-- The row. -/
  r : Fin R
  /-- A pointer to the slot holding the first required variable. -/
  p1 : Fin (k + 1)
  /-- A pointer to the slot holding the second required variable. -/
  p2 : Fin (k + 1)

/-- A certificate: the clause `i`, the slots `s` and `s'`, the leaf `j`, the row `r`, and the
values `u` and `u'` of the two slots. -/
structure NegR (m k W R n : ℕ) where
  /-- The clause. -/
  i : Fin m
  /-- The first slot. -/
  s : Fin k
  /-- The second slot. -/
  s' : Fin k
  /-- The leaf. -/
  j : Fin W
  /-- The row. -/
  r : Fin R
  /-- The value of the first slot. -/
  u : Fin n
  /-- The value of the second slot. -/
  u' : Fin n

/-- A gap: the clause `i`, the gap `g`, the leaf `j`, and the ends `lo` and `hi` of the gap, `0`
for an open end. -/
structure GapR (m k W n : ℕ) where
  /-- The clause. -/
  i : Fin m
  /-- The gap. -/
  g : Fin (k + 1)
  /-- The leaf. -/
  j : Fin W
  /-- The lower end. -/
  lo : Fin (n + 1)
  /-- The upper end. -/
  hi : Fin (n + 1)

instance : FinEnum (SlotR k n) :=
  FinEnum.ofEquiv _ ⟨fun q => (q.s, q.u), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : FinEnum (SelR m W R k) :=
  FinEnum.ofEquiv _ ⟨fun q => (q.i, q.j, q.r, q.p1, q.p2), fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

instance : FinEnum (NegR m k W R n) :=
  FinEnum.ofEquiv _ ⟨fun q => (q.i, q.s, q.s', q.j, q.r, q.u, q.u'),
    fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

instance : FinEnum (GapR m k W n) :=
  FinEnum.ofEquiv _ ⟨fun q => (q.i, q.g, q.j, q.lo, q.hi), fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- A valid selection vertex. -/
abbrev SelV (k m W R : ℕ) (cnf : List (List Leaf)) : Type :=
  {q : SelR m W R k // selValidD cnf q.i q.j q.r q.p1 q.p2 = true}

/-- A valid certificate vertex. -/
abbrev NegV (m k W R n : ℕ) (cnf : List (List Leaf)) : Type :=
  {q : NegR m k W R n // negValidD cnf q.i q.s q.s' q.j q.r q.u q.u' = true}

/-- A valid gap vertex. -/
abbrev GapV (k m W n : ℕ) (cnf : List (List Leaf)) : Type :=
  {q : GapR m k W n // gapValidD k cnf q.i q.g q.j q.lo q.hi = true}

/-- The vertices of the graph. -/
abbrev Vert (k n m W R : ℕ) (cnf : List (List Leaf)) : Type :=
  SlotR k n ⊕ SelV k m W R cnf ⊕ NegV m k W R n cnf ⊕ GapV k m W n cnf

/-- The levels of the graph: one for each slot, and for each clause a selection, a certificate
for each pair of slots, and each gap. -/
abbrev Lev (k m : ℕ) : Type := Fin k ⊕ (Fin m × (Unit ⊕ Fin k × Fin k ⊕ Fin (k + 1)))

variable {k n m W R cnf}

/-- The level of a vertex. -/
def lv (x : Vert k n m W R cnf) : Lev k m :=
  Sum.elim (fun q : SlotR k n => Sum.inl q.s)
    (Sum.elim (fun q : SelV k m W R cnf => Sum.inr (q.1.i, Sum.inl ()))
      (Sum.elim (fun q : NegV m k W R n cnf => Sum.inr (q.1.i, Sum.inr (Sum.inl (q.1.s, q.1.s'))))
        (fun q : GapV k m W n cnf => Sum.inr (q.1.i, Sum.inr (Sum.inr q.1.g))))) x

@[simp] theorem lv_slot (q : SlotR k n) : lv (Sum.inl q : Vert k n m W R cnf) = Sum.inl q.s := rfl
@[simp] theorem lv_sel (q : SelV k m W R cnf) :
    lv (Sum.inr (Sum.inl q) : Vert k n m W R cnf) = Sum.inr (q.1.i, Sum.inl ()) := rfl
@[simp] theorem lv_neg (q : NegV m k W R n cnf) :
    lv (Sum.inr (Sum.inr (Sum.inl q)) : Vert k n m W R cnf) = Sum.inr (q.1.i, Sum.inr (Sum.inl (q.1.s, q.1.s'))) := rfl
@[simp] theorem lv_gap (q : GapV k m W n cnf) :
    lv (Sum.inr (Sum.inr (Sum.inr q)) : Vert k n m W R cnf) = Sum.inr (q.1.i, Sum.inr (Sum.inr q.1.g)) := rfl

/-- The descriptor of a vertex. -/
def numD (x : Vert k n m W R cnf) : NDesc :=
  Sum.elim (fun q : SlotR k n => ⟨0, q.s, q.u, 0, 0, 0, 0, 0⟩)
    (Sum.elim (fun q : SelV k m W R cnf => ⟨1, q.1.i, q.1.j, q.1.r, q.1.p1, q.1.p2, 0, 0⟩)
      (Sum.elim (fun q : NegV m k W R n cnf => ⟨2, q.1.i, q.1.s, q.1.s', q.1.j, q.1.r, q.1.u, q.1.u'⟩)
        (fun q : GapV k m W n cnf => ⟨3, q.1.i, q.1.g, q.1.j, q.1.lo, q.1.hi, 0, 0⟩))) x

/-- **The graph of the normal form.** -/
def wcG (k : ℕ) (cnf : List (List Leaf)) (n m W R : ℕ) : SimpleGraph (Vert k n m W R cnf) :=
  SimpleGraph.fromRel fun x y => adjD k cnf (numD x) (numD y) = true

/-- Two distinct vertices are adjacent when their descriptors are. -/
theorem wcG_adj {x y : Vert k n m W R cnf} :
    (wcG k cnf n m W R).Adj x y ↔ x ≠ y ∧ adjD k cnf (numD x) (numD y) = true := by
  rw [wcG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, by rwa [adjD_symm] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inl h2⟩

/-! #### The adjacency of each pair of kinds -/

theorem adjD_slot_slot (q q' : SlotR k n) :
    adjD k cnf (numD (Sum.inl q : Vert k n m W R cnf)) (numD (Sum.inl q' : Vert k n m W R cnf)) =
      slotSlotD q.s q.u q'.s q'.u := rfl

theorem adjD_slot_sel (q : SlotR k n) (q' : SelV k m W R cnf) :
    adjD k cnf (numD (Sum.inl q : Vert k n m W R cnf)) (numD (Sum.inr (Sum.inl q') : Vert k n m W R cnf)) =
      slotSelD cnf q.s q.u q'.1.i q'.1.j q'.1.r q'.1.p1 q'.1.p2 := rfl

theorem adjD_slot_neg (q : SlotR k n) (q' : NegV m k W R n cnf) :
    adjD k cnf (numD (Sum.inl q : Vert k n m W R cnf)) (numD (Sum.inr (Sum.inr (Sum.inl q')) : Vert k n m W R cnf)) =
      slotNegD q.s q.u q'.1.s q'.1.s' q'.1.u q'.1.u' := rfl

theorem adjD_slot_gap (q : SlotR k n) (q' : GapV k m W n cnf) :
    adjD k cnf (numD (Sum.inl q : Vert k n m W R cnf)) (numD (Sum.inr (Sum.inr (Sum.inr q')) : Vert k n m W R cnf)) =
      slotGapD k cnf q.s q.u q'.1.i q'.1.g q'.1.j q'.1.lo q'.1.hi := rfl

theorem adjD_sel_neg (q : SelV k m W R cnf) (q' : NegV m k W R n cnf) :
    adjD k cnf (numD (Sum.inr (Sum.inl q) : Vert k n m W R cnf)) (numD (Sum.inr (Sum.inr (Sum.inl q')) : Vert k n m W R cnf)) =
      selNegD q.1.i q.1.j q.1.r q'.1.i q'.1.j q'.1.r := rfl

theorem adjD_sel_gap (q : SelV k m W R cnf) (q' : GapV k m W n cnf) :
    adjD k cnf (numD (Sum.inr (Sum.inl q) : Vert k n m W R cnf)) (numD (Sum.inr (Sum.inr (Sum.inr q')) : Vert k n m W R cnf)) =
      selGapD q.1.i q.1.j q'.1.i q'.1.j := rfl

theorem adjD_gap_gap (q q' : GapV k m W n cnf) :
    adjD k cnf (numD (Sum.inr (Sum.inr (Sum.inr q)) : Vert k n m W R cnf))
      (numD (Sum.inr (Sum.inr (Sum.inr q')) : Vert k n m W R cnf)) =
      (decide (q.1.i ≠ q'.1.i ∨ q.1.g ≠ q'.1.g) &&
        gapGapD cnf q.1.i q.1.g q.1.j q.1.lo q.1.hi q'.1.i q'.1.g q'.1.j q'.1.lo q'.1.hi) := rfl

theorem adjD_sel_sel (q q' : SelV k m W R cnf) :
    adjD k cnf (numD (Sum.inr (Sum.inl q) : Vert k n m W R cnf)) (numD (Sum.inr (Sum.inl q') : Vert k n m W R cnf)) = decide (q.1.i ≠ q'.1.i) :=
  rfl

theorem adjD_neg_neg (q q' : NegV m k W R n cnf) :
    adjD k cnf (numD (Sum.inr (Sum.inr (Sum.inl q)) : Vert k n m W R cnf))
      (numD (Sum.inr (Sum.inr (Sum.inl q')) : Vert k n m W R cnf))
      = decide (q.1.i ≠ q'.1.i ∨ (q.1.s ≠ q'.1.s ∨ q.1.s' ≠ q'.1.s')) := rfl

theorem adjD_neg_gap (q : NegV m k W R n cnf) (q' : GapV k m W n cnf) :
    adjD k cnf (numD (Sum.inr (Sum.inr (Sum.inl q)) : Vert k n m W R cnf))
      (numD (Sum.inr (Sum.inr (Sum.inr q')) : Vert k n m W R cnf)) = true := rfl

end Graph

/-! ### Cliques choose one vertex on each level -/

/-- Two vertices on one level are never adjacent. -/
theorem wcG_not_adj_of_lv {x y : Vert k n m W R cnf} (h : lv x = lv y) :
    ¬ (wcG k cnf n m W R).Adj x y := by
  intro hadj
  rw [wcG_adj] at hadj
  obtain ⟨hne, hadj⟩ := hadj
  rcases x with q | q | q | q <;> rcases y with q' | q' | q' | q' <;>
    simp only [lv_slot, lv_sel, lv_neg, lv_gap] at h
  · rw [adjD_slot_slot, slotSlotD_eq_true] at hadj
    have hs : q.s = q'.s := Sum.inl.inj h
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hs] at h1 <;> exact absurd h1 (Nat.lt_irrefl _)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rw [adjD_sel_sel, decide_eq_true_iff] at hadj
    simp at h
    exact hadj h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rw [adjD_neg_neg, decide_eq_true_iff] at hadj
    simp at h
    rcases hadj with hc | hc | hc
    · exact hc h.1
    · exact hc h.2.1
    · exact hc h.2.2
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rw [adjD_gap_gap, Bool.and_eq_true, decide_eq_true_iff] at hadj
    simp at h
    rcases hadj.1 with hc | hc
    · exact hc h.1
    · exact hc h.2

/-- **The levels of the vertices of a clique of the size of the level type are all different, and
there is one vertex on each**, in a graph in which two vertices on one level are never adjacent. -/
theorem exists_choice_of_clique_of_lv {X Lev : Type} [Fintype Lev] [DecidableEq Lev]
    {G : SimpleGraph X}
    (lv : X → Lev) (hnl : ∀ x y : X, lv x = lv y → ¬ G.Adj x y) {t : Finset X}
    (hcl : G.IsNClique (Fintype.card Lev) t) :
    ∃ f : Lev → X, (∀ l, lv (f l) = l) ∧ Function.Injective f ∧ (∀ l, f l ∈ t) ∧ ∀ x ∈ t, ∃ l, f l = x := by
  have hind : ∀ x ∈ t, ∀ y ∈ t, lv x = lv y → x = y := by
    intro x hx y hy hlv
    by_contra hne
    exact hnl x y hlv (hcl.1 (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hne)
  have hcard : (t.image lv).card = Fintype.card Lev := by
    rw [Finset.card_image_of_injOn hind, hcl.2]
  have huniv : t.image lv = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hex : ∀ l : Lev, ∃ x ∈ t, lv x = l := by
    intro l
    have : l ∈ t.image lv := by rw [huniv]; exact Finset.mem_univ l
    exact Finset.mem_image.1 this
  choose f hf1 hf2 using hex
  refine ⟨f, hf2, ?_, hf1, ?_⟩
  · intro l l' h
    have h3 := congrArg lv h
    rw [hf2, hf2] at h3
    exact h3
  · intro x hx
    exact ⟨lv x, (hind x hx (f (lv x)) (hf1 (lv x)) (hf2 (lv x)).symm).symm⟩

/-- The levels of the vertices of a clique of the size of the level type are all different, and
there is one vertex on each. -/
theorem exists_choice_of_clique {t : Finset (Vert k n m W R cnf)}
    (hcl : (wcG k cnf n m W R).IsNClique (Fintype.card (Lev k m)) t) :
    ∃ f : Lev k m → Vert k n m W R cnf,
      (∀ l, lv (f l) = l) ∧ Function.Injective f ∧ (∀ l, f l ∈ t) ∧ ∀ x ∈ t, ∃ l, f l = x :=
  exists_choice_of_clique_of_lv lv (fun _ _ h => wcG_not_adj_of_lv h) hcl

/-- **The vertices chosen on distinct levels of a clique are adjacent.** -/
theorem adj_of_choice_of_lv {X Lev : Type} [Fintype Lev] {G : SimpleGraph X}
    {t : Finset X} (hcl : G.IsNClique (Fintype.card Lev) t) {f : Lev → X}
    (hinj : Function.Injective f) (hmem : ∀ l, f l ∈ t) : ∀ l l', l ≠ l' → G.Adj (f l) (f l') :=
  fun l l' h => hcl.1 (Finset.mem_coe.2 (hmem l)) (Finset.mem_coe.2 (hmem l')) fun e => h (hinj e)

/-- The vertices chosen on distinct levels of a clique are adjacent. -/
theorem adj_of_choice {t : Finset (Vert k n m W R cnf)}
    (hcl : (wcG k cnf n m W R).IsNClique (Fintype.card (Lev k m)) t)
    {f : Lev k m → Vert k n m W R cnf} (hinj : Function.Injective f) (hmem : ∀ l, f l ∈ t) :
    ∀ l l', l ≠ l' → (wcG k cnf n m W R).Adj (f l) (f l') :=
  adj_of_choice_of_lv hcl hinj hmem

/-- The number of levels. -/
theorem card_Lev (k m : ℕ) :
    Fintype.card (Lev k m) = k + m * (1 + k * k + (k + 1)) := by
  simp only [Lev, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-! ### The code of the graph -/

instance : DecidableRel (wcG k cnf n m W R).Adj := fun _ _ => by
  unfold wcG
  infer_instance

/-- **The code of the graph of the normal form.** -/
def wcGraph (k : ℕ) (cnf : List (List Leaf)) (n m W R : ℕ) : GraphCode :=
  GraphCode.ofGraph (wcG k cnf n m W R)

/-- The number of vertices of the code. -/
theorem wcGraph_m (k : ℕ) (cnf : List (List Leaf)) (n m W R : ℕ) :
    (wcGraph k cnf n m W R).m = Fintype.card (Vert k n m W R cnf) := by
  rw [wcGraph]
  exact GraphCode.m_ofGraph _

/-- A clique along an embedding, for a graph on the image that keeps the adjacency. -/
theorem IsNClique_map' {X Y : Type} {G : SimpleGraph X} {G' : SimpleGraph Y} {n : ℕ} {s : Finset X}
    {f : X ↪ Y} (h : G.IsNClique n s) (hf : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → G'.Adj (f x) (f y)) :
    G'.IsNClique n (s.map f) := by
  refine (SimpleGraph.isNClique_iff _).2 ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, hx'⟩ := Finset.mem_map.1 hx
    obtain ⟨b, hb, hy'⟩ := Finset.mem_map.1 hy
    have h2 := hf a ha b hb (h.1 (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) fun e => hxy ?_)
    · rw [hx', hy'] at h2
      exact h2
    · rw [← hx', ← hy', e]
  · rw [Finset.card_map]
    exact h.2

/-- **A clique in the code of a graph is a clique in the graph.** -/
theorem clique_iff_ofGraph {X : Type} [FinEnum X] {G : SimpleGraph X} [DecidableRel G.Adj] (K : ℕ) :
    (∃ s : Finset (Fin (GraphCode.ofGraph G).m), (GraphCode.ofGraph G).graph.IsNClique K s) ↔
      ∃ t : Finset X, G.IsNClique K t := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map (FinEnum.equiv (α := X)).symm.toEmbedding, ?_⟩
    refine IsNClique_map' hs fun x _ y _ hxy => ?_
    exact (GraphCode.adj_ofGraph G _ _).1 hxy
  · rintro ⟨t, ht⟩
    refine ⟨t.map (FinEnum.equiv (α := X)).toEmbedding, ?_⟩
    refine IsNClique_map' ht fun x _ y _ hxy => ?_
    have h := (GraphCode.adj_ofGraph G (FinEnum.equiv (α := X) x) (FinEnum.equiv (α := X) y)).2
      (by simpa using hxy)
    exact h

/-- A clique in the code of the graph is a clique in the graph. -/
theorem wcGraph_clique_iff (k : ℕ) (cnf : List (List Leaf)) (n m W R K : ℕ) :
    (∃ s : Finset (Fin (wcGraph k cnf n m W R).m), (wcGraph k cnf n m W R).graph.IsNClique K s) ↔
      ∃ t : Finset (Vert k n m W R cnf), (wcG k cnf n m W R).IsNClique K t :=
  clique_iff_ofGraph K

/-! ### Helpers -/

/-- A false literal is a positive literal of a false variable or a negative literal of a true one. -/
theorem Lit.eval_eq_false_iff {x : ℕ → Bool} {l : Lit} :
    l.eval x = false ↔ (l.pos = true ∧ x l.v = false) ∨ (l.pos = false ∧ x l.v = true) := by
  unfold Lit.eval
  cases x l.v <;> cases l.pos <;> simp

/-- The normal form is true when each clause has a true leaf. -/
theorem cnfEval_of_forall_getD {x : ℕ → Bool} {cnf : List (List Leaf)}
    (h : ∀ i, i < cnf.length → (cnf.getD i []).any (Leaf.eval x) = true) : cnfEval x cnf = true := by
  induction cnf with
  | nil => rfl
  | cons cl cnf ih =>
    have h0 : cl.any (Leaf.eval x) = true := by
      have := h 0 (by simp)
      simpa using this
    have h1 : ∀ i, i < cnf.length → (cnf.getD i []).any (Leaf.eval x) = true := fun i hi =>
      h (i + 1) (by simp [hi])
    rw [show cnfEval x (cl :: cnf) = (cl.any (Leaf.eval x) && cnfEval x cnf) from rfl, h0, ih h1]
    rfl

/-- Each clause of a true normal form has a true leaf. -/
theorem cnfEval_forall_getD {x : ℕ → Bool} {cnf : List (List Leaf)} (h : cnfEval x cnf = true) :
    ∀ i, i < cnf.length → (cnf.getD i []).any (Leaf.eval x) = true := by
  induction cnf with
  | nil => intro i hi; simp at hi
  | cons cl cnf ih =>
    intro i hi
    simp only [cnfEval, List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => exact ih h.2 i (by simpa using hi)

/-- A nonzero element of `Fin (k + 1)` is the successor of an element of `Fin k`. -/
theorem Fin.succ_of_ne_zero {k : ℕ} {p : Fin (k + 1)} (h : p ≠ 0) : ∃ t : Fin k, p = Fin.succ t := by
  cases p using Fin.cases with
  | zero => exact absurd rfl h
  | succ t => exact ⟨t, rfl⟩

/-- The requirements of a sum of products are the variables of the positive literals of its row. -/
theorem Leaf.mem_reqs_of_isSigma {z : Leaf} (hs : z.isSigma = true) (r : ℕ) {a : ℕ} :
    a ∈ z.reqs r ↔ ∃ l ∈ z.rowOf r, l.pos = true ∧ l.v = a := by
  unfold Leaf.reqs
  rw [((Leaf.isSigma_eq_true z).1 hs).1]
  simp only [hs, Bool.cond_true]
  constructor
  · intro ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact ⟨l, (List.mem_filter.1 hl).1, (List.mem_filter.1 hl).2, rfl⟩
  · rintro ⟨l, hl, hp, rfl⟩
    exact List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, hp⟩, rfl⟩

/-- The requirements of a positive literal leaf. -/
theorem Leaf.reqs_lit_pos {z : Leaf} (hb : z.isBig = false) (hp : z.l.pos = true) (r : ℕ) :
    z.reqs r = [z.l.v] := by
  unfold Leaf.reqs
  rw [hb]
  simp only [Bool.cond_false, hp, Bool.cond_true]

/-- The requirements of a negative literal leaf. -/
theorem Leaf.reqs_lit_neg {z : Leaf} (hb : z.isBig = false) (hp : z.l.pos = false) (r : ℕ) :
    z.reqs r = [] := by
  unfold Leaf.reqs
  rw [hb]
  simp only [Bool.cond_false, hp, Bool.cond_false]

/-- The requirements of a product of sums. -/
theorem Leaf.reqs_pi {z : Leaf} (hp : z.isPi = true) (r : ℕ) : z.reqs r = [] := by
  unfold Leaf.reqs
  rw [((Leaf.isPi_eq_true z).1 hp).1]
  simp only [Leaf.isSigma_eq_false_of_isPi hp, Bool.cond_false, Bool.cond_true]

/-- A requirement is a required variable at some position. -/
theorem exists_reqAt_of_mem_reqs {cnf : List (List Leaf)} {i j r : ℕ} {a : ℕ}
    (ha : a ∈ (leafOf cnf i j).reqs r) :
    ∃ t, t < ((leafOf cnf i j).reqs r).length ∧ reqAt cnf i j r t = a := by
  obtain ⟨t, ht, ht'⟩ := List.exists_getD_of_mem 0 ha
  exact ⟨t, ht, ht'⟩

/-- Every true leaf has a good selection. -/
theorem Leaf.exists_goodSel {x : ℕ → Bool} {z : Leaf} (hz : z.eval x = true) :
    ∃ r, z.GoodSel x r := by
  rcases Leaf.isPi_or_isSigma_or_lit z with hpi | hs | hl
  · have hb := ((Leaf.isPi_eq_true z).1 hpi).1
    have hs' := Leaf.isSigma_eq_false_of_isPi hpi
    refine ⟨0, ?_, hz, fun h => absurd h (Bool.eq_false_iff.1 hs')⟩
    rw [Leaf.selRowOK_eq_true]
    exact ⟨fun h => absurd hb (Bool.eq_false_iff.1 h), fun h => absurd h (Bool.eq_false_iff.1 hs'),
      fun _ => ⟨rfl, fun ρ hρ => Leaf.no_empty_row_of_eval_isPi hpi hz hρ⟩⟩
  · have hb := ((Leaf.isSigma_eq_true z).1 hs).1
    have hp' := Leaf.isPi_eq_false_of_isSigma hs
    obtain ⟨r, hr, hall⟩ := Leaf.exists_row_of_eval_isSigma hs hz
    refine ⟨r, ?_, hz, fun _ => hall⟩
    rw [Leaf.selRowOK_eq_true]
    exact ⟨fun h => absurd hb (Bool.eq_false_iff.1 h), fun _ => hr,
      fun h => absurd h (Bool.eq_false_iff.1 hp')⟩
  · refine ⟨0, ?_, hz, fun h => absurd ((Leaf.isSigma_eq_true z).1 h).1 (Bool.eq_false_iff.1 hl)⟩
    rw [Leaf.selRowOK_eq_true]
    exact ⟨fun _ => rfl, fun h => absurd ((Leaf.isSigma_eq_true z).1 h).1 (Bool.eq_false_iff.1 hl),
      fun h => absurd ((Leaf.isPi_eq_true z).1 h).1 (Bool.eq_false_iff.1 hl)⟩

/-- For a variable that is not a slot value, some gap of the slots contains it: the slots below
it come first. -/
theorem exists_gap {k n : ℕ} (u : Fin k → Fin n) (hmono : ∀ s s', s < s' → u s < u s') {a : Fin n}
    (ha : ∀ t, u t ≠ a) :
    ∃ g : Fin (k + 1), (∀ t : Fin k, t.val < g.val → (u t).val < a.val) ∧
      (∀ t : Fin k, g.val ≤ t.val → a.val < (u t).val) := by
  induction k with
  | zero => exact ⟨0, fun t => t.elim0, fun t => t.elim0⟩
  | succ k ih =>
    by_cases h1 : a.val < (u (Fin.last k)).val
    · obtain ⟨g, hg1, hg2⟩ := ih (fun s : Fin k => u (Fin.castSucc s))
        (fun s s' h => hmono _ _ (by simpa using h)) (fun t => ha _)
      refine ⟨Fin.castSucc g, fun t ht => ?_, fun t ht => ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | htlast
        · have ht' : t'.val < g.val := by simpa using ht
          simpa using hg1 t' ht'
        · rw [htlast] at ht
          have h3 := g.isLt
          simp at ht
          omega
      · rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | htlast
        · have ht' : g.val ≤ t'.val := by simpa using ht
          simpa using hg2 t' ht'
        · rw [htlast]
          simpa using h1
    · have h2 : (u (Fin.last k)).val < a.val := by
        rcases lt_or_ge (u (Fin.last k)).val a.val with h | h
        · exact h
        · exact absurd (Fin.ext (le_antisymm h (Nat.le_of_not_lt h1))) (ha (Fin.last k)).symm
      refine ⟨Fin.last (k + 1), fun t _ => ?_, fun t ht => ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | htlast
        · calc (u (Fin.castSucc t')).val ≤ (u (Fin.last k)).val :=
              Fin.le_def.1 (le_of_lt (hmono _ _ (Fin.castSucc_lt_last t')))
          _ < a.val := h2
        · rw [htlast]
          exact h2
      · have h4 := t.isLt
        simp at ht
        omega

/-- The entry of a list at an index below its length is in the list. -/
theorem List.getD_mem' {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases hl : l[i]? with
  | none => rw [List.getElem?_eq_none_iff] at hl; omega
  | some a => simp only [Option.getD_some]; exact List.mem_of_getElem? hl

/-- A leaf of a clause of the normal form is in the clause. -/
theorem leafOf_mem (cnf : List (List Leaf)) {i j : ℕ} (hj : j < (clauseOf cnf i).length) :
    leafOf cnf i j ∈ clauseOf cnf i := by
  rw [leafOf]
  exact List.mem_of_getD _ Leaf.dflt hj

/-- A clause of the normal form is in the normal form. -/
theorem clauseOf_mem (cnf : List (List Leaf)) {i : ℕ} (hi : i < cnf.length) :
    clauseOf cnf i ∈ cnf := by
  show cnf.getD i [] ∈ cnf
  exact List.getD_mem' hi []

/-- A required variable is below `n`. -/
theorem Leaf.lt_of_mem_reqs {n : ℕ} {z : Leaf} {r a : ℕ} (hs : z.selRowOK r = true)
    (hb : z.isBig = false → z.l.v < n) (hbg : ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n)
    (ha : a ∈ z.reqs r) : a < n := by
  obtain ⟨h1, h2, h3⟩ := (Leaf.selRowOK_eq_true z r).1 hs
  unfold Leaf.reqs at ha
  by_cases hbig : z.isBig = true
  · rw [hbig] at ha
    simp only [Bool.cond_true] at ha
    by_cases hsig : z.isSigma = true
    · rw [hsig] at ha
      simp only [Bool.cond_true] at ha
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
      exact hbg _ (Leaf.rowOf_mem z (h2 hsig)) l (List.mem_filter.1 hl).1
    · rw [Bool.eq_false_iff.2 hsig] at ha
      simp only [Bool.cond_false] at ha
      cases ha
  · rw [Bool.eq_false_iff.2 hbig] at ha
    simp only [Bool.cond_false] at ha
    by_cases hp : z.l.pos = true
    · rw [hp] at ha
      have : a = z.l.v := List.mem_singleton.1 ha
      rw [this]
      exact hb (Bool.eq_false_iff.2 hbig)
    · rw [Bool.eq_false_iff.2 hp] at ha
      simp only [Bool.cond_false] at ha
      cases ha

/-- A row of at most two literals with a nonempty set of witnesses for its variables has two
witnesses that serve all its literals. -/
theorem two_of_row {α : Type} {R : ℕ → α → Prop} {ρ : List Lit} (hne : ρ ≠ [])
    (h2 : ρ.length ≤ 2) (hR : ∀ l ∈ ρ, ∃ t : α, R l.v t) :
    ∃ t1 t2 : α, ∀ l ∈ ρ, R l.v t1 ∨ R l.v t2 := by
  cases ρ with
  | nil => exact absurd rfl hne
  | cons l1 rest =>
    obtain ⟨t1, ht1⟩ := hR l1 List.mem_cons_self
    cases rest with
    | nil =>
      refine ⟨t1, t1, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | h
      · exact Or.inl ht1
      · cases h
    | cons l2 rest2 =>
      obtain ⟨t2, ht2⟩ := hR l2 (List.mem_cons_of_mem _ List.mem_cons_self)
      cases rest2 with
      | nil =>
        refine ⟨t1, t2, fun l hl => ?_⟩
        rcases List.mem_cons.1 hl with rfl | h
        · exact Or.inl ht1
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr ht2
          · cases h
      | cons l3 rest3 =>
        exfalso
        simp at h2

/-- A leaf of a clause of the normal form is in a clause of the normal form. -/
theorem leafOf_mem_cnf (cnf : List (List Leaf)) {i j : ℕ} (hi : i < cnf.length)
    (hj : j < (clauseOf cnf i).length) : ∃ cl ∈ cnf, leafOf cnf i j ∈ cl := by
  obtain ⟨i', hi', hi'eq⟩ := List.exists_getD_of_mem [] (clauseOf_mem cnf hi)
  have h1 : (clauseOf cnf i).getD j Leaf.dflt ∈ cnf.getD i' [] := by
    rw [hi'eq]
    exact List.mem_of_getD _ Leaf.dflt hj
  exact ⟨cnf.getD i' [], List.getD_mem' hi' [], h1⟩

/-- The requirements of a sum of products are the positive variables of its row. -/
theorem Leaf.reqs_sigma {z : Leaf} (hs : z.isSigma = true) (r : ℕ) :
    z.reqs r = ((z.rowOf r).filter fun l => l.pos).map Lit.v := by
  unfold Leaf.reqs
  rw [((Leaf.isSigma_eq_true z).1 hs).1]
  simp only [hs, Bool.cond_true]

/-- The slot before the gap `g`. -/
def gapPred {k : ℕ} {g : Fin (k + 1)} (h : g ≠ 0) : Fin k :=
  ⟨g.val - 1, by have h1 := g.isLt; have h2 : g.val ≠ 0 := fun e => h (Fin.ext e); omega⟩

/-- The lower end of the gap `g` of the slots `u`: open for the first gap, else one above the
slot before the gap. -/
def loOf {k n : ℕ} (u : Fin k → Fin n) (g : Fin (k + 1)) : Fin (n + 1) :=
  if h : g = 0 then 0 else Fin.succ (u (gapPred h))

/-- The slot after the gap `g`. -/
def gapSucc {k : ℕ} {g : Fin (k + 1)} (h : g ≠ Fin.last k) : Fin k :=
  ⟨g.val, Fin.val_lt_last h⟩

/-- The upper end of the gap `g` of the slots `u`: open for the last gap, else one above the slot
after the gap. -/
def hiOf {k n : ℕ} (u : Fin k → Fin n) (g : Fin (k + 1)) : Fin (n + 1) :=
  if h : g = Fin.last k then 0 else Fin.succ (u (gapSucc h))

theorem gapPred_val {k : ℕ} {g : Fin (k + 1)} (h : g ≠ 0) : (gapPred h).val = g.val - 1 := rfl

theorem gapSucc_val {k : ℕ} {g : Fin (k + 1)} (h : g ≠ Fin.last k) : (gapSucc h).val = g.val := rfl

theorem loOf_zero {k n : ℕ} (u : Fin k → Fin n) : loOf u 0 = 0 := by simp [loOf]

theorem loOf_ne_zero {k n : ℕ} (u : Fin k → Fin n) {g : Fin (k + 1)} (h : g ≠ 0) :
    loOf u g = Fin.succ (u (gapPred h)) := by simp [loOf, h]

theorem hiOf_last {k n : ℕ} (u : Fin k → Fin n) : hiOf u (Fin.last k) = 0 := by simp [hiOf]

theorem hiOf_ne_last {k n : ℕ} (u : Fin k → Fin n) {g : Fin (k + 1)} (h : g ≠ Fin.last k) :
    hiOf u g = Fin.succ (u (gapSucc h)) := by simp [hiOf, h]

/-- A pointer: the successor of the slot of the `t`-th required variable if there is one, and `0`
otherwise. -/
def dptr {k : ℕ} (L : ℕ) (slotOf : (t : ℕ) → t < L → Fin k) (t : ℕ) : Fin (k + 1) :=
  if h : t < L then Fin.succ (slotOf t h) else 0

theorem dptr_eq {k : ℕ} {L : ℕ} (slotOf : (t : ℕ) → t < L → Fin k) {t : ℕ} (h : t < L) :
    dptr L slotOf t = Fin.succ (slotOf t h) := dite_eq_left h

theorem dptr_zero {k : ℕ} {L : ℕ} (slotOf : (t : ℕ) → t < L → Fin k) {t : ℕ} (h : ¬ t < L) :
    dptr L slotOf t = 0 := dite_eq_right h

/-! ### A satisfying assignment gives a clique -/

set_option maxHeartbeats 2000000 in
/-- **A satisfying assignment of weight `k` gives a clique.** The normal form is narrow: its
clauses have at most `W` leaves, its leaves at most `R` rows, and the rows of its large gates at
most two literals; all its variables are below `n`. -/
theorem clique_of_cnfEval {k n W R : ℕ} (hR : 1 ≤ R) {cnf : List (List Leaf)} {x : Fin n → Bool}
    (hx : (univ.filter fun i => x i = true).card = k)
    (hW : ∀ cl ∈ cnf, cl.length ≤ W) (hRw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hnarrow : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ 2)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n)
    (hcnf : cnfEval (fun a => (List.ofFn x).getD a false) cnf = true) :
    ∃ t : Finset (Vert k n cnf.length W R cnf),
      (wcG k cnf n cnf.length W R).IsNClique (k + cnf.length * (1 + k * k + (k + 1))) t := by
  classical
  -- the slots: the true variables in increasing order
  obtain ⟨u, huS, huinj, hmono, hfind⟩ :
      ∃ u : Fin k → Fin n, (∀ s, x (u s) = true) ∧ Function.Injective u ∧
        (∀ s s', s < s' → u s < u s') ∧ ∀ a : Fin n, x a = true → ∃ s, u s = a := by
    refine ⟨fun s => Finset.orderEmbOfFin (univ.filter fun i => x i = true) hx s, fun s => ?_, ?_, ?_, ?_⟩
    · exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ hx s)).2
    · exact (Finset.orderEmbOfFin _ hx).injective
    · intro s s' h
      exact (Finset.orderEmbOfFin _ hx).strictMono h
    · intro a ha
      have hmem : a ∈ Set.range (Finset.orderEmbOfFin (univ.filter fun i => x i = true) hx) := by
        rw [Finset.range_orderEmbOfFin]
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha
      exact Set.mem_range.1 hmem
  -- the assignment on all numbers
  set X : ℕ → Bool := fun a => (List.ofFn x).getD a false with hX
  have hXn : ∀ a : Fin n, X a.val = x a := by
    intro a
    have h1 : (List.ofFn x).getD a.val false = (List.ofFn x)[a.val] :=
      List.getD_of_lt (by simp [List.length_ofFn]) false
    show (List.ofFn x).getD a.val false = x a
    rw [h1]
    simp
  have hnotS : ∀ a : ℕ, (∀ s, (u s).val ≠ a) → X a = false := by
    intro a ha
    by_cases han : a < n
    · have hxa : x ⟨a, han⟩ = false := by
        cases hx' : x ⟨a, han⟩ with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨s, hs⟩ := hfind _ hx'
          exact ha s (congrArg Fin.val hs)
      show X (⟨a, han⟩ : Fin n).val = false
      rw [hXn]
      exact hxa
    · have hlen : ¬ a < (List.ofFn x).length := by simp only [List.length_ofFn]; exact han
      show (List.ofFn x).getD a false = false
      exact List.getD_eq_default false (Nat.le_of_not_lt hlen)
  -- each clause has a leaf with a good selection
  have hcl : ∀ i : Fin cnf.length, (clauseOf cnf i).any (Leaf.eval X) = true :=
    fun i => cnfEval_forall_getD hcnf i (Fin.isLt i)
  have hleaf : ∀ i : Fin cnf.length,
      ∃ j r, j < (clauseOf cnf i).length ∧ (leafOf cnf i j).GoodSel X r := by
    intro i
    obtain ⟨z, hz1, hz2⟩ := List.any_eq_true.1 (hcl i)
    obtain ⟨j, hj, hjz⟩ := List.exists_getD_of_mem Leaf.dflt hz1
    obtain ⟨r, hr⟩ := Leaf.exists_goodSel hz2
    refine ⟨j, r, hj, ?_⟩
    have hz : leafOf cnf i j = z := hjz
    rw [hz]
    exact hr
  choose sj sr hsj hgood using hleaf
  have hzmem : ∀ i : Fin cnf.length, ∃ cl ∈ cnf, leafOf cnf i (sj i) ∈ cl :=
    fun i => leafOf_mem_cnf cnf (Fin.isLt i) (hsj i)
  have hsr : ∀ i : Fin cnf.length, (sr i) < R := by
    intro i
    obtain ⟨h1, h2, h3⟩ := (Leaf.selRowOK_eq_true _ _).1 (hgood i).1
    rcases Leaf.isPi_or_isSigma_or_lit (leafOf cnf i (sj i)) with hp | hs | hl
    · rw [(h3 hp).1]
      omega
    · obtain ⟨cl, hcl1, hcl2⟩ := hzmem i
      exact lt_of_lt_of_le (h2 hs) (hRw cl hcl1 _ hcl2)
    · rw [h1 hl]
      omega
  -- a slot for each required variable
  have hreq : ∀ (i : Fin cnf.length) (t : ℕ), t < ((leafOf cnf i (sj i)).reqs (sr i)).length →
      ∃ s : Fin k, (u s).val = reqAt cnf i (sj i) (sr i) t := by
    intro i t ht
    obtain ⟨cl, hcl1, hcl2⟩ := hzmem i
    have hm : reqAt cnf i (sj i) (sr i) t ∈ (leafOf cnf i (sj i)).reqs (sr i) := by
      unfold reqAt
      rw [List.getD_of_lt ht 0]
      exact List.getElem_mem ht
    have h1 := (hgood i).reqs hm
    have h2 := Leaf.lt_of_mem_reqs (hgood i).1 (hbelow cl hcl1 _ hcl2).1 (hbelow cl hcl1 _ hcl2).2 hm
    obtain ⟨s, hs⟩ := hfind ⟨reqAt cnf i (sj i) (sr i) t, h2⟩ ((hXn _).symm.trans h1)
    exact ⟨s, congrArg Fin.val hs⟩
  choose slotOf hslotOf using hreq
  -- at most two required variables
  have hL : ∀ i : Fin cnf.length, ((leafOf cnf i (sj i)).reqs (sr i)).length ≤ 2 := by
    intro i
    obtain ⟨cl, hcl1, hcl2⟩ := hzmem i
    obtain ⟨h1, h2, h3⟩ := (Leaf.selRowOK_eq_true _ _).1 (hgood i).1
    rcases Leaf.isPi_or_isSigma_or_lit (leafOf cnf i (sj i)) with hp | hs | hl
    · rw [Leaf.reqs_pi hp]
      simp
    · rw [Leaf.reqs_sigma hs, List.length_map]
      exact (List.length_filter_le _ _).trans
        (Big.length_le_of_width_le (hnarrow cl hcl1 _ hcl2) (Leaf.rowOf_mem _ (h2 hs)))
    · by_cases hp : (leafOf cnf i (sj i)).l.pos = true
      · rw [Leaf.reqs_lit_pos hl hp]
        simp
      · rw [Leaf.reqs_lit_neg hl (Bool.eq_false_iff.2 hp)]
        simp

  -- the selection of each clause
  have hsel : ∀ i : Fin cnf.length, ∃ q : SelR cnf.length W R k,
      q.i = i ∧ selValidP cnf ↑q.i ↑q.j ↑q.r ↑q.p1 ↑q.p2 ∧ q.j.val = sj i ∧ q.r.val = sr i ∧
      ((∃ s : Fin k, q.p1 = Fin.succ s ∧ (u s).val = reqAt cnf i (sj i) (sr i) 0) ∨
        (q.p1 = 0 ∧ ¬ 0 < ((leafOf cnf i (sj i)).reqs (sr i)).length)) ∧
      ((∃ s : Fin k, q.p2 = Fin.succ s ∧ (u s).val = reqAt cnf i (sj i) (sr i) 1) ∨
        (q.p2 = 0 ∧ ¬ 1 < ((leafOf cnf i (sj i)).reqs (sr i)).length)) := by
    intro i
    refine ⟨⟨i, ⟨sj i, lt_of_lt_of_le (hsj i) (hW _ (clauseOf_mem cnf (Fin.isLt i)))⟩,
      ⟨sr i, hsr i⟩,
      dptr ((leafOf cnf i (sj i)).reqs (sr i)).length (slotOf i) 0,
      dptr ((leafOf cnf i (sj i)).reqs (sr i)).length (slotOf i) 1⟩,
      rfl, ?_, rfl, rfl, ?_, ?_⟩
    · refine ⟨hsj i, ?_, ?_, ?_⟩
      · show (leafOf cnf i (sj i)).selRowOK (sr i) = true
        exact (hgood i).1
      · intro h
        dsimp only at h
        rw [dptr_eq (slotOf i) (by omega : (0 : ℕ) < ((leafOf cnf i (sj i)).reqs (sr i)).length)]
        simp
      · intro h
        dsimp only at h
        rw [dptr_eq (slotOf i) (by omega : (1 : ℕ) < ((leafOf cnf i (sj i)).reqs (sr i)).length)]
        simp
    · by_cases h : 0 < ((leafOf cnf i (sj i)).reqs (sr i)).length
      · refine Or.inl ⟨slotOf i 0 h, dptr_eq (slotOf i) h, hslotOf i 0 h⟩
      · exact Or.inr ⟨dptr_zero (slotOf i) h, h⟩
    · by_cases h : 1 < ((leafOf cnf i (sj i)).reqs (sr i)).length
      · have h0 : 0 < ((leafOf cnf i (sj i)).reqs (sr i)).length := by omega
        exact Or.inl ⟨slotOf i 1 h, dptr_eq (slotOf i) h, hslotOf i 1 h⟩
      · exact Or.inr ⟨dptr_zero (slotOf i) h, h⟩
  obtain ⟨selOf, hseli, hselV, hselj, hselr, hptr1, hptr2⟩ :
      ∃ selOf : Fin cnf.length → SelR cnf.length W R k,
        (∀ i, (selOf i).i = i) ∧
        (∀ i, selValidP cnf ↑(selOf i).i ↑(selOf i).j ↑(selOf i).r ↑(selOf i).p1 ↑(selOf i).p2) ∧
        (∀ i, ↑(selOf i).j = sj i) ∧ (∀ i, ↑(selOf i).r = sr i) ∧
        (∀ i, (∃ s : Fin k, (selOf i).p1 = Fin.succ s ∧
            (u s).val = reqAt cnf i (sj i) (sr i) 0) ∨
          ((selOf i).p1 = 0 ∧ ¬ 0 < ((leafOf cnf i (sj i)).reqs (sr i)).length)) ∧
        (∀ i, (∃ s : Fin k, (selOf i).p2 = Fin.succ s ∧
            (u s).val = reqAt cnf i (sj i) (sr i) 1) ∨
          ((selOf i).p2 = 0 ∧ ¬ 1 < ((leafOf cnf i (sj i)).reqs (sr i)).length)) :=
    ⟨fun i => (hsel i).choose, fun i => (hsel i).choose_spec.1, fun i => (hsel i).choose_spec.2.1,
      fun i => (hsel i).choose_spec.2.2.1, fun i => (hsel i).choose_spec.2.2.2.1,
      fun i => (hsel i).choose_spec.2.2.2.2.1, fun i => (hsel i).choose_spec.2.2.2.2.2⟩
  -- the certificate of each clause and pair of slots
  have hneg : ∀ (i : Fin cnf.length) (a b : Fin k),
      negValidP cnf ↑(selOf i).i ↑(selOf i).j ↑(selOf i).r ↑(u a) ↑(u b) := by
    intro i a b
    refine ⟨by rw [hseli i, hselj]; exact hsj i, ?_, ?_⟩
    · show (leafOf cnf ↑(selOf i).i ↑(selOf i).j.val).selRowOK ↑(selOf i).r = true
      rw [hselj i, hselr i, hseli i]
      exact (hgood i).1
    · intro N hN hall
      rw [hselj i, hselr i, hseli i] at hN
      obtain ⟨v, hv, hXv⟩ := (hgood i).negSets hN
      rcases hall v hv with h1 | h1
      · rw [h1, hXn, huS a] at hXv
        exact Bool.noConfusion hXv
      · rw [h1, hXn, huS b] at hXv
        exact Bool.noConfusion hXv
  -- slots are monotone
  have hmono' : ∀ s t : Fin k, s ≤ t → u s ≤ u t := by
    intro s t h
    rcases lt_or_eq_of_le h with h1 | h1
    · exact le_of_lt (hmono _ _ h1)
    · rw [h1]
  -- a true variable is not in a gap
  have hnotmem : ∀ (a : Fin n) (g : Fin (k + 1)), x a = true →
      ¬ InGap ↑(loOf u g) ↑(hiOf u g) ↑a := by
    intro a g ha hIn
    obtain ⟨hlo, hhi⟩ := hIn
    obtain ⟨s, hs⟩ := hfind a ha
    rw [← hs] at hlo hhi
    rcases Nat.lt_or_ge (s.val) g.val with h1 | h1
    · have hg0 : g ≠ 0 := by
        intro h
        subst h
        simp at h1
      rw [loOf_ne_zero u hg0] at hlo
      have hle := Fin.le_def.1 (hmono' s (gapPred hg0) (Fin.le_def.2 (by rw [gapPred_val]; omega)))
      have h4 : (gapPred hg0).val = g.val - 1 := gapPred_val hg0
      rcases hlo with h | h
      · exact absurd h (by simp)
      · rw [Fin.val_succ] at h
        omega
    · have hgk : g ≠ Fin.last k := by
        intro h
        subst h
        simp only [Fin.val_last] at h1
        have h3 := s.isLt
        omega
      rw [hiOf_ne_last u hgk] at hhi
      have hle := Fin.le_def.1 (hmono' (gapSucc hgk) s
        (Fin.le_def.2 (by rw [show (gapSucc hgk).val = g.val from gapSucc_val hgk]; exact h1)))
      have h4 : (gapSucc hgk).val = g.val := gapSucc_val hgk
      rcases hhi with h | h
      · exact absurd h (by simp)
      · rw [Fin.val_succ] at h
        omega
  -- a variable of a gap is false
  have hgapX : ∀ (g : Fin (k + 1)) {a : ℕ}, InGap ↑(loOf u g) ↑(hiOf u g) a → X a = false := by
    intro g a ha
    refine hnotS a ?_
    intro s hseq
    rw [← hseq] at ha
    exact hnotmem (u s) g (huS s) ha
  -- the gap of each clause
  have hgap : ∀ (i : Fin cnf.length) (g : Fin (k + 1)),
      gapValidP k cnf ↑(selOf i).i ↑g ↑(selOf i).j ↑(loOf u g) ↑(hiOf u g) := by
    intro i g
    refine ⟨by rw [hseli i, hselj]; exact hsj i, ⟨?_, ?_⟩, ?_⟩
    · constructor
      · intro h
        have hg : g = 0 := Fin.ext h
        rw [hg]
        exact congrArg Fin.val (loOf_zero u)
      · intro h
        by_contra hg
        rw [loOf_ne_zero u (fun hgx => hg (congrArg Fin.val hgx))] at h
        exact Fin.succ_ne_zero _ (Fin.ext h)
    · constructor
      · intro h
        have hg : g = Fin.last k := Fin.ext h
        rw [hg]
        exact congrArg Fin.val (hiOf_last u)
      · intro h
        by_contra hg
        rw [hiOf_ne_last u (fun hgx => hg (congrArg Fin.val hgx))] at h
        exact Fin.succ_ne_zero _ (Fin.ext h)
    · rintro ⟨ρ, hρ, hall1, hpos, hall3⟩
      have hfalse : ρ.any (Lit.eval X) = false := by
        refine list_any_eq_false.2 fun l hl => ?_
        rw [Lit.eval_eq_false_iff]
        exact Or.inl ⟨hall1 l hl, hgapX g (hall3 l hl)⟩
      rw [hselj i, hseli i] at hρ
      rcases Leaf.isPi_or_isSigma_or_lit (leafOf cnf i (sj i)) with hp | hs | hl
      · rw [Leaf.piRows_of_isPi hp] at hρ
        rw [Leaf.rows_true_of_eval_isPi hp (hgood i).2.1 hρ] at hfalse
        exact Bool.noConfusion hfalse
      · rw [Leaf.piRows_of_not_isPi (Leaf.isPi_eq_false_of_isSigma hs)] at hρ
        exact absurd hρ (by simp)
      · rw [Leaf.piRows_of_not_isPi (by simp [Leaf.isPi, hl])] at hρ
        exact absurd hρ (by simp)
  -- the rows of the selected leaves are true
  have hrowtrue : ∀ (i : Fin cnf.length) (ρ : List Lit),
      ρ ∈ (leafOf cnf i (sj i)).piRows → ρ.any (Lit.eval X) = true := by
    intro i ρ hρ
    rcases Leaf.isPi_or_isSigma_or_lit (leafOf cnf i (sj i)) with hp | hs | hl
    · rw [Leaf.piRows_of_isPi hp] at hρ
      exact Leaf.rows_true_of_eval_isPi hp (hgood i).2.1 hρ
    · rw [Leaf.piRows_of_not_isPi (Leaf.isPi_eq_false_of_isSigma hs)] at hρ
      exact absurd hρ (by simp)
    · rw [Leaf.piRows_of_not_isPi (by simp [Leaf.isPi, hl])] at hρ
      exact absurd hρ (by simp)
  -- the choice of one vertex on each level
  have hselProof : ∀ i : Fin cnf.length,
      selValidD cnf (selOf i).i (selOf i).j (selOf i).r (selOf i).p1 (selOf i).p2 = true :=
    fun i => (selValidD_eq_true _ _ _ _ _ _).2 (hselV i)
  have hnegProof : ∀ (i : Fin cnf.length) (a b : Fin k),
      negValidD cnf i a b (selOf i).j (selOf i).r (u a) (u b) = true :=
    fun i a b => (negValidD_eq_true _ _ _ _ _ _ _ _).2 (by simpa [hseli i] using hneg i a b)
  have hgapProof : ∀ (i : Fin cnf.length) (g : Fin (k + 1)),
      gapValidD k cnf i g (selOf i).j (loOf u g) (hiOf u g) = true :=
    fun i g => (gapValidD_eq_true _ _ _ _ _ _ _).2 (by simpa [hseli i] using hgap i g)
  obtain ⟨f, hfs, hfsel, hfneg, hfgap⟩ :
      ∃ f : Lev k cnf.length → Vert k n cnf.length W R cnf,
        (∀ s : Fin k, f (Sum.inl s) = Sum.inl ⟨s, u s⟩) ∧
        (∀ i : Fin cnf.length,
          f (Sum.inr (i, Sum.inl ())) = Sum.inr (Sum.inl ⟨selOf i, hselProof i⟩)) ∧
        (∀ (i : Fin cnf.length) (a b : Fin k),
          f (Sum.inr (i, Sum.inr (Sum.inl (a, b)))) =
            Sum.inr (Sum.inr (Sum.inl
              ⟨⟨i, a, b, (selOf i).j, (selOf i).r, u a, u b⟩, hnegProof i a b⟩))) ∧
        (∀ (i : Fin cnf.length) (g : Fin (k + 1)),
          f (Sum.inr (i, Sum.inr (Sum.inr g))) =
            Sum.inr (Sum.inr (Sum.inr
              ⟨⟨i, g, (selOf i).j, loOf u g, hiOf u g⟩, hgapProof i g⟩))) :=
    ⟨fun l =>
      Sum.elim
        (fun s : Fin k => (Sum.inl ⟨s, u s⟩ : Vert k n cnf.length W R cnf))
        (fun p : Fin cnf.length × (Unit ⊕ Fin k × Fin k ⊕ Fin (k + 1)) =>
          Sum.elim
            (fun _ : Unit =>
              (Sum.inr (Sum.inl
                ⟨selOf p.1,
                  (selValidD_eq_true cnf (selOf p.1).i (selOf p.1).j (selOf p.1).r (selOf p.1).p1
                    (selOf p.1).p2).2 (hselV p.1)⟩) : Vert k n cnf.length W R cnf))
            (fun r : Fin k × Fin k ⊕ Fin (k + 1) =>
              Sum.elim
                (fun q : Fin k × Fin k =>
                  (Sum.inr (Sum.inr (Sum.inl
                    ⟨⟨p.1, q.1, q.2, (selOf p.1).j, (selOf p.1).r, u q.1, u q.2⟩,
                      (negValidD_eq_true cnf p.1 q.1 q.2 (selOf p.1).j (selOf p.1).r (u q.1)
                        (u q.2)).2 (by simpa [hseli p.1] using hneg p.1 q.1 q.2)⟩)) :
                      Vert k n cnf.length W R cnf))
                (fun g : Fin (k + 1) =>
                  (Sum.inr (Sum.inr (Sum.inr
                    ⟨⟨p.1, g, (selOf p.1).j, loOf u g, hiOf u g⟩,
                      (gapValidD_eq_true k cnf p.1 g (selOf p.1).j (loOf u g) (hiOf u g)).2
                        (by simpa [hseli p.1] using hgap p.1 g)⟩)) :
                      Vert k n cnf.length W R cnf))
                r)
            p.2)
        l,
      fun s => rfl, fun i => rfl, fun i a b => rfl, fun i g => rfl⟩
  -- one vertex on each level
  have hlf : ∀ l, lv (f l) = l := by
    intro l
    rcases l with s | ⟨i, i2⟩
    · rw [hfs, lv_slot]
    · rcases i2 with _ | ⟨a, b⟩ | g
      · rw [hfsel, lv_sel, hseli]
      · rw [hfneg, lv_neg]
      · rw [hfgap, lv_gap]
  have hinjf : Function.Injective f := fun l l' h => by rw [← hlf l, ← hlf l', h]
  -- adjacent on distinct levels
  have hadj : ∀ l l' : Lev k cnf.length, l ≠ l' →
      (wcG k cnf n cnf.length W R).Adj (f l) (f l') := by
    intro l l' hne
    have hne' : f l ≠ f l' := fun h => hne (hinjf h)
    rw [wcG_adj]
    refine ⟨hne', ?_⟩
    rcases l with s | ⟨i, i2⟩
    · rcases l' with s' | ⟨i', i2'⟩
      · rw [hfs, hfs]
        rw [adjD_slot_slot, slotSlotD_eq_true]
        have hs : s ≠ s' := fun h => hne (by rw [h])
        rcases lt_trichotomy s s' with h | h | h
        · exact Or.inl ⟨h, hmono _ _ h⟩
        · exact absurd h hs
        · exact Or.inr ⟨h, hmono _ _ h⟩
      · rcases i2' with _ | ⟨a', b'⟩ | g'
        · rw [hfs, hfsel]
          rw [adjD_slot_sel, slotSelD_eq_true]
          dsimp only
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨t, ht⟩ := Fin.succ_of_ne_zero (p := (selOf i').p1) (fun h0 => by rw [h0] at h; simp at h)
            rcases hptr1 i' with ⟨t', hp1, hut⟩ | ⟨hp0, _⟩
            · rw [hp1] at h
              rw [Fin.val_succ] at h
              have hts : t' = s := Fin.ext (by omega)
              rw [← hts, hseli i', hselj i', hselr i']
              exact hut
            · rw [hp0] at h
              simp at h
          · obtain ⟨t, ht⟩ := Fin.succ_of_ne_zero (p := (selOf i').p2) (fun h0 => by rw [h0] at h; simp at h)
            rcases hptr2 i' with ⟨t', hp2, hut⟩ | ⟨hp0, _⟩
            · rw [hp2] at h
              rw [Fin.val_succ] at h
              have hts : t' = s := Fin.ext (by omega)
              rw [← hts, hseli i', hselj i', hselr i']
              exact hut
            · rw [hp0] at h
              simp at h
        · rw [hfs, hfneg]
          rw [adjD_slot_neg, slotNegD_eq_true]
          dsimp only
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have hs : s = a' := Fin.ext h
            rw [hs]
          · have hs : s = b' := Fin.ext h
            rw [hs]
        · rw [hfs, hfgap]
          rw [adjD_slot_gap, slotGapD_eq_true]
          dsimp only
          refine ⟨⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩, ?_⟩
          · have hg : g' ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
            rw [loOf_ne_zero u hg]
            have hs : s = gapPred hg := Fin.ext (by rw [gapPred_val]; omega)
            rw [hs, Fin.val_succ]
          · have hg : g' ≠ Fin.last k := fun h0 => by rw [h0] at h1; simp at h1
            rw [hiOf_ne_last u hg]
            have hs : s = gapSucc hg := Fin.ext (by rw [gapSucc_val]; exact h2)
            rw [hs, Fin.val_succ]
          · rintro ⟨ρ, hρ, hpos, hneg, hne1, hne2⟩
            have hfalse : ρ.any (Lit.eval X) = false := by
              refine list_any_eq_false.2 fun l hl => ?_
              by_cases hp : l.pos = true
              · rw [Lit.eval_eq_false_iff]
                exact Or.inl ⟨hp, hgapX g' (hpos l hl hp)⟩
              · rw [Lit.eval_eq_false_iff]
                refine Or.inr ⟨Bool.eq_false_iff.2 hp, ?_⟩
                have hv : l.v = (u s).val := hneg l hl (Bool.eq_false_iff.2 hp)
                rw [hv, hXn]
                exact huS s
            rw [hselj i'] at hρ
            rw [hrowtrue i' ρ hρ] at hfalse
            exact Bool.noConfusion hfalse
    · rcases i2 with _ | ⟨a, b⟩ | g
      · rcases l' with s' | ⟨i', i2'⟩
        · rw [hfsel, hfs]
          rw [adjD_symm, adjD_slot_sel, slotSelD_eq_true]
          dsimp only
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨t, ht⟩ := Fin.succ_of_ne_zero (p := (selOf i).p1) (fun h0 => by rw [h0] at h; simp at h)
            rcases hptr1 i with ⟨t', hp1, hut⟩ | ⟨hp0, _⟩
            · rw [hp1] at h
              rw [Fin.val_succ] at h
              have hts : t' = s' := Fin.ext (by omega)
              rw [← hts, hseli i, hselj i, hselr i]
              exact hut
            · rw [hp0] at h
              simp at h
          · obtain ⟨t, ht⟩ := Fin.succ_of_ne_zero (p := (selOf i).p2) (fun h0 => by rw [h0] at h; simp at h)
            rcases hptr2 i with ⟨t', hp2, hut⟩ | ⟨hp0, _⟩
            · rw [hp2] at h
              rw [Fin.val_succ] at h
              have hts : t' = s' := Fin.ext (by omega)
              rw [← hts, hseli i, hselj i, hselr i]
              exact hut
            · rw [hp0] at h
              simp at h
        · rcases i2' with _ | ⟨a', b'⟩ | g'
          · rw [hfsel, hfsel]
            rw [adjD_sel_sel, decide_eq_true_iff]
            dsimp only
            rw [hseli i, hseli i']
            exact fun h => hne (by rw [h])
          · rw [hfsel, hfneg]
            rw [adjD_sel_neg, selNegD_eq_true]
            dsimp only
            rw [hseli i]
            intro h
            have hii : i = i' := Fin.ext h
            subst hii
            exact ⟨rfl, rfl⟩
          · rw [hfsel, hfgap]
            rw [adjD_sel_gap, selGapD_eq_true]
            dsimp only
            rw [hseli i]
            intro h
            have hii : i = i' := Fin.ext h
            subst hii
            rfl
      · rcases l' with s' | ⟨i', i2'⟩
        · rw [hfneg, hfs]
          rw [adjD_symm, adjD_slot_neg, slotNegD_eq_true]
          dsimp only
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have hs : s' = a := Fin.ext h
            rw [hs]
          · have hs : s' = b := Fin.ext h
            rw [hs]
        · rcases i2' with _ | ⟨a', b'⟩ | g'
          · rw [hfneg, hfsel]
            rw [adjD_symm, adjD_sel_neg, selNegD_eq_true]
            dsimp only
            rw [hseli i']
            intro h
            have hii : i' = i := Fin.ext h
            subst hii
            exact ⟨rfl, rfl⟩
          · rw [hfneg, hfneg]
            rw [adjD_neg_neg, decide_eq_true_iff]
            dsimp only
            by_cases hii : i = i'
            · subst hii
              by_cases haa : a = a'
              · subst haa
                by_cases hbb : b = b'
                · subst hbb
                  exact absurd rfl hne
                · exact Or.inr (Or.inr hbb)
              · exact Or.inr (Or.inl haa)
            · exact Or.inl hii
          · rw [hfneg, hfgap]
            rw [adjD_neg_gap]
      · rcases l' with s' | ⟨i', i2'⟩
        · rw [hfgap, hfs]
          rw [adjD_symm, adjD_slot_gap, slotGapD_eq_true]
          dsimp only
          refine ⟨⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩, ?_⟩
          · have hg : g ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
            rw [loOf_ne_zero u hg]
            have hs : s' = gapPred hg := Fin.ext (by rw [gapPred_val]; omega)
            rw [hs, Fin.val_succ]
          · have hg : g ≠ Fin.last k := fun h0 => by rw [h0] at h1; simp at h1
            rw [hiOf_ne_last u hg]
            have hs : s' = gapSucc hg := Fin.ext (by rw [gapSucc_val]; exact h2)
            rw [hs, Fin.val_succ]
          · rintro ⟨ρ, hρ, hpos, hneg, hne1, hne2⟩
            have hfalse : ρ.any (Lit.eval X) = false := by
              refine list_any_eq_false.2 fun l hl => ?_
              by_cases hp : l.pos = true
              · rw [Lit.eval_eq_false_iff]
                exact Or.inl ⟨hp, hgapX g (hpos l hl hp)⟩
              · rw [Lit.eval_eq_false_iff]
                refine Or.inr ⟨Bool.eq_false_iff.2 hp, ?_⟩
                have hv : l.v = (u s').val := hneg l hl (Bool.eq_false_iff.2 hp)
                rw [hv, hXn]
                exact huS s'
            rw [hselj i] at hρ
            rw [hrowtrue i ρ hρ] at hfalse
            exact Bool.noConfusion hfalse
        · rcases i2' with _ | ⟨a', b'⟩ | g'
          · rw [hfgap, hfsel]
            rw [adjD_symm, adjD_sel_gap, selGapD_eq_true]
            dsimp only
            rw [hseli i']
            intro h
            have hii : i' = i := Fin.ext h
            subst hii
            rfl
          · rw [hfgap, hfneg]
            rw [adjD_symm, adjD_neg_gap]
          · rw [hfgap, hfgap]
            rw [adjD_gap_gap, Bool.and_eq_true, decide_eq_true_iff]
            dsimp only
            have hcom : i = i' → sj i = sj i' ∧
                (¬ ∃ ρ ∈ (leafOf cnf ↑i (sj i)).piRows,
                  HBetween ρ ↑(loOf u g) ↑(hiOf u g) ↑(loOf u g') ↑(hiOf u g')) ∧
                (¬ ∃ ρ ∈ (leafOf cnf ↑i' (sj i')).piRows,
                  HBetween ρ ↑(loOf u g) ↑(hiOf u g) ↑(loOf u g') ↑(hiOf u g')) := by
              intro hii
              subst hii
              have hc : ¬ ∃ ρ ∈ (leafOf cnf ↑i (sj i)).piRows,
                  HBetween ρ ↑(loOf u g) ↑(hiOf u g) ↑(loOf u g') ↑(hiOf u g') := by
                rintro ⟨ρ, hρ, hall1, hin1, hin2, hall⟩
                have hfalse : ρ.any (Lit.eval X) = false := by
                  refine list_any_eq_false.2 fun l hl => ?_
                  rw [Lit.eval_eq_false_iff]
                  refine Or.inl ⟨hall1 l hl, ?_⟩
                  rcases hall l hl with h | h
                  · exact hgapX g h
                  · exact hgapX g' h
                rw [hrowtrue i ρ hρ] at hfalse
                exact Bool.noConfusion hfalse
              exact ⟨rfl, hc, hc⟩
            refine ⟨?_, ?_⟩
            · by_cases hii : i = i'
              · subst hii
                exact Or.inr (fun e => hne (by rw [e]))
              · exact Or.inl hii
            · rw [gapGapD_eq_true', hselj i, hselj i']
              rintro ⟨h1, h2⟩
              have hii : i = i' := Fin.ext h1
              exact hcom hii
  -- the clique
  refine ⟨Finset.univ.image f, (SimpleGraph.isNClique_iff _).2 ⟨?_, ?_⟩⟩
  · intro a ha b hb hab
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hb
    exact hadj l l' (fun e => hab (by rw [e]))
  · rw [Finset.card_image_of_injective _ hinjf, Finset.card_univ, card_Lev]

/-! ### A clique gives a satisfying assignment -/

/-- A vertex on a slot level is a slot with that index. -/
theorem eq_slot_of_lv {k n m W R : ℕ} {cnf : List (List Leaf)} {s : Fin k}
    {x : Vert k n m W R cnf} (h : lv x = Sum.inl s) : ∃ u : Fin n, x = Sum.inl ⟨s, u⟩ := by
  rcases x with q | q | q | q
  · rw [lv_slot] at h
    have hs : q.s = s := Sum.inl.inj h
    subst hs
    exact ⟨q.u, by cases q; rfl⟩
  · simp [lv_sel] at h
  · simp [lv_neg] at h
  · simp [lv_gap] at h

/-- A vertex on a selection level is a valid selection of that clause. -/
theorem eq_sel_of_lv {k n m W R : ℕ} {cnf : List (List Leaf)} {i : Fin m}
    {x : Vert k n m W R cnf} (h : lv x = Sum.inr (i, Sum.inl ())) :
    ∃ (q : SelR m W R k) (hq : selValidD cnf q.i q.j q.r q.p1 q.p2 = true),
      x = Sum.inr (Sum.inl ⟨q, hq⟩) ∧ q.i = i := by
  rcases x with q | q | q | q
  · simp [lv_slot] at h
  · rw [lv_sel] at h
    exact ⟨q.1, q.2, rfl, (Prod.mk.inj (Sum.inr.inj h)).1⟩
  · simp [lv_neg] at h
  · simp [lv_gap] at h

/-- A vertex on a certificate level is a valid certificate of that clause and pair of slots. -/
theorem eq_neg_of_lv {k n m W R : ℕ} {cnf : List (List Leaf)} {i : Fin m} {a b : Fin k}
    {x : Vert k n m W R cnf} (h : lv x = Sum.inr (i, Sum.inr (Sum.inl (a, b)))) :
    ∃ (q : NegR m k W R n) (hq : negValidD cnf q.i q.s q.s' q.j q.r q.u q.u' = true),
      x = Sum.inr (Sum.inr (Sum.inl ⟨q, hq⟩)) ∧ q.i = i ∧ q.s = a ∧ q.s' = b := by
  rcases x with q | q | q | q
  · simp [lv_slot] at h
  · simp [lv_sel] at h
  · rw [lv_neg] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
    obtain ⟨h3, h4⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h2))
    exact ⟨q.1, q.2, rfl, h1, h3, h4⟩
  · simp [lv_gap] at h

/-- A vertex on a gap level is a valid gap of that clause and index. -/
theorem eq_gap_of_lv {k n m W R : ℕ} {cnf : List (List Leaf)} {i : Fin m} {g : Fin (k + 1)}
    {x : Vert k n m W R cnf} (h : lv x = Sum.inr (i, Sum.inr (Sum.inr g))) :
    ∃ (q : GapR m k W n) (hq : gapValidD k cnf q.i q.g q.j q.lo q.hi = true),
      x = Sum.inr (Sum.inr (Sum.inr ⟨q, hq⟩)) ∧ q.i = i ∧ q.g = g := by
  rcases x with q | q | q | q
  · simp [lv_slot] at h
  · simp [lv_sel] at h
  · simp [lv_neg] at h
  · rw [lv_gap] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact ⟨q.1, q.2, rfl, h1, Sum.inr.inj (Sum.inr.inj h2)⟩

/-- The variables of a row of a product of sums with no positive literal falsify it. -/
theorem Leaf.mem_negSets_pi {z : Leaf} (hp : z.isPi = true) {r : ℕ} {ρ : List Lit}
    (hρ : ρ ∈ z.g.lits) (hall : ∀ l ∈ ρ, l.pos = false) : ρ.map Lit.v ∈ z.negSets r := by
  have hall' : ρ.all (fun l => !l.pos) = true :=
    List.all_eq_true.2 fun l hl => by simpa using hall l hl
  unfold Leaf.negSets
  rw [((Leaf.isPi_eq_true z).1 hp).1]
  simp only [Leaf.isSigma_eq_false_of_isPi hp, Bool.cond_false, Leaf.piRows_of_isPi hp]
  exact List.mem_map.2 ⟨ρ, List.mem_filter.2 ⟨hρ, hall'⟩, rfl⟩

/-- A negative literal of the selected row of a sum of products falsifies it. -/
theorem Leaf.mem_negSets_sigma {z : Leaf} (hs : z.isSigma = true) {r : ℕ} {l : Lit}
    (hl : l ∈ z.rowOf r) (hp : l.pos = false) : [l.v] ∈ z.negSets r := by
  unfold Leaf.negSets
  rw [((Leaf.isSigma_eq_true z).1 hs).1]
  simp only [hs, Bool.cond_true]
  exact List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, by simpa using hp⟩, rfl⟩

/-- A negative literal leaf is falsified by its variable. -/
theorem Leaf.mem_negSets_lit_neg {z : Leaf} (hb : z.isBig = false) (hp : z.l.pos = false) {r : ℕ} :
    [z.l.v] ∈ z.negSets r := by
  unfold Leaf.negSets
  rw [hb]
  simp only [Bool.cond_false, hp, Bool.cond_false, List.mem_cons, List.not_mem_nil, or_false]

/-- A list of at most two elements containing two distinct elements consists of them. -/
theorem row_two {α : Type} {l0 l1 : α} {ρ : List α} (h0 : l0 ∈ ρ) (h1 : l1 ∈ ρ) (hne : l0 ≠ l1)
    (h2 : ρ.length ≤ 2) : ∀ l ∈ ρ, l = l0 ∨ l = l1 := by
  cases ρ with
  | nil => cases h0
  | cons a rest =>
    cases rest with
    | nil =>
      exfalso
      have e0 : l0 = a := List.mem_singleton.1 h0
      have e1 : l1 = a := List.mem_singleton.1 h1
      exact hne (e0.trans e1.symm)
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        have h0' : l0 = a ∨ l0 = b := by
          rcases List.mem_cons.1 h0 with e | e
          · exact Or.inl e
          · exact Or.inr (List.mem_singleton.1 e)
        have h1' : l1 = a ∨ l1 = b := by
          rcases List.mem_cons.1 h1 with e | e
          · exact Or.inl e
          · exact Or.inr (List.mem_singleton.1 e)
        have hne' : ¬ (l0 = a ∧ l1 = a) := fun h => hne (h.1.trans h.2.symm)
        have hne'' : ¬ (l0 = b ∧ l1 = b) := fun h => hne (h.1.trans h.2.symm)
        intro l hl
        rcases List.mem_cons.1 hl with e | e
        · rcases h0' with e0 | e0
          · exact Or.inl (e.trans e0.symm)
          · rcases h1' with e1 | e1
            · exact Or.inr (e.trans e1.symm)
            · exact absurd ⟨e0, e1⟩ hne''
        · have el : l = b := List.mem_singleton.1 e
          rcases h1' with e1 | e1
          · rcases h0' with e0 | e0
            · exact absurd ⟨e0, e1⟩ hne'
            · exact Or.inl (el.trans e0.symm)
          · exact Or.inr (el.trans e1.symm)
      | cons c rest3 =>
        exfalso
        simp at h2

/-- **A leaf with certificates is true.** The slots `u` hold the true variables; a required
variable is held by a slot; no falsifying set of variables is within two slots; no row of
positive literals lies in, or spans, the gaps `(lo g, hi g)`; no row has its negative literals on
a slot and its positive literals in a gap; every false variable is in a gap. -/
theorem goodSel_of_cert {k n : ℕ} {z : Leaf} {r : ℕ} {X : ℕ → Bool} (u : Fin k → Fin n)
    (huS : ∀ s, X (u s).val = true)
    (hfind : ∀ a : Fin n, X a.val = true → ∃ s, u s = a)
    (hsel : z.selRowOK r = true)
    (hreq : ∀ a ∈ z.reqs r, ∃ s : Fin k, (u s).val = a)
    (hneg : ∀ N ∈ z.negSets r, ∀ s s' : Fin k, ¬ ∀ a ∈ N, a = (u s).val ∨ a = (u s').val)
    (lo hi : Fin (k + 1) → Fin (n + 1))
    (hhin : ∀ g ρ, ρ ∈ z.piRows → ¬ HIn ρ ↑(lo g) ↑(hi g))
    (hbetween : ∀ g g' : Fin (k + 1), g ≠ g' → ∀ ρ ∈ z.piRows,
      ¬ HBetween ρ ↑(lo g) ↑(hi g) ↑(lo g') ↑(hi g'))
    (hcrow : ∀ (s : Fin k) (g : Fin (k + 1)) ρ, ρ ∈ z.piRows → ¬ CRow ρ ↑(lo g) ↑(hi g) ↑(u s))
    (hcover : ∀ a : Fin n, X a.val = false → ∃ g, InGap ↑(lo g) ↑(hi g) a.val)
    (hbelow : (z.isBig = false → z.l.v < n) ∧ ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n)
    (hnarrow : z.g.width ≤ 2) :
    z.GoodSel X r ∧ ∀ ρ ∈ z.piRows, ρ.any (Lit.eval X) = true := by
  have hXfalse : ∀ a : ℕ, a < n → (∀ s, (u s).val ≠ a) → X a = false := by
    intro a ha hall
    cases hXa : X a with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨s, hs⟩ := hfind ⟨a, ha⟩ hXa
      exact hall s (congrArg Fin.val hs)
  have hXtrue : ∀ a : ℕ, a < n → X a = true → ∃ s : Fin k, (u s).val = a := by
    intro a ha hXa
    obtain ⟨s, hs⟩ := hfind ⟨a, ha⟩ hXa
    exact ⟨s, congrArg Fin.val hs⟩
  obtain ⟨h1, h2, h3⟩ := (Leaf.selRowOK_eq_true z r).1 hsel
  -- the product of sums
  have hpiall : ∀ ρ ∈ z.piRows, ρ.any (Lit.eval X) = true := by
    intro ρ hρ
    by_contra hfalse
    have hall := list_any_eq_false.1 (Bool.eq_false_iff.2 hfalse)
    have hp : z.isPi = true := by
      by_contra hp'
      rw [Leaf.piRows_of_not_isPi (Bool.eq_false_iff.2 hp')] at hρ
      exact absurd hρ (by simp)
    have hρ' : ρ ∈ z.g.lits := Leaf.piRows_of_isPi hp ▸ hρ
    have hne : ρ ≠ [] := h3 hp |>.2 ρ hρ'
    have hlen : ρ.length ≤ 2 := Big.length_le_of_width_le hnarrow hρ'
    have hallneg : ∀ l ∈ ρ, l.pos = false → X l.v = true := by
      intro l hl hp'
      rcases Lit.eval_eq_false_iff.1 (hall l hl) with h | h
      · exact Bool.noConfusion (h.1.symm.trans hp')
      · exact h.2
    have hallpos : ∀ l ∈ ρ, l.pos = true → X l.v = false := by
      intro l hl hp'
      rcases Lit.eval_eq_false_iff.1 (hall l hl) with h | h
      · exact h.2
      · exact Bool.noConfusion (h.1.symm.trans hp')
    by_cases hex : ∃ l ∈ ρ, l.pos = false
    · obtain ⟨l0, hl0, hp0⟩ := hex
      have h0 : X l0.v = true := hallneg l0 hl0 hp0
      have hlt0 : l0.v < n := hbelow.2 ρ hρ' l0 hl0
      obtain ⟨t0, ht0⟩ := hXtrue l0.v hlt0 h0
      by_cases hex2 : ∃ l ∈ ρ, l.pos = true
      · obtain ⟨l1, hl1, hp1⟩ := hex2
        have h1' : X l1.v = false := hallpos l1 hl1 hp1
        have hlt1 : l1.v < n := hbelow.2 ρ hρ' l1 hl1
        obtain ⟨g, hg⟩ := hcover ⟨l1.v, hlt1⟩ h1'
        have h01 : l0 ≠ l1 := fun e => Bool.noConfusion (hp0.symm.trans ((congrArg Lit.pos e).trans hp1))

        have hmem := row_two hl0 hl1 h01 hlen
        have hc : CRow ρ ↑(lo g) ↑(hi g) ↑(u t0) :=
          ⟨fun l hl hpl => by
              rcases hmem l hl with rfl | rfl
              · exact Bool.noConfusion (hpl.symm.trans hp0)
              · exact hg,
            fun l hl hnl => by
              rcases hmem l hl with rfl | rfl
              · exact ht0.symm
              · exact Bool.noConfusion (hnl.symm.trans hp1),
            ⟨l1, hl1, hp1⟩, ⟨l0, hl0, hp0, ht0.symm⟩⟩
        exact hcrow t0 g ρ hρ hc
      · push Not at hex2
        have hallneg' : ∀ l ∈ ρ, l.pos = false := fun l hl => Bool.eq_false_iff.2 (hex2 l hl)
        obtain ⟨t1, t2, h12⟩ := two_of_row (R := fun a s => (u s).val = a) hne hlen
          (fun l hl => hXtrue l.v (hbelow.2 ρ hρ' l hl) (hallneg l hl (hallneg' l hl)))
        have hmem' : ρ.map Lit.v ∈ z.negSets r := Leaf.mem_negSets_pi hp hρ' hallneg'
        refine hneg _ hmem' t1 t2 (fun a ha => ?_)
        obtain ⟨l, hl, hlv⟩ := List.mem_map.1 ha
        rw [← hlv]
        exact (h12 l hl).imp Eq.symm Eq.symm
    · push Not at hex
      have hallpos' : ∀ l ∈ ρ, l.pos = true := by
        intro l hl
        cases hb : l.pos with
          | true => rfl
          | false => exact absurd hb (hex l hl)
      obtain ⟨g1, g2, hg12⟩ := two_of_row (R := fun a g => InGap ↑(lo g) ↑(hi g) a) hne hlen
        (fun l hl => hcover ⟨l.v, hbelow.2 ρ hρ' l hl⟩ (hallpos l hl (hallpos' l hl)))
      by_cases heq : g1 = g2
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil ρ hne
        exact hhin g1 ρ hρ ⟨hallpos', ⟨l, hl, hallpos' l hl⟩, fun l hl => ((hg12 l hl).elim id (fun h => heq ▸ h))⟩
      · by_cases hex1 : ∃ l ∈ ρ, InGap ↑(lo g1) ↑(hi g1) l.v
        · by_cases hex2 : ∃ l ∈ ρ, InGap ↑(lo g2) ↑(hi g2) l.v
          · obtain ⟨l1, hl1, hi1⟩ := hex1
            obtain ⟨l2, hl2, hi2⟩ := hex2
            exact hbetween g1 g2 heq ρ hρ ⟨hallpos', ⟨l1, hl1, hi1⟩, ⟨l2, hl2, hi2⟩, hg12⟩
          · push Not at hex2
            obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil ρ hne
            exact hhin g1 ρ hρ ⟨hallpos', ⟨l, hl, hallpos' l hl⟩, fun l hl => (hg12 l hl).resolve_right (hex2 l hl)⟩
        · push Not at hex1
          obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil ρ hne
          exact hhin g2 ρ hρ ⟨hallpos', ⟨l, hl, hallpos' l hl⟩, fun l hl => (hg12 l hl).resolve_left (hex1 l hl)⟩
  -- every literal of the selected row of a sum of products is true
  have hall_of_row : ∀ hs : z.isSigma = true, ∀ l ∈ z.rowOf r, Lit.eval X l = true := by
    intro hs l hl
    by_cases hp : l.pos = true
    · show (X l.v == l.pos) = true
      rw [hp]
      have hmem : l.v ∈ z.reqs r := (Leaf.mem_reqs_of_isSigma hs r).2 ⟨l, hl, hp, rfl⟩
      obtain ⟨s, hs'⟩ := hreq l.v hmem
      rw [← hs']
      exact huS s
    · have hp' : l.pos = false := Bool.eq_false_iff.2 hp
      show (X l.v == l.pos) = true
      rw [hp']
      have hlt : l.v < n := hbelow.2 _ (Leaf.rowOf_mem z (h2 hs)) l hl
      have hXf : X l.v = false := by
        have hnone : ∀ s : Fin k, (u s).val ≠ l.v := by
            intro s hseq
            exact hneg [l.v] (Leaf.mem_negSets_sigma hs hl (Bool.eq_false_iff.2 hp)) s s
              (fun a ha => Or.inl ((List.mem_singleton.1 ha).trans hseq.symm))
        rw [hXfalse l.v hlt hnone]
      rw [hXf]
      rfl
  -- the value of the leaf, and the selected row
  refine ⟨⟨hsel, ?_, ?_⟩, hpiall⟩
  · rcases Leaf.isPi_or_isSigma_or_lit z with hp | hs | hl
    · exact Leaf.eval_pi_of_rows hp (fun ρ hρ => hpiall ρ (Leaf.piRows_of_isPi hp ▸ hρ))
    · exact Leaf.eval_sigma_of_row hs (h2 hs) (List.all_eq_true.2 (hall_of_row hs))
    · rw [Leaf.eval_of_lit hl]
      show (X z.l.v == z.l.pos) = true
      by_cases hp : z.l.pos = true
      · rw [hp]
        have hmem : z.l.v ∈ z.reqs r := by
          rw [Leaf.reqs_lit_pos hl hp]
          exact List.mem_singleton.2 rfl
        obtain ⟨s, hs'⟩ := hreq z.l.v hmem
        rw [← hs', huS s]
        rfl
      · have hp' : z.l.pos = false := Bool.eq_false_iff.2 hp
        rw [hp']
        show (X z.l.v == false) = true
        have hnone : ∀ s : Fin k, (u s).val ≠ z.l.v := by
            intro s hseq
            exact hneg [z.l.v] (Leaf.mem_negSets_lit_neg hl hp') s s
              (fun a ha => Or.inl ((List.mem_singleton.1 ha).trans hseq.symm))
        rw [hXfalse z.l.v (hbelow.1 hl) hnone]
        rfl
  · intro hs
    exact List.all_eq_true.2 (hall_of_row hs)

/-- An element of a list of length at most two is its first or its second entry. -/
theorem mem_le_two_getD {α : Type} {l : List α} (d : α) {a : α} (h : a ∈ l) (h2 : l.length ≤ 2) :
    a = l.getD 0 d ∨ a = l.getD 1 d := by
  cases l with
  | nil => cases h
  | cons b l =>
    cases l with
    | nil => exact Or.inl (List.mem_singleton.1 h)
    | cons c l =>
      cases l with
      | nil =>
        rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl rfl
        · rw [List.mem_singleton.1 h]
          exact Or.inr rfl
      | cons e l =>
        exfalso
        simp at h2

/-- An element of a list of length at most two is its first entry, or its second entry when
there is one. -/
theorem mem_le_two_getD' {α : Type} {l : List α} (d : α) {a : α} (h : a ∈ l) (h2 : l.length ≤ 2) :
    a = l.getD 0 d ∨ (1 < l.length ∧ a = l.getD 1 d) := by
  cases l with
  | nil => cases h
  | cons b l =>
    cases l with
    | nil => exact Or.inl (List.mem_singleton.1 h)
    | cons c l =>
      cases l with
      | nil =>
        rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl rfl
        · rw [List.mem_singleton.1 h]
          exact Or.inr ⟨by simp, rfl⟩
      | cons e l =>
        exfalso
        simp at h2

/-- A leaf of a narrow normal form has at most two required variables, all its variables are
below `n`, and its large gate has width at most two. -/
theorem leaf_facts {n : ℕ} {cnf : List (List Leaf)}
    (hnarrow : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ 2)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n)
    {z : Leaf} (hz : ∃ cl ∈ cnf, z ∈ cl) {r : ℕ} (hsel : z.selRowOK r = true) :
    (z.reqs r).length ≤ 2 ∧ ((z.isBig = false → z.l.v < n) ∧ ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n) ∧
      z.g.width ≤ 2 := by
  obtain ⟨cl, hcl1, hcl2⟩ := hz
  obtain ⟨h1, h2, h3⟩ := (Leaf.selRowOK_eq_true z r).1 hsel
  refine ⟨?_, hbelow cl hcl1 z hcl2, hnarrow cl hcl1 z hcl2⟩
  rcases Leaf.isPi_or_isSigma_or_lit z with hp | hs | hl
  · rw [Leaf.reqs_pi hp]
    simp
  · rw [Leaf.reqs_sigma hs, List.length_map]
    exact (List.length_filter_le _ _).trans
      (Big.length_le_of_width_le (hnarrow cl hcl1 z hcl2) (Leaf.rowOf_mem z (h2 hs)))
  · by_cases hp : z.l.pos = true
    · rw [Leaf.reqs_lit_pos hl hp]
      simp
    · rw [Leaf.reqs_lit_neg hl (Bool.eq_false_iff.2 hp)]
      simp

set_option maxHeartbeats 4000000 in
/-- **A clique gives a satisfying assignment.** For a narrow normal form, a clique of the
graph with `k + m (1 + k² + k + 1)` vertices gives an assignment with exactly `k` true variables
that satisfies the clauses. -/
theorem cnfEval_of_clique {k n W R : ℕ} (_h_R : 1 ≤ R) {cnf : List (List Leaf)}
    (_h_W : ∀ cl ∈ cnf, cl.length ≤ W)
    (_h_Rw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hnarrow : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ 2)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n)
    {t : Finset (Vert k n cnf.length W R cnf)}
    (hcl : (wcG k cnf n cnf.length W R).IsNClique (k + cnf.length * (1 + k * k + (k + 1))) t) :
    ∃ x : Fin n → Bool, (univ.filter fun i => x i = true).card = k ∧
        cnfEval (fun a => (List.ofFn x).getD a false) cnf = true := by
  classical
  have hcard : Fintype.card (Lev k cnf.length) = k + cnf.length * (1 + k * k + (k + 1)) :=
    card_Lev k cnf.length
  have hcl' : (wcG k cnf n cnf.length W R).IsNClique (Fintype.card (Lev k cnf.length)) t := by
    rw [hcard]
    exact hcl
  obtain ⟨f, hlv, hinj, hmem, hcov⟩ := exists_choice_of_clique hcl'
  have hadj := adj_of_choice hcl' hinj hmem
  -- adjacency of the vertices on two distinct levels, as an equation of descriptors
  have hdesc : ∀ (l l' : Lev k cnf.length), l ≠ l' →
      adjD k cnf (numD (f l)) (numD (f l')) = true := by
    intro l l' hne
    have := (wcG_adj.1 (hadj l l' hne)).2
    exact this
  -- the slots
  have hslot : ∀ s : Fin k, ∃ u : Fin n, f (Sum.inl s) = Sum.inl ⟨s, u⟩ :=
    fun s => eq_slot_of_lv (hlv (Sum.inl s))
  choose u hu using hslot
  have hmono : ∀ s s' : Fin k, s < s' → u s < u s' := by
    intro s s' h
    have h2 := hdesc _ _ (fun e => by rw [Sum.inl.injEq] at e; exact absurd e (fun e' => Nat.not_le.2 h (Fin.le_of_eq e')))
    rw [hu, hu] at h2
    rw [adjD_slot_slot, slotSlotD_eq_true] at h2
    dsimp only at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd h3 (Nat.lt_asymm (Fin.lt_def.1 h))
    · exact h4
  have huinj : Function.Injective u := StrictMono.injective (fun a b h => hmono a b h)
  -- the selections
  have hselv : ∀ i : Fin cnf.length, ∃ (q : SelR cnf.length W R k) (hq : _ = true),
      f (Sum.inr (i, Sum.inl ())) = Sum.inr (Sum.inl ⟨q, hq⟩) ∧ q.i = i :=
    fun i => eq_sel_of_lv (hlv (Sum.inr (i, Sum.inl ())))
  choose qsel hqselV hqselEq hqseli using hselv
  -- the certificates
  have hnegv : ∀ (i : Fin cnf.length) (a b : Fin k), ∃ (q : NegR cnf.length k W R n) (hq : _ = true),
      f (Sum.inr (i, Sum.inr (Sum.inl (a, b)))) = Sum.inr (Sum.inr (Sum.inl ⟨q, hq⟩)) ∧
        q.i = i ∧ q.s = a ∧ q.s' = b :=
    fun i a b => eq_neg_of_lv (hlv (Sum.inr (i, Sum.inr (Sum.inl (a, b)))))
  choose qneg hqnegV hqnegEq hqnegi hqnegs hqnegs' using hnegv
  -- the gaps
  have hgapv : ∀ (i : Fin cnf.length) (g : Fin (k + 1)), ∃ (q : GapR cnf.length k W n) (hq : _ = true),
      f (Sum.inr (i, Sum.inr (Sum.inr g))) = Sum.inr (Sum.inr (Sum.inr ⟨q, hq⟩)) ∧
        q.i = i ∧ q.g = g :=
    fun i g => eq_gap_of_lv (hlv (Sum.inr (i, Sum.inr (Sum.inr g))))
  choose qgap hqgapV hqgapEq hqgapi hqgapg using hgapv
  -- the assignment: the true variables are the slots
  have hcard' : (univ.filter fun a : Fin n => decide (a ∈ univ.image u) = true).card = k := by
    have hf : univ.filter (fun a : Fin n => decide (a ∈ univ.image u) = true) = univ.image u := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [hf, Finset.card_image_of_injective _ huinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun a => decide (a ∈ univ.image u), hcard', ?_⟩
  set X : ℕ → Bool := fun a => (List.ofFn (fun a => decide (a ∈ univ.image u))).getD a false with hX
  have hXn : ∀ a : Fin n, X a.val = decide (a ∈ univ.image u) := by
    intro a
    have h1 : (List.ofFn (fun a => decide (a ∈ univ.image u))).getD a.val false =
        (List.ofFn (fun a => decide (a ∈ univ.image u)))[a.val] :=
      List.getD_of_lt (by simp [List.length_ofFn]) false
    show (List.ofFn (fun a => decide (a ∈ univ.image u))).getD a.val false = _
    rw [h1]
    simp
  have huS : ∀ s : Fin k, X (u s).val = true := by
    intro s
    rw [hXn]
    simp
  have hfind : ∀ a : Fin n, X a.val = true → ∃ s, u s = a := by
    intro a h
    rw [hXn] at h
    have ha : a ∈ univ.image u := by simpa using h
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 ha
    exact ⟨s, hs⟩
  have hnotmem : ∀ a : Fin n, X a.val = false → ∀ s, u s ≠ a := by
    intro a h s hs
    rw [hXn] at h
    have ha : a ∉ univ.image u := by simpa using h
    exact ha (Finset.mem_image.2 ⟨s, Finset.mem_univ _, hs⟩)
  -- the adjacency facts
  have hselgap : ∀ (i : Fin cnf.length) (g : Fin (k + 1)), (qsel i).j.val = (qgap i g).j.val := by
    intro i g
    have h2 := hdesc (Sum.inr (i, Sum.inl ())) (Sum.inr (i, Sum.inr (Sum.inr g)))
      (fun h => by simp at h)
    rw [hqselEq i, hqgapEq i g, adjD_sel_gap, selGapD_eq_true] at h2
    dsimp only at h2
    exact h2 (congrArg Fin.val (by rw [hqseli i, hqgapi i g]))
  have hselneg : ∀ (i : Fin cnf.length) (a b : Fin k),
      (qneg i a b).j.val = (qsel i).j.val ∧ (qneg i a b).r.val = (qsel i).r.val := by
    intro i a b
    have h2 := hdesc (Sum.inr (i, Sum.inl ())) (Sum.inr (i, Sum.inr (Sum.inl (a, b))))
      (fun h => by simp at h)
    rw [hqselEq i, hqnegEq i a b, adjD_sel_neg, selNegD_eq_true] at h2
    dsimp only at h2
    have hi : (qsel i).i = (qneg i a b).i := by rw [hqseli i, hqnegi i]
    have h4 := h2 (congrArg Fin.val hi)
    exact ⟨h4.1.symm, h4.2.symm⟩
  have hslotneg : ∀ (i : Fin cnf.length) (a b : Fin k),
      (qneg i a b).u = u a ∧ (qneg i a b).u' = u b := by
    intro i a b
    have h2 := hdesc (Sum.inl a) (Sum.inr (i, Sum.inr (Sum.inl (a, b))))
      (fun h => by simp at h)
    rw [hu a, hqnegEq i a b, adjD_slot_neg, slotNegD_eq_true] at h2
    dsimp only at h2
    have h3 := hdesc (Sum.inl b) (Sum.inr (i, Sum.inr (Sum.inl (a, b))))
      (fun h => by simp at h)
    rw [hu b, hqnegEq i a b, adjD_slot_neg, slotNegD_eq_true] at h3
    dsimp only at h3
    exact ⟨Fin.ext ((h2.1 (congrArg Fin.val (hqnegs i a b).symm)).symm),
      Fin.ext ((h3.2 (congrArg Fin.val (hqnegs' i a b).symm)).symm)⟩
  have hslotgap : ∀ (s : Fin k) (i : Fin cnf.length) (g : Fin (k + 1)),
      ¬ ∃ ρ ∈ (leafOf cnf ↑(qgap i g).i ↑(qgap i g).j).piRows,
        CRow ρ ↑(qgap i g).lo ↑(qgap i g).hi ↑(u s) := by
    intro s i g
    have h2 := hdesc (Sum.inl s) (Sum.inr (i, Sum.inr (Sum.inr g)))
      (fun h => by simp at h)
    rw [hu s, hqgapEq i g, adjD_slot_gap, slotGapD_eq_true] at h2
    exact h2.2
  have hgapgap : ∀ (i : Fin cnf.length) (g g' : Fin (k + 1)), g ≠ g' →
      ¬ ∃ ρ ∈ (leafOf cnf ↑i ↑(qsel i).j).piRows,
        HBetween ρ ↑(qgap i g).lo ↑(qgap i g).hi ↑(qgap i g').lo ↑(qgap i g').hi := by
    intro i g g' hne
    have h2 := hdesc (Sum.inr (i, Sum.inr (Sum.inr g))) (Sum.inr (i, Sum.inr (Sum.inr g')))
      (fun h => hne (Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj h)))))
    rw [hqgapEq i g, hqgapEq i g', adjD_gap_gap, Bool.and_eq_true, decide_eq_true_iff,
      gapGapD_eq_true'] at h2
    dsimp only at h2
    rw [hqgapi i g, hqgapi i g', hqgapg i g, hqgapg i g', ← hselgap i g, ← hselgap i g'] at h2
    exact (h2.2 ⟨rfl, fun e => hne (Fin.ext e)⟩).2.1
  -- the slot–selection adjacency
  have hslotgapP : ∀ (s : Fin k) (i : Fin cnf.length) (g : Fin (k + 1)),
      slotGapP k ↑s ↑(u s) ↑(qgap i g).g ↑(qgap i g).lo ↑(qgap i g).hi := by
    intro s i g
    have h2 := hdesc (Sum.inl s) (Sum.inr (i, Sum.inr (Sum.inr g)))
      (fun h => by simp at h)
    rw [hu s, hqgapEq i g, adjD_slot_gap, slotGapD_eq_true] at h2
    dsimp only at h2
    exact h2.1
  have hslotgap : ∀ (s : Fin k) (i : Fin cnf.length) (g : Fin (k + 1)),
      ¬ ∃ ρ ∈ (leafOf cnf ↑(qgap i g).i ↑(qgap i g).j).piRows,
        CRow ρ ↑(qgap i g).lo ↑(qgap i g).hi ↑(u s) := by
    intro s i g
    have h2 := hdesc (Sum.inl s) (Sum.inr (i, Sum.inr (Sum.inr g)))
      (fun h => by simp at h)
    rw [hu s, hqgapEq i g, adjD_slot_gap, slotGapD_eq_true] at h2
    dsimp only at h2
    exact h2.2
  have hslotsel : ∀ (s : Fin k) (i : Fin cnf.length),
      slotSelP cnf ↑s ↑(u s) ↑(qsel i).i ↑(qsel i).j ↑(qsel i).r ↑(qsel i).p1 ↑(qsel i).p2 := by
    intro s i
    have h2 := hdesc (Sum.inl s) (Sum.inr (i, Sum.inl ())) (fun h => by simp at h)
    rw [hu s, hqselEq i, adjD_slot_sel, slotSelD_eq_true] at h2
    dsimp only at h2
    exact h2
  -- the leaf of each clause is in the normal form
  have hleafmem : ∀ i : Fin cnf.length, ∃ cl ∈ cnf, leafOf cnf ↑(qsel i).i ↑(qsel i).j ∈ cl := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := (selValidD_eq_true _ _ _ _ _ _).1 (hqselV i)
    rw [hqseli i]
    rw [hqseli i] at h1
    exact leafOf_mem_cnf cnf (i := i) i.isLt h1
  -- the required variables are held by slots
  have hreq : ∀ (i : Fin cnf.length) (a : ℕ),
      a ∈ (leafOf cnf ↑(qsel i).i ↑(qsel i).j).reqs ↑(qsel i).r → ∃ s : Fin k, (u s).val = a := by
    intro i a ha
    obtain ⟨h1, h2, h3, h4⟩ := (selValidD_eq_true _ _ _ _ _ _).1 (hqselV i)
    obtain ⟨hlen, hbroad, hwidth⟩ := leaf_facts hnarrow hbelow (hleafmem i) h2
    rcases mem_le_two_getD' 0 ha hlen with rfl | ⟨hpos, rfl⟩
    · have hp : (qsel i).p1 ≠ 0 := fun h0 => h3 (List.length_pos_of_mem ha) (congrArg Fin.val h0)
      obtain ⟨t, ht⟩ := Fin.succ_of_ne_zero hp
      exact ⟨t, (hslotsel t i).1 (by rw [ht, Fin.val_succ])⟩
    · have hp : (qsel i).p2 ≠ 0 := fun h0 => h4 hpos (congrArg Fin.val h0)
      obtain ⟨t, ht⟩ := Fin.succ_of_ne_zero hp
      exact ⟨t, (hslotsel t i).2 (by rw [ht, Fin.val_succ])⟩
  -- no falsifying set of variables is within two slots
  have hneg' : ∀ (i : Fin cnf.length) (s s' : Fin k),
      ∀ N ∈ (leafOf cnf ↑(qsel i).i ↑(qsel i).j).negSets ↑(qsel i).r,
        ¬ ∀ a ∈ N, a = (u s).val ∨ a = (u s').val := by
    intro i s s' N hN
    obtain ⟨h1, h2, h3⟩ :=
      (negValidD_eq_true _ _ _ _ _ _ _ _).1 (hqnegV i s s')
    have hN' : N ∈ (leafOf cnf ↑(qneg i s s').i ↑(qneg i s s').j).negSets ↑(qneg i s s').r := by
      rw [hqnegi i, (hselneg i s s').1, (hselneg i s s').2]
      rw [hqseli i] at hN
      exact hN
    intro hall
    apply h3 N hN'
    rw [(hslotneg i s s').1, (hslotneg i s s').2]
    exact hall
  -- no row of positive literals lies in a gap
  have hhin : ∀ (i : Fin cnf.length) (g : Fin (k + 1)) (ρ : List Lit),
      ρ ∈ (leafOf cnf ↑(qsel i).i ↑(qsel i).j).piRows →
        ¬ HIn ρ ↑(qgap i g).lo ↑(qgap i g).hi := by
    intro i g ρ hρ
    obtain ⟨h1, h2, h3⟩ := (gapValidD_eq_true _ _ _ _ _ _ _).1 (hqgapV i g)
    intro hH
    apply h3
    refine ⟨ρ, ?_, hH⟩
    rw [hqgapi i g, ← hselgap i g]
    rw [hqseli i] at hρ
    exact hρ
  -- no row of positive literals spans two gaps
  have hbetween : ∀ (i : Fin cnf.length) (g g' : Fin (k + 1)), g ≠ g' → ∀ ρ ∈
      (leafOf cnf ↑(qsel i).i ↑(qsel i).j).piRows,
        ¬ HBetween ρ ↑(qgap i g).lo ↑(qgap i g).hi ↑(qgap i g').lo ↑(qgap i g').hi := by
    intro i g g' hne ρ hρ hH
    apply hgapgap i g g' hne
    refine ⟨ρ, ?_, hH⟩
    rw [hqseli i] at hρ
    exact hρ
  -- no row has its negative literals on a slot and its positive literals in a gap
  have hcrow : ∀ (s : Fin k) (i : Fin cnf.length) (g : Fin (k + 1)) (ρ : List Lit),
      ρ ∈ (leafOf cnf ↑(qsel i).i ↑(qsel i).j).piRows →
        ¬ CRow ρ ↑(qgap i g).lo ↑(qgap i g).hi ↑(u s) := by
    intro s i g ρ hρ hC
    apply hslotgap s i g
    refine ⟨ρ, ?_, hC⟩
    rw [hqgapi i g, ← hselgap i g]
    rw [hqseli i] at hρ
    exact hρ
  -- every false variable is in a gap
  have hcover : ∀ (i : Fin cnf.length) (a : Fin n), X a.val = false →
      ∃ g : Fin (k + 1), InGap ↑(qgap i g).lo ↑(qgap i g).hi a.val := by
    intro i a h
    obtain ⟨g, hg1, hg2⟩ := exists_gap u hmono (fun s => hnotmem a h s)
    obtain ⟨h1, h2, h3⟩ := (gapValidD_eq_true _ _ _ _ _ _ _).1 (hqgapV i g)
    have hgg : (qgap i g).g = g := hqgapg i g
    refine ⟨g, ⟨?_, ?_⟩⟩
    · by_cases hg0 : g = 0
      · exact Or.inl (h2.1.1 (by rw [hgg]; exact congrArg Fin.val hg0))
      · right
        have hpos : 0 < g.val := by
          have := g.isLt
          by_contra h0
          have : g = 0 := Fin.ext (Nat.le_zero.1 (Nat.not_lt.1 h0))
          exact hg0 this
        have hgp : (gapPred hg0).val + 1 = ↑(qgap i g).g := by rw [hgg, gapPred_val]; omega
        have hs := (hslotgapP (gapPred hg0) i g).1 (by rw [hgg]; exact hpos) hgp
        have hu' : (u (gapPred hg0)).val < a.val :=
          Fin.lt_def.1 (hg1 (gapPred hg0) (by rw [gapPred_val]; omega))
        rw [← hs]
        show (u (gapPred hg0)).val + 1 - 1 < a.val
        omega
    · by_cases hgk : g = Fin.last k
      · exact Or.inl (h2.2.1 (by rw [hgg]; exact congrArg Fin.val hgk))
      · right
        have hgs : (gapSucc hgk).val = ↑(qgap i g).g := by rw [hgg, gapSucc_val hgk]
        have hlt : ↑(qgap i g).g < k := by rw [hgg]; exact Fin.val_lt_last hgk
        have hs := (hslotgapP (gapSucc hgk) i g).2 hlt hgs
        have hu' : a.val < (u (gapSucc hgk)).val :=
          Fin.lt_def.1 (hg2 (gapSucc hgk) (by rw [gapSucc_val]))
        rw [← hs]
        show a.val < (u (gapSucc hgk)).val + 1 - 1
        omega
  -- each clause has a true leaf
  have hgood : ∀ i : Fin cnf.length,
      (leafOf cnf ↑(qsel i).i ↑(qsel i).j).GoodSel X ↑(qsel i).r := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := (selValidD_eq_true _ _ _ _ _ _).1 (hqselV i)
    obtain ⟨hlen, hbroad, hwidth⟩ := leaf_facts hnarrow hbelow (hleafmem i) h2
    exact (goodSel_of_cert u huS hfind h2 (hreq i) (fun N hN s s' => hneg' i s s' N hN)
      (fun g => (qgap i g).lo) (fun g => (qgap i g).hi) (hhin i) (hbetween i) (hcrow · i)
      (hcover i) hbroad hwidth).1
  refine cnfEval_of_forall_getD ?_
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := (selValidD_eq_true _ _ _ _ _ _).1 (hqselV ⟨i, hi⟩)
  have hg := hgood ⟨i, hi⟩
  refine List.any_eq_true.2 ⟨leafOf cnf ↑(qsel ⟨i, hi⟩).i ↑(qsel ⟨i, hi⟩).j, ?_, hg.2.1⟩
  rw [hqseli ⟨i, hi⟩]
  rw [hqseli ⟨i, hi⟩] at h1
  exact leafOf_mem cnf (i := i) h1

/-- **Correctness of the construction.** For a narrow normal form, the graph of the construction
has a clique of `k + m (1 + k² + k + 1)` vertices iff some assignment with exactly `k` true
variables satisfies the clauses. -/
theorem wcGraph_iff {k n W R : ℕ} (hR : 1 ≤ R) {cnf : List (List Leaf)}
    (hW : ∀ cl ∈ cnf, cl.length ≤ W) (hRw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hnarrow : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ 2)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n) :
    (∃ x : Fin n → Bool, (univ.filter fun i => x i = true).card = k ∧
        cnfEval (fun a => (List.ofFn x).getD a false) cnf = true) ↔
    ∃ s : Finset (Fin (wcGraph k cnf n cnf.length W R).m),
      (wcGraph k cnf n cnf.length W R).graph.IsNClique (k + cnf.length * (1 + k * k + (k + 1))) s := by
  rw [wcGraph_clique_iff]
  constructor
  · intro h
    obtain ⟨x, hx1, hx2⟩ := h
    exact clique_of_cnfEval hR (x := x) hx1 hW hRw hnarrow hbelow hx2
  · intro h
    obtain ⟨t, ht⟩ := h
    exact cnfEval_of_clique hR hW hRw hnarrow hbelow ht

end Param

end HasseTreedepth
