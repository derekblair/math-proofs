import MathProofs.HasseTreedepth.WeftClique

/-!
# From a normal form with wide rows to a Clique instance

The graph of `WeftClique.lean` handles the narrow normal forms whose large gates have rows of at
most two literals, which is the normal form of the circuits of depth at most two. This file gives
the construction for **every** width: a conjunction of clauses whose leaves are literals or large
gates whose rows have at most `w` literals, for any `w`. With the normal form of `WeftOne.lean` at
budget `d`, whose rows have at most `2 ^ d` literals, this is the second step of the reduction of
Downey and Fellows from weighted weft-one satisfiability to Clique, for every depth.

A clique has one vertex on each *level*.

* **The assignment.** There are `k` levels of slots `(s, u)`: the `s`-th smallest true variable
  is `u`. Two slots are adjacent only in increasing order.
* **The clauses.** A clause `i` has a *selection* level: a vertex `(i, j, r)` says that clause `i`
  is made true by its leaf `j`, by its row `r` if that leaf is a sum of products.
* **Certificates.** For each tuple of *places* there is a certificate level. A place is a slot
  (`< k`) or a gap (`k + g`). A certificate `(i, j, r, P, U, LO, HI)` names the selected leaf and
  row, a place `P` for each of the `w` positions of a row, the value `U` that each slot place
  claims for its slot, and the ends `LO`, `HI` that each gap place claims for its gap; `P` is a
  number whose digits in base `2k + 1` are the places, and `U`, `LO`, `HI` have their digits in
  base `n + 1`. The certificate is *valid* when it does not show the selected leaf false: no row
  of a product of sums has all its literals false through their places, and no literal of the
  selected row of another leaf is false through its place. A negative literal is false through a
  slot place whose value is its variable; a positive literal is false through a gap place whose
  gap contains its variable.
* **Adjacency.** A certificate is adjacent to a selection of its clause only if it names the same
  leaf and row, and to a slot only if every slot place for that slot holds that value and the
  ends of every gap place are those that the slot forces. So in a clique, whose certificate on a
  level names the selected leaf, the data of the certificate is the data of the slots.

If the selected leaf were false, a row of a product of sums would have all its literals false, or
the selected row of another leaf would have a false literal; each false literal has a place, a
slot or a gap, and the certificate of that tuple of places would be a valid certificate showing
the leaf false. So the selected leaf is true.

* `wG`: the graph; `wGraph`: its code; `wGraph_iff`: it has a clique of `k + m (1 + (2k+1)^w)`
  vertices, `m` the number of clauses, iff some assignment with exactly `k` true variables
  satisfies the clauses.

The number of vertices is a function of `k` and `w` times a power of `n + 1`: each certificate
carries `w` numbers below `n + 1` for each of its three data. The graph of `WeftClique.lean` is
the special case for rows of two literals with fewer vertices; it is kept for the circuits of
depth at most two.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### Digits -/

/-- The digit `t` of `a` in base `b`. -/
def digit (b a t : ℕ) : ℕ := a / b ^ t % b

/-- The number whose digits in base `b` are `f 0, …, f (w - 1)`. -/
def numOf (b w : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range w).map fun t => f t * b ^ t).sum

theorem numOf_zero (b : ℕ) (f : ℕ → ℕ) : numOf b 0 f = 0 := rfl

theorem numOf_succ (b w : ℕ) (f : ℕ → ℕ) : numOf b (w + 1) f = numOf b w f + f w * b ^ w := by
  simp only [numOf, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

theorem digit_lt {b : ℕ} (hb : 0 < b) (a t : ℕ) : digit b a t < b :=
  Nat.mod_lt (a / b ^ t) (y := b) hb

theorem numOf_lt (hb : 0 < b) (w : ℕ) (f : ℕ → ℕ) (hf : ∀ t, f t < b) : numOf b w f < b ^ w := by
  induction w with
  | zero => simp [numOf_zero]
  | succ w ih =>
    rw [numOf_succ, pow_succ]
    have h1 : 1 ≤ b ^ w := Nat.one_le_pow _ _ hb
    have h2 : f w * b ^ w + b ^ w = (f w + 1) * b ^ w := by ring
    have h3 := hf w
    have h4 : (f w + 1) * b ^ w ≤ b * b ^ w := Nat.mul_le_mul_right _ (by omega)
    have h5 : b ^ w * b = b * b ^ w := Nat.mul_comm _ _
    omega

/-- The digits of the number of a tuple are the tuple. -/
theorem digit_numOf (hb : 0 < b) (w : ℕ) (f : ℕ → ℕ) (hf : ∀ t, f t < b) {t : ℕ} (ht : t < w) :
    digit b (numOf b w f) t = f t := by
  unfold digit
  induction w generalizing t with
  | zero => exact absurd ht (Nat.not_lt_zero t)
  | succ w ih =>
    rw [numOf_succ]
    by_cases htw : t < w
    · have hp : b ^ w = b ^ (w - t) * b ^ t := by rw [← Nat.pow_add]; congr 1; omega
      have hb1 : b ∣ b ^ (w - t) := by
        rw [show w - t = (w - t - 1) + 1 from by omega, pow_succ]
        exact Dvd.intro _ (Nat.mul_comm _ _)
      rw [hp, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos hb), Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hb1 (f w)), add_zero, Nat.mod_mod]
      exact ih htw
    · have h : w = t := by omega
      subst h
      have hlt : numOf b w f < b ^ w := numOf_lt hb w f hf
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_eq_of_lt (hf w)]

/-! ### The gaps of the slots -/

theorem mono_of_strictMono {k n : ℕ} {u : Fin k → Fin n} (hmono : ∀ s s', s < s' → u s < u s')
    (s t : Fin k) (h : s ≤ t) : u s ≤ u t := by
  rcases lt_or_eq_of_le h with h1 | h1
  · exact le_of_lt (hmono _ _ h1)
  · rw [h1]

/-- A variable that is not a slot value lies in one of the gaps. -/
theorem inGap_of_exists_gap {k n : ℕ} {u : Fin k → Fin n} {a : Fin n} {g : Fin (k + 1)}
    (h1 : ∀ t : Fin k, t.val < g.val → (u t).val < a.val)
    (h2 : ∀ t : Fin k, g.val ≤ t.val → a.val < (u t).val) :
    InGap ↑(loOf u g) ↑(hiOf u g) ↑a := by
  refine ⟨?_, ?_⟩
  · by_cases hg : g = 0
    · refine Or.inl ?_
      rw [hg]
      exact congrArg Fin.val (loOf_zero u)
    · right
      rw [loOf_ne_zero u hg]
      have hg1 : 0 < g.val := by
        by_contra h0
        exact hg (Fin.ext (Nat.le_zero.1 (Nat.not_lt.1 h0)))
      have hlt := h1 (gapPred hg) (by rw [gapPred_val]; omega)
      rw [Fin.val_succ]
      have h1' : (gapPred hg).val = g.val - 1 := gapPred_val hg
      omega
  · by_cases hg : g = Fin.last k
    · refine Or.inl ?_
      rw [hg]
      exact congrArg Fin.val (hiOf_last u)
    · right
      rw [hiOf_ne_last u hg]
      have hlt := h2 (gapSucc hg) (by rw [gapSucc_val])
      rw [Fin.val_succ]
      have hs : (gapSucc hg).val = g.val := gapSucc_val hg
      omega

/-- A slot value is not in a gap of the slots. -/
theorem not_inGap_of_slot {k n : ℕ} {u : Fin k → Fin n} (hmono : ∀ s s', s < s' → u s < u s')
    {s : Fin k} {g : Fin (k + 1)} : ¬ InGap ↑(loOf u g) ↑(hiOf u g) ↑(u s) := by
  rintro ⟨hlo, hhi⟩
  have hmono' := mono_of_strictMono hmono
  rcases Nat.lt_or_ge (s.val) g.val with h1 | h1
  · have hg0 : g ≠ 0 := by
      intro h
      rw [h] at h1
      simp at h1
    rw [loOf_ne_zero u hg0] at hlo
    have hle := Fin.le_def.1 (hmono' s (gapPred hg0)
      (Fin.le_def.2 (by rw [gapPred_val]; omega)))
    have h4 : (gapPred hg0).val = g.val - 1 := gapPred_val hg0
    rcases hlo with h | h
    · rw [Fin.val_succ] at h
      omega
    · rw [Fin.val_succ] at h
      omega
  · have hgk : g ≠ Fin.last k := by
      intro h
      rw [h] at h1
      simp only [Fin.val_last] at h1
      have h3 := s.isLt
      omega
    rw [hiOf_ne_last u hgk] at hhi
    have hle := Fin.le_def.1 (hmono' (gapSucc hgk) s
      (Fin.le_def.2 (by rw [show (gapSucc hgk).val = g.val from gapSucc_val hgk]; exact h1)))
    have h4 : (gapSucc hgk).val = g.val := gapSucc_val hgk
    rcases hhi with h | h
    · rw [Fin.val_succ] at h
      omega
    · rw [Fin.val_succ] at h
      omega

/-- The ends of a gap are those that the slots at its ends force. -/
theorem slotGapP_loOf_hiOf {k n : ℕ} (u : Fin k → Fin n) (s : Fin k) (g : Fin (k + 1)) :
    slotGapP k ↑s ↑(u s) ↑g ↑(loOf u g) ↑(hiOf u g) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have hg : g ≠ 0 := by
      intro h0
      rw [h0] at h1
      exact absurd h1 (Nat.not_lt_zero 0)
    rw [loOf_ne_zero u hg]
    have hs : s = gapPred hg := Fin.ext (by rw [gapPred_val]; omega)
    rw [hs, Fin.val_succ]
  · have hg : g ≠ Fin.last k := by
      intro h0
      rw [h0] at h1
      simp only [Fin.val_last] at h1
      exact absurd h1 (Nat.lt_irrefl k)
    rw [hiOf_ne_last u hg]
    have hs : s = gapSucc hg := Fin.ext (by rw [gapSucc_val]; exact h2)
    rw [hs, Fin.val_succ]

/-- **The ends of a gap place of a certificate agree with the slots** when they are open as they
should be and agree with every slot. -/
theorem lo_hi_eq_of_slotGapP {k n : ℕ} {u : Fin k → Fin n} {g lo hi : ℕ} (hg : g < k + 1)
    (hlo : g = 0 → lo = 0) (hhi : g = k → hi = 0)
    (hadj : ∀ s : Fin k, slotGapP k ↑s ↑(u s) g lo hi) :
    ∃ g' : Fin (k + 1), ↑g' = g ∧ lo = ↑(loOf u g') ∧ hi = ↑(hiOf u g') := by
  refine ⟨⟨g, hg⟩, rfl, ?_, ?_⟩
  · by_cases h0 : g = 0
    · have hne : (⟨g, hg⟩ : Fin (k + 1)) = 0 := Fin.ext h0
      rw [hlo h0, hne]
      exact congrArg Fin.val (loOf_zero u)
    · have hpos : 0 < g := by omega
      have hne : (⟨g, hg⟩ : Fin (k + 1)) ≠ 0 := by
        intro h
        exact h0 (by simpa using congrArg Fin.val h)
      rw [loOf_ne_zero u hne]
      have hval : (⟨g, hg⟩ : Fin (k + 1)).val = g := rfl
      have h1 := (hadj (gapPred hne)).1 hpos (by rw [gapPred_val]; omega)
      rw [← h1, Fin.val_succ]
  · by_cases hk : g = k
    · have hlast : (⟨g, hg⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hk
      rw [hhi hk, hlast]
      exact (congrArg Fin.val (hiOf_last u)).symm
    · have hlt : g < k := by omega
      have hne : (⟨g, hg⟩ : Fin (k + 1)) ≠ Fin.last k := by
        intro h
        exact hk (by simpa using congrArg Fin.val h)
      rw [hiOf_ne_last u hne]
      have h1 := (hadj (gapSucc hne)).2 hlt (by rw [gapSucc_val])
      rw [← h1, Fin.val_succ]

/-! ### Falsification through a place -/

theorem not_eq_true' {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | true => exact Bool.noConfusion h
  | false => rfl

theorem not_eq_false' {b : Bool} (h : (!b) = false) : b = true := by
  cases b with
  | true => rfl
  | false => exact Bool.noConfusion h

/-- The literal `l` is false through the place `p`: through a slot `p < k`, it is negative and its
variable is the value `u` of the slot; through a gap `p - k`, it is positive and its variable lies
in the gap with the ends `lo` and `hi`. -/
@[reducible] def LitFalseAt (k p u lo hi : ℕ) (l : Lit) : Prop :=
  (p < k ∧ l.pos = false ∧ l.v = u) ∨ (k ≤ p ∧ l.pos = true ∧ InGap lo hi l.v)

/-- Whether a literal is false through a place. -/
def litFalseAtD (k p u lo hi : ℕ) (l : Lit) : Bool :=
  bif decide (p < k) then (!l.pos && decide (l.v = u)) else (l.pos && inGap lo hi l.v)

theorem litFalseAtD_eq_true {k p u lo hi : ℕ} {l : Lit} :
    litFalseAtD k p u lo hi l = true ↔ LitFalseAt k p u lo hi l := by
  unfold litFalseAtD LitFalseAt
  by_cases h : p < k
  · have hk : ¬ k ≤ p := by omega
    rw [decide_eq_true h, Bool.cond_true]
    simp only [h, hk, true_and, false_and, or_false, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
  · have hk : k ≤ p := by omega
    rw [decide_eq_false h, Bool.cond_false]
    simp only [h, hk, false_and, false_or, true_and, Bool.and_eq_true, inGap_eq_true]

/-- The row `ρ` is false through the certificate `(pl, us, los, his)`: each of its literals is
false through its place. -/
def rowFalseD (k : ℕ) (pl us los his : ℕ → ℕ) (ρ : List Lit) : Bool :=
  (List.range ρ.length).all fun t =>
    litFalseAtD k (pl t) (us t) (los t) (his t) (ρ.getD t Lit.dflt)

/-- Some literal of `ρ` is false through its place. -/
def litFalseInD (k : ℕ) (pl us los his : ℕ → ℕ) (ρ : List Lit) : Bool :=
  (List.range ρ.length).any fun t =>
    litFalseAtD k (pl t) (us t) (los t) (his t) (ρ.getD t Lit.dflt)

theorem rowFalseD_eq_true {k : ℕ} {pl us los his : ℕ → ℕ} {ρ : List Lit} :
    rowFalseD k pl us los his ρ = true ↔
      ∀ t < ρ.length, LitFalseAt k (pl t) (us t) (los t) (his t) (ρ.getD t Lit.dflt) := by
  unfold rowFalseD
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    exact litFalseAtD_eq_true.1 (h t (List.mem_range.2 ht))
  · intro h t ht
    exact litFalseAtD_eq_true.2 (h t (List.mem_range.1 ht))

theorem litFalseInD_eq_true {k : ℕ} {pl us los his : ℕ → ℕ} {ρ : List Lit} :
    litFalseInD k pl us los his ρ = true ↔
      ∃ t < ρ.length, LitFalseAt k (pl t) (us t) (los t) (his t) (ρ.getD t Lit.dflt) := by
  unfold litFalseInD
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, List.mem_range.1 ht, litFalseAtD_eq_true.1 h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, List.mem_range.2 ht, litFalseAtD_eq_true.2 h⟩

/-- The row selected in the leaf `z` by `r`: the row `r` of a large gate, the literal of a literal
leaf. -/
def Leaf.selRow (z : Leaf) (r : ℕ) : List Lit := bif z.isBig then z.rowOf r else [z.l]

/-- **The certificate `(pl, us, los, his)` shows the selected leaf false**: a row of a product of
sums is false through its places, or a literal of the selected row of another leaf is. -/
def certFalseD (k : ℕ) (z : Leaf) (r : ℕ) (pl us los his : ℕ → ℕ) : Bool :=
  bif z.isPi then z.g.lits.any (rowFalseD k pl us los his)
  else litFalseInD k pl us los his (z.selRow r)

theorem certFalseD_of_isPi {k : ℕ} {z : Leaf} {r : ℕ} {pl us los his : ℕ → ℕ} (hp : z.isPi = true) :
    certFalseD k z r pl us los his = z.g.lits.any (rowFalseD k pl us los his) := by
  simp [certFalseD, hp]

theorem certFalseD_of_not_isPi {k : ℕ} {z : Leaf} {r : ℕ} {pl us los his : ℕ → ℕ}
    (hp : z.isPi = false) :
    certFalseD k z r pl us los his = litFalseInD k pl us los his (z.selRow r) := by
  simp [certFalseD, hp]

/-! ### False leaves -/

theorem List.exists_false_of_all_eq_false {α : Type} {f : α → Bool} {l : List α}
    (h : l.all f = false) : ∃ a ∈ l, f a = false := by
  have h1 : l.any (fun a => !f a) = true := by
    rw [List.any_neg']
    rw [h]
    rfl
  obtain ⟨a, ha, hfa⟩ := List.any_eq_true.1 h1
  exact ⟨a, ha, not_eq_true' hfa⟩

/-- A false product of sums has a row with all its literals false. -/
theorem exists_false_row_of_isPi {x : ℕ → Bool} {z : Leaf} (hp : z.isPi = true)
    (hz : z.eval x = false) : ∃ ρ ∈ z.g.lits, ∀ l ∈ ρ, Lit.eval x l = false := by
  have h1 : z.g.lits.any (fun ρ => !ρ.any (Lit.eval x)) = true := by
    rw [List.any_neg']
    rw [show z.g.lits.all (fun ρ => ρ.any (Lit.eval x)) = false from
      (Leaf.eval_of_isPi hp).symm.trans hz]
    rfl
  obtain ⟨ρ, hρ, hfalse⟩ := List.any_eq_true.1 h1
  exact ⟨ρ, hρ, list_any_eq_false.1 (not_eq_true' hfalse)⟩

/-- A false leaf that is not a product of sums has a false literal in its selected row. -/
theorem exists_false_lit_of_selRow {x : ℕ → Bool} {z : Leaf} {r : ℕ} (hp : z.isPi = false)
    (hsel : z.selRowOK r = true) (hz : z.eval x = false) :
    ∃ l ∈ z.selRow r, Lit.eval x l = false := by
  by_cases hb : z.isBig = true
  · have hs : z.isSigma = true := by
      rcases Leaf.isPi_or_isSigma_or_lit z with h1 | h1 | h1
      · rw [hp] at h1
        exact Bool.noConfusion h1
      · exact h1
      · rw [hb] at h1
        exact Bool.noConfusion h1
    obtain ⟨-, h2, -⟩ := (Leaf.selRowOK_eq_true z r).1 hsel
    have hall := hz
    rw [Leaf.eval_of_isSigma hs] at hall
    have hfalse : (z.rowOf r).all (Lit.eval x) = false := by
      cases h : (z.rowOf r).all (Lit.eval x) with
      | true =>
        exfalso
        rw [List.any_eq_true.2 ⟨z.rowOf r, Leaf.rowOf_mem z (h2 hs), h⟩] at hall
        exact Bool.noConfusion hall
      | false => rfl
    obtain ⟨l, hl, hlf⟩ := List.exists_false_of_all_eq_false hfalse
    refine ⟨l, ?_, hlf⟩
    rw [Leaf.selRow, hb]
    exact hl
  · have hb' : z.isBig = false := Bool.eq_false_iff.2 hb
    have hlf : z.l.eval x = false := by
      rw [← Leaf.eval_of_lit hb', hz]
    refine ⟨z.l, ?_, hlf⟩
    rw [Leaf.selRow, hb']
    simp

/-! ### Valid vertices -/

/-- A selection vertex `(i, j, r)` is valid: its leaf exists and its row can be selected. -/
@[reducible] def WSelValidP (cnf : List (List Leaf)) (i j r : ℕ) : Prop :=
  j < (clauseOf cnf i).length ∧ (leafOf cnf i j).selRowOK r = true

/-- Whether a selection vertex is valid. -/
def WSelValidD (cnf : List (List Leaf)) (i j r : ℕ) : Bool := decide (WSelValidP cnf i j r)

theorem WSelValidD_eq_true (cnf : List (List Leaf)) (i j r : ℕ) :
    WSelValidD cnf i j r = true ↔ WSelValidP cnf i j r := decide_eq_true_iff

/-- The gap ends of a place are open as they should be: a place for the first gap has lower end
`0`, a place for the last gap has upper end `0`. -/
@[reducible] def openEndsP (k p lo hi : ℕ) : Prop :=
  k ≤ p → ((p - k = 0 → lo = 0) ∧ (p - k = k → hi = 0))

/-- A certificate vertex `(i, j, r, P, U, LO, HI)` is valid: its leaf exists, its row can be
selected, its gap places have open ends, and it does not show the selected leaf false. -/
@[reducible] def WCertValidP (k n w : ℕ) (cnf : List (List Leaf)) (i j r P U LO HI : ℕ) : Prop :=
  j < (clauseOf cnf i).length ∧ (leafOf cnf i j).selRowOK r = true ∧
    (∀ t < w, openEndsP k (digit (2 * k + 1) P t) (digit (n + 1) LO t) (digit (n + 1) HI t)) ∧
    certFalseD k (leafOf cnf i j) r (digit (2 * k + 1) P) (digit (n + 1) U) (digit (n + 1) LO)
      (digit (n + 1) HI) = false

/-- Whether a certificate vertex is valid. -/
def WCertValidD (k n w : ℕ) (cnf : List (List Leaf)) (i j r P U LO HI : ℕ) : Bool :=
  decide (j < (clauseOf cnf i).length) && (leafOf cnf i j).selRowOK r &&
    ((List.range w).all fun t =>
      decide (openEndsP k (digit (2 * k + 1) P t) (digit (n + 1) LO t) (digit (n + 1) HI t))) &&
    !certFalseD k (leafOf cnf i j) r (digit (2 * k + 1) P) (digit (n + 1) U) (digit (n + 1) LO)
      (digit (n + 1) HI)

theorem WCertValidD_eq_true (k n w : ℕ) (cnf : List (List Leaf)) (i j r P U LO HI : ℕ) :
    WCertValidD k n w cnf i j r P U LO HI = true ↔ WCertValidP k n w cnf i j r P U LO HI := by
  unfold WCertValidD WCertValidP
  simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', bool_eq_false_iff,
    List.all_eq_true, List.mem_range, and_assoc]

/-! ### Adjacency -/

/-- Adjacency of the slot `(t, v)` and the certificate with the places `pl` and the data `us`,
`los`, `his`: the slot holds the value of every slot place for it, and every gap place has the ends
that the slot forces. -/
@[reducible] def slotCertP (k t v : ℕ) (pl us los his : ℕ → ℕ) (w : ℕ) : Prop :=
  ∀ t' < w, (pl t' < k → pl t' = t → v = us t') ∧
    (k ≤ pl t' → slotGapP k t v (pl t' - k) (los t') (his t'))

/-- Whether a slot and a certificate are adjacent. -/
def slotCertD (k n t v : ℕ) (w P U LO HI : ℕ) : Bool :=
  (List.range w).all fun t' =>
    decide ((digit (2 * k + 1) P t' < k → digit (2 * k + 1) P t' = t → v = digit (n + 1) U t') ∧
      (k ≤ digit (2 * k + 1) P t' →
        slotGapP k t v (digit (2 * k + 1) P t' - k) (digit (n + 1) LO t') (digit (n + 1) HI t')))

theorem slotCertD_eq_true (k n t v : ℕ) (w P U LO HI : ℕ) :
    slotCertD k n t v w P U LO HI = true ↔
      slotCertP k t v (digit (2 * k + 1) P) (digit (n + 1) U) (digit (n + 1) LO)
        (digit (n + 1) HI) w := by
  unfold slotCertD slotCertP
  simp only [List.all_eq_true, decide_eq_true_iff, List.mem_range]

/-- Adjacency of descriptors of different kinds, the first of the smaller tag: a slot and a
certificate, or a selection and a certificate of the same clause with the same leaf and row. A slot
and a selection are always adjacent. -/
def wAdj0D (k n w : ℕ) (a b : NDesc) : Bool :=
  bif decide (a.tag = 0) then
    bif decide (b.tag = 1) then true
    else slotCertD k n a.c1 a.c2 w b.c4 b.c5 b.c6 b.c7
  else bif decide (a.tag = 1) then selNegD a.c1 a.c2 a.c3 b.c1 b.c2 b.c3
  else true

/-- Adjacency of descriptors of the same kind: slots are adjacent in increasing order; two
selections, or two certificates, are adjacent only on different levels. -/
def wAdjEqD (a b : NDesc) : Bool :=
  bif decide (a.tag = 0) then slotSlotD a.c1 a.c2 b.c1 b.c2
  else bif decide (a.tag = 1) then decide (a.c1 ≠ b.c1)
  else decide (a.c1 ≠ b.c1 ∨ a.c4 ≠ b.c4)

/-- Adjacency of two descriptors: of different kinds by the smaller tag, of the same kind alike. -/
def wAdjD (k n w : ℕ) (a b : NDesc) : Bool :=
  bif decide (a.tag < b.tag) then wAdj0D k n w a b
  else bif decide (b.tag < a.tag) then wAdj0D k n w b a
  else wAdjEqD a b

/-- Adjacency of descriptors of the same kind is symmetric. -/
theorem wAdjEqD_symm {a b : NDesc} (hab : a.tag = b.tag) : wAdjEqD a b = wAdjEqD b a := by
  unfold wAdjEqD
  simp only [hab]
  by_cases h0 : b.tag = 0
  · simp only [decide_eq_true h0, Bool.cond_true, slotSlotD_symm]
  · by_cases h1 : b.tag = 1
    · simp only [decide_eq_false h0, Bool.cond_false, decide_eq_true h1, Bool.cond_true]
      simp [ne_comm]
    · simp only [decide_eq_false h0, decide_eq_false h1, Bool.cond_false]
      simp [ne_comm]

/-- Adjacency is symmetric. -/
theorem wAdjD_symm (k n w : ℕ) (a b : NDesc) : wAdjD k n w a b = wAdjD k n w b a := by
  unfold wAdjD
  by_cases h1 : a.tag < b.tag
  · have h2 : ¬ b.tag < a.tag := by omega
    simp only [decide_eq_true h1, Bool.cond_true, decide_eq_false h2, Bool.cond_false]
  · by_cases h2 : b.tag < a.tag
    · simp only [decide_eq_false h1, Bool.cond_false, decide_eq_true h2, Bool.cond_true]
    · have hb : a.tag = b.tag := by omega
      simp only [decide_eq_false h1, decide_eq_false h2, Bool.cond_false, wAdjEqD_symm hb]

/-- No descriptor is adjacent to itself. -/
theorem wAdjD_refl (k n w : ℕ) (a : NDesc) : wAdjD k n w a a = false := by
  unfold wAdjD wAdjEqD slotSlotD slotSlotP
  have h : ¬ a.tag < a.tag := Nat.lt_irrefl _
  simp only [decide_eq_false h, Bool.cond_false]
  by_cases h0 : a.tag = 0
  · simp [h0]
  · by_cases h1 : a.tag = 1
    · simp [h1]
    · simp [h0, h1]

/-! ### The graph -/

section WGraph

variable (k n m W R w : ℕ) (cnf : List (List Leaf))

/-- A selection: clause `i` is made true by its leaf `j`, by row `r`. -/
structure WSelR (m W R : ℕ) where
  /-- The clause. -/
  i : Fin m
  /-- The leaf. -/
  j : Fin W
  /-- The row. -/
  r : Fin R

/-- A certificate: the clause `i`, the leaf `j`, the row `r`, the places `P` and their data. -/
structure WCertR (m W R k w n : ℕ) where
  /-- The clause. -/
  i : Fin m
  /-- The leaf. -/
  j : Fin W
  /-- The row. -/
  r : Fin R
  /-- The places, as a number whose digits in base `2k + 1` are the places of the positions: a
  slot below `k`, a gap `k + g`. -/
  P : Fin ((2 * k + 1) ^ w)
  /-- The values of the slot places, as a number whose digits in base `n + 1` are the values. -/
  U : Fin ((n + 1) ^ w)
  /-- The lower ends of the gap places. -/
  LO : Fin ((n + 1) ^ w)
  /-- The upper ends of the gap places. -/
  HI : Fin ((n + 1) ^ w)

instance : FinEnum (WSelR m W R) :=
  FinEnum.ofEquiv _ ⟨fun q => (q.i, q.j, q.r), fun q => ⟨q.1, q.2.1, q.2.2⟩, fun _ => rfl, fun _ =>
    rfl⟩

instance : FinEnum (WCertR m W R k w n) :=
  FinEnum.ofEquiv _ ⟨fun q => (q.i, q.j, q.r, q.P, q.U, q.LO, q.HI),
    fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- A valid selection vertex. -/
abbrev WSelV (m W R : ℕ) (cnf : List (List Leaf)) : Type :=
  {q : WSelR m W R // WSelValidD cnf q.i q.j q.r = true}

/-- A valid certificate vertex. -/
abbrev WCertV (m W R k w n : ℕ) (cnf : List (List Leaf)) : Type :=
  {q : WCertR m W R k w n // WCertValidD k n w cnf q.i q.j q.r q.P q.U q.LO q.HI = true}

/-- The vertices of the graph. -/
abbrev WVert (k n m W R w : ℕ) (cnf : List (List Leaf)) : Type :=
  SlotR k n ⊕ WSelV m W R cnf ⊕ WCertV m W R k w n cnf

/-- The levels of the graph: one for each slot and, for each clause, a selection level and a
certificate level for each tuple of places. -/
abbrev WLev (k m w : ℕ) : Type := Fin k ⊕ (Fin m × (Unit ⊕ Fin ((2 * k + 1) ^ w)))

variable {k n m W R w cnf}

/-- The level of a vertex. -/
def wlv (x : WVert k n m W R w cnf) : WLev k m w :=
  Sum.elim (fun q : SlotR k n => Sum.inl q.s)
    (Sum.elim (fun q : WSelV m W R cnf => (Sum.inr (q.1.i, Sum.inl ()) : WLev k m w))
      (fun q : WCertV m W R k w n cnf => (Sum.inr (q.1.i, Sum.inr q.1.P) : WLev k m w))) x

@[simp] theorem wlv_slot (q : SlotR k n) : wlv (Sum.inl q : WVert k n m W R w cnf) = Sum.inl q.s :=
  rfl
@[simp] theorem wlv_sel (q : WSelV m W R cnf) :
    wlv (Sum.inr (Sum.inl q) : WVert k n m W R w cnf) = Sum.inr (q.1.i, Sum.inl ()) := rfl
@[simp] theorem wlv_cert (q : WCertV m W R k w n cnf) :
    wlv (Sum.inr (Sum.inr q) : WVert k n m W R w cnf) = Sum.inr (q.1.i, Sum.inr q.1.P) := rfl

/-- The descriptor of a vertex: a slot `(0, s, u)`, a selection `(1, i, j, r)`, or a certificate
`(2, i, j, r, P, U, LO, HI)`. -/
def wnumD (x : WVert k n m W R w cnf) : NDesc :=
  Sum.elim (fun q : SlotR k n => ⟨0, q.s, q.u, 0, 0, 0, 0, 0⟩)
    (Sum.elim (fun q : WSelV m W R cnf => ⟨1, q.1.i, q.1.j, q.1.r, 0, 0, 0, 0⟩)
      (fun q : WCertV m W R k w n cnf => ⟨2, q.1.i, q.1.j, q.1.r, q.1.P, q.1.U, q.1.LO, q.1.HI⟩)) x

/-- **The graph of the normal form with rows of at most `w` literals.** -/
def wG (k : ℕ) (cnf : List (List Leaf)) (n m W R w : ℕ) : SimpleGraph (WVert k n m W R w cnf) :=
  SimpleGraph.fromRel fun x y => wAdjD k n w (wnumD x) (wnumD y) = true

/-- Two distinct vertices are adjacent when their descriptors are. -/
theorem wG_adj {x y : WVert k n m W R w cnf} :
    (wG k cnf n m W R w).Adj x y ↔ x ≠ y ∧ wAdjD k n w (wnumD x) (wnumD y) = true := by
  rw [wG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, by rwa [wAdjD_symm] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inl h2⟩

/-! #### The adjacency of each pair of kinds -/

theorem wAdjD_slot_slot (q q' : SlotR k n) :
    wAdjD k n w (wnumD (Sum.inl q : WVert k n m W R w cnf))
      (wnumD (Sum.inl q' : WVert k n m W R w cnf)) = slotSlotD q.s q.u q'.s q'.u := rfl

theorem wAdjD_slot_sel (q : SlotR k n) (q' : WSelV m W R cnf) :
    wAdjD k n w (wnumD (Sum.inl q : WVert k n m W R w cnf))
      (wnumD (Sum.inr (Sum.inl q') : WVert k n m W R w cnf)) = true := rfl

theorem wAdjD_slot_cert (q : SlotR k n) (q' : WCertV m W R k w n cnf) :
    wAdjD k n w (wnumD (Sum.inl q : WVert k n m W R w cnf))
      (wnumD (Sum.inr (Sum.inr q') : WVert k n m W R w cnf)) =
      slotCertD k n q.s q.u w q'.1.P q'.1.U q'.1.LO q'.1.HI := rfl

theorem wAdjD_sel_cert (q : WSelV m W R cnf) (q' : WCertV m W R k w n cnf) :
    wAdjD k n w (wnumD (Sum.inr (Sum.inl q) : WVert k n m W R w cnf))
      (wnumD (Sum.inr (Sum.inr q') : WVert k n m W R w cnf)) =
      selNegD q.1.i q.1.j q.1.r q'.1.i q'.1.j q'.1.r := rfl

theorem wAdjD_sel_sel (q q' : WSelV m W R cnf) :
    wAdjD k n w (wnumD (Sum.inr (Sum.inl q) : WVert k n m W R w cnf))
      (wnumD (Sum.inr (Sum.inl q') : WVert k n m W R w cnf)) = decide (q.1.i ≠ q'.1.i) := rfl

theorem wAdjD_cert_cert (q q' : WCertV m W R k w n cnf) :
    wAdjD k n w (wnumD (Sum.inr (Sum.inr q) : WVert k n m W R w cnf))
      (wnumD (Sum.inr (Sum.inr q') : WVert k n m W R w cnf)) =
      decide (q.1.i ≠ q'.1.i ∨ q.1.P ≠ q'.1.P) := rfl

end WGraph

/-! ### Cliques choose one vertex on each level -/

/-- Two vertices on one level are never adjacent. -/
theorem wG_not_adj_of_lv {x y : WVert k n m W R w cnf} (h : wlv x = wlv y) :
    ¬ (wG k cnf n m W R w).Adj x y := by
  intro hadj
  rw [wG_adj] at hadj
  obtain ⟨hne, hadj⟩ := hadj
  rcases x with q | q | q <;> rcases y with q' | q' | q' <;>
    simp only [wlv_slot, wlv_sel, wlv_cert] at h
  · rw [wAdjD_slot_slot, slotSlotD_eq_true] at hadj
    have hs : q.s = q'.s := Sum.inl.inj h
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hs] at h1 <;> exact absurd h1 (Nat.lt_irrefl _)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rw [wAdjD_sel_sel, decide_eq_true_iff] at hadj
    simp at h
    exact hadj h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rw [wAdjD_cert_cert, decide_eq_true_iff] at hadj
    simp at h
    rcases hadj with hc | hc
    · exact hc h.1
    · exact hc h.2

/-- The levels of the vertices of a clique of the size of the level type are all different, and
there is one vertex on each. -/
theorem exists_choice_of_clique_w {t : Finset (WVert k n m W R w cnf)}
    (hcl : (wG k cnf n m W R w).IsNClique (Fintype.card (WLev k m w)) t) :
    ∃ f : WLev k m w → WVert k n m W R w cnf,
      (∀ l, wlv (f l) = l) ∧ Function.Injective f ∧ (∀ l, f l ∈ t) ∧ ∀ x ∈ t, ∃ l, f l = x :=
  exists_choice_of_clique_of_lv wlv (fun _ _ h => wG_not_adj_of_lv h) hcl

/-- The vertices chosen on distinct levels of a clique are adjacent. -/
theorem adj_of_choice_w {t : Finset (WVert k n m W R w cnf)}
    (hcl : (wG k cnf n m W R w).IsNClique (Fintype.card (WLev k m w)) t)
    {f : WLev k m w → WVert k n m W R w cnf} (hinj : Function.Injective f)
    (hmem : ∀ l, f l ∈ t) : ∀ l l', l ≠ l' → (wG k cnf n m W R w).Adj (f l) (f l') :=
  adj_of_choice_of_lv hcl hinj hmem

/-- The number of levels. -/
theorem card_WLev (k m w : ℕ) : Fintype.card (WLev k m w) = k + m * (1 + (2 * k + 1) ^ w) := by
  simp only [WLev, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]

/-! ### The code of the graph -/

instance : DecidableRel (wG k cnf n m W R w).Adj := fun _ _ => by
  unfold wG
  infer_instance

/-- **The code of the graph of the normal form.** -/
def wGraph (k : ℕ) (cnf : List (List Leaf)) (n m W R w : ℕ) : GraphCode :=
  GraphCode.ofGraph (wG k cnf n m W R w)

/-- The number of vertices of the code. -/
theorem wGraph_m (k : ℕ) (cnf : List (List Leaf)) (n m W R w : ℕ) :
    (wGraph k cnf n m W R w).m = Fintype.card (WVert k n m W R w cnf) := by
  rw [wGraph]
  exact GraphCode.m_ofGraph _

/-- A clique in the code of the graph is a clique in the graph. -/
theorem wGraph_clique_iff (k : ℕ) (cnf : List (List Leaf)) (n m W R w K : ℕ) :
    (∃ s : Finset (Fin (wGraph k cnf n m W R w).m), (wGraph k cnf n m W R w).graph.IsNClique K s) ↔
      ∃ t : Finset (WVert k n m W R w cnf), (wG k cnf n m W R w).IsNClique K t :=
  clique_iff_ofGraph K

/-! ### The vertices on each level -/

/-- A vertex on a slot level is a slot with that index. -/
theorem eq_slot_of_wlv {k n m W R w : ℕ} {cnf : List (List Leaf)} {s : Fin k}
    {x : WVert k n m W R w cnf} (h : wlv x = Sum.inl s) : ∃ u : Fin n, x = Sum.inl ⟨s, u⟩ := by
  rcases x with q | q | q
  · rw [wlv_slot] at h
    have hs : q.s = s := Sum.inl.inj h
    subst hs
    exact ⟨q.u, by cases q; rfl⟩
  · simp [wlv_sel] at h
  · simp [wlv_cert] at h

/-- A vertex on a selection level is a valid selection of that clause. -/
theorem eq_sel_of_wlv {k n m W R w : ℕ} {cnf : List (List Leaf)} {i : Fin m}
    {x : WVert k n m W R w cnf} (h : wlv x = Sum.inr (i, Sum.inl ())) :
    ∃ (q : WSelR m W R) (hq : WSelValidD cnf q.i q.j q.r = true),
      x = Sum.inr (Sum.inl ⟨q, hq⟩) ∧ q.i = i := by
  rcases x with q | q | q
  · simp [wlv_slot] at h
  · rw [wlv_sel] at h
    exact ⟨q.1, q.2, rfl, (Prod.mk.inj (Sum.inr.inj h)).1⟩
  · simp [wlv_cert] at h

/-- A vertex on a certificate level is a valid certificate of that clause and tuple of places. -/
theorem eq_cert_of_wlv {k n m W R w : ℕ} {cnf : List (List Leaf)} {i : Fin m}
    {P : Fin ((2 * k + 1) ^ w)} {x : WVert k n m W R w cnf}
    (h : wlv x = Sum.inr (i, Sum.inr P)) :
    ∃ (q : WCertR m W R k w n) (hq : WCertValidD k n w cnf q.i q.j q.r q.P q.U q.LO q.HI = true),
      x = Sum.inr (Sum.inr ⟨q, hq⟩) ∧ q.i = i ∧ q.P = P := by
  rcases x with q | q | q
  · simp [wlv_slot] at h
  · simp [wlv_sel] at h
  · rw [wlv_cert] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact ⟨q.1, q.2, rfl, h1, Sum.inr.inj h2⟩

/-! ### The certificate of real data -/

theorem eq_true_of_not_eq_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd rfl h

/-- The gap of a gap place is a gap. -/
theorem digit_sub_lt (k a t : ℕ) : digit (2 * k + 1) a t - k < k + 1 := by
  have h := digit_lt (by omega : 0 < 2 * k + 1) a t
  omega

/-- The values of the slot places of the certificate of the places `P` for the slots `u`. -/
def certU (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) : ℕ :=
  numOf (n + 1) w fun t =>
    if h : digit (2 * k + 1) P t < k then ↑(u ⟨digit (2 * k + 1) P t, h⟩) else 0

/-- The lower ends of the gap places. -/
def certLO (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) : ℕ :=
  numOf (n + 1) w fun t =>
    if digit (2 * k + 1) P t < k then 0
    else ↑(loOf u ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩)

/-- The upper ends of the gap places. -/
def certHI (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) : ℕ :=
  numOf (n + 1) w fun t =>
    if digit (2 * k + 1) P t < k then 0
    else ↑(hiOf u ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩)

theorem digit_certU_lt (k n : ℕ) (u : Fin k → Fin n) (P : ℕ) (t : ℕ) :
    (if h : digit (2 * k + 1) P t < k then ↑(u ⟨digit (2 * k + 1) P t, h⟩) else 0) < n + 1 := by
  by_cases h : digit (2 * k + 1) P t < k
  · rw [dite_eq_left h]
    have h1 := (u ⟨digit (2 * k + 1) P t, h⟩).isLt
    omega
  · rw [dite_eq_right h]
    omega

theorem digit_certLO_lt (k n : ℕ) (u : Fin k → Fin n) (P : ℕ) (t : ℕ) :
    (if digit (2 * k + 1) P t < k then 0
        else ↑(loOf u ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩)) < n + 1 := by
  by_cases h : digit (2 * k + 1) P t < k
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    have h1 := (loOf u ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩).isLt
    omega

theorem digit_certHI_lt (k n : ℕ) (u : Fin k → Fin n) (P : ℕ) (t : ℕ) :
    (if digit (2 * k + 1) P t < k then 0
        else ↑(hiOf u ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩)) < n + 1 := by
  by_cases h : digit (2 * k + 1) P t < k
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    have h1 := (hiOf u ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩).isLt
    omega

/-- The value of a slot place of the certificate of real data is the value of the slot. -/
theorem digit_certU_slot (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) {t : ℕ} (ht : t < w)
    (h : digit (2 * k + 1) P t < k) :
    digit (n + 1) (certU k n u w P) t = ↑(u ⟨digit (2 * k + 1) P t, h⟩) := by
  rw [certU, digit_numOf (Nat.succ_pos n) w _ (fun t => digit_certU_lt k n u P t) ht,
    dite_eq_left h]

/-- The value of a gap place of the certificate of real data is `0`. -/
theorem digit_certU_gap (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) {t : ℕ} (ht : t < w)
    (h : ¬ digit (2 * k + 1) P t < k) : digit (n + 1) (certU k n u w P) t = 0 := by
  rw [certU, digit_numOf (Nat.succ_pos n) w _ (fun t => digit_certU_lt k n u P t) ht,
    dite_eq_right h]

/-- The lower end of a slot place of the certificate of real data is `0`. -/
theorem digit_certLO_slot (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) {t : ℕ} (ht : t < w)
    (h : digit (2 * k + 1) P t < k) : digit (n + 1) (certLO k n u w P) t = 0 := by
  rw [certLO, digit_numOf (Nat.succ_pos n) w _ (fun t => digit_certLO_lt k n u P t) ht,
    ite_eq_left h]

/-- The upper end of a slot place of the certificate of real data is `0`. -/
theorem digit_certHI_slot (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) {t : ℕ} (ht : t < w)
    (h : digit (2 * k + 1) P t < k) : digit (n + 1) (certHI k n u w P) t = 0 := by
  rw [certHI, digit_numOf (Nat.succ_pos n) w _ (fun t => digit_certHI_lt k n u P t) ht,
    ite_eq_left h]

/-- The lower end of a gap place of the certificate of real data is the lower end of its gap. -/
theorem digit_certLO_gap (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) {t : ℕ} (ht : t < w)
    (h : ¬ digit (2 * k + 1) P t < k) :
    digit (n + 1) (certLO k n u w P) t =
      ↑(loOf u ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩) := by
  rw [certLO, digit_numOf (Nat.succ_pos n) w _ (fun t => digit_certLO_lt k n u P t) ht,
    ite_eq_right h]

/-- The upper end of a gap place of the certificate of real data is the upper end of its gap. -/
theorem digit_certHI_gap (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) {t : ℕ} (ht : t < w)
    (h : ¬ digit (2 * k + 1) P t < k) :
    digit (n + 1) (certHI k n u w P) t =
      ↑(hiOf u ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩) := by
  rw [certHI, digit_numOf (Nat.succ_pos n) w _ (fun t => digit_certHI_lt k n u P t) ht,
    ite_eq_right h]

/-- The value of a gap place of the certificate of real data is `0`, and the ends of a slot place
are `0`. -/
theorem digit_certU_lt' (k n : ℕ) (u : Fin k → Fin n) (w P : ℕ) {t : ℕ} (ht : t < w) :
    digit (n + 1) (certU k n u w P) t < n + 1 := by
  by_cases h : digit (2 * k + 1) P t < k
  · rw [digit_certU_slot k n u w P ht h]
    have h1 := (u ⟨digit (2 * k + 1) P t, h⟩).isLt
    omega
  · rw [digit_certU_gap k n u w P ht h]
    omega

/-- **A literal false through a place of the certificate of real data is false** under the
assignment of the slots. -/
theorem Lit.eval_eq_false_of_cert {k n w : ℕ} {X : ℕ → Bool} {u : Fin k → Fin n}
    (huS : ∀ s, X (u s).val = true)
    (hnotS : ∀ a : ℕ, (∀ s, (u s).val ≠ a) → X a = false)
    (hmono : ∀ s s', s < s' → u s < u s') (P : ℕ) {t : ℕ} (ht : t < w) {l : Lit}
    (hfalse : LitFalseAt k (digit (2 * k + 1) P t) (digit (n + 1) (certU k n u w P) t)
      (digit (n + 1) (certLO k n u w P) t) (digit (n + 1) (certHI k n u w P) t) l) :
    Lit.eval X l = false := by
  rcases hfalse with ⟨hp, hpos, hlv⟩ | ⟨hp, hpos, hin⟩
  · rw [digit_certU_slot k n u w P ht hp] at hlv
    show (X l.v == l.pos) = false
    rw [hlv, hpos, huS ⟨digit (2 * k + 1) P t, hp⟩]
    rfl
  · have hk : ¬ digit (2 * k + 1) P t < k := by omega
    rw [digit_certLO_gap k n u w P ht hk, digit_certHI_gap k n u w P ht hk] at hin
    show (X l.v == l.pos) = false
    rw [hpos]
    have hall : ∀ s : Fin k, (u s).val ≠ l.v := by
      intro s hs
      have hg := not_inGap_of_slot hmono (s := s)
        (g := ⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩)
      apply hg
      rw [hs]
      exact hin
    rw [hnotS l.v hall]
    rfl

/-- The literals of the selected row of a leaf that is not a product of sums are true. -/
theorem Leaf.all_selRow_of_GoodSel {x : ℕ → Bool} {z : Leaf} {r : ℕ} (h : z.GoodSel x r)
    (hp : z.isPi = false) : ∀ l ∈ z.selRow r, Lit.eval x l = true := by
  by_cases hb : z.isBig = true
  · have hs : z.isSigma = true := by
      rcases Leaf.isPi_or_isSigma_or_lit z with h1 | h1 | h1
      · rw [hp] at h1
        exact Bool.noConfusion h1
      · exact h1
      · rw [hb] at h1
        exact Bool.noConfusion h1
    have hall := List.all_eq_true.1 (h.2.2 hs)
    simp only [Leaf.selRow, hb, Bool.cond_true]
    intro l hl
    exact hall l hl
  · have hb' : z.isBig = false := Bool.eq_false_iff.2 hb
    simp only [Leaf.selRow, hb', Bool.cond_false]
    intro l hl
    have hle : l = z.l := List.mem_singleton.1 hl
    subst hle
    rw [← Leaf.eval_of_lit hb']
    exact h.2.1

/-- A literal of the selected row of a leaf whose variables are below `n` is below `n`. -/
theorem Leaf.lt_of_mem_selRow {n : ℕ} {z : Leaf} {r : ℕ}
    (hbelow : (z.isBig = false → z.l.v < n) ∧ ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n)
    {l : Lit} (hl : l ∈ z.selRow r) : l.v < n := by
  by_cases hb : z.isBig = true
  · simp only [Leaf.selRow, hb, Bool.cond_true, Leaf.rowOf] at hl
    by_cases hr : r < z.g.lits.length
    · rw [List.getD_of_lt hr []] at hl
      exact hbelow.2 _ (List.getElem_mem hr) l hl
    · rw [List.getD_eq_default [] (Nat.le_of_not_lt hr)] at hl
      exact absurd hl (List.not_mem_nil)
  · simp only [Leaf.selRow, hb, Bool.cond_false] at hl
    rw [List.mem_singleton.1 hl]
    exact hbelow.1 (Bool.eq_false_iff.2 hb)

/-- The selected row of a leaf of a normal form with rows of at most `w` literals has at most `w`
literals, when `w` is at least one. -/
theorem Leaf.length_selRow_le {z : Leaf} {r : ℕ} {w : ℕ} (hw : 1 ≤ w)
    (hwide : ∀ ρ ∈ z.g.lits, ρ.length ≤ w) : (z.selRow r).length ≤ w := by
  by_cases hb : z.isBig = true
  · simp only [Leaf.selRow, hb, Bool.cond_true, Leaf.rowOf]
    by_cases hr : r < z.g.lits.length
    · rw [List.getD_of_lt hr []]
      exact hwide _ (List.getElem_mem hr)
    · rw [List.getD_eq_default [] (Nat.le_of_not_lt hr)]
      simp
  · simp only [Leaf.selRow, hb, Bool.cond_false]
    omega

/-- **The certificate of real data is valid.** -/
theorem WCertValidD_certOf {k n w : ℕ} (cnf : List (List Leaf)) {i j r P : ℕ}
    (hj : j < (clauseOf cnf i).length) (hsel : (leafOf cnf i j).selRowOK r = true)
    {X : ℕ → Bool} {u : Fin k → Fin n}
    (huS : ∀ s, X (u s).val = true) (hnotS : ∀ a : ℕ, (∀ s, (u s).val ≠ a) → X a = false)
    (hmono : ∀ s s', s < s' → u s < u s') (hw : 1 ≤ w)
    (hwide : ∀ ρ ∈ (leafOf cnf i j).g.lits, ρ.length ≤ w)
    (htree : (leafOf cnf i j).eval X = true)
    (hrow : (leafOf cnf i j).isPi = false → ∀ l ∈ (leafOf cnf i j).selRow r, Lit.eval X l = true) :
    WCertValidP k n w cnf i j r P (certU k n u w P) (certLO k n u w P) (certHI k n u w P) := by
  refine ⟨hj, hsel, fun t ht hk => ⟨fun h0 => ?_, fun hk' => ?_⟩, ?_⟩
  · have hlt : ¬ digit (2 * k + 1) P t < k := by omega
    rw [digit_certLO_gap k n u w P ht hlt]
    have hz : (⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩ : Fin (k + 1)) = 0 :=
      Fin.ext (by show digit (2 * k + 1) P t - k = 0; omega)
    rw [hz]
    exact congrArg Fin.val (loOf_zero u)
  · have hlt : ¬ digit (2 * k + 1) P t < k := by omega
    rw [digit_certHI_gap k n u w P ht hlt]
    have hz : (⟨digit (2 * k + 1) P t - k, digit_sub_lt k P t⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simpa using hk')
    rw [hz]
    exact congrArg Fin.val (hiOf_last u)
  · by_cases hpi : (leafOf cnf i j).isPi = true
    · rw [certFalseD_of_isPi hpi]
      by_contra hcon
      have hany : (leafOf cnf i j).g.lits.any
          (rowFalseD k (digit (2 * k + 1) P) (digit (n + 1) (certU k n u w P))
            (digit (n + 1) (certLO k n u w P)) (digit (n + 1) (certHI k n u w P))) = true :=
        eq_true_of_not_eq_false hcon
      obtain ⟨ρ, hρ, hr⟩ := List.any_eq_true.1 hany
      have hall : ∀ l ∈ ρ, Lit.eval X l = false := by
        intro l hl
        obtain ⟨t, ht, htl⟩ := List.exists_getD_of_mem Lit.dflt hl
        exact Lit.eval_eq_false_of_cert (w := w) huS hnotS hmono P
          (lt_of_lt_of_le ht (hwide ρ hρ))
          (by rw [← htl]; exact rowFalseD_eq_true.1 hr t ht)
      have hrowtrue : ρ.any (Lit.eval X) = true := Leaf.rows_true_of_eval_isPi hpi htree hρ
      rw [list_any_eq_false.2 hall] at hrowtrue
      exact Bool.noConfusion hrowtrue
    · rw [certFalseD_of_not_isPi (Bool.eq_false_iff.2 hpi)]
      by_contra hcon
      obtain ⟨t, ht, hfa⟩ := litFalseInD_eq_true.1 (eq_true_of_not_eq_false hcon)
      have hmem : ((leafOf cnf i j).selRow r).getD t Lit.dflt ∈ (leafOf cnf i j).selRow r :=
        List.getD_mem' ht Lit.dflt
      have hlt : Lit.eval X (((leafOf cnf i j).selRow r).getD t Lit.dflt) = false :=
        Lit.eval_eq_false_of_cert (w := w) huS hnotS hmono P
          (lt_of_lt_of_le ht (Leaf.length_selRow_le hw hwide))
          hfa
      rw [hrow (Bool.eq_false_iff.2 hpi) _ hmem] at hlt
      exact Bool.noConfusion hlt

/-- **A false literal is false through its place in a certificate of the clique.** The place is a
slot holding its variable, for a negative literal, or a gap containing it, for a positive one; the
data of the certificate agrees with the slots. -/
theorem litFalseAt_of_place {k n w : ℕ} {u : Fin k → Fin n} {P U LO HI p : ℕ} {t : ℕ} (ht : t < w)
    (hp : digit (2 * k + 1) P t = p) (hpB : p < 2 * k + 1)
    (hadj : ∀ s : Fin k, slotCertP k ↑s ↑(u s) (digit (2 * k + 1) P) (digit (n + 1) U)
      (digit (n + 1) LO) (digit (n + 1) HI) w)
    (hopen : ∀ t' < w, openEndsP k (digit (2 * k + 1) P t') (digit (n + 1) LO t')
      (digit (n + 1) HI t'))
    {l : Lit}
    (hplace : (∃ s : Fin k, ↑s = p ∧ l.pos = false ∧ l.v = ↑(u s)) ∨
      (∃ g : Fin (k + 1), k ≤ p ∧ ↑g = p - k ∧ l.pos = true ∧
        InGap ↑(loOf u g) ↑(hiOf u g) l.v)) :
    LitFalseAt k p (digit (n + 1) U t) (digit (n + 1) LO t) (digit (n + 1) HI t) l := by
  rcases hplace with ⟨s, hs, hpos, hlv⟩ | ⟨g, hpk, hg, hpos, hin⟩
  · refine Or.inl ⟨by rw [← hs]; exact s.isLt, hpos, ?_⟩
    have h1 := (hadj s) t ht |>.1 (by rw [hp, ← hs]; exact s.isLt) (by rw [hp, ← hs])
    rw [← h1, hlv]
  · refine Or.inr ⟨hpk, hpos, ?_⟩
    have hk : k ≤ digit (2 * k + 1) P t := by rw [hp]; exact hpk
    obtain ⟨g', hg', hlo, hhi⟩ := lo_hi_eq_of_slotGapP (u := u) (g := p - k)
      (by have := hpB; omega)
      (fun h0 => (hopen t ht) hk |>.1 (by rw [hp]; exact h0))
      (fun hk' => (hopen t ht) hk |>.2 (by rw [hp]; exact hk'))
      (fun s => by simpa only [hp] using (hadj s) t ht |>.2 hk)
    have hgg : g' = g := Fin.ext (by rw [hg', hg])
    subst hgg
    rw [hlo, hhi]
    exact hin

/-- The place of a false literal: a gap containing its variable if it is positive, a slot holding it
if it is negative. The functions give, for each variable, a gap and a slot as numbers below
`k + 1`. -/
def placeOf (k : ℕ) (sOf gOf : Fin n → Fin (k + 1)) (pos : Bool) (a : Fin n) : ℕ :=
  if pos = true then k + ↑(gOf a) else ↑(sOf a)

/-- The place of a positive literal, or of a negative literal whose slot is below `k`, is a
place. -/
theorem placeOf_lt (k : ℕ) (sOf gOf : Fin n → Fin (k + 1)) {pos : Bool} (a : Fin n)
    (h : pos = true ∨ ↑(sOf a) < k) : placeOf k sOf gOf pos a < 2 * k + 1 := by
  unfold placeOf
  by_cases hp : pos = true
  · rw [ite_eq_left hp]
    have h1 := (gOf a).isLt
    omega
  · rw [ite_eq_right hp]
    rcases h with h | h
    · exact absurd h hp
    · have h1 := (sOf a).isLt
      omega

/-- The place of a positive literal is the gap of its variable. -/
theorem placeOf_true (k : ℕ) (sOf gOf : Fin n → Fin (k + 1)) {pos : Bool} (h : pos = true)
    (a : Fin n) : placeOf k sOf gOf pos a = k + ↑(gOf a) := by
  rw [placeOf, h]
  rfl

/-- The place of a negative literal is the slot of its variable. -/
theorem placeOf_false (k : ℕ) (sOf gOf : Fin n → Fin (k + 1)) {pos : Bool} (h : pos = false)
    (a : Fin n) : placeOf k sOf gOf pos a = ↑(sOf a) := by
  rw [placeOf, h]
  rfl

/-- The slot `(s, u s)` is adjacent to the certificate of real data with the places `P`. -/
theorem slotCertP_certOf {k n w : ℕ} (u : Fin k → Fin n) (P : ℕ) (s : Fin k) :
    slotCertP k ↑s ↑(u s) (digit (2 * k + 1) P) (digit (n + 1) (certU k n u w P))
      (digit (n + 1) (certLO k n u w P)) (digit (n + 1) (certHI k n u w P)) w := by
  intro t' ht'
  constructor
  · intro hlt heq
    rw [digit_certU_slot k n u w P ht' hlt]
    have hs : (⟨digit (2 * k + 1) P t', hlt⟩ : Fin k) = s := Fin.ext heq
    rw [hs]
  · intro hk
    have hk' : ¬ digit (2 * k + 1) P t' < k := by omega
    rw [digit_certLO_gap k n u w P ht' hk', digit_certHI_gap k n u w P ht' hk']
    exact slotGapP_loOf_hiOf u s ⟨digit (2 * k + 1) P t' - k, digit_sub_lt k P t'⟩

/-! ### A satisfying assignment gives a clique -/

set_option maxHeartbeats 2000000 in
/-- **A satisfying assignment of weight `k` gives a clique.** -/
theorem clique_of_cnfEval_w {k n W R w : ℕ} (hR : 1 ≤ R) (hw : 1 ≤ w) {cnf : List (List Leaf)}
    {x : Fin n → Bool} (hx : (univ.filter fun i => x i = true).card = k)
    (hW : ∀ cl ∈ cnf, cl.length ≤ W) (hRw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hwide : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ w)
    (hcnf : cnfEval (fun a => (List.ofFn x).getD a false) cnf = true) :
    ∃ t : Finset (WVert k n cnf.length W R w cnf),
      (wG k cnf n cnf.length W R w).IsNClique (k + cnf.length * (1 + (2 * k + 1) ^ w)) t := by
  classical
  -- the slots: the true variables in increasing order
  obtain ⟨u, huS, huinj, hmono, hfind⟩ :
      ∃ u : Fin k → Fin n, (∀ s, x (u s) = true) ∧ Function.Injective u ∧
        (∀ s s', s < s' → u s < u s') ∧ ∀ a : Fin n, x a = true → ∃ s, u s = a := by
    refine ⟨fun s => Finset.orderEmbOfFin (univ.filter fun i => x i = true) hx s, fun s => ?_, ?_,
      ?_, ?_⟩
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
  set X : ℕ → Bool := fun a => (List.ofFn x).getD a false with hX
  have hXn : ∀ a : Fin n, X a.val = x a := by
    intro a
    have h1 : (List.ofFn x).getD a.val false = (List.ofFn x)[a.val] :=
      List.getD_of_lt (by simp [List.length_ofFn]) false
    show (List.ofFn x).getD a.val false = x a
    rw [h1]
    simp
  have huSX : ∀ s : Fin k, X (u s).val = true := fun s => (hXn _).trans (huS s)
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
    exact ⟨j, r, hj, by have hz : leafOf cnf i j = z := hjz; rw [hz]; exact hr⟩
  choose sj sr hsj hgood using hleaf
  have hzmem : ∀ i : Fin cnf.length, ∃ cl ∈ cnf, leafOf cnf i (sj i) ∈ cl :=
    fun i => leafOf_mem_cnf cnf (Fin.isLt i) (hsj i)
  have hW' : ∀ i : Fin cnf.length, sj i < W :=
    fun i => lt_of_lt_of_le (hsj i) (hW _ (clauseOf_mem cnf (Fin.isLt i)))
  have hsr : ∀ i : Fin cnf.length, sr i < R := by
    intro i
    obtain ⟨h1, h2, h3⟩ := (Leaf.selRowOK_eq_true _ _).1 (hgood i).1
    rcases Leaf.isPi_or_isSigma_or_lit (leafOf cnf i (sj i)) with hp | hs | hl
    · rw [(h3 hp).1]
      omega
    · obtain ⟨cl, hcl1, hcl2⟩ := hzmem i
      exact lt_of_lt_of_le (h2 hs) (hRw cl hcl1 _ hcl2)
    · rw [h1 hl]
      omega
  have hwide' : ∀ i : Fin cnf.length, ∀ ρ ∈ (leafOf cnf i (sj i)).g.lits, ρ.length ≤ w := by
    intro i ρ hρ
    obtain ⟨cl, hcl1, hcl2⟩ := hzmem i
    exact Big.length_le_of_width_le (hwide cl hcl1 _ hcl2) hρ
  -- the selections and the certificates are valid
  have hselV : ∀ i : Fin cnf.length, WSelValidD cnf i (sj i) (sr i) = true :=
    fun i => (WSelValidD_eq_true cnf _ _ _).2 ⟨hsj i, (hgood i).1⟩
  have hU : ∀ P : ℕ, certU k n u w P < (n + 1) ^ w :=
    fun P => numOf_lt (Nat.succ_pos n) w _ (fun t => digit_certU_lt k n u P t)
  have hLO : ∀ P : ℕ, certLO k n u w P < (n + 1) ^ w :=
    fun P => numOf_lt (Nat.succ_pos n) w _ (fun t => digit_certLO_lt k n u P t)
  have hHI : ∀ P : ℕ, certHI k n u w P < (n + 1) ^ w :=
    fun P => numOf_lt (Nat.succ_pos n) w _ (fun t => digit_certHI_lt k n u P t)
  have hcertV : ∀ (i : Fin cnf.length) (P : Fin ((2 * k + 1) ^ w)),
      WCertValidD k n w cnf i (sj i) (sr i) P (certU k n u w P) (certLO k n u w P)
        (certHI k n u w P) = true :=
    fun i P => (WCertValidD_eq_true k n w cnf _ _ _ _ _ _ _).2
      (WCertValidD_certOf cnf (hsj i) (hgood i).1 huSX hnotS hmono hw (hwide' i) (hgood i).2.1
        (fun hp => Leaf.all_selRow_of_GoodSel (hgood i) hp))
  -- one vertex on each level
  obtain ⟨f, hfs, hfsel, hfcert⟩ :
      ∃ f : WLev k cnf.length w → WVert k n cnf.length W R w cnf,
        (∀ s : Fin k, f (Sum.inl s) = Sum.inl ⟨s, u s⟩) ∧
        (∀ i : Fin cnf.length, f (Sum.inr (i, Sum.inl ())) =
          Sum.inr (Sum.inl ⟨⟨i, ⟨sj i, hW' i⟩, ⟨sr i, hsr i⟩⟩, hselV i⟩)) ∧
        (∀ (i : Fin cnf.length) (P : Fin ((2 * k + 1) ^ w)), f (Sum.inr (i, Sum.inr P)) =
          Sum.inr (Sum.inr ⟨⟨i, ⟨sj i, hW' i⟩, ⟨sr i, hsr i⟩, P, ⟨certU k n u w P, hU P⟩,
            ⟨certLO k n u w P, hLO P⟩, ⟨certHI k n u w P, hHI P⟩⟩, hcertV i P⟩)) := by
    refine ⟨fun l =>
      Sum.elim
        (fun s : Fin k => (Sum.inl ⟨s, u s⟩ : WVert k n cnf.length W R w cnf))
        (fun p : Fin cnf.length × (Unit ⊕ Fin ((2 * k + 1) ^ w)) =>
          Sum.elim
            (fun _ : Unit =>
              (Sum.inr (Sum.inl ⟨⟨p.1, ⟨sj p.1, hW' p.1⟩, ⟨sr p.1, hsr p.1⟩⟩, hselV p.1⟩) :
                WVert k n cnf.length W R w cnf))
            (fun P : Fin ((2 * k + 1) ^ w) =>
              (Sum.inr (Sum.inr ⟨⟨p.1, ⟨sj p.1, hW' p.1⟩, ⟨sr p.1, hsr p.1⟩, P,
                ⟨certU k n u w P, hU P⟩, ⟨certLO k n u w P, hLO P⟩,
                ⟨certHI k n u w P, hHI P⟩⟩, hcertV p.1 P⟩) :
                WVert k n cnf.length W R w cnf))
            p.2)
        l,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have hlf : ∀ l, wlv (f l) = l := by
    intro l
    rcases l with s | ⟨i, i2⟩
    · rw [hfs, wlv_slot]
    · rcases i2 with _ | P
      · rw [hfsel, wlv_sel]
      · rw [hfcert, wlv_cert]
  have hinjf : Function.Injective f := fun l l' h => by rw [← hlf l, ← hlf l', h]
  -- adjacent on distinct levels
  have hsc : ∀ (s : Fin k) (i : Fin cnf.length) (P : Fin ((2 * k + 1) ^ w)),
      wAdjD k n w (wnumD (f (Sum.inl s))) (wnumD (f (Sum.inr (i, Sum.inr P)))) = true := by
    intro s i P
    rw [hfs, hfcert, wAdjD_slot_cert, slotCertD_eq_true]
    exact slotCertP_certOf u _ s
  have hadj : ∀ l l' : WLev k cnf.length w, l ≠ l' → (wG k cnf n cnf.length W R w).Adj (f l) (f l')
    := by
    intro l l' hne
    have hne' : f l ≠ f l' := fun h => hne (hinjf h)
    rw [wG_adj]
    refine ⟨hne', ?_⟩
    rcases l with s | ⟨i, i2⟩
    · rcases l' with s' | ⟨i', i2'⟩
      · rw [hfs, hfs, wAdjD_slot_slot, slotSlotD_eq_true]
        have hs : s ≠ s' := fun h => hne (by rw [h])
        rcases lt_trichotomy s s' with h | h | h
        · exact Or.inl ⟨h, hmono _ _ h⟩
        · exact absurd h hs
        · exact Or.inr ⟨h, hmono _ _ h⟩
      · rcases i2' with _ | P
        · rw [hfs, hfsel, wAdjD_slot_sel]
        · exact hsc s i' P
    · rcases i2 with _ | P
      · rcases l' with s' | ⟨i', i2'⟩
        · rw [hfsel, hfs, wAdjD_symm, wAdjD_slot_sel]
        · rcases i2' with _ | P'
          · rw [hfsel, hfsel, wAdjD_sel_sel, decide_eq_true_iff]
            intro h
            have hi : i = i' := by simpa using h
            subst hi
            exact hne rfl
          · rw [hfsel, hfcert, wAdjD_sel_cert, selNegD_eq_true]
            intro h
            have hi : i = i' := by apply Fin.ext; simpa using h
            subst hi
            exact ⟨rfl, rfl⟩
      · rcases l' with s' | ⟨i', i2'⟩
        · rw [wAdjD_symm]
          exact hsc s' i P
        · rcases i2' with _ | P'
          · rw [wAdjD_symm, hfsel, hfcert, wAdjD_sel_cert, selNegD_eq_true]
            intro h
            have hi : i' = i := by apply Fin.ext; simpa using h
            subst hi
            exact ⟨rfl, rfl⟩
          · rw [hfcert, hfcert, wAdjD_cert_cert, decide_eq_true_iff]
            by_cases hii : i = i'
            · subst hii
              exact Or.inr (fun h => hne (by rw [show P = P' from by simpa using h]))
            · exact Or.inl hii
  -- the clique
  refine ⟨Finset.univ.image f, (SimpleGraph.isNClique_iff _).2 ⟨?_, ?_⟩⟩
  · intro a ha b hb hab
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hb
    exact hadj l l' (fun e => hab (by rw [e]))
  · rw [Finset.card_image_of_injective _ hinjf, Finset.card_univ, card_WLev]

set_option maxHeartbeats 4000000 in
/-- **A clique gives a satisfying assignment.** -/
theorem cnfEval_of_clique_w {k n W R w : ℕ} (hw : 1 ≤ w) {cnf : List (List Leaf)}
    (hwide : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ w)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n)
    {t : Finset (WVert k n cnf.length W R w cnf)}
    (hcl : (wG k cnf n cnf.length W R w).IsNClique (k + cnf.length * (1 + (2 * k + 1) ^ w)) t) :
    ∃ x : Fin n → Bool, (univ.filter fun i => x i = true).card = k ∧
        cnfEval (fun a => (List.ofFn x).getD a false) cnf = true := by
  classical
  have hcard : Fintype.card (WLev k cnf.length w) = k + cnf.length * (1 + (2 * k + 1) ^ w) :=
    card_WLev k cnf.length w
  have hcl' : (wG k cnf n cnf.length W R w).IsNClique (Fintype.card (WLev k cnf.length w)) t := by
    rw [hcard]
    exact hcl
  obtain ⟨f, hlv, hinj, hmem, hcov⟩ := exists_choice_of_clique_w hcl'
  have hadj := adj_of_choice_w hcl' hinj hmem
  have hdesc : ∀ (l l' : WLev k cnf.length w), l ≠ l' →
      wAdjD k n w (wnumD (f l)) (wnumD (f l')) = true :=
    fun l l' hne => (wG_adj.1 (hadj l l' hne)).2
  -- the slots
  have hslot : ∀ s : Fin k, ∃ u : Fin n, f (Sum.inl s) = Sum.inl ⟨s, u⟩ :=
    fun s => eq_slot_of_wlv (hlv (Sum.inl s))
  choose u hu using hslot
  have hmono : ∀ s s' : Fin k, s < s' → u s < u s' := by
    intro s s' h
    have h2 := hdesc (Sum.inl s) (Sum.inl s') (fun e => by
      simp only [Sum.inl.injEq] at e
      exact absurd e (fun e' => Nat.not_le.2 h (Fin.le_of_eq e'.symm)))
    rw [hu, hu] at h2
    rw [wAdjD_slot_slot, slotSlotD_eq_true] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simpa using h4
    · exact absurd h3 (by simpa using Nat.lt_asymm (Fin.lt_def.1 h))
  have huinj : Function.Injective u := StrictMono.injective (fun a b h => hmono a b h)
  -- the selections and the certificates
  have hselv : ∀ i : Fin cnf.length, ∃ (q : WSelR cnf.length W R)
      (hq : WSelValidD cnf q.i q.j q.r = true),
      f (Sum.inr (i, Sum.inl ())) = Sum.inr (Sum.inl ⟨q, hq⟩) ∧ q.i = i :=
    fun i => eq_sel_of_wlv (hlv (Sum.inr (i, Sum.inl ())))
  choose qsel hqselV hqselEq hqseli using hselv
  have hcertv : ∀ (i : Fin cnf.length) (P : Fin ((2 * k + 1) ^ w)),
      ∃ (q : WCertR cnf.length W R k w n)
        (hq : WCertValidD k n w cnf q.i q.j q.r q.P q.U q.LO q.HI = true),
        f (Sum.inr (i, Sum.inr P)) = Sum.inr (Sum.inr ⟨q, hq⟩) ∧ q.i = i ∧ q.P = P :=
    fun i P => eq_cert_of_wlv (hlv (Sum.inr (i, Sum.inr P)))
  choose qcert hqcertV hqcertEq hqcerti hqcertP using hcertv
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
  have hselcert : ∀ (i : Fin cnf.length) (P : Fin ((2 * k + 1) ^ w)),
      ((qcert i P).j : ℕ) = (qsel i).j ∧ ((qcert i P).r : ℕ) = (qsel i).r := by
    intro i P
    have h2 := hdesc (Sum.inr (i, Sum.inl ())) (Sum.inr (i, Sum.inr P)) (fun h => by simp at h)
    rw [hqselEq i, hqcertEq i P, wAdjD_sel_cert, selNegD_eq_true] at h2
    have hi : ((qsel i).i : ℕ) = (qcert i P).i := by rw [hqseli i, hqcerti i P]
    have h4 := h2 hi
    exact ⟨by simpa using h4.1.symm, by simpa using h4.2.symm⟩
  have hslotcert : ∀ (s : Fin k) (i : Fin cnf.length) (P : Fin ((2 * k + 1) ^ w)),
      slotCertP k ↑s ↑(u s) (digit (2 * k + 1) ↑(qcert i P).P) (digit (n + 1) ↑(qcert i P).U)
        (digit (n + 1) ↑(qcert i P).LO) (digit (n + 1) ↑(qcert i P).HI) w := by
    intro s i P
    have h2 := hdesc (Sum.inl s) (Sum.inr (i, Sum.inr P)) (fun h => by simp at h)
    rw [hu s, hqcertEq i P, wAdjD_slot_cert, slotCertD_eq_true] at h2
    exact h2
  have hvalid : ∀ (i : Fin cnf.length) (P : Fin ((2 * k + 1) ^ w)),
      WCertValidP k n w cnf ↑(qcert i P).i ↑(qcert i P).j ↑(qcert i P).r ↑(qcert i P).P
        ↑(qcert i P).U ↑(qcert i P).LO ↑(qcert i P).HI :=
    fun i P => (WCertValidD_eq_true k n w cnf _ _ _ _ _ _ _).1 (hqcertV i P)
  have hleafmem : ∀ i : Fin cnf.length, ∃ cl ∈ cnf, leafOf cnf ↑(qsel i).i ↑(qsel i).j ∈ cl := by
    intro i
    obtain ⟨h1, h2⟩ := (WSelValidD_eq_true cnf _ _ _).1 (hqselV i)
    rw [hqseli i] at h1
    obtain ⟨cl, hcl1, hcl2⟩ := leafOf_mem_cnf cnf (i := i) i.isLt h1
    exact ⟨cl, hcl1, by rw [hqseli i]; exact hcl2⟩
  -- the places of the false literals
  have hgap : ∀ a : Fin n, X a.val = false → ∃ g : Fin (k + 1),
      InGap ↑(loOf u g) ↑(hiOf u g) ↑a := by
    intro a ha
    obtain ⟨g, hg1, hg2⟩ := exists_gap u hmono (fun s => hnotmem a ha s)
    exact ⟨g, inGap_of_exists_gap hg1 hg2⟩
  choose gOf' hgOf using hgap
  set gOf : Fin n → Fin (k + 1) := fun a => if h : X a.val = false then gOf' a h else Fin.last k
    with hgOfdef
  have hgOfT : ∀ a : Fin n, X a.val = false →
      InGap ↑(loOf u (gOf a)) ↑(hiOf u (gOf a)) ↑a := by
    intro a ha
    have hg := hgOf a ha
    rw [hgOfdef]
    simp only [dite_eq_left ha]
    exact hg
  have hslot' : ∀ a : Fin n, X a.val = true → ∃ s : Fin k, ↑(u s) = a.val := by
    intro a ha
    obtain ⟨s, hs⟩ := hfind a ha
    exact ⟨s, congrArg Fin.val hs⟩
  choose sOf' hsOf using hslot'
  set sOf : Fin n → Fin (k + 1) :=
    fun a => if h : X a.val = true then Fin.castLE (Nat.le_succ k) (sOf' a h) else Fin.last k
    with hsOfdef
  have hsOfT : ∀ a : Fin n, X a.val = true →
      ∃ h : ↑(sOf a) < k, ↑(u ⟨↑(sOf a), h⟩) = a.val := by
    intro a ha
    have hsa : sOf a = Fin.castLE (Nat.le_succ k) (sOf' a ha) := by
      rw [hsOfdef]
      exact dite_eq_left ha
    rw [hsa]
    exact ⟨(sOf' a ha).isLt, hsOf a ha⟩
  -- the leaf of each clause is true
  have hleaftrue : ∀ i : Fin cnf.length, (leafOf cnf ↑(qsel i).i ↑(qsel i).j).eval X = true := by
    intro i
    obtain ⟨cl, hcl1, hcl2⟩ := hleafmem i
    have hb : ((leafOf cnf ↑(qsel i).i ↑(qsel i).j).isBig = false →
        (leafOf cnf ↑(qsel i).i ↑(qsel i).j).l.v < n) ∧
        ∀ ρ ∈ (leafOf cnf ↑(qsel i).i ↑(qsel i).j).g.lits, ∀ l ∈ ρ, l.v < n :=
      hbelow cl hcl1 _ hcl2
    obtain ⟨hjmem, hjsel⟩ := (WSelValidD_eq_true cnf _ _ _).1 (hqselV i)
    rw [hqseli i] at hjmem
    by_contra hfalse
    have hfalse' : (leafOf cnf ↑(qsel i).i ↑(qsel i).j).eval X = false := Bool.eq_false_iff.2 hfalse
    have hwide' : ∀ ρ ∈ (leafOf cnf ↑(qsel i).i ↑(qsel i).j).g.lits, ρ.length ≤ w :=
      fun ρ hρ => Big.length_le_of_width_le (hwide cl hcl1 _ hcl2) hρ
    -- the place of a false literal is a place
    have hplt : ∀ (l : Lit) (hl : l.v < n) (hlf : Lit.eval X l = false),
        placeOf k sOf gOf l.pos ⟨l.v, hl⟩ < 2 * k + 1 := by
      intro l hl hlf
      refine placeOf_lt k sOf gOf _ ?_
      rcases Lit.eval_eq_false_iff.1 hlf with ⟨hpos, -⟩ | ⟨hpos, hXt⟩
      · exact Or.inl hpos
      · right
        obtain ⟨hlt1, -⟩ := hsOfT ⟨l.v, hl⟩ hXt
        exact hlt1
    -- one position of the certificate of any tuple of places
    have hstep : ∀ (Pstar : ℕ) (hP : Pstar < (2 * k + 1) ^ w) (t : ℕ) (ht : t < w) (l : Lit)
        (hl : l.v < n) (hlf : Lit.eval X l = false),
        digit (2 * k + 1) Pstar t = placeOf k sOf gOf l.pos ⟨l.v, hl⟩ →
        LitFalseAt k (digit (2 * k + 1) ↑(qcert i ⟨Pstar, hP⟩).P t)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).U t) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).LO t)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).HI t) l := by
      intro Pstar hP t ht l hl hlf heq
      have hPval : ↑(qcert i ⟨Pstar, hP⟩).P = Pstar := by rw [hqcertP i ⟨Pstar, hP⟩]
      rw [hPval, heq]
      have hpltl := hplt l hl hlf
      have hsc := fun s => hslotcert s i ⟨Pstar, hP⟩
      rw [hPval] at hsc
      have hop := (hvalid i ⟨Pstar, hP⟩).2.2.1
      rw [hPval] at hop
      rcases Lit.eval_eq_false_iff.1 hlf with ⟨hpos, hXf⟩ | ⟨hpos, hXt⟩
      · have hin := hgOfT ⟨l.v, hl⟩ hXf
        refine litFalseAt_of_place ht heq hpltl hsc hop
          (Or.inr ⟨gOf ⟨l.v, hl⟩, ?_, ?_, hpos, ?_⟩)
        · rw [placeOf_true k sOf gOf hpos _]
          omega
        · rw [placeOf_true k sOf gOf hpos _]
          omega
        · simpa using hin
      · obtain ⟨hlt1, hlt2⟩ := hsOfT ⟨l.v, hl⟩ hXt
        have hlt2' : ↑(u ⟨↑(sOf ⟨l.v, hl⟩), hlt1⟩) = l.v := by simpa using hlt2
        refine litFalseAt_of_place ht heq hpltl hsc hop
          (Or.inl ⟨⟨↑(sOf ⟨l.v, hl⟩), hlt1⟩, ?_, hpos, ?_⟩)
        · rw [placeOf_false k sOf gOf hpos _]
        · exact hlt2'.symm
    -- a false product of sums has a false row; a false other leaf has a false selected literal
    rcases Leaf.isPi_or_isSigma_or_lit (leafOf cnf ↑(qsel i).i ↑(qsel i).j) with hpi | hsig | hlit
    · obtain ⟨ρ, hρ, hall⟩ := exists_false_row_of_isPi hpi hfalse'
      have hlts : ∀ t < ρ.length, (ρ.getD t Lit.dflt).v < n := fun t ht =>
        hb.2 ρ hρ _ (List.getD_mem' ht Lit.dflt)
      set π : ℕ → ℕ := fun t => if ht : t < ρ.length then
        placeOf k sOf gOf (ρ.getD t Lit.dflt).pos ⟨(ρ.getD t Lit.dflt).v, hlts t ht⟩ else k with hπ
      have hπlt : ∀ t, π t < 2 * k + 1 := by
        intro t
        rw [hπ]
        dsimp only
        by_cases ht : t < ρ.length
        · rw [dite_eq_left ht]
          exact hplt _ (hlts t ht) (hall _ (List.getD_mem' ht Lit.dflt))
        · rw [dite_eq_right ht]
          omega
      set Pstar := numOf (2 * k + 1) w π with hPstar
      have hP : Pstar < (2 * k + 1) ^ w := numOf_lt (by omega) w π hπlt
      have hdig : ∀ t < w, digit (2 * k + 1) Pstar t = π t := (fun t ht => digit_numOf (by omega) w
        π hπlt ht)
      have hρw : ρ.length ≤ w := hwide' ρ hρ
      have hPval : ↑(qcert i ⟨Pstar, hP⟩).P = Pstar := by rw [hqcertP i ⟨Pstar, hP⟩]
      have hrowfalse : rowFalseD k (digit (2 * k + 1) ↑(qcert i ⟨Pstar, hP⟩).P)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).U) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).LO)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).HI) ρ = true := by
        rw [hPval, rowFalseD_eq_true]
        intro t ht
        have h1 := hstep Pstar hP t (lt_of_lt_of_le ht hρw) _ (hlts t ht)
          (hall _ (List.getD_mem' ht Lit.dflt))
          (by rw [hdig t (lt_of_lt_of_le ht hρw), hπ]; dsimp only; rw [dite_eq_left ht])
        rw [hPval] at h1
        exact h1
      have hcf : certFalseD k (leafOf cnf ↑(qsel i).i ↑(qsel i).j) ↑(qcert i ⟨Pstar, hP⟩).r
          (digit (2 * k + 1) ↑(qcert i ⟨Pstar, hP⟩).P) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).U)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).LO) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).HI) =
          true := by
        rw [certFalseD_of_isPi hpi, List.any_eq_true.2 ⟨ρ, hρ, hrowfalse⟩]
      have hv := hvalid i ⟨Pstar, hP⟩
      rw [hqcerti i ⟨Pstar, hP⟩, (hselcert i ⟨Pstar, hP⟩).1, (hselcert i ⟨Pstar, hP⟩).2] at hv
      rw [hqseli i, (hselcert i ⟨Pstar, hP⟩).2] at hcf
      have h4 := hv.2.2.2
      rw [hcf] at h4
      exact Bool.noConfusion h4
    · have hpi' : (leafOf cnf ↑(qsel i).i ↑(qsel i).j).isPi = false := by
        obtain ⟨hb, hp⟩ := (Leaf.isSigma_eq_true _).1 hsig
        simp [Leaf.isPi, hb, hp]
      obtain ⟨l, hlmem, hlf⟩ := exists_false_lit_of_selRow hpi' hjsel hfalse'
      have hltv : l.v < n := Leaf.lt_of_mem_selRow hb hlmem
      obtain ⟨t0, ht0, ht0l⟩ := List.exists_getD_of_mem Lit.dflt hlmem
      have ht0w : t0 < w := lt_of_lt_of_le ht0 (Leaf.length_selRow_le hw hwide')
      set π : ℕ → ℕ := fun t => if t = t0 then placeOf k sOf gOf l.pos ⟨l.v, hltv⟩ else k with hπ
      have hπlt : ∀ t, π t < 2 * k + 1 := by
        intro t
        rw [hπ]
        dsimp only
        by_cases ht : t = t0
        · rw [ite_eq_left ht]
          exact hplt l hltv hlf
        · rw [ite_eq_right ht]
          omega
      set Pstar := numOf (2 * k + 1) w π with hPstar
      have hP : Pstar < (2 * k + 1) ^ w := numOf_lt (by omega) w π hπlt
      have hdig : digit (2 * k + 1) Pstar t0 = π t0 := digit_numOf (by omega) w π hπlt ht0w
      have hPval : ↑(qcert i ⟨Pstar, hP⟩).P = Pstar := by rw [hqcertP i ⟨Pstar, hP⟩]
      have hlitfalse : litFalseInD k (digit (2 * k + 1) ↑(qcert i ⟨Pstar, hP⟩).P)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).U) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).LO)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).HI)
          ((leafOf cnf ↑(qsel i).i ↑(qsel i).j).selRow ↑(qsel i).r) = true := by
        rw [hPval, litFalseInD_eq_true]
        refine ⟨t0, ht0, ?_⟩
        have h1 := hstep Pstar hP t0 ht0w l hltv hlf
          (by rw [hdig, hπ]; dsimp only; rw [ite_eq_left rfl])
        rw [hPval] at h1
        rw [ht0l]
        exact h1
      have hcf : certFalseD k (leafOf cnf ↑(qsel i).i ↑(qsel i).j) ↑(qcert i ⟨Pstar, hP⟩).r
          (digit (2 * k + 1) ↑(qcert i ⟨Pstar, hP⟩).P) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).U)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).LO) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).HI) =
          true := by
        rw [certFalseD_of_not_isPi hpi', (hselcert i ⟨Pstar, hP⟩).2, hlitfalse]
      have hv := hvalid i ⟨Pstar, hP⟩
      rw [hqcerti i ⟨Pstar, hP⟩, (hselcert i ⟨Pstar, hP⟩).1, (hselcert i ⟨Pstar, hP⟩).2] at hv
      rw [hqseli i, (hselcert i ⟨Pstar, hP⟩).2] at hcf
      have h4 := hv.2.2.2
      rw [hcf] at h4
      exact Bool.noConfusion h4
    · have hpi' : (leafOf cnf ↑(qsel i).i ↑(qsel i).j).isPi = false := by
        simp [Leaf.isPi, hlit]
      obtain ⟨l, hlmem, hlf⟩ := exists_false_lit_of_selRow hpi' hjsel hfalse'
      have hltv : l.v < n := Leaf.lt_of_mem_selRow hb hlmem
      obtain ⟨t0, ht0, ht0l⟩ := List.exists_getD_of_mem Lit.dflt hlmem
      have ht0w : t0 < w := lt_of_lt_of_le ht0 (Leaf.length_selRow_le hw hwide')
      set π : ℕ → ℕ := fun t => if t = t0 then placeOf k sOf gOf l.pos ⟨l.v, hltv⟩ else k with hπ
      have hπlt : ∀ t, π t < 2 * k + 1 := by
        intro t
        rw [hπ]
        dsimp only
        by_cases ht : t = t0
        · rw [ite_eq_left ht]
          exact hplt l hltv hlf
        · rw [ite_eq_right ht]
          omega
      set Pstar := numOf (2 * k + 1) w π with hPstar
      have hP : Pstar < (2 * k + 1) ^ w := numOf_lt (by omega) w π hπlt
      have hdig : digit (2 * k + 1) Pstar t0 = π t0 := digit_numOf (by omega) w π hπlt ht0w
      have hPval : ↑(qcert i ⟨Pstar, hP⟩).P = Pstar := by rw [hqcertP i ⟨Pstar, hP⟩]
      have hlitfalse : litFalseInD k (digit (2 * k + 1) ↑(qcert i ⟨Pstar, hP⟩).P)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).U) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).LO)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).HI)
          ((leafOf cnf ↑(qsel i).i ↑(qsel i).j).selRow ↑(qsel i).r) = true := by
        rw [hPval, litFalseInD_eq_true]
        refine ⟨t0, ht0, ?_⟩
        have h1 := hstep Pstar hP t0 ht0w l hltv hlf
          (by rw [hdig, hπ]; dsimp only; rw [ite_eq_left rfl])
        rw [hPval] at h1
        rw [ht0l]
        exact h1
      have hcf : certFalseD k (leafOf cnf ↑(qsel i).i ↑(qsel i).j) ↑(qcert i ⟨Pstar, hP⟩).r
          (digit (2 * k + 1) ↑(qcert i ⟨Pstar, hP⟩).P) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).U)
          (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).LO) (digit (n + 1) ↑(qcert i ⟨Pstar, hP⟩).HI) =
          true := by
        rw [certFalseD_of_not_isPi hpi', (hselcert i ⟨Pstar, hP⟩).2, hlitfalse]
      have hv := hvalid i ⟨Pstar, hP⟩
      rw [hqcerti i ⟨Pstar, hP⟩, (hselcert i ⟨Pstar, hP⟩).1, (hselcert i ⟨Pstar, hP⟩).2] at hv
      rw [hqseli i, (hselcert i ⟨Pstar, hP⟩).2] at hcf
      have h4 := hv.2.2.2
      rw [hcf] at h4
      exact Bool.noConfusion h4
  -- each clause has a true leaf
  refine cnfEval_of_forall_getD ?_
  intro i hi
  have hg := hleaftrue ⟨i, hi⟩
  refine List.any_eq_true.2 ⟨leafOf cnf ↑(qsel ⟨i, hi⟩).i ↑(qsel ⟨i, hi⟩).j, ?_, hg⟩
  rw [hqseli ⟨i, hi⟩]
  obtain ⟨h1, h2⟩ := (WSelValidD_eq_true cnf _ _ _).1 (hqselV ⟨i, hi⟩)
  rw [hqseli ⟨i, hi⟩] at h1
  exact leafOf_mem cnf (i := i) h1

/-- **Correctness of the construction.** For a normal form whose rows have at most `w` literals,
with `w` at least one, the graph of the construction has a clique of `k + m (1 + (2k+1)^w)`
vertices iff some assignment with exactly `k` true variables satisfies the clauses. -/
theorem wGraph_iff {k n W R w : ℕ} (hR : 1 ≤ R) (hw : 1 ≤ w) {cnf : List (List Leaf)}
    (hW : ∀ cl ∈ cnf, cl.length ≤ W) (hRw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hwide : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ w)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n) :
    (∃ x : Fin n → Bool, (univ.filter fun i => x i = true).card = k ∧
        cnfEval (fun a => (List.ofFn x).getD a false) cnf = true) ↔
    ∃ s : Finset (Fin (wGraph k cnf n cnf.length W R w).m),
      (wGraph k cnf n cnf.length W R w).graph.IsNClique (k + cnf.length * (1 + (2 * k + 1) ^ w)) s
        := by
  rw [wGraph_clique_iff]
  constructor
  · intro h
    obtain ⟨x, hx1, hx2⟩ := h
    exact clique_of_cnfEval_w hR hw hx1 hW hRw hwide hx2
  · intro h
    obtain ⟨t, ht⟩ := h
    exact cnfEval_of_clique_w hw hwide hbelow ht

end Param

end HasseTreedepth
