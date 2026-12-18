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
  FinEnum.ofEquiv _ ⟨fun q => (q.i, q.j, q.r), fun q => ⟨q.1, q.2.1, q.2.2⟩, fun _ => rfl, fun _ => rfl⟩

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

@[simp] theorem wlv_slot (q : SlotR k n) : wlv (Sum.inl q : WVert k n m W R w cnf) = Sum.inl q.s := rfl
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

end Param

end HasseTreedepth
