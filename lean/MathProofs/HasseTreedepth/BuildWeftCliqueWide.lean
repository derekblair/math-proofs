import MathProofs.HasseTreedepth.WeftReductionWide

/-!
# The reduction from the circuits of every depth to Clique in polynomial time

The map `wcsMapW d` of `WeftReductionWide.lean`, from a circuit and a weight to the Clique
instance of the graph of `WeftCliqueWide.lean`, is computed in polynomial time in every cost
model, so it is computable in FPT time. The cost model gains no law here: every step is a
consequence of the closure lemmas of `Programs.lean`, of the lemmas of `BuildWeftClique.lean` and
of lemmas added in this file.

* **Digits.** `digits w b a`: the `w` digits of `a` in base `b`, the least significant first,
  computed in polynomial time (`pts_digits`); `digits_getD_eq_digit`: for `a < b ^ w` the digit
  `t` of `a` is the `t`-th of them. The functions on the graph that read the places and the data
  of a certificate from its numbers (`slotCertD`, `WCertValidD`, `certFalseD`) equal the
  functions that read them from the lists of digits (`slotCertL`, `WCertValidL`, `certFalseL`),
  and those are decided in polynomial time.
* **Adjacency through the digits.** `wAdjL` is `wAdjD` with the slot–certificate test read from
  the digits; it equals `wAdjD` on the descriptors of the vertices (`wAdjL_numD`), whose numbers
  are below their bases (`wnumD_bounds`), and it is decided in polynomial time.
* **The bound on the rows.** `nfRows` is a fold of the maximum (`nfRows_eq_foldl`) computed in
  polynomial time (`pts_nfRows`).
* **The descriptors.** The vertices are described by eight numbers; `ndescWL` lists the
  descriptors of the slots, of the valid selections and of the valid certificates from ranges of
  numbers, in the order of the enumeration (`map_wnumD_toList`), and the code of the graph is
  the matrix of `wAdjL` on that list (`toData_wGraph`). The list of descriptors, the graph
  (`pts_graphW`) and the map at every budget (`pts_wcsMapW`) are computed in polynomial time.
* Hence `fptComputable_wcsMapW d`, the reduction `wcsReductionW M d` from the circuits of depth
  `d` to Clique in every cost model, and **`w1Hard_clique M`**: Clique is W[1]-hard in every cost
  model, with W[1] defined by the weighted satisfiability of the circuits of weft one.
-/

namespace HasseTreedepth

namespace Param

open Finset

variable {M : CostModel}

/-! ### The digits of a number -/

/-- The `w` digits of `a` in base `b`, the least significant first. -/
def digits : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | w + 1, b, a => a % b :: digits w b (a / b)

theorem digits_succ (w b a : ℕ) : digits (w + 1) b a = a % b :: digits w b (a / b) := rfl

theorem digits_length : ∀ (w b a : ℕ), (digits w b a).length = w
  | 0, _, _ => rfl
  | w + 1, b, a => by rw [digits_succ, List.length_cons, digits_length w b (a / b)]

theorem digits_getD : ∀ (w b a t : ℕ), t < w → (digits w b a).getD t 0 = a / b ^ t % b := by
  intro w
  induction w with
  | zero => intro b a t h; exact absurd h (Nat.not_lt_zero t)
  | succ w ih =>
    intro b a t h
    cases t with
    | zero =>
      rw [digits_succ, pow_zero, Nat.div_one]
      rfl
    | succ t =>
      rw [digits_succ, List.getD_cons_succ, ih b (a / b) t (by simpa using h),
        Nat.div_div_eq_div_mul, ← pow_succ']

theorem digits_getD_of_ge {w b a t : ℕ} (ht : w ≤ t) : (digits w b a).getD t 0 = 0 := by
  rw [List.getD_eq_default 0 (by rw [digits_length]; omega)]

theorem digit_eq_zero_of_ge {w b a t : ℕ} (h : a < b ^ w) (ht : w ≤ t) : digit b a t = 0 := by
  unfold digit
  cases Nat.eq_zero_or_pos b with
  | inl hb =>
    rw [hb] at h
    rw [hb, Nat.mod_zero]
    cases w with
    | zero =>
      rw [pow_zero] at h
      have ha : a = 0 := by omega
      rw [ha, Nat.zero_div]
    | succ w =>
      rw [pow_succ, Nat.mul_zero] at h
      exact absurd h (Nat.not_lt_zero a)
  | inr hb =>
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right hb ht))]
    simp

/-- **The digit `t` of a number below `b ^ w` is the `t`-th of its `w` digits.** -/
theorem digits_getD_eq_digit {w b a t : ℕ} (h : a < b ^ w) :
    (digits w b a).getD t 0 = digit b a t := by
  by_cases ht : t < w
  · exact digits_getD w b a t ht
  · rw [digits_getD_of_ge (by omega), digit_eq_zero_of_ge h (by omega)]

/-- **The digits are computed in polynomial time.** -/
theorem pts_digits (w : ℕ) : PTS M fun q : ℕ × ℕ => digits w q.1 q.2 := by
  induction w with
  | zero => exact (PTS.const []).of_eq fun _ => rfl
  | succ w ih =>
    exact (((PTS.mod PTS.snd PTS.fst).cons'
      ((PTS.fst.pair (PTS.div PTS.snd PTS.fst)).comp ih))).of_eq fun q => by
        show digits (w + 1) q.1 q.2 = _
        rw [digits_succ]

/-! ### The certificate functions through the digits -/

theorem List.all_congr_fun {α : Type} {p q : α → Bool} (l : List α) (h : ∀ a, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.all_cons, List.all_cons, h a, ih]

theorem List.any_congr_fun {α : Type} {p q : α → Bool} (l : List α) (h : ∀ a, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.any_cons, List.any_cons, h a, ih]

/-- `rowFalseD` with the places and the data read from the lists of digits. -/
def rowFalseL (k : ℕ) (dP dU dLO dHI : List ℕ) (ρ : List Lit) : Bool :=
  (List.range ρ.length).all fun t =>
    litFalseAtD k (dP.getD t 0) (dU.getD t 0) (dLO.getD t 0) (dHI.getD t 0) (ρ.getD t Lit.dflt)

/-- `litFalseInD` with the places and the data read from the lists of digits. -/
def litFalseInL (k : ℕ) (dP dU dLO dHI : List ℕ) (ρ : List Lit) : Bool :=
  (List.range ρ.length).any fun t =>
    litFalseAtD k (dP.getD t 0) (dU.getD t 0) (dLO.getD t 0) (dHI.getD t 0) (ρ.getD t Lit.dflt)

/-- `certFalseD` with the places and the data read from the lists of digits. -/
def certFalseL (k : ℕ) (z : Leaf) (r : ℕ) (dP dU dLO dHI : List ℕ) : Bool :=
  bif z.isPi then z.g.lits.any (rowFalseL k dP dU dLO dHI)
  else litFalseInL k dP dU dLO dHI (z.selRow r)

/-- The row is false through the digits iff it is false through the places and the data. -/
theorem rowFalseL_eq {k w bP bD P U LO HI : ℕ} (hP : P < bP ^ w) (hU : U < bD ^ w)
    (hLO : LO < bD ^ w) (hHI : HI < bD ^ w) (ρ : List Lit) :
    rowFalseD k (digit bP P) (digit bD U) (digit bD LO) (digit bD HI) ρ =
      rowFalseL k (digits w bP P) (digits w bD U) (digits w bD LO) (digits w bD HI) ρ := by
  unfold rowFalseD rowFalseL
  rw [List.all_congr_fun]
  intro t
  rw [digits_getD_eq_digit hP, digits_getD_eq_digit hU, digits_getD_eq_digit hLO,
    digits_getD_eq_digit hHI]

/-- Some literal of the row is false through the digits iff some literal is false through the
places and the data. -/
theorem litFalseInL_eq {k w bP bD P U LO HI : ℕ} (hP : P < bP ^ w) (hU : U < bD ^ w)
    (hLO : LO < bD ^ w) (hHI : HI < bD ^ w) (ρ : List Lit) :
    litFalseInD k (digit bP P) (digit bD U) (digit bD LO) (digit bD HI) ρ =
      litFalseInL k (digits w bP P) (digits w bD U) (digits w bD LO) (digits w bD HI) ρ := by
  unfold litFalseInD litFalseInL
  rw [List.any_congr_fun]
  intro t
  rw [digits_getD_eq_digit hP, digits_getD_eq_digit hU, digits_getD_eq_digit hLO,
    digits_getD_eq_digit hHI]

/-- The certificate shows the leaf false through the digits iff it does through the places and the
data. -/
theorem certFalseL_eq {k w bP bD P U LO HI : ℕ} (hP : P < bP ^ w) (hU : U < bD ^ w)
    (hLO : LO < bD ^ w) (hHI : HI < bD ^ w) (z : Leaf) (r : ℕ) :
    certFalseD k z r (digit bP P) (digit bD U) (digit bD LO) (digit bD HI) =
      certFalseL k z r (digits w bP P) (digits w bD U) (digits w bD LO) (digits w bD HI) := by
  unfold certFalseD certFalseL
  by_cases hp : z.isPi = true
  · rw [hp]
    exact List.any_congr_fun _ fun ρ => rowFalseL_eq hP hU hLO hHI ρ
  · rw [Bool.eq_false_iff.2 hp]
    exact litFalseInL_eq hP hU hLO hHI (z.selRow r)

/-- The open ends of a place, read from the lists of digits. -/
def openEndsL (k : ℕ) (dP dLO dHI : List ℕ) (t : ℕ) : Bool :=
  decide (openEndsP k (dP.getD t 0) (dLO.getD t 0) (dHI.getD t 0))

/-- The validity of a certificate from the digits of its numbers, its clause and its leaf. -/
def WCertValidL (k w : ℕ) (cl : List Leaf) (j : ℕ) (z : Leaf) (r : ℕ) (dP dU dLO dHI : List ℕ) :
    Bool :=
  decide (j < cl.length) && z.selRowOK r &&
    ((List.range w).all fun t => openEndsL k dP dLO dHI t) && !certFalseL k z r dP dU dLO dHI

/-- The validity of a certificate is its validity from the digits of its numbers. -/
theorem WCertValidD_eq_digits {k n w P U LO HI : ℕ} (hP : P < (2 * k + 1) ^ w)
    (hU : U < (n + 1) ^ w) (hLO : LO < (n + 1) ^ w) (hHI : HI < (n + 1) ^ w)
    (cnf : List (List Leaf)) (i j r : ℕ) :
    WCertValidD k n w cnf i j r P U LO HI =
      WCertValidL k w (clauseOf cnf i) j (leafOf cnf i j) r (digits w (2 * k + 1) P)
        (digits w (n + 1) U) (digits w (n + 1) LO) (digits w (n + 1) HI) := by
  unfold WCertValidD WCertValidL openEndsL
  have hcong : (List.range w).all (fun t =>
      decide (openEndsP k (digit (2 * k + 1) P t) (digit (n + 1) LO t) (digit (n + 1) HI t))) =
      (List.range w).all (fun t =>
        decide (openEndsP k ((digits w (2 * k + 1) P).getD t 0) ((digits w (n + 1) LO).getD t 0)
          ((digits w (n + 1) HI).getD t 0))) := by
    rw [List.all_congr_fun]
    intro t
    rw [digits_getD_eq_digit hP, digits_getD_eq_digit hLO, digits_getD_eq_digit hHI]
  rw [hcong, certFalseL_eq hP hU hLO hHI]

/-- Adjacency of a slot and a certificate from the digits of its numbers. -/
def slotCertL (k t v : ℕ) (dP dU dLO dHI : List ℕ) (w : ℕ) : Bool :=
  (List.range w).all fun t' =>
    decide ((dP.getD t' 0 < k → dP.getD t' 0 = t → v = dU.getD t' 0) ∧
      (k ≤ dP.getD t' 0 → slotGapP k t v (dP.getD t' 0 - k) (dLO.getD t' 0) (dHI.getD t' 0)))

/-- Adjacency of a slot and a certificate is the adjacency from the digits. -/
theorem slotCertD_eq_digits {k n w t v P U LO HI : ℕ} (hP : P < (2 * k + 1) ^ w)
    (hU : U < (n + 1) ^ w) (hLO : LO < (n + 1) ^ w) (hHI : HI < (n + 1) ^ w) :
    slotCertD k n t v w P U LO HI =
      slotCertL k t v (digits w (2 * k + 1) P) (digits w (n + 1) U) (digits w (n + 1) LO)
        (digits w (n + 1) HI) w := by
  unfold slotCertD slotCertL
  rw [List.all_congr_fun]
  intro t'
  rw [digits_getD_eq_digit hP, digits_getD_eq_digit hU, digits_getD_eq_digit hLO,
    digits_getD_eq_digit hHI]

/-! ### The certificate functions in polynomial time -/

section WideTime


/-- A literal through a place, in polynomial time. -/
theorem pts_litFalseAtD : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit =>
    litFalseAtD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  unfold litFalseAtD
  have hk : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit => q.1 := PTS.fst
  have hp : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit => q.2.1 := PTS.snd.fst'
  have hu : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit => q.2.2.1 := PTS.snd.snd'.fst'
  have hlo : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit => q.2.2.2.1 := PTS.snd.snd'.snd'.fst'
  have hhi : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit => q.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.fst'
  have hl : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit => q.2.2.2.2.2 := PTS.snd.snd'.snd'.snd'.snd'
  have hv : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit => q.2.2.2.2.2.v := hl.comp Lit.v'
  have hpos : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit => q.2.2.2.2.2.pos := hl.comp Lit.pos'
  have hs : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × Lit =>
      (q.2.2.2.1, (q.2.2.2.2.1, q.2.2.2.2.2.v)) := hlo.pair (hhi.pair hv)
  exact PTS.cond' (PTS.lt' hp hk) ((PTS.not' hpos).and' (PTS.eq' hv hu))
    (hpos.and' (hs.comp pts_inGap))

/-- The data of a certificate: the budget `k`, the leaf, the row, and the lists of digits of its
places and data. -/
abbrev CertEnv := ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ

theorem CertEnv.k' : PTS M fun q : CertEnv => q.1 := PTS.fst
theorem CertEnv.z' : PTS M fun q : CertEnv => q.2.1 := PTS.snd.fst'
theorem CertEnv.r' : PTS M fun q : CertEnv => q.2.2.1 := PTS.snd.snd'.fst'
theorem CertEnv.P' : PTS M fun q : CertEnv => q.2.2.2.1 := PTS.snd.snd'.snd'.fst'
theorem CertEnv.U' : PTS M fun q : CertEnv => q.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.fst'
theorem CertEnv.LO' : PTS M fun q : CertEnv => q.2.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.snd'.fst'
theorem CertEnv.HI' : PTS M fun q : CertEnv => q.2.2.2.2.2.2 := PTS.snd.snd'.snd'.snd'.snd'.snd'

/-- A row is false through the places and the data, in polynomial time. -/
theorem pts_rowFalseE : PTS M fun q : CertEnv × List Lit =>
    rowFalseL q.1.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2 q.2 := by
  unfold rowFalseL
  have hL : PTS M fun q : CertEnv × List Lit => List.range q.2.length :=
    PTS.range' (PTS.length' PTS.snd)
  have hP : PTS M fun q : (CertEnv × List Lit) × ℕ => q.1.1.2.2.2.1.getD q.2 0 :=
    PTS.getD' ((PTS.fst.comp PTS.fst).comp CertEnv.P') PTS.snd 0
  have hU : PTS M fun q : (CertEnv × List Lit) × ℕ => q.1.1.2.2.2.2.1.getD q.2 0 :=
    PTS.getD' ((PTS.fst.comp PTS.fst).comp CertEnv.U') PTS.snd 0
  have hLO : PTS M fun q : (CertEnv × List Lit) × ℕ => q.1.1.2.2.2.2.2.1.getD q.2 0 :=
    PTS.getD' ((PTS.fst.comp PTS.fst).comp CertEnv.LO') PTS.snd 0
  have hHI : PTS M fun q : (CertEnv × List Lit) × ℕ => q.1.1.2.2.2.2.2.2.getD q.2 0 :=
    PTS.getD' ((PTS.fst.comp PTS.fst).comp CertEnv.HI') PTS.snd 0
  have hrow : PTS M fun q : (CertEnv × List Lit) × ℕ => q.1.2.getD q.2 Lit.dflt :=
    PTS.getD' (PTS.fst.comp PTS.snd) PTS.snd Lit.dflt
  have hs : PTS M fun q : (CertEnv × List Lit) × ℕ =>
      (q.1.1.1, (q.1.1.2.2.2.1.getD q.2 0, (q.1.1.2.2.2.2.1.getD q.2 0,
        (q.1.1.2.2.2.2.2.1.getD q.2 0, (q.1.1.2.2.2.2.2.2.getD q.2 0, q.1.2.getD q.2 Lit.dflt)))))
          :=
    ((PTS.fst.comp PTS.fst).comp CertEnv.k').pair (hP.pair (hU.pair (hLO.pair (hHI.pair hrow))))
  exact PTS.allOf hL (hs.comp pts_litFalseAtD)

/-- The selected row of a leaf, in polynomial time. -/
theorem pts_selRow : PTS M fun q : Leaf × ℕ => Leaf.selRow q.1 q.2 :=
  PTS.cond' (PTS.fst.comp Leaf.isBig') pts_rowOf
    (PTS.cons' (PTS.fst.comp Leaf.l') (PTS.const []))

/-- **The certificate does not show the leaf false**, decided in polynomial time. -/
theorem pts_certFalseL : PTS M fun q : CertEnv =>
    certFalseL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  unfold certFalseL
  have hrows : PTS M fun q : CertEnv => q.2.1.g.lits := (CertEnv.z'.comp Leaf.g').comp Big.lits'
  have hsel : PTS M fun q : CertEnv => q.2.1.selRow q.2.2.1 := (CertEnv.z'.pair CertEnv.r').comp
    pts_selRow
  have hlen : PTS M fun q : CertEnv => (q.2.1.selRow q.2.2.1).length := PTS.length' hsel
  have hrng : PTS M fun q : CertEnv => List.range (q.2.1.selRow q.2.2.1).length := PTS.range' hlen
  have hP : PTS M fun q : CertEnv × ℕ => q.1.2.2.2.1.getD q.2 0 :=
    PTS.getD' (PTS.fst.comp CertEnv.P') PTS.snd 0
  have hU : PTS M fun q : CertEnv × ℕ => q.1.2.2.2.2.1.getD q.2 0 :=
    PTS.getD' (PTS.fst.comp CertEnv.U') PTS.snd 0
  have hLO : PTS M fun q : CertEnv × ℕ => q.1.2.2.2.2.2.1.getD q.2 0 :=
    PTS.getD' (PTS.fst.comp CertEnv.LO') PTS.snd 0
  have hHI : PTS M fun q : CertEnv × ℕ => q.1.2.2.2.2.2.2.getD q.2 0 :=
    PTS.getD' (PTS.fst.comp CertEnv.HI') PTS.snd 0
  have hlit : PTS M fun q : CertEnv × ℕ => (q.1.2.1.selRow q.1.2.2.1).getD q.2 Lit.dflt :=
    PTS.getD' (PTS.fst.comp hsel) PTS.snd Lit.dflt
  have hs : PTS M fun q : CertEnv × ℕ =>
      (q.1.1, (q.1.2.2.2.1.getD q.2 0, (q.1.2.2.2.2.1.getD q.2 0,
        (q.1.2.2.2.2.2.1.getD q.2 0, (q.1.2.2.2.2.2.2.getD q.2 0,
          (q.1.2.1.selRow q.1.2.2.1).getD q.2 Lit.dflt))))) :=
    ((PTS.fst.comp CertEnv.k').pair (hP.pair (hU.pair (hLO.pair (hHI.pair hlit)))))
  exact PTS.cond' (CertEnv.z'.comp pts_isPi) (PTS.anyOf hrows pts_rowFalseE)
    (PTS.anyOf hrng (hs.comp pts_litFalseAtD))

/-- The open ends of a place, read from the lists of digits, in polynomial time. -/
theorem pts_openEndsL : PTS M fun q : ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
    openEndsL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold openEndsL openEndsP
  simp only [decide_and', decide_imp']
  pts

/-- **The validity of a certificate from the digits of its numbers**, decided in polynomial
time. -/
theorem pts_WCertValidL : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ
  × List ℕ =>
    WCertValidL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1
      q.2.2.2.2.2.2.2.1
      q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2 := by
  unfold WCertValidL
  have hk : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
    q.1 :=
    PTS.fst
  have hw : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.1 := PTS.snd.fst'
  have hj : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.2.2.1 := PTS.snd.snd'.snd'.fst'
  have hz : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.fst'
  have hr : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.snd'.fst'
  have hP : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.2.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.snd'.snd'.fst'
  have hU : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.2.2.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hLO : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.2.2.2.2.2.2.2.1 := PTS.snd.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hHI : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.2.2.2.2.2.2.2.2 := PTS.snd.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have hlen : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      (q.2.2.1).length := PTS.length' (PTS.snd.snd'.fst')
  have h1 : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      decide (q.2.2.2.1 < (q.2.2.1).length) := PTS.lt' hj hlen
  have h2 : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      q.2.2.2.2.1.selRowOK q.2.2.2.2.2.1 := (hz.pair hr).comp pts_selRowOK
  have hrng : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      List.range q.2.1 := PTS.range' hw
  have hs : PTS M fun q : (ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
    ℕ =>
      (q.1.1, q.1.2.2.2.2.2.2.1, q.1.2.2.2.2.2.2.2.2.1, q.1.2.2.2.2.2.2.2.2.2, q.2) :=
    ((PTS.fst.comp hk).pair ((PTS.fst.comp hP).pair
      ((PTS.fst.comp hLO).pair ((PTS.fst.comp hHI).pair PTS.snd))))
  have h3 : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      (List.range q.2.1).all fun t =>
        openEndsL q.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2 t :=
    PTS.allOf hrng (hs.comp pts_openEndsL)
  have he : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      (q.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.2.2) :=
    hk.pair (hz.pair (hr.pair (hP.pair (hU.pair (hLO.pair hHI)))))
  have h4 : PTS M fun q : ℕ × ℕ × List Leaf × ℕ × Leaf × ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      !certFalseL q.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2 := PTS.not' (he.comp pts_certFalseL)
  exact ((h1.and' h2).and' h3).and' h4

/-- The adjacency of a slot and a certificate at one position. -/
def slotCertStep (k t v p u lo hi : ℕ) : Bool :=
  ((!decide (p < k)) || (!decide (p = t)) || decide (v = u)) &&
    ((!decide (k ≤ p)) || decide (slotGapP k t v (p - k) lo hi))

theorem pts_slotCertStep : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    slotCertStep q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  unfold slotCertStep
  simp only [decide_and', decide_imp']
  pts

theorem slotCertL_step (k t v : ℕ) (dP dU dLO dHI : List ℕ) (w : ℕ) :
    slotCertL k t v dP dU dLO dHI w =
      (List.range w).all fun t' =>
        slotCertStep k t v (dP.getD t' 0) (dU.getD t' 0) (dLO.getD t' 0) (dHI.getD t' 0) := by
  simp only [slotCertL, slotCertStep, decide_and', decide_imp', slotGapP, Bool.or_assoc]

/-- The adjacency of a slot and a certificate at one position, for the data of the certificate and
the position. -/
def slotCertStepE (q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ) : Bool :=
  slotCertStep q.1.1 q.1.2.1 q.1.2.2.1 (q.1.2.2.2.1.getD q.2 0) (q.1.2.2.2.2.1.getD q.2 0)
    (q.1.2.2.2.2.2.1.getD q.2 0) (q.1.2.2.2.2.2.2.1.getD q.2 0)

theorem pts_slotCertStepE : PTS M slotCertStepE := by
  have hk : PTS M fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ => q.1.1 :=
    PTS.fst.comp PTS.fst
  have ht : PTS M fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ => q.1.2.1 :=
    PTS.fst.comp PTS.snd.fst'
  have hv : PTS M fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ => q.1.2.2.1 :=
    PTS.fst.comp PTS.snd.snd'.fst'
  have hP : PTS M fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ =>
      q.1.2.2.2.1.getD q.2 0 :=
    PTS.getD' (PTS.fst.comp (PTS.snd.snd'.snd'.fst')) PTS.snd 0
  have hU : PTS M fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ =>
      q.1.2.2.2.2.1.getD q.2 0 :=
    PTS.getD' (PTS.fst.comp (PTS.snd.snd'.snd'.snd'.fst')) PTS.snd 0
  have hLO : PTS M fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ =>
      q.1.2.2.2.2.2.1.getD q.2 0 :=
    PTS.getD' (PTS.fst.comp (PTS.snd.snd'.snd'.snd'.snd'.fst')) PTS.snd 0
  have hHI : PTS M fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ =>
      q.1.2.2.2.2.2.2.1.getD q.2 0 :=
    PTS.getD' (PTS.fst.comp (PTS.snd.snd'.snd'.snd'.snd'.snd'.fst')) PTS.snd 0
  have hs : PTS M fun q : (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ =>
      (q.1.1, (q.1.2.1, (q.1.2.2.1, (q.1.2.2.2.1.getD q.2 0, (q.1.2.2.2.2.1.getD q.2 0,
        (q.1.2.2.2.2.2.1.getD q.2 0, q.1.2.2.2.2.2.2.1.getD q.2 0)))))) :=
    hk.pair (ht.pair (hv.pair (hP.pair (hU.pair (hLO.pair hHI)))))
  exact hs.comp pts_slotCertStep

/-- Adjacency of a slot and a certificate from the lists of digits, in polynomial time. -/
theorem pts_slotCertL : PTS M fun q : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
    slotCertL q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2
      := by
  simp only [slotCertL_step]
  exact PTS.allOf (PTS.range' (PTS.snd.snd'.snd'.snd'.snd'.snd'.snd')) pts_slotCertStepE

/-- Adjacency of a slot and a certificate from the digits of the numbers of the descriptor, in
polynomial time. -/
theorem pts_slotCertE (w : ℕ) : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) =>
    slotCertL q.1.1 q.2.1 q.2.2.1 (digits w (2 * q.1.1 + 1) q.2.2.2.c4)
      (digits w (q.1.2 + 1) q.2.2.2.c5) (digits w (q.1.2 + 1) q.2.2.2.c6)
      (digits w (q.1.2 + 1) q.2.2.2.c7) w := by
  have hk : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) => q.1.1 := PTS.fst.comp PTS.fst
  have hn : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) => q.1.2 := PTS.fst.comp PTS.snd
  have ht : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) => q.2.1 := PTS.snd.fst'
  have hv : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) => q.2.2.1 := PTS.snd.snd'.fst'
  have hb : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) => q.2.2.2 := PTS.snd.snd'.snd'
  have hbase : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) => 2 * q.1.1 + 1 :=
    ((PTS.const 2).mul hk).add (PTS.const 1)
  have hn1 : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) => q.1.2 + 1 := hn.add (PTS.const 1)
  have hP : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) =>
      digits w (2 * q.1.1 + 1) q.2.2.2.c4 := (hbase.pair (hb.comp NDesc.c4')).comp (pts_digits w)
  have hU : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) =>
      digits w (q.1.2 + 1) q.2.2.2.c5 := (hn1.pair (hb.comp NDesc.c5')).comp (pts_digits w)
  have hLO : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) =>
      digits w (q.1.2 + 1) q.2.2.2.c6 := (hn1.pair (hb.comp NDesc.c6')).comp (pts_digits w)
  have hHI : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) =>
      digits w (q.1.2 + 1) q.2.2.2.c7 := (hn1.pair (hb.comp NDesc.c7')).comp (pts_digits w)
  have hs : PTS M fun q : (ℕ × ℕ) × ℕ × (ℕ × NDesc) =>
      (q.1.1, (q.2.1, (q.2.2.1, (digits w (2 * q.1.1 + 1) q.2.2.2.c4,
        (digits w (q.1.2 + 1) q.2.2.2.c5, (digits w (q.1.2 + 1) q.2.2.2.c6,
          (digits w (q.1.2 + 1) q.2.2.2.c7, w))))))) :=
    hk.pair (ht.pair (hv.pair (hP.pair (hU.pair (hLO.pair (hHI.pair (PTS.const w)))))))
  exact hs.comp pts_slotCertL

/-- Slots in increasing order, in polynomial time. -/
theorem pts_slotSlotD : PTS M fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
    slotSlotD q.1.1 q.1.2 q.2.1 q.2.2 := by
  unfold slotSlotD slotSlotP
  simp only [decide_or', decide_and']
  pts

/-- A selection and a certificate of one clause with the same leaf and row, in polynomial time. -/
theorem pts_selNegD : PTS M fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
    selNegD q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold selNegD selNegP
  simp only [decide_imp', decide_and']
  pts

/-- Two numbers are different, in polynomial time. -/
theorem pts_decide_ne : PTS M fun q : ℕ × ℕ => decide (q.1 ≠ q.2) := by
  simp only [decide_ne']
  exact PTS.not' (PTS.eq' PTS.fst PTS.snd)

/-- Adjacency of descriptors of the same kind, in polynomial time. -/
theorem pts_wAdjEqD : PTS M fun q : NDesc × NDesc => wAdjEqD q.1 q.2 := by
  unfold wAdjEqD
  have hA : PTS M fun q : NDesc × NDesc => q.1 := PTS.fst
  have hB : PTS M fun q : NDesc × NDesc => q.2 := PTS.snd
  have hs : PTS M fun q : NDesc × NDesc =>
      ((q.1.c1, q.1.c2), (q.2.c1, q.2.c2)) :=
    ((hA.comp NDesc.c1').pair (hA.comp NDesc.c2')).pair ((hB.comp NDesc.c1').pair (hB.comp
      NDesc.c2'))
  have ht : PTS M fun q : NDesc × NDesc => q.1.tag := hA.comp NDesc.tag'
  exact PTS.cond' (PTS.eq' ht (PTS.const (0 : ℕ))) (hs.comp pts_slotSlotD)
    (PTS.cond' (PTS.eq' ht (PTS.const (1 : ℕ)))
      (((hA.comp NDesc.c1').pair (hB.comp NDesc.c1')).comp pts_decide_ne)
      (PTS.or' (((hA.comp NDesc.c1').pair (hB.comp NDesc.c1')).comp pts_decide_ne)
        (((hA.comp NDesc.c4').pair (hB.comp NDesc.c4')).comp pts_decide_ne)))

/-- Adjacency of descriptors of different kinds through the digits: a slot and a certificate, or a
selection and a certificate of the same clause with the same leaf and row. -/
def wAdj0L (k n w : ℕ) (a b : NDesc) : Bool :=
  bif decide (a.tag = 0) then
    bif decide (b.tag = 1) then true
    else slotCertL k a.c1 a.c2 (digits w (2 * k + 1) b.c4) (digits w (n + 1) b.c5)
      (digits w (n + 1) b.c6) (digits w (n + 1) b.c7) w
  else bif decide (a.tag = 1) then selNegD a.c1 a.c2 a.c3 b.c1 b.c2 b.c3
  else true

/-- Adjacency of two descriptors through the digits. -/
def wAdjL (k n w : ℕ) (a b : NDesc) : Bool :=
  bif decide (a.tag < b.tag) then wAdj0L k n w a b
  else bif decide (b.tag < a.tag) then wAdj0L k n w b a
  else wAdjEqD a b

/-- Adjacency of descriptors of different kinds through the digits, in polynomial time. -/
theorem pts_wAdj0L (w : ℕ) : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc =>
    wAdj0L q.1.1 q.1.2 w q.2.1 q.2.2 := by
  unfold wAdj0L
  have hA : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.2.1 := PTS.snd.fst'
  have hB : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.2.2 := PTS.snd.snd'
  have hk : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.1.1 := PTS.fst.comp PTS.fst
  have hn : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.1.2 := PTS.fst.comp PTS.snd
  have hsc : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc =>
      slotCertL q.1.1 q.2.1.c1 q.2.1.c2 (digits w (2 * q.1.1 + 1) q.2.2.c4)
        (digits w (q.1.2 + 1) q.2.2.c5) (digits w (q.1.2 + 1) q.2.2.c6)
        (digits w (q.1.2 + 1) q.2.2.c7) w :=
    ((hk.pair hn).pair ((hA.comp NDesc.c1').pair ((hA.comp NDesc.c2').pair hB))).comp
      (pts_slotCertE w)
  have hsel : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc =>
      selNegD q.2.1.c1 q.2.1.c2 q.2.1.c3 q.2.2.c1 q.2.2.c2 q.2.2.c3 :=
    (((hA.comp NDesc.c1').pair ((hA.comp NDesc.c2').pair (hA.comp NDesc.c3'))).pair
      ((hB.comp NDesc.c1').pair ((hB.comp NDesc.c2').pair (hB.comp NDesc.c3')))).comp
      pts_selNegD
  have htagA : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.2.1.tag := hA.comp NDesc.tag'
  have htagB : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.2.2.tag := hB.comp NDesc.tag'
  have ht0 : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => decide (q.2.1.tag = 0) :=
    PTS.eq' htagA (PTS.const (0 : ℕ))
  have ht1 : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => decide (q.2.1.tag = 1) :=
    PTS.eq' htagA (PTS.const (1 : ℕ))
  have hb1 : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => decide (q.2.2.tag = 1) :=
    PTS.eq' htagB (PTS.const (1 : ℕ))
  exact PTS.cond' ht0 (PTS.cond' hb1 (PTS.const true) hsc)
    (PTS.cond' ht1 hsel (PTS.const true))

/-- Adjacency of two descriptors through the digits, in polynomial time. -/
theorem pts_wAdjL (w : ℕ) : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc =>
    wAdjL q.1.1 q.1.2 w q.2.1 q.2.2 := by
  have hA : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.2.1 := PTS.snd.fst'
  have hB : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.2.2 := PTS.snd.snd'
  have hswap : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => (q.1, (q.2.2, q.2.1)) :=
    PTS.fst.pair (hB.pair hA)
  have h0' : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => wAdj0L q.1.1 q.1.2 w q.2.2 q.2.1 :=
    hswap.comp (pts_wAdj0L w)
  have htagA : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.2.1.tag := hA.comp NDesc.tag'
  have htagB : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc => q.2.2.tag := hB.comp NDesc.tag'
  unfold wAdjL
  exact PTS.cond' (PTS.lt' htagA htagB) (pts_wAdj0L w)
    (PTS.cond' (PTS.lt' htagB htagA) h0' ((hA.pair hB).comp pts_wAdjEqD))

/-- A descriptor of a certificate has its numbers below the bases of their digits. -/
def CertBounds (k n w : ℕ) (a : NDesc) : Prop :=
  a.c4 < (2 * k + 1) ^ w ∧ a.c5 < (n + 1) ^ w ∧ a.c6 < (n + 1) ^ w ∧ a.c7 < (n + 1) ^ w

theorem certBounds_zero (t c1 c2 c3 k n w : ℕ) : CertBounds k n w ⟨t, c1, c2, c3, 0, 0, 0, 0⟩ := by
  refine ⟨Nat.pow_pos (by omega), Nat.pow_pos (by omega), Nat.pow_pos (by omega), Nat.pow_pos (by
    omega)⟩

/-- **The numbers of the descriptor of a vertex are below the bases.** -/
theorem wnumD_bounds (k n m W R w : ℕ) (cnf : List (List Leaf)) (x : WVert k n m W R w cnf) :
    CertBounds k n w (wnumD x) := by
  rcases x with q | q | q
  · exact certBounds_zero _ _ _ _ _ _ _
  · exact certBounds_zero _ _ _ _ _ _ _
  · exact ⟨q.1.P.isLt, q.1.U.isLt, q.1.LO.isLt, q.1.HI.isLt⟩

/-- Adjacency through the digits is the adjacency, for a second descriptor within the bases. -/
theorem wAdj0L_eq {k n w : ℕ} {a b : NDesc} (hb : CertBounds k n w b) :
    wAdj0L k n w a b = wAdj0D k n w a b := by
  unfold wAdj0L wAdj0D
  by_cases h0 : a.tag = 0
  · simp only [decide_eq_true h0, Bool.cond_true]
    by_cases h1 : b.tag = 1
    · simp only [decide_eq_true h1, Bool.cond_true]
    · simp only [decide_eq_false h1, Bool.cond_false]
      exact (slotCertD_eq_digits hb.1 hb.2.1 hb.2.2.1 hb.2.2.2).symm
  · simp only [decide_eq_false h0, Bool.cond_false]

/-- Adjacency through the digits is the adjacency, for descriptors within the bases. -/
theorem wAdjL_eq {k n w : ℕ} {a b : NDesc} (ha : CertBounds k n w a) (hb : CertBounds k n w b) :
    wAdjL k n w a b = wAdjD k n w a b := by
  unfold wAdjL wAdjD
  by_cases h1 : a.tag < b.tag
  · simp only [decide_eq_true h1, Bool.cond_true]
    exact wAdj0L_eq hb
  · simp only [decide_eq_false h1, Bool.cond_false]
    by_cases h2 : b.tag < a.tag
    · simp only [decide_eq_true h2, Bool.cond_true]
      exact wAdj0L_eq ha
    · simp only [decide_eq_false h2, Bool.cond_false]

/-- Adjacency of the descriptors of two vertices is the adjacency of the vertices. -/
theorem wAdjD_numD (k n m W R w : ℕ) (cnf : List (List Leaf)) (u v : WVert k n m W R w cnf) :
    wAdjD k n w (wnumD u) (wnumD v) = decide ((wG k cnf n m W R w).Adj u v) := by
  have h : ∀ (u v : WVert k n m W R w cnf), ((wG k cnf n m W R w).Adj u v ↔ u ≠ v ∧
      wAdjD k n w (wnumD u) (wnumD v) = true) := fun u v => wG_adj
  by_cases huv : u = v
  · subst huv
    have hnot : ¬ (wG k cnf n m W R w).Adj u u := wG_not_adj_of_lv rfl
    have hd : decide ((wG k cnf n m W R w).Adj u u) = false := by
      rw [Bool.decide_congr (show (wG k cnf n m W R w).Adj u u ↔ False from ⟨hnot, False.elim⟩)]
      rfl
    rw [hd, wAdjD_refl]
  · have htp : (wG k cnf n m W R w).Adj u v ↔ wAdjD k n w (wnumD u) (wnumD v) = true := by
      rw [h u v, and_iff_right huv]
    rw [Bool.decide_congr htp, Bool.decide_eq_true]

/-- Adjacency through the digits of the descriptors of two vertices is the adjacency of the
vertices. -/
theorem wAdjL_numD (k n m W R w : ℕ) (cnf : List (List Leaf)) (u v : WVert k n m W R w cnf) :
    wAdjL k n w (wnumD u) (wnumD v) = decide ((wG k cnf n m W R w).Adj u v) := by
  rw [wAdjL_eq (wnumD_bounds k n m W R w cnf u) (wnumD_bounds k n m W R w cnf v)]
  exact wAdjD_numD k n m W R w cnf u v

end WideTime

section WideBuild

/-! ### The bound on the rows in polynomial time -/

/-- Folding the maximum of a mapped list, from the left. -/
theorem List.foldl_max_map' {α : Type} (f : α → ℕ) : ∀ (l : List α) (acc : ℕ),
    l.foldl (fun acc a => max acc (f a)) acc = (l.map f).foldl max acc
  | [], _ => rfl
  | a :: l, acc => by simp only [List.foldl_cons, List.map_cons, List.foldl_max_map' f l]

/-- The bound on the rows as a fold from the left. -/
theorem nfRows_eq_foldl (cnf : List (List Leaf)) :
    nfRows cnf = max 1 ((cnf.flatMap id).foldl (fun acc z => max acc z.g.lits.length) 0) := by
  have h0 : nfRows cnf = max 1 (((cnf.flatMap id).map (fun z => z.g.lits.length)).foldr max 0) :=
    rfl
  rw [h0, List.foldr_max_eq_foldl, ← List.foldl_max_map']

/-- The fold of the bound on the rows runs in polynomial time. -/
theorem pt_maxRows : PT M fun q : List (List Leaf) × List Leaf =>
    q.2.foldl (fun acc z => max acc z.g.lits.length) 0 := by
  have hstep : PTS M fun q : List (List Leaf) × (ℕ × Leaf) => max q.2.1 q.2.2.g.lits.length :=
    ((PTS.snd.fst').pair ((PTS.snd.snd'.comp ((Leaf.g').comp Big.lits'))).length').comp pts_max
  obtain ⟨t, ht, htp⟩ := hstep.1
  obtain ⟨C', e, htp'⟩ := htp
  refine PT.foldl (P := fun q acc => acc ≤ csize q.2) (B := fun q => C' * (3 * csize q + 4) ^ e) 0
    ht
    (fun q => ⟨Nat.zero_le _, fun z hz acc hacc => max_le hacc ?_⟩) ?_ ?_
  · exact le_trans (csize_leaf_ge z) (csize_le_of_mem hz)
  · intro q z hz acc hacc
    refine (htp' (q.1, acc, z)).trans ?_
    have h2 : csize z ≤ csize q.2 := csize_le_of_mem hz
    show C' * (csize (q.1, acc, z) + 1) ^ e ≤ C' * (3 * csize q + 4) ^ e
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ e)
    rw [csize_prod, csize_prod, csize_prod, csize_nat]
    omega
  · exact PolyIn.of_poly ((PolyBounded.const C').mul
      ((((PolyBounded.const 3).mul PolyBounded.id).add (PolyBounded.const 4)).pow e)) fun _ =>
        le_rfl

/-- The fold of the bound on the rows is below the size of the list. -/
theorem foldl_maxRows_le : ∀ (l : List Leaf),
    l.foldl (fun acc z => max acc z.g.lits.length) 0 ≤ csize l := by
  have H : ∀ (l : List Leaf) (acc : ℕ),
      l.foldl (fun acc z => max acc z.g.lits.length) acc ≤ max acc (csize l) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons z l ih =>
      intro acc
      rw [List.foldl_cons]
      have hz := csize_leaf_ge z
      refine le_trans (ih _) ?_
      rw [csize_cons]
      omega
  intro l
  have h := H l 0
  rw [Nat.zero_max] at h
  exact h

/-- **The bound on the rows of the clauses is computed in polynomial time.** -/
theorem pts_nfRows : PTS M nfRows := by
  have hflat : PTS M fun q : List (List Leaf) => q.flatMap id := by
    refine ⟨(PTS.flatMap₂ (PTS.ident (α := List (List Leaf)))
      (PTS.snd (α := List (List Leaf)) (β := List Leaf))).1, ?_⟩
    · refine PolyIn.self.mono fun q => ?_
      show csize (List.flatMap id q) ≤ _
      rw [← List.flatten_eq_flatMap]
      exact csize_flatten_le q
  have hcg : PTS M fun q : List (List Leaf) => (q, q.flatMap id) := PTS.ident.pair hflat
  have hfold : PTS M fun q : List (List Leaf) =>
      (q.flatMap id).foldl (fun acc z => max acc z.g.lits.length) 0 := by
    refine ⟨(hcg.1.comp pt_maxRows hcg.2).of_eq fun q => rfl, ⟨2, 1, fun q => ?_⟩⟩
    show csize ((q.flatMap id).foldl (fun acc z => max acc z.g.lits.length) 0) ≤ _
    rw [csize_nat, pow_one]
    have h1 := foldl_maxRows_le (q.flatMap id)
    have h2 : csize (List.flatMap id q) ≤ csize q := by
      rw [← List.flatten_eq_flatMap]
      exact csize_flatten_le q
    omega
  have hf : PTS M fun q : List (List Leaf) =>
      max 1 ((q.flatMap id).foldl (fun acc z => max acc z.g.lits.length) 0) :=
    ((PTS.const 1).pair hfold).comp pts_max
  refine ⟨(hf.of_eq nfRows_eq_foldl).1, ⟨2, 1, fun q => ?_⟩⟩
  show csize (nfRows q) ≤ _
  rw [csize_nat, pow_one]
  have h := nfRows_le q
  omega

/-! ### The descriptors of the vertices -/

/-- The descriptor of the selection `(i, j, r)`. -/
def wSelD (i j r : ℕ) : NDesc := ⟨1, i, j, r, 0, 0, 0, 0⟩

/-- The descriptor of the certificate `(i, j, r, P, U, LO, HI)`. -/
def wCertD (i j r P U LO HI : ℕ) : NDesc := ⟨2, i, j, r, P, U, LO, HI⟩

theorem wnumD_sel (k n m W R w : ℕ) (cnf : List (List Leaf)) (q : WSelV m W R cnf) :
    wnumD (Sum.inr (Sum.inl q) : WVert k n m W R w cnf) = wSelD q.1.i q.1.j q.1.r := rfl

theorem wnumD_cert (k n m W R w : ℕ) (cnf : List (List Leaf)) (q : WCertV m W R k w n cnf) :
    wnumD (Sum.inr (Sum.inr q) : WVert k n m W R w cnf) =
      wCertD q.1.i q.1.j q.1.r q.1.P q.1.U q.1.LO q.1.HI := rfl

theorem wnumD_slot (k n m W R w : ℕ) (cnf : List (List Leaf)) (q : SlotR k n) :
    wnumD (Sum.inl q : WVert k n m W R w cnf) = slotD q.s q.u := rfl

/-- The ranges of the three indices of a selection. -/
def wSelTuples (m W R : ℕ) : List (ℕ × ℕ × ℕ) :=
  List.range m ×ˢ (List.range W ×ˢ List.range R)

/-- The ranges of the seven indices of a certificate. -/
def wCertTuples (m W R Bw Nw : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  List.range m ×ˢ
    (List.range W ×ˢ (List.range R ×ˢ (List.range Bw ×ˢ
      (List.range Nw ×ˢ (List.range Nw ×ˢ List.range Nw)))))

/-- The valid selections, as descriptors. -/
def wSelL (m W R : ℕ) (cnf : List (List Leaf)) : List NDesc :=
  (wSelTuples m W R).filter (fun q => WSelValidD cnf q.1 q.2.1 q.2.2) |>.map
    (fun q => wSelD q.1 q.2.1 q.2.2)

/-- The valid certificates, as descriptors. -/
def wCertL (k n w m W R : ℕ) (cnf : List (List Leaf)) : List NDesc :=
  (wCertTuples m W R ((2 * k + 1) ^ w) ((n + 1) ^ w)).filter
      (fun q => WCertValidD k n w cnf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
        q.2.2.2.2.2.2) |>.map
    (fun q => wCertD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)

/-- The valid certificates from the digits of their numbers, as descriptors. -/
def wCertLD (k n w : ℕ) (cnf : List (List Leaf)) (m W R : ℕ) : List NDesc :=
  (wCertTuples m W R ((2 * k + 1) ^ w) ((n + 1) ^ w)).filter
      (fun q => WCertValidL k w (clauseOf cnf q.1) q.2.1 (leafOf cnf q.1 q.2.1) q.2.2.1
        (digits w (2 * k + 1) q.2.2.2.1) (digits w (n + 1) q.2.2.2.2.1)
        (digits w (n + 1) q.2.2.2.2.2.1) (digits w (n + 1) q.2.2.2.2.2.2)) |>.map
    (fun q => wCertD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)

/-- **The descriptors of the vertices of the graph, from numbers**: the slots, then the valid
selections and certificates, each in the order of the ranges of its indices. -/
def ndescWL (k n m W R w : ℕ) (cnf : List (List Leaf)) : List NDesc :=
  (slotTuples k n).map (fun q => slotD q.1 q.2) ++ (wSelL m W R cnf ++ wCertL k n w m W R cnf)

/-- The membership in the ranges of the seven indices of a certificate. -/
theorem mem_wCertTuples {m W R Bw Nw : ℕ} {q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} :
    q ∈ wCertTuples m W R Bw Nw ↔
      q.1 < m ∧ q.2.1 < W ∧ q.2.2.1 < R ∧ q.2.2.2.1 < Bw ∧ q.2.2.2.2.1 < Nw ∧ q.2.2.2.2.2.1 < Nw ∧
        q.2.2.2.2.2.2 < Nw := by
  rcases q with ⟨q1, q2, q3, q4, q5, q6, q7⟩
  simp only [wCertTuples, List.mem_product, List.mem_range]

/-- The valid certificates are those from the digits of their numbers. -/
theorem wCertL_eq (k n w m W R : ℕ) (cnf : List (List Leaf)) :
    wCertL k n w m W R cnf = wCertLD k n w cnf m W R := by
  unfold wCertL wCertLD
  have h : (wCertTuples m W R ((2 * k + 1) ^ w) ((n + 1) ^ w)).filter
      (fun q => WCertValidD k n w cnf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
        q.2.2.2.2.2.2) =
      (wCertTuples m W R ((2 * k + 1) ^ w) ((n + 1) ^ w)).filter
      (fun q => WCertValidL k w (clauseOf cnf q.1) q.2.1 (leafOf cnf q.1 q.2.1) q.2.2.1
        (digits w (2 * k + 1) q.2.2.2.1) (digits w (n + 1) q.2.2.2.2.1)
        (digits w (n + 1) q.2.2.2.2.2.1) (digits w (n + 1) q.2.2.2.2.2.2)) := by
    refine List.filter_congr fun q hq => ?_
    rw [mem_wCertTuples] at hq
    exact WCertValidD_eq_digits hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2 cnf q.1
      q.2.1 q.2.2.1
  rw [h]

/-! ### The descriptors in the order of the enumeration -/

theorem toList_wslot (k n m W R w : ℕ) (cnf : List (List Leaf)) :
    (FinEnum.toList (SlotR k n)).map (fun q => wnumD (Sum.inl q : WVert k n m W R w cnf)) =
      (slotTuples k n).map (fun q => slotD q.1 q.2) := by
  show (FinEnum.toList (SlotR k n)).map (fun q : SlotR k n => slotD q.s q.u) = _
  unfold instFinEnumSlotR slotTuples
  rw [FinEnum.toList_ofEquiv, FinEnum.toList_prod, FinEnum.toList_fin k, FinEnum.toList_fin n,
    List.map_map]
  simp only [Function.comp_def, ← List.map_coe_finRange_eq_range, List.map_product, List.map_map]
  rfl

theorem toList_wsel (k n m W R w : ℕ) (cnf : List (List Leaf)) :
    (FinEnum.toList (WSelV m W R cnf)).map
        (fun q => wnumD (Sum.inr (Sum.inl q) : WVert k n m W R w cnf)) = wSelL m W R cnf := by
  show (FinEnum.toList (WSelV m W R cnf)).map
      (fun q : WSelV m W R cnf => wSelD q.1.i q.1.j q.1.r) = _
  unfold wSelL wSelTuples
  rw [FinEnum.toList_subtype (fun q : WSelR m W R => WSelValidD cnf q.i q.j q.r = true),
    List.map_filterMap_dite _ _ (fun q : WSelR m W R => wSelD q.i q.j q.r)]
  unfold instFinEnumWSelR
  rw [FinEnum.toList_ofEquiv, FinEnum.toList_prod, FinEnum.toList_prod, List.filter_map,
    List.map_map, FinEnum.toList_fin m, FinEnum.toList_fin W, FinEnum.toList_fin R]
  simp only [Function.comp_def, ← List.map_coe_finRange_eq_range, List.map_product, List.filter_map,
    List.map_map, Bool.decide_eq_true]
  rfl

theorem toList_wcert (k n m W R w : ℕ) (cnf : List (List Leaf)) :
    (FinEnum.toList (WCertV m W R k w n cnf)).map
        (fun q => wnumD (Sum.inr (Sum.inr q) : WVert k n m W R w cnf)) =
      wCertL k n w m W R cnf := by
  show (FinEnum.toList (WCertV m W R k w n cnf)).map
      (fun q : WCertV m W R k w n cnf => wCertD q.1.i q.1.j q.1.r q.1.P q.1.U q.1.LO q.1.HI) = _
  unfold wCertL wCertTuples
  rw [FinEnum.toList_subtype (fun q : WCertR m W R k w n =>
      WCertValidD k n w cnf q.i q.j q.r q.P q.U q.LO q.HI = true),
    List.map_filterMap_dite _ _
      (fun q : WCertR m W R k w n => wCertD q.i q.j q.r q.P q.U q.LO q.HI)]
  unfold instFinEnumWCertR
  rw [FinEnum.toList_ofEquiv, FinEnum.toList_prod, FinEnum.toList_prod, FinEnum.toList_prod,
    FinEnum.toList_prod, FinEnum.toList_prod, FinEnum.toList_prod, List.filter_map, List.map_map,
    FinEnum.toList_fin, FinEnum.toList_fin, FinEnum.toList_fin, FinEnum.toList_fin,
    FinEnum.toList_fin]
  simp only [Function.comp_def, ← List.map_coe_finRange_eq_range, List.map_product, List.filter_map,
    List.map_map, Bool.decide_eq_true]
  rfl

/-- **The descriptors in the order of the enumeration** are those of the list of descriptors. -/
theorem map_wnumD_toList (k n m W R w : ℕ) (cnf : List (List Leaf)) :
    (FinEnum.toList (WVert k n m W R w cnf)).map wnumD = ndescWL k n m W R w cnf := by
  simp only [FinEnum.toList_sum, List.map_append, List.map_map']
  unfold ndescWL
  rw [toList_wslot k n m W R w cnf, ← toList_wsel k n m W R w cnf, ← toList_wcert k n m W R w cnf]

/-! ### The code of the graph through the descriptors -/

/-- **The code of the graph through the descriptors.** -/
theorem toData_wGraph (k n m W R w : ℕ) (cnf : List (List Leaf)) :
    (wGraph k cnf n m W R w).toData = matrixOf (ndescWL k n m W R w cnf) (wAdjL k n w) := by
  rw [wGraph, GraphCode.toData_ofGraph_eq _ wnumD (wAdjL k n w) ?_, map_wnumD_toList]
  intro u v
  exact wAdjL_numD k n m W R w cnf u v

/-- **The code of the graph is the code of the matrix of its descriptors.** -/
theorem enc_wGraph (k n m W R w : ℕ) (cnf : List (List Leaf)) :
    enc (wGraph k cnf n m W R w) =
      enc (GraphCode.ofRows (matrixOf (ndescWL k n m W R w cnf) (wAdjL k n w))) := by
  have h1 := toData_wGraph k n m W R w cnf
  have h2 := GraphCode.ofRows_matrixOf (ndescWL k n m W R w cnf) (wAdjL k n w)
  show enc (wGraph k cnf n m W R w).toData =
    enc (GraphCode.ofRows (matrixOf (ndescWL k n m W R w cnf) (wAdjL k n w))).toData
  rw [h1, h2]

/-! ### The list of descriptors and the graph in polynomial time -/

/-- The data of the descriptors of the wide graph: `k` and `n`, the sizes `m`, `W` and `R`, and
the clauses. -/
abbrev WDescEnv := (ℕ × ℕ) × (ℕ × ℕ × ℕ) × List (List Leaf)

theorem WDescEnv.k' : PTS M fun q : WDescEnv => q.1.1 := PTS.fst.comp PTS.fst
theorem WDescEnv.n' : PTS M fun q : WDescEnv => q.1.2 := PTS.fst.comp PTS.snd
theorem WDescEnv.m' : PTS M fun q : WDescEnv => q.2.1.1 := PTS.snd.fst'.fst'
theorem WDescEnv.W' : PTS M fun q : WDescEnv => q.2.1.2.1 := PTS.snd.fst'.snd'.fst'
theorem WDescEnv.R' : PTS M fun q : WDescEnv => q.2.1.2.2 := PTS.snd.fst'.snd'.snd'
theorem WDescEnv.cnf' : PTS M fun q : WDescEnv => q.2.2 := PTS.snd.snd'

theorem pts_wSelD : PTS M fun q : ℕ × ℕ × ℕ => wSelD q.1 q.2.1 q.2.2 := by
  unfold wSelD
  pts

theorem pts_wCertD : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    wCertD q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
  unfold wCertD
  pts

theorem pts_wSelTuples : PTS M fun q : ℕ × ℕ × ℕ => wSelTuples q.1 q.2.1 q.2.2 := by
  unfold wSelTuples
  exact ((PTS.range' PTS.fst).product'
    ((PTS.range' PTS.snd.fst').product' (PTS.range' PTS.snd.snd'))).of_eq fun _ => rfl

theorem pts_wCertTuples : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ =>
    wCertTuples q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold wCertTuples
  have r1 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => List.range q.1 := PTS.range' PTS.fst
  have r2 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => List.range q.2.1 := PTS.range' PTS.snd.fst'
  have r3 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => List.range q.2.2.1 := PTS.range' PTS.snd.snd'.fst'
  have r4 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => List.range q.2.2.2.1 :=
    PTS.range' PTS.snd.snd'.snd'.fst'
  have r5 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ => List.range q.2.2.2.2 :=
    PTS.range' PTS.snd.snd'.snd'.snd'
  have h1 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ =>
      List.range q.2.2.2.2 ×ˢ (List.range q.2.2.2.2 ×ˢ List.range q.2.2.2.2) :=
    r5.product' (r5.product' r5)
  have h2 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ =>
      List.range q.2.2.2.1 ×ˢ
        (List.range q.2.2.2.2 ×ˢ (List.range q.2.2.2.2 ×ˢ List.range q.2.2.2.2)) := r4.product' h1
  have h3 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ =>
      List.range q.2.2.1 ×ˢ (List.range q.2.2.2.1 ×ˢ
        (List.range q.2.2.2.2 ×ˢ (List.range q.2.2.2.2 ×ˢ List.range q.2.2.2.2))) := r3.product' h2
  have h4 : PTS M fun q : ℕ × ℕ × ℕ × ℕ × ℕ =>
      List.range q.2.1 ×ˢ (List.range q.2.2.1 ×ˢ (List.range q.2.2.2.1 ×ˢ
        (List.range q.2.2.2.2 ×ˢ (List.range q.2.2.2.2 ×ˢ List.range q.2.2.2.2)))) := r2.product' h3
  exact (r1.product' h4).of_eq fun _ => rfl

/-- The validity of a selection, from the clauses and its indices, in polynomial time. -/
theorem pts_WSelValidD' : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ =>
    WSelValidD q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hcl : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ => clauseOf q.1 q.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp pts_clauseOf
  have hleaf : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ => leafOf q.1 q.2.1 q.2.2.1 :=
    (PTS.fst.pair (PTS.snd.fst'.pair PTS.snd.snd'.fst')).comp pts_leafOf
  have h1 : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ =>
      decide (q.2.2.1 < (clauseOf q.1 q.2.1).length) := PTS.lt' PTS.snd.snd'.fst' hcl.length'
  have h2 : PTS M fun q : List (List Leaf) × ℕ × ℕ × ℕ =>
      (leafOf q.1 q.2.1 q.2.2.1).selRowOK q.2.2.2 := (hleaf.pair PTS.snd.snd'.snd').comp
        pts_selRowOK
  simp only [WSelValidD, WSelValidP, decide_and']
  exact h1.and' h2

/-- The valid selections, as descriptors, in polynomial time. -/
theorem pts_wSelL : PTS M fun q : WDescEnv => wSelL q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2 := by
  have hT : PTS M fun q : WDescEnv => wSelTuples q.2.1.1 q.2.1.2.1 q.2.1.2.2 :=
    (WDescEnv.m'.pair (WDescEnv.W'.pair WDescEnv.R')).comp pts_wSelTuples
  have hV : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ =>
      WSelValidD q.1.2.2 q.2.1 q.2.2.1 q.2.2.2 :=
    ((PTS.fst.comp WDescEnv.cnf').pair
      (PTS.snd.fst'.pair (PTS.snd.snd'.fst'.pair PTS.snd.snd'.snd'))).comp pts_WSelValidD'
  exact ((PTS.filter₂ hT hV).comp (PTS.map' pts_wSelD)).of_eq fun _ => rfl

/-- The validity of a certificate from the digits of its numbers, in polynomial time. -/
theorem pts_certValidE (w : ℕ) : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    WCertValidL q.1.1.1 w (clauseOf q.1.2.2 q.2.1) q.2.2.1 (leafOf q.1.2.2 q.2.1 q.2.2.1) q.2.2.2.1
      (digits w (2 * q.1.1.1 + 1) q.2.2.2.2.1) (digits w (q.1.1.2 + 1) q.2.2.2.2.2.1)
      (digits w (q.1.1.2 + 1) q.2.2.2.2.2.2.1) (digits w (q.1.1.2 + 1) q.2.2.2.2.2.2.2) := by
  have hk : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.1.1.1 :=
    PTS.fst.comp WDescEnv.k'
  have hn : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.1.1.2 :=
    PTS.fst.comp WDescEnv.n'
  have hcnf : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.1.2.2 :=
    PTS.fst.comp WDescEnv.cnf'
  have hi : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have hj : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.1 := PTS.snd.snd'.fst'
  have hr : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.2.2.2.1 :=
    PTS.snd.snd'.snd'.fst'
  have hcl : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => clauseOf q.1.2.2 q.2.1 :=
    (hcnf.pair hi).comp pts_clauseOf
  have hleaf : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      leafOf q.1.2.2 q.2.1 q.2.2.1 := (hcnf.pair (hi.pair hj)).comp pts_leafOf
  have hbase : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => 2 * q.1.1.1 + 1 :=
    ((PTS.const 2).mul hk).add (PTS.const 1)
  have hn1 : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => q.1.1.2 + 1 := hn.add (PTS.const
    1)
  have hP : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      digits w (2 * q.1.1.1 + 1) q.2.2.2.2.1 :=
    (hbase.pair PTS.snd.snd'.snd'.snd'.fst').comp (pts_digits w)
  have hU : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      digits w (q.1.1.2 + 1) q.2.2.2.2.2.1 :=
    (hn1.pair PTS.snd.snd'.snd'.snd'.snd'.fst').comp (pts_digits w)
  have hLO : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      digits w (q.1.1.2 + 1) q.2.2.2.2.2.2.1 :=
    (hn1.pair PTS.snd.snd'.snd'.snd'.snd'.snd'.fst').comp (pts_digits w)
  have hHI : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      digits w (q.1.1.2 + 1) q.2.2.2.2.2.2.2 :=
    (hn1.pair PTS.snd.snd'.snd'.snd'.snd'.snd'.snd').comp (pts_digits w)
  have hs : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      (q.1.1.1, w, clauseOf q.1.2.2 q.2.1, q.2.2.1, leafOf q.1.2.2 q.2.1 q.2.2.1, q.2.2.2.1,
        digits w (2 * q.1.1.1 + 1) q.2.2.2.2.1, digits w (q.1.1.2 + 1) q.2.2.2.2.2.1,
        digits w (q.1.1.2 + 1) q.2.2.2.2.2.2.1, digits w (q.1.1.2 + 1) q.2.2.2.2.2.2.2) :=
    hk.pair ((PTS.const w).pair (hcl.pair (hj.pair (hleaf.pair (hr.pair (hP.pair
      (hU.pair (hLO.pair hHI))))))))
  exact hs.comp pts_WCertValidL

theorem pts_wCertLD (w : ℕ) : PTS M fun q : WDescEnv =>
    wCertLD q.1.1 q.1.2 w q.2.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2 := by
  have hT : PTS M fun q : WDescEnv =>
      wCertTuples q.2.1.1 q.2.1.2.1 q.2.1.2.2 ((2 * q.1.1 + 1) ^ w) ((q.1.2 + 1) ^ w) := by
    have hBw : PTS M fun q : WDescEnv => (2 * q.1.1 + 1) ^ w :=
      (((PTS.const 2).mul WDescEnv.k').add (PTS.const 1)).pow' w
    have hNw : PTS M fun q : WDescEnv => (q.1.2 + 1) ^ w := (WDescEnv.n'.add (PTS.const 1)).pow' w
    have hs : PTS M fun q : WDescEnv =>
        (q.2.1.1, (q.2.1.2.1, (q.2.1.2.2, ((2 * q.1.1 + 1) ^ w, (q.1.2 + 1) ^ w)))) :=
      WDescEnv.m'.pair (WDescEnv.W'.pair (WDescEnv.R'.pair (hBw.pair hNw)))
    exact hs.comp pts_wCertTuples
  have hV : PTS M fun q : WDescEnv × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      WCertValidL q.1.1.1 w (clauseOf q.1.2.2 q.2.1) q.2.2.1 (leafOf q.1.2.2 q.2.1 q.2.2.1)
        q.2.2.2.1
        (digits w (2 * q.1.1.1 + 1) q.2.2.2.2.1) (digits w (q.1.1.2 + 1) q.2.2.2.2.2.1)
        (digits w (q.1.1.2 + 1) q.2.2.2.2.2.2.1) (digits w (q.1.1.2 + 1) q.2.2.2.2.2.2.2) :=
    pts_certValidE w
  exact ((PTS.filter₂ hT hV).comp (PTS.map' pts_wCertD)).of_eq fun _ => rfl

/-- The valid certificates, as descriptors, in polynomial time. -/
theorem pts_wCertL (w : ℕ) : PTS M fun q : WDescEnv =>
    wCertL q.1.1 q.1.2 w q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2 :=
  (pts_wCertLD w).of_eq fun q =>
    wCertL_eq q.1.1 q.1.2 w q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2

/-- **The list of descriptors is built in polynomial time.** -/
theorem pts_ndescWL (w : ℕ) : PTS M fun q : WDescEnv =>
    ndescWL q.1.1 q.1.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2 w q.2.2 := by
  have hslots : PTS M fun q : WDescEnv => (slotTuples q.1.1 q.1.2).map (fun q => slotD q.1 q.2) :=
    ((WDescEnv.k'.pair WDescEnv.n').comp pts_slotTuples).comp (PTS.map' pts_slotD) |>.of_eq
      fun _ => rfl
  exact (hslots.append' (pts_wSelL.append' (pts_wCertL w))).of_eq fun _ => rfl

/-- **The code of the graph from its data**, in polynomial time. -/
theorem pts_graphW (w : ℕ) : PTS M fun q : WDescEnv =>
    GraphCode.ofRows (matrixOf (ndescWL q.1.1 q.1.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2 w q.2.2)
      (wAdjL q.1.1 q.1.2 w)) := by
  have hL : PTS M fun q : WDescEnv =>
      ndescWL q.1.1 q.1.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2 w q.2.2 := pts_ndescWL w
  have hrel : PT M fun q : WDescEnv × NDesc × NDesc => wAdjL q.1.1.1 q.1.1.2 w q.2.1 q.2.2 :=
    ((((PTS.fst.comp PTS.fst.fst').pair (PTS.fst.comp PTS.fst.snd')).pair
      (PTS.snd.fst'.pair PTS.snd.snd')).comp (pts_wAdjL w)).1
  exact ((PTS.matrixOf hL hrel).comp PTS.ofRows).of_eq fun _ => rfl

/-! ### The map in polynomial time -/

/-- The size of the clique. -/
theorem pts_wcsKW (w : ℕ) : PTS M fun q : ℕ × ℕ => wcsKW q.1 q.2 w := by
  unfold wcsKW
  have hp : PTS M fun q : ℕ × ℕ => (2 * q.2 + 1) ^ w :=
    (((PTS.const 2).mul PTS.snd).add (PTS.const 1)).pow' w
  exact PTS.snd.add (PTS.fst.mul ((PTS.const 1).add hp))

/-- **The map is computed in polynomial time**, for every budget. -/
theorem pts_wcsMapW (d : ℕ) : PTS M (wcsMapW d) := by
  have hcnf : PTS M fun q : Circuit × ℕ => nfOf d q.1 := PTS.fst.comp (pts_nfOf d)
  have hn : PTS M fun q : Circuit × ℕ => q.1.n := PTS.fst.comp Circuit.n'
  have hp : PTS M fun q : Circuit × ℕ => 2 ^ d := PTS.const _
  have hr : PTS M fun q : Circuit × ℕ => nfRows (nfOf d q.1) :=
    (PTS.fst.comp (pts_nfOf d)).comp pts_nfRows
  have hs : PTS M fun q : Circuit × ℕ =>
      ((q.2, q.1.n), (((nfOf d q.1).length, (2 ^ d, nfRows (nfOf d q.1))), nfOf d q.1)) :=
    (PTS.snd.pair hn).pair (((hcnf.length').pair (hp.pair hr)).pair hcnf)
  have hg : PTS M fun q : WDescEnv =>
      GraphCode.ofRows (matrixOf (ndescWL q.1.1 q.1.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2 (2 ^ d) q.2.2)
        (wAdjL q.1.1 q.1.2 (2 ^ d))) := pts_graphW (2 ^ d)
  have hG : PTS M fun q : Circuit × ℕ =>
      GraphCode.ofRows (matrixOf (ndescWL q.2 q.1.n (nfOf d q.1).length (2 ^ d)
        (nfRows (nfOf d q.1)) (2 ^ d) (nfOf d q.1)) (wAdjL q.2 q.1.n (2 ^ d))) :=
    (hs.comp hg).of_eq fun q => rfl
  have hG' : PTS M fun q : Circuit × ℕ =>
      wGraph q.2 (nfOf d q.1) q.1.n (nfOf d q.1).length (2 ^ d) (nfRows (nfOf d q.1)) (2 ^ d) :=
    hG.recode fun q => enc_wGraph q.2 q.1.n (nfOf d q.1).length (2 ^ d) (nfRows (nfOf d q.1)) (2 ^
      d)
      (nfOf d q.1)
  have hK : PTS M fun q : Circuit × ℕ => wcsKW (nfOf d q.1).length q.2 (2 ^ d) :=
    ((hcnf.length').pair PTS.snd).comp (pts_wcsKW (2 ^ d))
  exact (PTS.cond' (PTS.fst.comp (pts_wcsOKN d)) (hG'.pair hK)
    ((PTS.const noGraph).pair (PTS.const 1))).of_eq fun _ => rfl

/-- **The map is computable in FPT time**, for every budget: it is computed in polynomial time. -/
theorem fptComputable_wcsMapW (d : ℕ) : FPTComputable M (wcs d).toParameterized (wcsMapW d) :=
  FPTComputable.of_pt (pts_wcsMapW d).1 PolyIn.self

/-- **The reduction from the circuits of depth `d` to Clique**, in every cost model. -/
def wcsReductionW (M : CostModel) (d : ℕ) : FPTReduction M (wcs d) clique where
  map := wcsMapW d
  correct := wcsMapW_correct d
  computable := fptComputable_wcsMapW d
  paramBound := wcsParamBoundW d
  param_le := wcsMapW_param_le d
  size_le := wcsMapW_size_le d

/-- **Clique is W[1]-hard in every cost model**: every circuit problem of weft at most one reduces
to Clique in FPT time. -/
theorem w1Hard_clique (M : CostModel) : W1Hard M clique := by
  rw [w1Hard_iff]
  intro d
  exact ⟨wcsReductionW M d⟩

end WideBuild

end Param

end HasseTreedepth
