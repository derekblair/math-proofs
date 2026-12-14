import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Linarith
import MathProofs.ErdosGyarfas.LinearC3.WalkKernel

/-!
# Zero-GCD integer-cleared Eisenstein certificate kernel (`GenericKernel`)

Verifies per-quotient-vector flat-table collision certificates over `A₀ × A₁`, where:
- `A₀` has trivial `C₃`-action (`T = id`), with integer-cleared linear equations;
- `A₁` has cyclotomic `C₃`-action (`I + T + T² = 0`), with Eisenstein-integer-cleared
  linear equations over `ℤ[z]/(z² + z + 1)`.

Every pivot denominator and norm is verified smooth with respect to `cert.mask`
(subset of `{2, 3, 5, 7, 13, 19, 31}`), requiring zero rational arithmetic and zero
`Nat.gcd` calls inside the kernel checker. Soundness plugs directly into
`EGLinearC3.Certificate.sound`.
-/

namespace EGLinearC3

/-! ## Eisenstein integer arithmetic (`ℤ[z]/(z² + z + 1)`) -/

/-- Element `a + b z ∈ ℤ[z]/(z² + z + 1)`. -/
abbrev Eis := ℤ × ℤ

def eisZero : Eis := (0, 0)
def eisOne : Eis := (1, 0)
def eisAdd (x y : Eis) : Eis := (x.1 + y.1, x.2 + y.2)
def eisSub (x y : Eis) : Eis := (x.1 - y.1, x.2 - y.2)
def eisMul (x y : Eis) : Eis := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eisConj (x : Eis) : Eis := (x.1 - x.2, -x.2)
def eisScale (d : ℕ) (x : Eis) : Eis := ((d : ℤ) * x.1, (d : ℤ) * x.2)
def eisNorm (x : Eis) : ℕ := (x.1 * x.1 - x.1 * x.2 + x.2 * x.2).toNat

def eisPow (e : ℕ) : Eis :=
  if e == 0 then (1, 0)
  else if e == 1 then (0, 1)
  else (-1, -1)

theorem eisNorm_nonneg (x : Eis) : 0 ≤ x.1 * x.1 - x.1 * x.2 + x.2 * x.2 := by
  have h : 4 * (x.1 * x.1 - x.1 * x.2 + x.2 * x.2) =
      (2 * x.1 - x.2) * (2 * x.1 - x.2) + 3 * (x.2 * x.2) := by ring
  have h1 : 0 ≤ (2 * x.1 - x.2) * (2 * x.1 - x.2) := mul_self_nonneg _
  have h2 : 0 ≤ x.2 * x.2 := mul_self_nonneg _
  linarith

theorem eisNorm_coe (x : Eis) :
    ((eisNorm x : ℕ) : ℤ) = x.1 * x.1 - x.1 * x.2 + x.2 * x.2 :=
  Int.toNat_of_nonneg (eisNorm_nonneg x)

/-! ## Vector and row-table operations (computable kernel) -/

abbrev IntRow := Option (ℕ × List ℤ)
abbrev EisRow := Option (ℕ × List Eis)

def getInt (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0
def getEis (l : List Eis) (i : ℕ) : Eis := l.getD i eisZero

def addAtInt : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | x :: xs, 0, v => (x + v) :: xs
  | x :: xs, n + 1, v => x :: addAtInt xs n v

def addAtEis : List Eis → ℕ → Eis → List Eis
  | [], _, _ => []
  | x :: xs, 0, v => eisAdd x v :: xs
  | x :: xs, n + 1, v => x :: addAtEis xs n v

def subAtEis : List Eis → ℕ → Eis → List Eis
  | [], _, _ => []
  | x :: xs, 0, v => eisSub x v :: xs
  | x :: xs, n + 1, v => x :: subAtEis xs n v

/-- Product of all pivot denominators `d_i` in a row table. -/
def prodDenInt : List IntRow → ℕ
  | [] => 1
  | none :: rest => prodDenInt rest
  | some (d, _) :: rest => d * prodDenInt rest

def prodDenEis : List EisRow → ℕ
  | [] => 1
  | none :: rest => prodDenEis rest
  | some (d, _) :: rest => d * prodDenEis rest

/-- Count number of pivot rows in a table. -/
def countPivots {α : Type*} : List (Option α) → ℕ
  | [] => 0
  | none :: rest => countPivots rest
  | some _ :: rest => countPivots rest + 1

/-- Check structural validity of an integer row table of width `r`. -/
def validIntRows (r mask : ℕ) (rows : List IntRow) : Bool :=
  rows.length == r &&
  allLt r (fun i =>
    match rows.getD i none with
    | none => true
    | some (d, cs) =>
        isSmoothMask mask d && cs.length == r && getInt cs i == (d : ℤ) &&
        allLt r (fun j =>
          if j == i then true
          else match rows.getD j none with
               | none => true
               | some _ => getInt cs j == 0))

/-- Check structural validity of an Eisenstein row table of width `r`. -/
def validEisRows (r mask : ℕ) (rows : List EisRow) : Bool :=
  rows.length == r &&
  allLt r (fun i =>
    match rows.getD i none with
    | none => true
    | some (d, cs) =>
        isSmoothMask mask d && cs.length == r && getEis cs i == ((d : ℤ), 0) &&
        allLt r (fun j =>
          if j == i then true
          else match rows.getD j none with
               | none => true
               | some _ => getEis cs j == eisZero))

/-- Compute reduced `j`-th entry `D * v[j] - ∑_{i pivot} (D / d_i) * v[i] * R_i[j]` for free `j`. -/
def reduceIntEntry (r D : ℕ) (rows : List IntRow) (v : List ℤ) (j : ℕ) : ℤ :=
  match rows.getD j none with
  | some _ => 0
  | none =>
      let rec go : ℕ → ℤ → ℤ
        | 0, acc => acc
        | i + 1, acc =>
            match rows.getD i none with
            | none => go i acc
            | some (di, ri) =>
                let scale : ℤ := ((D / di : ℕ) : ℤ)
                go i (acc - scale * (getInt v i * getInt ri j))
      go r ((D : ℤ) * getInt v j)

def reduceInt (r : ℕ) (rows : List IntRow) (v : List ℤ) : List ℤ :=
  let D := prodDenInt rows
  (List.range r).map (reduceIntEntry r D rows v)

/-- Compute reduced `j`-th entry in Eisenstein arithmetic for free `j`. -/
def reduceEisEntry (r D : ℕ) (rows : List EisRow) (v : List Eis) (j : ℕ) : Eis :=
  match rows.getD j none with
  | some _ => eisZero
  | none =>
      let rec go : ℕ → Eis → Eis
        | 0, acc => acc
        | i + 1, acc =>
            match rows.getD i none with
            | none => go i acc
            | some (di, ri) =>
                let term := eisMul (getEis v i) (getEis ri j)
                go i (eisSub acc (eisScale (D / di) term))
      go r (eisScale D (getEis v j))

def reduceEis (r : ℕ) (rows : List EisRow) (v : List Eis) : List Eis :=
  let D := prodDenEis rows
  (List.range r).map (reduceEisEntry r D rows v)

def firstNonzeroInt (r : ℕ) (v : List ℤ) : Option ℕ :=
  (List.range r).find? (fun i => getInt v i != 0)

def firstNonzeroEis (r : ℕ) (v : List Eis) : Option ℕ :=
  (List.range r).find? (fun i => getEis v i != eisZero)

/-- Verify a collision transition on side 0 (integer rows).
Returns `0` (invalid), `1` (unchanged), or `2` (strictly gained one pivot). -/
def checkIntStep (r mask : ℕ) (rows : List IntRow) (d : List ℤ) (rows' : List IntRow) : ℕ :=
  let red := reduceInt r rows d
  match firstNonzeroInt r red with
  | none => if rows == rows' then 1 else 0
  | some p =>
      match rows.getD p none, rows'.getD p none with
      | none, some (dNew, rNew) =>
          let u := getInt red p
          let nu := u.natAbs
          let sgn : ℤ := if u < 0 then -1 else 1
          if isSmoothMask mask nu && Nat.blt 0 dNew && nu % dNew == 0 then
            let g := nu / dNew
            let okNew := allLt r (fun j => (g : ℤ) * getInt rNew j == sgn * getInt red j)
            let okOld := allLt r (fun i =>
              if i == p then true
              else match rows.getD i none, rows'.getD i none with
                   | none, none => true
                   | some (di, ri), some (di', ri') =>
                       if Nat.blt 0 di' && (dNew * di) % di' == 0 then
                         let gi := (dNew * di) / di'
                         let c := getInt ri p
                         allLt r (fun j =>
                           (gi : ℤ) * getInt ri' j == (dNew : ℤ) * getInt ri j - c * getInt rNew j)
                       else false
                   | _, _ => false)
            if okNew && okOld then 2 else 0
          else 0
      | _, _ => 0

/-- Verify a collision transition on side 1 (Eisenstein rows).
Returns `0` (invalid), `1` (unchanged), or `2` (strictly gained one pivot). -/
def checkEisStep (r mask : ℕ) (rows : List EisRow) (d : List Eis) (rows' : List EisRow) : ℕ :=
  let red := reduceEis r rows d
  match firstNonzeroEis r red with
  | none => if rows == rows' then 1 else 0
  | some p =>
      match rows.getD p none, rows'.getD p none with
      | none, some (dNew, rNew) =>
          let u := getEis red p
          let nu := eisNorm u
          let cu := eisConj u
          if isSmoothMask mask nu && Nat.blt 0 dNew && nu % dNew == 0 then
            let g := nu / dNew
            let okNew := allLt r (fun j => eisScale g (getEis rNew j) == eisMul cu (getEis red j))
            let okOld := allLt r (fun i =>
              if i == p then true
              else match rows.getD i none, rows'.getD i none with
                   | none, none => true
                   | some (di, ri), some (di', ri') =>
                       if Nat.blt 0 di' && (dNew * di) % di' == 0 then
                         let gi := (dNew * di) / di'
                         let c := getEis ri p
                         allLt r (fun j =>
                           eisScale gi (getEis ri' j) ==
                             eisSub (eisScale dNew (getEis ri j)) (eisMul c (getEis rNew j)))
                       else false
                   | _, _ => false)
            if okNew && okOld then 2 else 0
          else 0
      | _, _ => 0

/-- One symbolic step along edge `(walkVert walkBits k, walkVert walkBits (k + 1))`. -/
def genWalkStep (B : BaseKind) (q walkBits k : ℕ) (st : ℕ × List ℤ × List Eis) :
    ℕ × List ℤ × List Eis :=
  let (e, f0, f1) := st
  let u := walkVert walkBits k
  let v := walkVert walkBits (k + 1)
  if u < v then
    match B.chordIdxOrdered u v with
    | some idx =>
        ((e + BaseKind.qDigit q idx) % 3,
         addAtInt f0 idx 1,
         addAtEis f1 idx (eisPow e))
    | none => (e, f0, f1)
  else
    match B.chordIdxOrdered v u with
    | some idx =>
        let e' := (e + 3 - BaseKind.qDigit q idx) % 3
        (e',
         addAtInt f0 idx (-1),
         subAtEis f1 idx (eisPow e'))
    | none => (e, f0, f1)

/-- Pure integer/Eisenstein symbolic walk trace of length `k + 1`. -/
def genWalkState (B : BaseKind) (q walkBits : ℕ) : ℕ → ℕ × List ℤ × List Eis
  | 0 => (0, List.replicate B.numChords 0, List.replicate B.numChords eisZero)
  | k + 1 => genWalkStep B q walkBits k (genWalkState B q walkBits k)

/-- Structurally recursive builder of `fuel + 1` walk states `(v_k, e_k, f0_k, f1_k)`. -/
def genWalkTraceGo (B : BaseKind) (q walkBits : ℕ) :
    ℕ → ℕ → ℕ × List ℤ × List Eis → List (ℕ × ℕ × List ℤ × List Eis) →
      List (ℕ × ℕ × List ℤ × List Eis)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, k, st, acc =>
      let st' := genWalkStep B q walkBits k st
      genWalkTraceGo B q walkBits fuel (k + 1) st'
        ((walkVert walkBits (k + 1), st'.1, st'.2.1, st'.2.2) :: acc)

/-- Fast forward builder of all `L + 1` walk states `(v_k, e_k, f0_k, f1_k)`. -/
def genWalkTrace (B : BaseKind) (q walkBits L : ℕ) : List (ℕ × ℕ × List ℤ × List Eis) :=
  let st0 := (0, List.replicate B.numChords 0, List.replicate B.numChords eisZero)
  genWalkTraceGo B q walkBits L 0 st0 [(walkVert walkBits 0, st0.1, st0.2.1, st0.2.2)]

/-- One node of a flat-table generic certificate. -/
structure GenNode where
  walkPow : ℕ
  walkBits : ℕ
  rows0 : List IntRow
  rows1 : List EisRow
  links : List ℕ

instance : Inhabited GenNode := ⟨⟨2, 0, [], [], []⟩⟩

/-- Complete per-`q` generic certificate (root is always node `0`). -/
structure GenCert where
  q : ℕ
  mask : ℕ
  nodes : List GenNode

def unitEisVec (r k : ℕ) : List Eis :=
  (List.range r).map (fun j => if j == k then eisOne else eisZero)

def initRows0 (r : ℕ) : List IntRow := List.replicate r none

def initRows1 (r q : ℕ) : List EisRow :=
  match BaseKind.firstNonzeroDigit r q with
  | none => List.replicate r none
  | some k => (List.range r).map (fun i => if i == k then some (1, unitEisVec r k) else none)

def subVecInt (r : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range r).map (fun j => getInt a j - getInt b j)

def subVecEis (r : ℕ) (a b : List Eis) : List Eis :=
  (List.range r).map (fun j => eisSub (getEis a j) (getEis b j))

/-- Check one node `nd` inside `nodes`. -/
def checkGenNode (B : BaseKind) (q mask : ℕ) (nodes : List GenNode) (nd : GenNode) : Bool :=
  let r := B.numChords
  let L := walkLen nd.walkPow
  validIntRows r mask nd.rows0 &&
  validEisRows r mask nd.rows1 &&
  walkValid B nd.walkPow nd.walkBits &&
  let tr := genWalkTrace B q nd.walkBits L
  let (_, eL, f0L, f1L) := tr.getD L (0, 0, [], [])
  eL == 0 &&
  (firstNonzeroInt r (reduceInt r nd.rows0 f0L)).isNone &&
  (firstNonzeroEis r (reduceEis r nd.rows1 f1L)).isNone &&
  allLt L (fun i =>
    let (vi, ei, f0i, f1i) := tr.getD i (0, 0, [], [])
    allLt i (fun j =>
      let (vj, ej, f0j, f1j) := tr.getD j (0, 0, [], [])
      if vi == vj && ei == ej then
        match findLink nd.links i j with
        | none => false
        | some childIdx =>
            if Nat.blt childIdx nodes.length then
              let ch := nodes.getD childIdx default
              let s0 := checkIntStep r mask nd.rows0 (subVecInt r f0i f0j) ch.rows0
              let s1 := checkEisStep r mask nd.rows1 (subVecEis r f1i f1j) ch.rows1
              s0 != 0 && s1 != 0 && (s0 == 2 || s1 == 2)
            else false
      else true))

/-- Check a complete per-`q` generic certificate. -/
def checkGenCert (B : BaseKind) (cert : GenCert) : Bool :=
  let r := B.numChords
  Nat.blt 0 cert.nodes.length &&
  let root := cert.nodes.getD 0 default
  root.rows0 == initRows0 r &&
  root.rows1 == initRows1 r cert.q &&
  allLt cert.nodes.length (fun s =>
    checkGenNode B cert.q cert.mask cert.nodes (cert.nodes.getD s default))

/-! ## Semantic evaluation and soundness proof -/

section Soundness

/-- Evaluate an integer coefficient list on `x : Fin r → A₀`. -/
def evalInt {r : ℕ} {A₀ : Type*} [AddCommGroup A₀] (cs : List ℤ) (x : Fin r → A₀) : A₀ :=
  ∑ j : Fin r, (getInt cs j.val) • x j

/-- Evaluate an Eisenstein coefficient list on `x : Fin r → A₁`. -/
def evalEis {r : ℕ} {A₁ : Type*} [AddCommGroup A₁] (act₁ : C3Action A₁)
    (cs : List Eis) (x : Fin r → A₁) : A₁ :=
  ∑ j : Fin r, eisAct act₁ (getEis cs j.val).1 (getEis cs j.val).2 (x j)

/-- Assignment `x` satisfies all equations of an integer row table. -/
def SatIntRows {r : ℕ} {A₀ : Type*} [AddCommGroup A₀] (rows : List IntRow) (x : Fin r → A₀) : Prop :=
  ∀ i : Fin r, ∀ d cs, rows.getD i.val none = some (d, cs) → evalInt cs x = 0

/-- Assignment `x` satisfies all equations of an Eisenstein row table. -/
def SatEisRows {r : ℕ} {A₁ : Type*} [AddCommGroup A₁] (act₁ : C3Action A₁)
    (rows : List EisRow) (x : Fin r → A₁) : Prop :=
  ∀ i : Fin r, ∀ d cs, rows.getD i.val none = some (d, cs) → evalEis act₁ cs x = 0

/-! ### Helper lemmas on `List.getD`, `addAt`, `prodDen`, `countPivots` -/

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem getD_map_range {α : Type*} (r : ℕ) (f : ℕ → α) (d : α) (j : ℕ) (hj : j < r) :
    ((List.range r).map f).getD j d = f j := by
  have hlen : j < ((List.range r).map f).length := by simp [hj]
  rw [getD_eq_getElem_of_lt _ _ _ hlen]
  simp [List.getElem_map, List.getElem_range]

private theorem getInt_addAtInt (l : List ℤ) (idx : ℕ) (v : ℤ) (j : ℕ) (hidx : idx < l.length) :
    getInt (addAtInt l idx v) j = getInt l j + if j = idx then v else 0 := by
  induction l generalizing idx j with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => simp [addAtInt, getInt]
      | succ j => simp [addAtInt, getInt]
    | succ idx =>
      cases j with
      | zero => simp [addAtInt, getInt]
      | succ j =>
        simp only [addAtInt, getInt, List.getD_cons_succ]
        have := ih idx j (by simpa using hidx)
        simpa [getInt] using this

private theorem length_addAtInt (l : List ℤ) (idx : ℕ) (v : ℤ) :
    (addAtInt l idx v).length = l.length := by
  induction l generalizing idx with
  | nil => rfl
  | cons x xs ih => cases idx <;> simp [addAtInt, ih]

private theorem getEis_addAtEis (l : List Eis) (idx : ℕ) (v : Eis) (j : ℕ) (hidx : idx < l.length) :
    getEis (addAtEis l idx v) j = if j = idx then eisAdd (getEis l j) v else getEis l j := by
  induction l generalizing idx j with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => simp [addAtEis, getEis]
      | succ j => simp [addAtEis, getEis]
    | succ idx =>
      cases j with
      | zero => simp [addAtEis, getEis]
      | succ j =>
        simp only [addAtEis, getEis, List.getD_cons_succ]
        have := ih idx j (by simpa using hidx)
        simpa [getEis] using this

private theorem getEis_subAtEis (l : List Eis) (idx : ℕ) (v : Eis) (j : ℕ) (hidx : idx < l.length) :
    getEis (subAtEis l idx v) j = if j = idx then eisSub (getEis l j) v else getEis l j := by
  induction l generalizing idx j with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => simp [subAtEis, getEis]
      | succ j => simp [subAtEis, getEis]
    | succ idx =>
      cases j with
      | zero => simp [subAtEis, getEis]
      | succ j =>
        simp only [subAtEis, getEis, List.getD_cons_succ]
        have := ih idx j (by simpa using hidx)
        simpa [getEis] using this

private theorem length_addAtEis (l : List Eis) (idx : ℕ) (v : Eis) :
    (addAtEis l idx v).length = l.length := by
  induction l generalizing idx with
  | nil => rfl
  | cons x xs ih => cases idx <;> simp [addAtEis, ih]

private theorem length_subAtEis (l : List Eis) (idx : ℕ) (v : Eis) :
    (subAtEis l idx v).length = l.length := by
  induction l generalizing idx with
  | nil => rfl
  | cons x xs ih => cases idx <;> simp [subAtEis, ih]

private theorem prodDenInt_dvd (rows : List IntRow) (i d : ℕ) (cs : List ℤ)
    (h : rows.getD i none = some (d, cs)) : d ∣ prodDenInt rows := by
  induction rows generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at h
      subst h
      exact Nat.dvd_mul_right d _
    | succ i =>
      simp only [List.getD_cons_succ] at h
      cases x with
      | none => exact ih i h
      | some p => exact dvd_mul_of_dvd_right (ih i h) p.1

private theorem prodDenEis_dvd (rows : List EisRow) (i d : ℕ) (cs : List Eis)
    (h : rows.getD i none = some (d, cs)) : d ∣ prodDenEis rows := by
  induction rows generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at h
      subst h
      exact Nat.dvd_mul_right d _
    | succ i =>
      simp only [List.getD_cons_succ] at h
      cases x with
      | none => exact ih i h
      | some p => exact dvd_mul_of_dvd_right (ih i h) p.1

private theorem prodDenInt_mulInj {A : Type*} [AddCommGroup A] {mask : ℕ}
    (hmask : MaskInj A mask) (rows : List IntRow)
    (hall : ∀ i d cs, rows.getD i none = some (d, cs) → isSmoothMask mask d = true) :
    MulInj A (prodDenInt rows) := by
  induction rows with
  | nil => exact mulInj_one A
  | cons x xs ih =>
    cases x with
    | none =>
      exact ih (fun i d cs h => hall (i + 1) d cs h)
    | some p =>
      exact mulInj_mul (mulInj_of_isSmoothMask hmask (hall 0 p.1 p.2 rfl))
        (ih (fun i d cs h => hall (i + 1) d cs h))

private theorem prodDenEis_mulInj {A : Type*} [AddCommGroup A] {mask : ℕ}
    (hmask : MaskInj A mask) (rows : List EisRow)
    (hall : ∀ i d cs, rows.getD i none = some (d, cs) → isSmoothMask mask d = true) :
    MulInj A (prodDenEis rows) := by
  induction rows with
  | nil => exact mulInj_one A
  | cons x xs ih =>
    cases x with
    | none =>
      exact ih (fun i d cs h => hall (i + 1) d cs h)
    | some p =>
      exact mulInj_mul (mulInj_of_isSmoothMask hmask (hall 0 p.1 p.2 rfl))
        (ih (fun i d cs h => hall (i + 1) d cs h))

private theorem countPivots_le_length {α : Type*} (l : List (Option α)) :
    countPivots l ≤ l.length := by
  induction l with
  | nil => simp [countPivots]
  | cons x xs ih => cases x <;> simp [countPivots] <;> omega

private theorem countPivots_eq_sum {α : Type*} (l : List (Option α)) :
    countPivots l = ∑ i : Fin l.length, if (l.getD i.val none).isSome then 1 else 0 := by
  induction l with
  | nil => simp [countPivots]
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin xs.length,
        if ((x :: xs).getD i.succ.val none).isSome then 1 else 0) =
        ∑ i : Fin xs.length, if (xs.getD i.val none).isSome then 1 else 0 := by
      rfl
    rw [htail, ← ih]
    cases x <;> simp [countPivots, add_comm]

/-! ### Reduction soundness on side 0 (integers) and side 1 (Eisenstein integers) -/

private theorem reduceIntEntry_go_eq (r D : ℕ) (rows : List IntRow) (v : List ℤ) (j : ℕ) :
    ∀ k ≤ r, ∀ acc : ℤ,
      reduceIntEntry.go D rows v j k acc =
        acc - ∑ i : Fin r, if i.val < k then
          match rows.getD i.val none with
          | none => 0
          | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j)
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro _ acc
    simp [reduceIntEntry.go]
  | succ k ih =>
    intro hk acc
    unfold reduceIntEntry.go
    have hsplit : (∑ i : Fin r, if i.val < k + 1 then
        match rows.getD i.val none with
        | none => (0 : ℤ)
        | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j)
      else 0) =
      (∑ i : Fin r, if i.val < k then
        match rows.getD i.val none with
        | none => (0 : ℤ)
        | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j)
      else 0) +
      (match rows.getD k none with
       | none => (0 : ℤ)
       | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v k * getInt ri j)) := by
      have hterm : ∀ i : Fin r,
          (if i.val < k + 1 then
            match rows.getD i.val none with
            | none => (0 : ℤ)
            | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j)
          else 0) =
          (if i.val < k then
            match rows.getD i.val none with
            | none => (0 : ℤ)
            | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j)
          else 0) +
          (if i = ⟨k, by omega⟩ then
            match rows.getD k none with
            | none => (0 : ℤ)
            | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v k * getInt ri j)
          else 0) := by
        intro i
        by_cases hik : i.val < k
        · have hne : i ≠ ⟨k, by omega⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          have hlt1 : i.val < k + 1 := by omega
          simp [hik, hne, hlt1]
        · by_cases heq : i.val = k
          · have hieq : i = ⟨k, by omega⟩ := Fin.ext heq
            simp [hieq]
          · have hne : i ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
            have hge1 : ¬ (i.val < k + 1) := by omega
            simp [hik, hne, hge1]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    cases hrow : rows.getD k none with
    | none =>
      dsimp only
      rw [ih (by omega) acc, hsplit, hrow, add_zero]
    | some p =>
      rcases p with ⟨di, ri⟩
      dsimp only
      rw [ih (by omega), hsplit, hrow]
      ring

/-- Key identity on side 0: on `SatIntRows rows x`, `evalInt (reduceInt r rows v) x = D • evalInt v x`. -/
theorem evalInt_reduceInt {r : ℕ} {A₀ : Type*} [AddCommGroup A₀] {mask : ℕ}
    {rows : List IntRow} (hval : validIntRows r mask rows = true)
    (v : List ℤ) {x : Fin r → A₀} (hsat : SatIntRows rows x) :
    evalInt (reduceInt r rows v) x = (prodDenInt rows) • evalInt v x := by
  set D := prodDenInt rows
  have hval' := hval
  unfold validIntRows at hval'
  simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hval'
  rcases hval' with ⟨hrows_len, hrows_ok⟩
  -- For each pivot row `i`, `D • (v[i] • x i) = - ∑_{j free} ((D / di) * v[i] * ri[j]) • x j`.
  have hpiv_eq : ∀ i : Fin r, ∀ di ri, rows.getD i.val none = some (di, ri) →
      (D : ℤ) • (getInt v i.val • x i) +
        ∑ j : Fin r, (if (rows.getD j.val none).isNone then
          (((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j.val)) • x j else 0) = 0 := by
    intro i di ri hri
    have hri_ok := hrows_ok i.val i.isLt
    rw [hri] at hri_ok
    simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hri_ok
    have hdiag : getInt ri i.val = (di : ℤ) := hri_ok.1.2
    have hoff : ∀ j : Fin r, j ≠ i → (rows.getD j.val none).isSome → getInt ri j.val = 0 := by
      intro j hne hsome
      have hj := hri_ok.2 j.val j.isLt
      have hne' : j.val ≠ i.val := Fin.val_ne_of_ne hne
      simp only [hne', ite_false] at hj
      cases h : rows.getD j.val none with
      | none => rw [h] at hsome; simp at hsome
      | some _ => rw [h] at hj; exact beq_iff_eq.1 hj
    have hev : evalInt ri x = 0 := hsat i di ri hri
    have hsplit_ri : evalInt ri x = (di : ℤ) • x i +
        ∑ j : Fin r, if (rows.getD j.val none).isNone then getInt ri j.val • x j else 0 := by
      unfold evalInt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
      congr 1
      have hi_not_none : (rows.getD i.val none).isNone = false := by rw [hri]; rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi_not_none]
      simp only [Bool.false_eq_true, ite_false, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.1 hj).1
      cases h : rows.getD j.val none with
      | none => simp
      | some _ =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
        rw [hoff j hne (by rw [h]; rfl), zero_smul]
    rw [hsplit_ri] at hev
    have hdvd : di ∣ D := prodDenInt_dvd rows i.val di ri hri
    have hmulD : ((D / di : ℕ) : ℤ) * (di : ℤ) = (D : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hsc := congrArg (fun a => (((D / di : ℕ) : ℤ) * getInt v i.val) • a) hev
    rw [smul_zero, smul_add, Finset.smul_sum] at hsc
    have h1 : (((D / di : ℕ) : ℤ) * getInt v i.val) • (di : ℤ) • x i =
        (D : ℤ) • (getInt v i.val • x i) := by
      rw [← mul_zsmul, ← mul_zsmul]
      congr 1
      calc ((D / di : ℕ) : ℤ) * getInt v i.val * (di : ℤ)
          = ((D / di : ℕ) : ℤ) * (di : ℤ) * getInt v i.val := by ring
        _ = (D : ℤ) * getInt v i.val := by rw [hmulD]
    rw [h1] at hsc
    refine Eq.trans ?_ hsc
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_ite, smul_zero]
    split_ifs
    · rw [← mul_zsmul]; congr 1; ring
    · rfl
  -- Now sum `evalInt (reduceInt r rows v) x` directly!
  have hred : evalInt (reduceInt r rows v) x =
      ∑ j : Fin r, if (rows.getD j.val none).isNone then
        ((D : ℤ) * getInt v j.val) • x j -
          ∑ i : Fin r, (match rows.getD i.val none with
            | none => (0 : ℤ)
            | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j.val)) • x j
      else 0 := by
    unfold evalInt reduceInt
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getInt, getD_map_range r _ 0 j.val j.isLt]
    unfold reduceIntEntry
    cases h : rows.getD j.val none with
    | some _ => simp
    | none =>
      simp only [Option.isNone_none, ite_true]
      rw [reduceIntEntry_go_eq r D rows v j.val r (le_refl r)]
      simp only [Fin.is_lt, ite_true, sub_zsmul, Finset.sum_smul]
      exact (sub_eq_add_neg _ _).symm
  rw [hred]
  -- Rewrite the LHS by swapping the double sum and cancelling via `hpiv_eq`:
  have hswap : (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ∑ i : Fin r, (match rows.getD i.val none with
          | none => (0 : ℤ)
          | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j.val)) • x j
      else 0) =
      ∑ i : Fin r, match rows.getD i.val none with
        | none => (0 : A₀)
        | some (di, ri) =>
            ∑ j : Fin r, if (rows.getD j.val none).isNone then
              (((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j.val)) • x j else 0 := by
    trans (∑ j : Fin r, ∑ i : Fin r,
      if (rows.getD j.val none).isNone then
        (match rows.getD i.val none with
         | none => (0 : ℤ)
         | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j.val)) • x j
      else 0)
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases rows.getD i.val none with
      | none => simp
      | some p => rfl
  have hsplit_lhs : (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ((D : ℤ) * getInt v j.val) • x j -
          ∑ i : Fin r, (match rows.getD i.val none with
            | none => (0 : ℤ)
            | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j.val)) • x j
      else 0) =
      (∑ j : Fin r, if (rows.getD j.val none).isNone then ((D : ℤ) * getInt v j.val) • x j else 0) -
      (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ∑ i : Fin r, (match rows.getD i.val none with
          | none => (0 : ℤ)
          | some (di, ri) => ((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j.val)) • x j
      else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit_lhs, hswap]
  have hpiv_sum : (∑ i : Fin r, match rows.getD i.val none with
        | none => (0 : A₀)
        | some (di, ri) =>
            ∑ j : Fin r, if (rows.getD j.val none).isNone then
              (((D / di : ℕ) : ℤ) * (getInt v i.val * getInt ri j.val)) • x j else 0) =
      -(∑ i : Fin r, if (rows.getD i.val none).isSome then (D : ℤ) • (getInt v i.val • x i) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : rows.getD i.val none with
    | none => simp
    | some p =>
      rcases p with ⟨di, ri⟩
      simp only [Option.isSome_some, ite_true]
      exact eq_neg_of_add_eq_zero_right (hpiv_eq i di ri h)
  rw [hpiv_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
  rw [← natCast_zsmul, evalInt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases rows.getD j.val none <;> simp [mul_zsmul]

/-! ### Reduction soundness on side 1 (Eisenstein integers) -/

private theorem reduceEisEntry_go_eq (r D : ℕ) (rows : List EisRow) (v : List Eis) (j : ℕ) :
    ∀ k ≤ r, ∀ acc : Eis,
      ((reduceEisEntry.go D rows v j k acc).1 =
        acc.1 - ∑ i : Fin r, if i.val < k then
          match rows.getD i.val none with
          | none => (0 : ℤ)
          | some (di, ri) => (eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j))).1
        else 0) ∧
      ((reduceEisEntry.go D rows v j k acc).2 =
        acc.2 - ∑ i : Fin r, if i.val < k then
          match rows.getD i.val none with
          | none => (0 : ℤ)
          | some (di, ri) => (eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j))).2
        else 0) := by
  intro k
  induction k with
  | zero =>
    intro _ acc
    simp [reduceEisEntry.go]
  | succ k ih =>
    intro hk acc
    unfold reduceEisEntry.go
    have hsplit : ∀ f : ℕ → ℤ,
        (∑ i : Fin r, if i.val < k + 1 then f i.val else 0) =
        (∑ i : Fin r, if i.val < k then f i.val else 0) + f k := by
      intro f
      have hterm : ∀ i : Fin r,
          (if i.val < k + 1 then f i.val else 0) =
          (if i.val < k then f i.val else 0) + (if i = ⟨k, by omega⟩ then f k else 0) := by
        intro i
        by_cases hik : i.val < k
        · have hne : i ≠ ⟨k, by omega⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          simp [hik, hne, show i.val < k + 1 by omega]
        · by_cases heq : i.val = k
          · have hieq : i = ⟨k, by omega⟩ := Fin.ext heq
            simp [hieq]
          · have hne : i ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
            simp [hik, hne, show ¬ (i.val < k + 1) by omega]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    cases hrow : rows.getD k none with
    | none =>
      dsimp only
      rcases ih (by omega) acc with ⟨h1, h2⟩
      constructor
      · rw [h1, hsplit (fun m => match rows.getD m none with
          | none => (0 : ℤ)
          | some (di, ri) => (eisScale (D / di) (eisMul (getEis v m) (getEis ri j))).1)]
        rw [hrow, add_zero]
      · rw [h2, hsplit (fun m => match rows.getD m none with
          | none => (0 : ℤ)
          | some (di, ri) => (eisScale (D / di) (eisMul (getEis v m) (getEis ri j))).2)]
        rw [hrow, add_zero]
    | some p =>
      rcases p with ⟨di, ri⟩
      dsimp only
      rcases ih (by omega) (eisSub acc (eisScale (D / di) (eisMul (getEis v k) (getEis ri j)))) with ⟨h1, h2⟩
      constructor
      · rw [h1, hsplit (fun m => match rows.getD m none with
          | none => (0 : ℤ)
          | some (di, ri) => (eisScale (D / di) (eisMul (getEis v m) (getEis ri j))).1)]
        simp only [eisSub, hrow]; ring
      · rw [h2, hsplit (fun m => match rows.getD m none with
          | none => (0 : ℤ)
          | some (di, ri) => (eisScale (D / di) (eisMul (getEis v m) (getEis ri j))).2)]
        simp only [eisSub, hrow]; ring

/-- Key identity on side 1: on `SatEisRows act₁ rows x`,
`evalEis act₁ (reduceEis r rows v) x = D • evalEis act₁ v x`. -/
theorem evalEis_reduceEis {r : ℕ} {A₁ : Type*} [AddCommGroup A₁] {act₁ : C3Action A₁}
    (hcyc : ∀ y : A₁, y + act₁.toFun y + act₁.toFun (act₁.toFun y) = 0)
    {mask : ℕ} {rows : List EisRow} (hval : validEisRows r mask rows = true)
    (v : List Eis) {x : Fin r → A₁} (hsat : SatEisRows act₁ rows x) :
    evalEis act₁ (reduceEis r rows v) x = (prodDenEis rows) • evalEis act₁ v x := by
  set D := prodDenEis rows
  have hval' := hval
  unfold validEisRows at hval'
  simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hval'
  rcases hval' with ⟨hrows_len, hrows_ok⟩
  have hpiv_eq : ∀ i : Fin r, ∀ di ri, rows.getD i.val none = some (di, ri) →
      D • eisAct act₁ (getEis v i.val).1 (getEis v i.val).2 (x i) +
        ∑ j : Fin r, (if (rows.getD j.val none).isNone then
          let t := eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j.val))
          eisAct act₁ t.1 t.2 (x j) else 0) = 0 := by
    intro i di ri hri
    have hri_ok := hrows_ok i.val i.isLt
    rw [hri] at hri_ok
    simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hri_ok
    have hdiag : getEis ri i.val = ((di : ℤ), 0) := hri_ok.1.2
    have hoff : ∀ j : Fin r, j ≠ i → (rows.getD j.val none).isSome → getEis ri j.val = eisZero := by
      intro j hne hsome
      have hj := hri_ok.2 j.val j.isLt
      have hne' : j.val ≠ i.val := Fin.val_ne_of_ne hne
      simp only [hne', ite_false] at hj
      cases h : rows.getD j.val none with
      | none => rw [h] at hsome; simp at hsome
      | some _ => rw [h] at hj; exact beq_iff_eq.1 hj
    have hev : evalEis act₁ ri x = 0 := hsat i di ri hri
    have hsplit_ri : evalEis act₁ ri x = di • x i +
        ∑ j : Fin r, if (rows.getD j.val none).isNone then
          eisAct act₁ (getEis ri j.val).1 (getEis ri j.val).2 (x j) else 0 := by
      unfold evalEis
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
      have hdiag_act : eisAct act₁ (di : ℤ) 0 (x i) = di • x i := by
        simp [eisAct]
      rw [hdiag_act]
      congr 1
      have hi_not_none : (rows.getD i.val none).isNone = false := by rw [hri]; rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi_not_none]
      simp only [Bool.false_eq_true, ite_false, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.1 hj).1
      cases h : rows.getD j.val none with
      | none => simp
      | some _ =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
        rw [hoff j hne (by rw [h]; rfl), eisZero, eisAct_zero_left]
    rw [hsplit_ri] at hev
    have hdvd : di ∣ D := prodDenEis_dvd rows i.val di ri hri
    have hmulD : (D / di) * di = D := Nat.div_mul_cancel hdvd
    -- Apply `(D / di) • eisAct act₁ (v[i].1) (v[i].2)` to `hev = 0`!
    have heis_sum : ∀ (S : Finset (Fin r)) (f : Fin r → A₁) (a b : ℤ),
        eisAct act₁ a b (∑ j ∈ S, f j) = ∑ j ∈ S, eisAct act₁ a b (f j) := by
      intro S f a b
      classical
      induction S using Finset.induction_on with
      | empty => simp [eisAct_map_zero]
      | insert k s hks ih =>
        rw [Finset.sum_insert hks, eisAct_map_add, ih, Finset.sum_insert hks]
    have hsc := congrArg (fun y => (D / di) • eisAct act₁ (getEis v i.val).1 (getEis v i.val).2 y) hev
    rw [eisAct_map_zero, smul_zero, eisAct_map_add, smul_add, heis_sum, Finset.smul_sum] at hsc
    have h1 : (D / di) • eisAct act₁ (getEis v i.val).1 (getEis v i.val).2 (di • x i) =
        D • eisAct act₁ (getEis v i.val).1 (getEis v i.val).2 (x i) := by
      have hcomm : eisAct act₁ (getEis v i.val).1 (getEis v i.val).2 (di • x i) =
          di • eisAct act₁ (getEis v i.val).1 (getEis v i.val).2 (x i) := by
        simp only [eisAct, map_nsmul, smul_add, smul_comm _ di]
      rw [hcomm, ← mul_nsmul', hmulD]
    rw [h1] at hsc
    refine Eq.trans ?_ hsc
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hnone : (rows.getD j.val none).isNone = true
    · simp only [hnone, ite_true]
      rw [eisAct_mul hcyc, eisAct_nsmul]
      rfl
    · rw [ite_eq_right_iff.2 (fun h => absurd h hnone),
          ite_eq_right_iff.2 (fun h => absurd h hnone), eisAct_map_zero, smul_zero]
  have heis_fin_sum : ∀ (S : Finset (Fin r)) (f : Fin r → ℤ) (g : Fin r → ℤ) (y : A₁),
      eisAct act₁ (∑ i ∈ S, f i) (∑ i ∈ S, g i) y = ∑ i ∈ S, eisAct act₁ (f i) (g i) y := by
    intro S f g y
    classical
    induction S using Finset.induction_on with
    | empty => simp [eisAct_zero_left]
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, Finset.sum_insert hks, eisAct_add, ih, Finset.sum_insert hks]
  have hred : evalEis act₁ (reduceEis r rows v) x =
      ∑ j : Fin r, if (rows.getD j.val none).isNone then
        D • eisAct act₁ (getEis v j.val).1 (getEis v j.val).2 (x j) -
          ∑ i : Fin r, match rows.getD i.val none with
            | none => (0 : A₁)
            | some (di, ri) =>
                let t := eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j.val))
                eisAct act₁ t.1 t.2 (x j)
      else 0 := by
    unfold evalEis reduceEis
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getEis, getD_map_range r _ eisZero j.val j.isLt]
    unfold reduceEisEntry
    cases h : rows.getD j.val none with
    | some _ => simp [eisZero, eisAct_zero_left]
    | none =>
      simp only [Option.isNone_none, ite_true]
      rcases reduceEisEntry_go_eq r D rows v j.val r (le_refl r) (eisScale D (getEis v j.val)) with ⟨h1, h2⟩
      rw [h1, h2]
      simp only [Fin.is_lt, ite_true]
      dsimp only [eisScale]
      rw [eisAct_sub, ← eisAct_nsmul, heis_fin_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases rows.getD i.val none with
      | none => simp [eisAct_zero_left]
      | some p => rfl
  rw [hred]
  have hswap : (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ∑ i : Fin r, match rows.getD i.val none with
          | none => (0 : A₁)
          | some (di, ri) =>
              let t := eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j.val))
              eisAct act₁ t.1 t.2 (x j)
      else 0) =
      ∑ i : Fin r, match rows.getD i.val none with
        | none => (0 : A₁)
        | some (di, ri) =>
            ∑ j : Fin r, if (rows.getD j.val none).isNone then
              let t := eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j.val))
              eisAct act₁ t.1 t.2 (x j) else 0 := by
    trans (∑ j : Fin r, ∑ i : Fin r,
      if (rows.getD j.val none).isNone then
        match rows.getD i.val none with
        | none => (0 : A₁)
        | some (di, ri) =>
            let t := eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j.val))
            eisAct act₁ t.1 t.2 (x j)
      else 0)
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases rows.getD i.val none with
      | none => simp
      | some p => rfl
  have hsplit_lhs : (∑ j : Fin r, if (rows.getD j.val none).isNone then
        D • eisAct act₁ (getEis v j.val).1 (getEis v j.val).2 (x j) -
          ∑ i : Fin r, match rows.getD i.val none with
            | none => (0 : A₁)
            | some (di, ri) =>
                let t := eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j.val))
                eisAct act₁ t.1 t.2 (x j)
      else 0) =
      (∑ j : Fin r, if (rows.getD j.val none).isNone then
        D • eisAct act₁ (getEis v j.val).1 (getEis v j.val).2 (x j) else 0) -
      (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ∑ i : Fin r, match rows.getD i.val none with
          | none => (0 : A₁)
          | some (di, ri) =>
              let t := eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j.val))
              eisAct act₁ t.1 t.2 (x j)
      else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit_lhs, hswap]
  have hpiv_sum : (∑ i : Fin r, match rows.getD i.val none with
        | none => (0 : A₁)
        | some (di, ri) =>
            ∑ j : Fin r, if (rows.getD j.val none).isNone then
              let t := eisScale (D / di) (eisMul (getEis v i.val) (getEis ri j.val))
              eisAct act₁ t.1 t.2 (x j) else 0) =
      -(∑ i : Fin r, if (rows.getD i.val none).isSome then
        D • eisAct act₁ (getEis v i.val).1 (getEis v i.val).2 (x i) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : rows.getD i.val none with
    | none => simp
    | some p =>
      rcases p with ⟨di, ri⟩
      simp only [Option.isSome_some, ite_true]
      exact eq_neg_of_add_eq_zero_right (hpiv_eq i di ri h)
  rw [hpiv_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
  rw [evalEis, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases rows.getD j.val none <;> simp

/-! ### Link-step soundness (`checkIntStep` and `checkEisStep`) -/

private theorem checkIntStep_sound {r mask : ℕ} {A₀ : Type*} [AddCommGroup A₀]
    (hmask : MaskInj A₀ mask)
    {rows rows' : List IntRow} (hval : validIntRows r mask rows = true)
    (hval' : validIntRows r mask rows' = true)
    {d : List ℤ} {x : Fin r → A₀}
    (hsat : SatIntRows rows x) (hd : evalInt d x = 0)
    (hstep : checkIntStep r mask rows d rows' ≠ 0) :
    SatIntRows rows' x ∧
    (checkIntStep r mask rows d rows' = 1 → countPivots rows' = countPivots rows) ∧
    (checkIntStep r mask rows d rows' = 2 → countPivots rows' = countPivots rows + 1) := by
  have hval_len : rows.length = r := by
    unfold validIntRows at hval; simp only [Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1
  have hval'_len : rows'.length = r := by
    unfold validIntRows at hval'; simp only [Bool.and_eq_true, beq_iff_eq] at hval'; exact hval'.1
  have hsmooth_rows : ∀ i di ri, rows.getD i none = some (di, ri) → isSmoothMask mask di = true := by
    intro i di ri h
    unfold validIntRows at hval
    simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hval
    have hi : i < r := by
      by_contra hge
      have hle : rows.length ≤ i := by rw [hval.1]; exact Nat.le_of_not_lt hge
      have hnone : rows.getD i none = none := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
      rw [hnone] at h; cases h
    have hok := hval.2 i hi
    rw [h] at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.1
  unfold checkIntStep at hstep ⊢
  set red := reduceInt r rows d
  cases hfind : firstNonzeroInt r red with
  | none =>
    simp only [hfind] at hstep ⊢
    by_cases heq : rows = rows'
    · subst heq; simp [hsat]
    · have hf : (rows == rows') = false := beq_false_of_ne heq
      simp [hf] at hstep
  | some p =>
    simp only [hfind] at hstep ⊢
    have hp_lt : p < r := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    cases hrowp : rows.getD p none with
    | some _ => rw [hrowp] at hstep; exact absurd rfl hstep
    | none =>
      cases hrowp' : rows'.getD p none with
      | none => rw [hrowp, hrowp'] at hstep; exact absurd rfl hstep
      | some pairNew =>
        rcases pairNew with ⟨dNew, rNew⟩
        rw [hrowp, hrowp'] at hstep
        dsimp only at hstep ⊢
        set u := getInt red p
        set nu := u.natAbs
        set sgn : ℤ := if u < 0 then -1 else 1
        by_cases hcond : (isSmoothMask mask nu && Nat.blt 0 dNew && (nu % dNew == 0)) = true
        · simp only [hcond, ite_true] at hstep ⊢
          set g := nu / dNew
          simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨hsmooth_nu, hdNew_pos⟩, hdvd_nu⟩
          have hok_both : (allLt r (fun j => (g : ℤ) * getInt rNew j == sgn * getInt red j) &&
              allLt r (fun i =>
                if i == p then true
                else match rows.getD i none, rows'.getD i none with
                     | none, none => true
                     | some (di, ri), some (di', ri') =>
                         if Nat.blt 0 di' && (dNew * di) % di' == 0 then
                           let gi := (dNew * di) / di'
                           let c := getInt ri p
                           allLt r (fun j =>
                             (gi : ℤ) * getInt ri' j == (dNew : ℤ) * getInt ri j - c * getInt rNew j)
                         else false
                     | _, _ => false)) = true := by
            by_contra hf
            have hf' : _ = false := Bool.eq_false_iff.2 hf
            simp only [hf', Bool.false_eq_true, ite_false] at hstep
            exact absurd rfl hstep
          simp only [hok_both, ite_true]
          simp only [Bool.and_eq_true, allLt_eq_true_iff, beq_iff_eq] at hok_both
          rcases hok_both with ⟨hokNew, hokOld⟩
          have hred_zero : evalInt red x = 0 := by
            rw [evalInt_reduceInt hval d hsat, hd, smul_zero]
          have hg_dvd : g ∣ nu := Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hdvd_nu)
          have hg_inj : MulInj A₀ g :=
            mulInj_of_dvd hg_dvd (mulInj_of_isSmoothMask hmask hsmooth_nu)
          have hdNew_inj : MulInj A₀ dNew :=
            mulInj_of_dvd (Nat.dvd_of_mod_eq_zero hdvd_nu) (mulInj_of_isSmoothMask hmask hsmooth_nu)
          have hrNew_zero : evalInt rNew x = 0 := by
            apply hg_inj
            rw [← natCast_zsmul, evalInt, Finset.smul_sum]
            have h1 : (∑ j : Fin r, (g : ℤ) • getInt rNew j.val • x j) =
                sgn • evalInt red x := by
              rw [evalInt, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_zsmul, ← mul_zsmul, hokNew j.val j.isLt]
            rw [h1, hred_zero, smul_zero]
          refine ⟨?_, fun h => by omega, fun _ => ?_⟩
          · intro i di' ri' hri'
            by_cases hip : i.val = p
            · rw [hip, hrowp'] at hri'
              cases hri'
              exact hrNew_zero
            · have hi_ok := hokOld i.val i.isLt
              simp only [hip, ite_false, hri'] at hi_ok
              cases hri : rows.getD i.val none with
              | none => rw [hri] at hi_ok; cases hi_ok
              | some pairOld =>
                rcases pairOld with ⟨di, ri⟩
                rw [hri] at hi_ok
                dsimp only at hi_ok
                by_cases hc : 0 < di' ∧ (dNew * di) % di' = 0
                · simp only [Nat.blt_eq, beq_iff_eq, hc, and_self, ite_true,
                    allLt_eq_true_iff] at hi_ok
                  have hgi_dvd : (dNew * di) / di' ∣ dNew * di :=
                    Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hc.2)
                  have hdi_inj : MulInj A₀ di :=
                    mulInj_of_isSmoothMask hmask (hsmooth_rows i.val di ri hri)
                  have hgi_inj : MulInj A₀ ((dNew * di) / di') :=
                    mulInj_of_dvd hgi_dvd (mulInj_mul hdNew_inj hdi_inj)
                  apply hgi_inj
                  rw [← natCast_zsmul, evalInt, Finset.smul_sum]
                  have hcomb : (∑ j : Fin r, (((dNew * di) / di' : ℕ) : ℤ) • getInt ri' j.val • x j) =
                      (dNew : ℤ) • evalInt ri x - getInt ri p • evalInt rNew x := by
                    rw [evalInt, evalInt, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← mul_zsmul, hi_ok j.val j.isLt, sub_zsmul, mul_zsmul, mul_zsmul, ← sub_eq_add_neg]
                  rw [hcomb, hsat i di ri hri, hrNew_zero, smul_zero, smul_zero, sub_self]
                · simp only [Nat.blt_eq, hc, ite_false] at hi_ok
                  cases hi_ok
          · rw [countPivots_eq_sum rows', countPivots_eq_sum rows]
            have hcast' : (∑ i : Fin rows'.length, if (rows'.getD i.val none).isSome then 1 else 0) =
                ∑ i : Fin r, if (rows'.getD i.val none).isSome then 1 else 0 := by
              subst hval'_len; rfl
            have hcast : (∑ i : Fin rows.length, if (rows.getD i.val none).isSome then 1 else 0) =
                ∑ i : Fin r, if (rows.getD i.val none).isSome then 1 else 0 := by
              subst hval_len; rfl
            rw [hcast', hcast]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp_lt⟩ : Fin r)),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp_lt⟩ : Fin r))]
            have hrest : (∑ i ∈ Finset.univ.erase (⟨p, hp_lt⟩ : Fin r),
                if (rows'.getD i.val none).isSome then 1 else 0) =
                ∑ i ∈ Finset.univ.erase (⟨p, hp_lt⟩ : Fin r),
                if (rows.getD i.val none).isSome then 1 else 0 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i.val ≠ p := Fin.val_ne_of_ne (Finset.mem_erase.1 hi).1
              have hi_ok := hokOld i.val i.isLt
              simp only [hne, ite_false] at hi_ok
              cases h1 : rows.getD i.val none <;> cases h2 : rows'.getD i.val none
              · rfl
              · rw [h1, h2] at hi_ok; cases hi_ok
              · rw [h1, h2] at hi_ok; cases hi_ok
              · rfl
            rw [hrest, hrowp, hrowp']
            simp [add_comm]
        · have hf : _ = false := Bool.eq_false_iff.2 hcond
          simp only [hf, Bool.false_eq_true, ite_false] at hstep
          exact absurd rfl hstep

private theorem checkEisStep_sound {r mask : ℕ} {A₁ : Type*} [AddCommGroup A₁]
    {act₁ : C3Action A₁} (hcyc : ∀ y : A₁, y + act₁.toFun y + act₁.toFun (act₁.toFun y) = 0)
    (hmask : MaskInj A₁ mask)
    {rows rows' : List EisRow} (hval : validEisRows r mask rows = true)
    (hval' : validEisRows r mask rows' = true)
    {d : List Eis} {x : Fin r → A₁}
    (hsat : SatEisRows act₁ rows x) (hd : evalEis act₁ d x = 0)
    (hstep : checkEisStep r mask rows d rows' ≠ 0) :
    SatEisRows act₁ rows' x ∧
    (checkEisStep r mask rows d rows' = 1 → countPivots rows' = countPivots rows) ∧
    (checkEisStep r mask rows d rows' = 2 → countPivots rows' = countPivots rows + 1) := by
  have hval_len : rows.length = r := by
    unfold validEisRows at hval; simp only [Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1
  have hval'_len : rows'.length = r := by
    unfold validEisRows at hval'; simp only [Bool.and_eq_true, beq_iff_eq] at hval'; exact hval'.1
  have hsmooth_rows : ∀ i di ri, rows.getD i none = some (di, ri) → isSmoothMask mask di = true := by
    intro i di ri h
    unfold validEisRows at hval
    simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hval
    have hi : i < r := by
      by_contra hge
      have hle : rows.length ≤ i := by rw [hval.1]; exact Nat.le_of_not_lt hge
      have hnone : rows.getD i none = none := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
      rw [hnone] at h; cases h
    have hok := hval.2 i hi
    rw [h] at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.1
  have heis_sum : ∀ (S : Finset (Fin r)) (f : Fin r → A₁) (a b : ℤ),
      eisAct act₁ a b (∑ j ∈ S, f j) = ∑ j ∈ S, eisAct act₁ a b (f j) := by
    intro S f a b
    classical
    induction S using Finset.induction_on with
    | empty => simp [eisAct_map_zero]
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, eisAct_map_add, ih, Finset.sum_insert hks]
  unfold checkEisStep at hstep ⊢
  set red := reduceEis r rows d
  cases hfind : firstNonzeroEis r red with
  | none =>
    simp only [hfind] at hstep ⊢
    by_cases heq : rows = rows'
    · subst heq; simp [hsat]
    · have hf : (rows == rows') = false := beq_false_of_ne heq
      simp [hf] at hstep
  | some p =>
    simp only [hfind] at hstep ⊢
    have hp_lt : p < r := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    cases hrowp : rows.getD p none with
    | some _ => rw [hrowp] at hstep; exact absurd rfl hstep
    | none =>
      cases hrowp' : rows'.getD p none with
      | none => rw [hrowp, hrowp'] at hstep; exact absurd rfl hstep
      | some pairNew =>
        rcases pairNew with ⟨dNew, rNew⟩
        rw [hrowp, hrowp'] at hstep
        dsimp only at hstep ⊢
        set u := getEis red p
        set nu := eisNorm u
        set cu := eisConj u
        by_cases hcond : (isSmoothMask mask nu && Nat.blt 0 dNew && (nu % dNew == 0)) = true
        · simp only [hcond, ite_true] at hstep ⊢
          set g := nu / dNew
          simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨hsmooth_nu, hdNew_pos⟩, hdvd_nu⟩
          have hok_both : (allLt r (fun j => eisScale g (getEis rNew j) == eisMul cu (getEis red j)) &&
              allLt r (fun i =>
                if i == p then true
                else match rows.getD i none, rows'.getD i none with
                     | none, none => true
                     | some (di, ri), some (di', ri') =>
                         if Nat.blt 0 di' && (dNew * di) % di' == 0 then
                           let gi := (dNew * di) / di'
                           let c := getEis ri p
                           allLt r (fun j =>
                             eisScale gi (getEis ri' j) ==
                               eisSub (eisScale dNew (getEis ri j)) (eisMul c (getEis rNew j)))
                         else false
                     | _, _ => false)) = true := by
            by_contra hf
            have hf' : _ = false := Bool.eq_false_iff.2 hf
            simp only [hf', Bool.false_eq_true, ite_false] at hstep
            exact absurd rfl hstep
          simp only [hok_both, ite_true]
          simp only [Bool.and_eq_true, allLt_eq_true_iff, beq_iff_eq] at hok_both
          rcases hok_both with ⟨hokNew, hokOld⟩
          have hred_zero : evalEis act₁ red x = 0 := by
            rw [evalEis_reduceEis hcyc hval d hsat, hd, smul_zero]
          have hg_dvd : g ∣ nu := Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hdvd_nu)
          have hg_inj : MulInj A₁ g :=
            mulInj_of_dvd hg_dvd (mulInj_of_isSmoothMask hmask hsmooth_nu)
          have hdNew_inj : MulInj A₁ dNew :=
            mulInj_of_dvd (Nat.dvd_of_mod_eq_zero hdvd_nu) (mulInj_of_isSmoothMask hmask hsmooth_nu)
          have hrNew_zero : evalEis act₁ rNew x = 0 := by
            apply hg_inj
            rw [evalEis, Finset.smul_sum]
            have h1 : (∑ j : Fin r, g • eisAct act₁ (getEis rNew j.val).1 (getEis rNew j.val).2 (x j)) =
                eisAct act₁ cu.1 cu.2 (evalEis act₁ red x) := by
              rw [evalEis, heis_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [eisAct_nsmul, eisAct_mul hcyc]
              have hEq := hokNew j.val j.isLt
              have h1' : ((g : ℤ) * (getEis rNew j.val).1) = (eisMul cu (getEis red j.val)).1 :=
                congrArg Prod.fst hEq
              have h2' : ((g : ℤ) * (getEis rNew j.val).2) = (eisMul cu (getEis red j.val)).2 :=
                congrArg Prod.snd hEq
              rw [h1', h2']
              rfl
            rw [h1, hred_zero, eisAct_map_zero]
          refine ⟨?_, fun h => by omega, fun _ => ?_⟩
          · intro i di' ri' hri'
            by_cases hip : i.val = p
            · rw [hip, hrowp'] at hri'
              cases hri'
              exact hrNew_zero
            · have hi_ok := hokOld i.val i.isLt
              simp only [hip, ite_false, hri'] at hi_ok
              cases hri : rows.getD i.val none with
              | none => rw [hri] at hi_ok; cases hi_ok
              | some pairOld =>
                rcases pairOld with ⟨di, ri⟩
                rw [hri] at hi_ok
                dsimp only at hi_ok
                by_cases hc : 0 < di' ∧ (dNew * di) % di' = 0
                · simp only [Nat.blt_eq, beq_iff_eq, hc, and_self, ite_true,
                    allLt_eq_true_iff] at hi_ok
                  have hgi_dvd : (dNew * di) / di' ∣ dNew * di :=
                    Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hc.2)
                  have hdi_inj : MulInj A₁ di :=
                    mulInj_of_isSmoothMask hmask (hsmooth_rows i.val di ri hri)
                  have hgi_inj : MulInj A₁ ((dNew * di) / di') :=
                    mulInj_of_dvd hgi_dvd (mulInj_mul hdNew_inj hdi_inj)
                  apply hgi_inj
                  rw [evalEis, Finset.smul_sum]
                  have hcomb : (∑ j : Fin r, ((dNew * di) / di') •
                        eisAct act₁ (getEis ri' j.val).1 (getEis ri' j.val).2 (x j)) =
                      dNew • evalEis act₁ ri x -
                        eisAct act₁ (getEis ri p).1 (getEis ri p).2 (evalEis act₁ rNew x) := by
                    rw [evalEis, evalEis, Finset.smul_sum, heis_sum, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [eisAct_nsmul, eisAct_nsmul, eisAct_mul hcyc, ← eisAct_sub]
                    have hEq := hi_ok j.val j.isLt
                    have h1' := congrArg Prod.fst hEq
                    have h2' := congrArg Prod.snd hEq
                    dsimp only [eisScale, eisSub, eisMul] at h1' h2'
                    rw [h1', h2']
                  rw [hcomb, hsat i di ri hri, hrNew_zero, smul_zero, eisAct_map_zero, sub_self]
                · simp only [Nat.blt_eq, hc, ite_false] at hi_ok
                  cases hi_ok
          · rw [countPivots_eq_sum rows', countPivots_eq_sum rows]
            have hcast' : (∑ i : Fin rows'.length, if (rows'.getD i.val none).isSome then 1 else 0) =
                ∑ i : Fin r, if (rows'.getD i.val none).isSome then 1 else 0 := by
              subst hval'_len; rfl
            have hcast : (∑ i : Fin rows.length, if (rows.getD i.val none).isSome then 1 else 0) =
                ∑ i : Fin r, if (rows.getD i.val none).isSome then 1 else 0 := by
              subst hval_len; rfl
            rw [hcast', hcast]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp_lt⟩ : Fin r)),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp_lt⟩ : Fin r))]
            have hrest : (∑ i ∈ Finset.univ.erase (⟨p, hp_lt⟩ : Fin r),
                if (rows'.getD i.val none).isSome then 1 else 0) =
                ∑ i ∈ Finset.univ.erase (⟨p, hp_lt⟩ : Fin r),
                if (rows.getD i.val none).isSome then 1 else 0 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i.val ≠ p := Fin.val_ne_of_ne (Finset.mem_erase.1 hi).1
              have hi_ok := hokOld i.val i.isLt
              simp only [hne, ite_false] at hi_ok
              cases h1 : rows.getD i.val none <;> cases h2 : rows'.getD i.val none
              · rfl
              · rw [h1, h2] at hi_ok; cases hi_ok
              · rw [h1, h2] at hi_ok; cases hi_ok
              · rfl
            rw [hrest, hrowp, hrowp']
            simp [add_comm]
        · have hf : _ = false := Bool.eq_false_iff.2 hcond
          simp only [hf, Bool.false_eq_true, ite_false] at hstep
          exact absurd rfl hstep

private theorem checkIntStep_ne_zero_iff (r mask : ℕ) (rows : List IntRow) (d : List ℤ)
    (rows' : List IntRow) :
    checkIntStep r mask rows d rows' ≠ 0 →
    checkIntStep r mask rows d rows' = 1 ∨ checkIntStep r mask rows d rows' = 2 := by
  unfold checkIntStep; dsimp only
  split
  · split_ifs <;> simp
  · split
    · split_ifs <;> simp
    · simp

private theorem checkEisStep_ne_zero_iff (r mask : ℕ) (rows : List EisRow) (d : List Eis)
    (rows' : List EisRow) :
    checkEisStep r mask rows d rows' ≠ 0 →
    checkEisStep r mask rows d rows' = 1 ∨ checkEisStep r mask rows d rows' = 2 := by
  unfold checkEisStep; dsimp only
  split
  · split_ifs <;> simp
  · split
    · split_ifs <;> simp
    · simp

/-! ### Relating `genWalkTrace` to the actual lifted walk on `A₀ × A₁` -/

private theorem genWalkTrace_getD (B : BaseKind) (q walkBits L : ℕ) :
    ∀ k ≤ L, (genWalkTrace B q walkBits L).getD k (0, 0, [], []) =
      let (e, f0, f1) := genWalkState B q walkBits k
      (walkVert walkBits k, e, f0, f1) := by
  have hgo : ∀ (fuel k : ℕ) (acc : List (ℕ × ℕ × List ℤ × List Eis)),
      acc.length = k + 1 →
      (∀ t ≤ k, acc.reverse.getD t (0, 0, [], []) =
        let (e, f0, f1) := genWalkState B q walkBits t
        (walkVert walkBits t, e, f0, f1)) →
      ∀ t ≤ k + fuel,
        (genWalkTraceGo B q walkBits fuel k (genWalkState B q walkBits k) acc).getD t (0, 0, [], []) =
          let (et, f0t, f1t) := genWalkState B q walkBits t
          (walkVert walkBits t, et, f0t, f1t) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k acc _ hacc t ht
      simpa [genWalkTraceGo] using hacc t ht
    | succ fuel ih =>
      intro k acc hlen hacc t ht
      unfold genWalkTraceGo
      dsimp only
      set st1 := genWalkState B q walkBits (k + 1)
      change (genWalkTraceGo B q walkBits fuel (k + 1) st1
        ((walkVert walkBits (k + 1), st1.1, st1.2.1, st1.2.2) :: acc)).getD t (0, 0, [], []) = _
      refine ih (k + 1) ((walkVert walkBits (k + 1), st1.1, st1.2.1, st1.2.2) :: acc)
        (by simp [hlen]) ?_ t (by omega)
      intro s hs
      rw [List.reverse_cons]
      by_cases hsk : s ≤ k
      · have hlt : s < acc.reverse.length := by simp [hlen]; omega
        rw [getD_eq_getElem_of_lt _ _ _ (by simp [hlen]; omega),
            List.getElem_append_left hlt,
            ← getD_eq_getElem_of_lt _ _ _ hlt]
        exact hacc s hsk
      · have hseq : s = k + 1 := by omega
        subst hseq
        rw [getD_eq_getElem_of_lt _ _ _ (by simp [hlen]),
            List.getElem_append_right (by simp [hlen])]
        simp [hlen, st1]
  intro k hk
  exact hgo L 0 [(walkVert walkBits 0, 0, List.replicate B.numChords 0, List.replicate B.numChords eisZero)]
    rfl (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0
      rfl) k (by omega)

private theorem genWalkState_len (B : BaseKind) (q walkBits : ℕ) (k : ℕ) :
    (genWalkState B q walkBits k).1 = walkExp B q walkBits k ∧
    (genWalkState B q walkBits k).2.1.length = B.numChords ∧
    (genWalkState B q walkBits k).2.2.length = B.numChords := by
  induction k with
  | zero => simp [genWalkState, walkExp]
  | succ k ih =>
    rcases ih with ⟨he, h0, h1⟩
    unfold genWalkState genWalkStep walkExp stepExp
    dsimp only
    rw [he]
    split_ifs
    · cases B.chordIdxOrdered (walkVert walkBits k) (walkVert walkBits (k + 1)) with
      | none => exact ⟨rfl, h0, h1⟩
      | some idx => exact ⟨rfl, by rw [length_addAtInt, h0], by rw [length_addAtEis, h1]⟩
    · cases B.chordIdxOrdered (walkVert walkBits (k + 1)) (walkVert walkBits k) with
      | none => exact ⟨rfl, h0, h1⟩
      | some idx => exact ⟨rfl, by rw [length_addAtInt, h0], by rw [length_subAtEis, h1]⟩

private theorem eisPow_act {A₁ : Type*} [AddCommGroup A₁] {act₁ : C3Action A₁}
    (hcyc : ∀ y : A₁, y + act₁.toFun y + act₁.toFun (act₁.toFun y) = 0)
    (e : ℕ) (he : e < 3) (y : A₁) :
    eisAct act₁ (eisPow e).1 (eisPow e).2 y = act₁.pow (e : ZMod 3) y := by
  interval_cases e
  · simp [eisPow, eisAct, C3Action.pow_zero]
  · simp [eisPow, eisAct, C3Action.pow_one]
  · simp only [eisPow, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
      eisAct, neg_smul, one_zsmul, Nat.cast_ofNat, C3Action.pow_two]
    have h := eq_neg_of_add_eq_zero_right (hcyc y)
    rw [h]; abel

/-- The lifted translation along `liftedGroup` on `A₀ × A₁` equals `(evalInt f0 a₀, evalEis act₁ f1 a₁)`. -/
private theorem liftedGroup_trans_gen (B : BaseKind)
    {A₀ A₁ : Type*} [AddCommGroup A₀] [AddCommGroup A₁]
    {act₁ : C3Action A₁}
    (hcyc : ∀ y : A₁, y + act₁.toFun y + act₁.toFun (act₁.toFun y) = 0)
    (q : ℕ) (a₀ : Fin B.numChords → A₀) (a₁ : Fin B.numChords → A₁)
    {walkPow walkBits : ℕ} (hvalid : walkValid B walkPow walkBits = true) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ walkPow),
      let g := liftedGroup B
        (fun i => (⟨(a₀ i, a₁ i), decodeQ B.numChords q i⟩ :
          SemidirectC3 ((C3Action.trivial A₀).prod act₁)))
        hvalid k hk
      let (_, f0, f1) := genWalkState B q walkBits k
      g.trans = (evalInt f0 a₀, evalEis act₁ f1 a₁) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only [liftedGroup, genWalkState]
    ext
    · simp [evalInt, getInt]
    · simp [evalEis, getEis, eisZero, eisAct_zero_left]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hlen := genWalkState_len B q walkBits k
    have hexp_k := liftedGroup_exp B ((C3Action.trivial A₀).prod act₁) q (fun i => (a₀ i, a₁ i))
      hvalid k (by omega)
    have hexp_lt : walkExp B q walkBits k < 3 := walkExp_lt B q walkBits k
    dsimp only [liftedGroup, genWalkState, genWalkStep, gaugedVoltage]
    rw [SemidirectC3.mul_trans, ih', hexp_k, hlen.1]
    split_ifs with hlt
    · cases h : B.chordIdxOrdered (walkVert walkBits k) (walkVert walkBits (k + 1)) with
      | none =>
        rw [chordIdxFin_eq_none h]
        simp [SemidirectC3.one_trans]
      | some idx =>
        rw [chordIdxFin_eq_some h]
        dsimp only
        have hidx_lt : idx < B.numChords := BaseKind.chordIdxOrdered_lt h
        ext
        · simp only [Prod.fst_add, C3Action.prod_pow, C3Action.trivial_pow]
          change evalInt (genWalkState B q walkBits k).2.1 a₀ + a₀ ⟨idx, hidx_lt⟩ =
            evalInt (addAtInt (genWalkState B q walkBits k).2.1 idx 1) a₀
          unfold evalInt
          have hterm : ∀ j : Fin B.numChords,
              getInt (addAtInt (genWalkState B q walkBits k).2.1 idx 1) j.val • a₀ j =
              getInt (genWalkState B q walkBits k).2.1 j.val • a₀ j +
                if j = ⟨idx, hidx_lt⟩ then a₀ j else 0 := by
            intro j
            rw [getInt_addAtInt _ idx 1 j.val (by rw [hlen.2.1]; exact hidx_lt)]
            by_cases hj : j = ⟨idx, hidx_lt⟩
            · subst hj; simp [add_zsmul]
            · have hne : j.val ≠ idx := Fin.val_ne_of_ne hj
              simp [hj, hne]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        · simp only [Prod.snd_add, C3Action.prod_pow]
          change evalEis act₁ (genWalkState B q walkBits k).2.2 a₁ +
              act₁.pow (walkExp B q walkBits k : ZMod 3) (a₁ ⟨idx, hidx_lt⟩) =
            evalEis act₁ (addAtEis (genWalkState B q walkBits k).2.2 idx (eisPow (walkExp B q walkBits k))) a₁
          unfold evalEis
          have hterm : ∀ j : Fin B.numChords,
              let c := getEis (addAtEis (genWalkState B q walkBits k).2.2 idx (eisPow (walkExp B q walkBits k))) j.val
              eisAct act₁ c.1 c.2 (a₁ j) =
              eisAct act₁ (getEis (genWalkState B q walkBits k).2.2 j.val).1
                          (getEis (genWalkState B q walkBits k).2.2 j.val).2 (a₁ j) +
                if j = ⟨idx, hidx_lt⟩ then act₁.pow (walkExp B q walkBits k : ZMod 3) (a₁ j) else 0 := by
            intro j
            dsimp only
            rw [getEis_addAtEis _ idx _ j.val (by rw [hlen.2.2]; exact hidx_lt)]
            by_cases hj : j = ⟨idx, hidx_lt⟩
            · subst hj
              simp only [ite_true, eisAdd, eisAct_add]
              rw [eisPow_act hcyc _ hexp_lt]
            · have hne : j.val ≠ idx := Fin.val_ne_of_ne hj
              simp [hj, hne]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
    · cases h : B.chordIdxOrdered (walkVert walkBits (k + 1)) (walkVert walkBits k) with
      | none =>
        rw [chordIdxFin_eq_none h]
        simp [SemidirectC3.one_trans]
      | some idx =>
        rw [chordIdxFin_eq_some h]
        dsimp only
        have hidx_lt : idx < B.numChords := BaseKind.chordIdxOrdered_lt h
        set en := (walkExp B q walkBits k + 3 - BaseKind.qDigit q idx) % 3
        have hen_lt : en < 3 := Nat.mod_lt _ (by omega)
        have hdig_lt : BaseKind.qDigit q idx < 3 := Nat.mod_lt _ (by omega)
        have hen_zmod : (walkExp B q walkBits k : ZMod 3) + -(decodeQ B.numChords q ⟨idx, hidx_lt⟩) =
            (en : ZMod 3) := by
          simp only [decodeQ]
          have hcast : en = (walkExp B q walkBits k + (3 - BaseKind.qDigit q idx)) % 3 := by
            dsimp only [en]; congr 1; omega
          rw [hcast, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omega)]
          have h3 : ((3 : ℕ) : ZMod 3) = 0 := rfl
          rw [h3, zero_sub]
        ext
        · simp only [Prod.fst_add, C3Action.prod_pow, C3Action.trivial_pow, SemidirectC3.inv_trans,
            Prod.fst_neg]
          change evalInt (genWalkState B q walkBits k).2.1 a₀ + -a₀ ⟨idx, hidx_lt⟩ =
            evalInt (addAtInt (genWalkState B q walkBits k).2.1 idx (-1)) a₀
          unfold evalInt
          have hterm : ∀ j : Fin B.numChords,
              getInt (addAtInt (genWalkState B q walkBits k).2.1 idx (-1)) j.val • a₀ j =
              getInt (genWalkState B q walkBits k).2.1 j.val • a₀ j +
                if j = ⟨idx, hidx_lt⟩ then -a₀ j else 0 := by
            intro j
            rw [getInt_addAtInt _ idx (-1) j.val (by rw [hlen.2.1]; exact hidx_lt)]
            by_cases hj : j = ⟨idx, hidx_lt⟩
            · subst hj; simp [add_zsmul]
            · have hne : j.val ≠ idx := Fin.val_ne_of_ne hj
              simp [hj, hne]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        · simp only [Prod.snd_add, C3Action.prod_pow, SemidirectC3.inv_trans, Prod.snd_neg]
          change evalEis act₁ (genWalkState B q walkBits k).2.2 a₁ +
              act₁.pow (walkExp B q walkBits k : ZMod 3)
                (-(act₁.pow (-(decodeQ B.numChords q ⟨idx, hidx_lt⟩)) (a₁ ⟨idx, hidx_lt⟩))) =
            evalEis act₁ (subAtEis (genWalkState B q walkBits k).2.2 idx (eisPow en)) a₁
          rw [map_neg, ← act₁.pow_add, hen_zmod]
          unfold evalEis
          have hterm : ∀ j : Fin B.numChords,
              let c := getEis (subAtEis (genWalkState B q walkBits k).2.2 idx (eisPow en)) j.val
              eisAct act₁ c.1 c.2 (a₁ j) =
              eisAct act₁ (getEis (genWalkState B q walkBits k).2.2 j.val).1
                          (getEis (genWalkState B q walkBits k).2.2 j.val).2 (a₁ j) +
                if j = ⟨idx, hidx_lt⟩ then -(act₁.pow (en : ZMod 3) (a₁ j)) else 0 := by
            intro j
            dsimp only
            rw [getEis_subAtEis _ idx _ j.val (by rw [hlen.2.2]; exact hidx_lt)]
            by_cases hj : j = ⟨idx, hidx_lt⟩
            · subst hj
              simp only [ite_true, eisSub, eisAct_sub]
              rw [eisPow_act hcyc _ hen_lt, sub_eq_add_neg]
            · have hne : j.val ≠ idx := Fin.val_ne_of_ne hj
              simp [hj, hne]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp

/-- Main soundness theorem for a per-`q` generic certificate (`checkGenCert`). -/
theorem checkGenCert_sound (B : BaseKind) {A : Type*} [AddCommGroup A] (act : C3Action A)
    (cert : GenCert)
    (hcheck : checkGenCert B cert = true)
    (h3 : MulBij A 3)
    (hmask : MaskInj A cert.mask)
    (hcanon : BaseKind.IsCanonicalQ B.numChords cert.q)
    (a : Fin B.numChords → A) :
    HasSmallDyadicCycle
      (voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)))
        (gaugedVoltage_symm B _)).Adj 32 := by
  -- Step 1: Embed `A ↪ A₀ × A₁` via `exists_split_of_mulBij_three`.
  obtain ⟨f, hf_inj, hconj⟩ := exists_split_of_mulBij_three act h3
  let A₀ := fixedSubgroup act
  let A₁ := compSubgroup act
  let act₁ : C3Action A₁ := compAction act
  have hcyc₁ : ∀ y : A₁, y + act₁.toFun y + act₁.toFun (act₁.toFun y) = 0 := fun y => by
    ext; exact y.2
  have hmask₀ : MaskInj A₀ cert.mask := maskInj_fixedSubgroup hmask
  have hmask₁ : MaskInj A₁ cert.mask := maskInj_compSubgroup hmask
  let actP : C3Action (A₀ × A₁) := (C3Action.trivial A₀).prod act₁
  let a' : Fin B.numChords → A₀ × A₁ := fun i => f.toAddMonoidHom (a i)
  -- Pull back from `A₀ × A₁` to `A` along `SemidirectC3.mapHom f`:
  refine hasSmallDyadicCycle_of_injective_hom (gaugedVoltage_symm B _)
    (SemidirectC3.mapHom f) (SemidirectC3.mapHom_injective f hf_inj) ?_ ?_
  · intro u v huv; rw [gaugedVoltage_symm B _ u v huv, map_inv]
  have hlift_emb :
      voltageLift B.graph
        (fun u v => SemidirectC3.mapHom f
          (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)) u v))
        (by intro u v huv; rw [gaugedVoltage_symm B _ u v huv, map_inv]) =
      voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a' i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actP)))
        (gaugedVoltage_symm B _) := by
    ext x y
    have hpt : ∀ u v : Fin B.numVerts,
        SemidirectC3.mapHom f
          (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)) u v) =
        gaugedVoltage B (fun i => (⟨a' i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actP)) u v := by
      intro u v
      unfold gaugedVoltage
      split_ifs
      · cases B.chordIdxFin u.val v.val with
        | none => exact map_one _
        | some i => rfl
      · cases B.chordIdxFin v.val u.val with
        | none => exact map_one _
        | some i => dsimp only; rw [map_inv]; rfl
    simp [voltageLift, hpt]
  rw [hlift_emb]
  -- Step 2: Apply root conjugation on `A₁` to kill the `A₁`-component of the first nonzero-exponent chord.
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : A₁, ∀ k, BaseKind.firstNonzeroDigit B.numChords cert.q = some k →
      (hk : k < B.numChords) →
      (a' ⟨k, hk⟩).2 + t₁ - act₁.toFun t₁ = 0 := by
    cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
    | none => exact ⟨0, fun _ h => by cases h⟩
    | some k =>
      have hk : k < B.numChords := List.mem_range.1 (List.mem_of_find?_eq_some hfd)
      obtain ⟨t₁, ht₁⟩ := hconj (a' ⟨k, hk⟩).2
      exact ⟨t₁, fun k' hk' _ => by cases hk'; exact ht₁⟩
  refine hasSmallDyadicCycle_of_gauged_conj B actP a' (decodeQ B.numChords cert.q) (0, t₁) ?_
  let a₀ : Fin B.numChords → A₀ := fun i => (a' i + (0, t₁) - actP.pow (decodeQ B.numChords cert.q i) (0, t₁)).1
  let a₁ : Fin B.numChords → A₁ := fun i => (a' i + (0, t₁) - actP.pow (decodeQ B.numChords cert.q i) (0, t₁)).2
  have ha_eq : ∀ i, a' i + (0, t₁) - actP.pow (decodeQ B.numChords cert.q i) (0, t₁) =
      (a₀ i, a₁ i) := fun _ => rfl
  simp_rw [ha_eq]
  -- Step 3: Unpack `hcheck` and instantiate `EGLinearC3.Certificate.sound`!
  unfold checkGenCert at hcheck
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, allLt_eq_true_iff] at hcheck
  rcases hcheck with ⟨hpos, ⟨hroot0, hroot1⟩, hnodes⟩
  have hnd_ok : ∀ s : Fin cert.nodes.length,
      checkGenNode B cert.q cert.mask cert.nodes (cert.nodes.getD s.val default) = true :=
    fun s => hnodes s.val s.isLt
  have hnd_valid : ∀ s : Fin cert.nodes.length,
      let nd := cert.nodes.getD s.val default
      validIntRows B.numChords cert.mask nd.rows0 = true ∧
      validEisRows B.numChords cert.mask nd.rows1 = true ∧
      walkValid B nd.walkPow nd.walkBits = true := by
    intro s
    have hs := hnd_ok s
    unfold checkGenNode at hs
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨⟨⟨hv0, hv1⟩, hwalk⟩, _⟩
    exact ⟨hv0, hv1, hwalk⟩
  let X := (Fin B.numChords → A₀) × (Fin B.numChords → A₁)
  let adj : X → (Fin B.numVerts × SemidirectC3 actP) → (Fin B.numVerts × SemidirectC3 actP) → Prop :=
    fun x => (voltageLift B.graph
      (gaugedVoltage B (fun i => (⟨(x.1 i, x.2 i), decodeQ B.numChords cert.q i⟩ : SemidirectC3 actP)))
      (gaugedVoltage_symm B _)).Adj
  let certObj : Certificate (I := Fin cert.nodes.length) adj 32 := {
    region := fun s x =>
      let nd := cert.nodes.getD s.val default
      SatIntRows nd.rows0 x.1 ∧ SatEisRows act₁ nd.rows1 x.2
    rank := fun s =>
      let nd := cert.nodes.getD s.val default
      2 * B.numChords - (countPivots nd.rows0 + countPivots nd.rows1)
    power := fun s => (cert.nodes.getD s.val default).walkPow
    vertex := fun s x k =>
      let nd := cert.nodes.getD s.val default
      liftedVert B
        (fun i => (⟨(x.1 i, x.2 i), decodeQ B.numChords cert.q i⟩ : SemidirectC3 actP))
        (hnd_valid s).2.2 k
    minPower := fun s => (walkValid_bounds (hnd_valid s).2.2).1
    maxLength := fun s => by
      have hle : (cert.nodes.getD s.val default).walkPow ≤ 5 := (walkValid_bounds (hnd_valid s).2.2).2.1
      calc 2 ^ (cert.nodes.getD s.val default).walkPow ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hle
        _ = 32 := rfl
    closes := fun s x ⟨hsat0, hsat1⟩ => by
      have hs := hnd_ok s
      unfold checkGenNode at hs
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hs
      rcases hs with ⟨_, ⟨⟨heL_raw, hred0_raw⟩, hred1_raw⟩, _⟩
      set nd := cert.nodes.getD s.val default
      set L := walkLen nd.walkPow
      have hL : L = 2 ^ nd.walkPow := walkLen_eq_pow nd.walkPow
      have htr := genWalkTrace_getD B cert.q nd.walkBits L L (le_refl L)
      have heL : (genWalkTrace B cert.q nd.walkBits L).getD L (0, 0, [], []) =
          (walkVert nd.walkBits L, (genWalkState B cert.q nd.walkBits L).1,
           (genWalkState B cert.q nd.walkBits L).2.1,
           (genWalkState B cert.q nd.walkBits L).2.2) := htr
      have heL_zero : (genWalkState B cert.q nd.walkBits L).1 = 0 := by
        simpa only [nd, L, heL] using heL_raw
      have hred0_none : firstNonzeroInt B.numChords (reduceInt B.numChords nd.rows0
          (genWalkState B cert.q nd.walkBits L).2.1) = none := by
        simpa only [nd, L, heL] using hred0_raw
      have hred1_none : firstNonzeroEis B.numChords (reduceEis B.numChords nd.rows1
          (genWalkState B cert.q nd.walkBits L).2.2) = none := by
        simpa only [nd, L, heL] using hred1_raw
      refine liftedVert_closes B _ (hnd_valid s).2.2 ?_
      apply SemidirectC3.ext
      · -- `trans = (0, 0)`
        rw [liftedGroup_trans_gen B hcyc₁ cert.q x.1 x.2 (hnd_valid s).2.2 (2 ^ nd.walkPow) (le_refl _)]
        dsimp only [nd]
        rw [← hL]
        apply Prod.ext
        · -- Side 0: `evalInt f0L x.1 = 0`
          have hprod_inj : MulInj A₀ (prodDenInt nd.rows0) := by
            refine prodDenInt_mulInj hmask₀ nd.rows0 (fun i di ri h => ?_)
            have hv0 := (hnd_valid s).1
            unfold validIntRows at hv0
            simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hv0
            have hi : i < B.numChords := by
              by_contra hge
              have hle : nd.rows0.length ≤ i := by rw [hv0.1]; exact Nat.le_of_not_lt hge
              have hnone : nd.rows0.getD i none = none := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
              rw [hnone] at h; cases h
            have hok := hv0.2 i hi; rw [h] at hok
            simp only [Bool.and_eq_true] at hok; exact hok.1.1.1
          apply hprod_inj
          rw [← evalInt_reduceInt (hnd_valid s).1 _ hsat0]
          unfold evalInt
          refine Finset.sum_eq_zero fun j _ => ?_
          have hzj : getInt (reduceInt B.numChords nd.rows0 (genWalkState B cert.q nd.walkBits L).2.1) j.val = 0 := by
            have := List.find?_eq_none.1 hred0_none j.val (List.mem_range.2 j.isLt)
            simpa using this
          rw [hzj, zero_smul]
        · -- Side 1: `evalEis act₁ f1L x.2 = 0`
          have hprod_inj : MulInj A₁ (prodDenEis nd.rows1) := by
            refine prodDenEis_mulInj hmask₁ nd.rows1 (fun i di ri h => ?_)
            have hv1 := (hnd_valid s).2.1
            unfold validEisRows at hv1
            simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hv1
            have hi : i < B.numChords := by
              by_contra hge
              have hle : nd.rows1.length ≤ i := by rw [hv1.1]; exact Nat.le_of_not_lt hge
              have hnone : nd.rows1.getD i none = none := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
              rw [hnone] at h; cases h
            have hok := hv1.2 i hi; rw [h] at hok
            simp only [Bool.and_eq_true] at hok; exact hok.1.1.1
          apply hprod_inj
          rw [← evalEis_reduceEis hcyc₁ (hnd_valid s).2.1 _ hsat1]
          unfold evalEis
          refine Finset.sum_eq_zero fun j _ => ?_
          have hzj : getEis (reduceEis B.numChords nd.rows1 (genWalkState B cert.q nd.walkBits L).2.2) j.val = eisZero := by
            have := List.find?_eq_none.1 hred1_none j.val (List.mem_range.2 j.isLt)
            simpa using this
          rw [hzj, eisZero, eisAct_zero_left]
      · -- `exp = 0`
        rw [liftedGroup_exp B actP cert.q _ (hnd_valid s).2.2 (2 ^ nd.walkPow) (le_refl _)]
        dsimp only [nd]
        rw [← hL, ← (genWalkState_len B cert.q nd.walkBits L).1, heL_zero]
        rfl
    collision := fun s x ⟨hsat0, hsat1⟩ i j hne hcol => by
      -- WLOG `j.val < i.val` (swap if `i.val < j.val`).
      have hord : (j.val < i.val ∧
            liftedVert B (fun k => (⟨(x.1 k, x.2 k), decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
              (hnd_valid s).2.2 i =
            liftedVert B (fun k => (⟨(x.1 k, x.2 k), decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
              (hnd_valid s).2.2 j) ∨
          (i.val < j.val ∧
            liftedVert B (fun k => (⟨(x.1 k, x.2 k), decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
              (hnd_valid s).2.2 j =
            liftedVert B (fun k => (⟨(x.1 k, x.2 k), decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
              (hnd_valid s).2.2 i) := by
        have hvne : i.val ≠ j.val := Fin.val_ne_of_ne hne
        by_cases hji : j.val < i.val
        · exact Or.inl ⟨hji, hcol⟩
        · exact Or.inr ⟨by omega, hcol.symm⟩
      -- Handle both symmetrically by factoring out a single `j' < i'` proof!
      suffices hmain : ∀ (i' j' : Fin (2 ^ (cert.nodes.getD s.val default).walkPow)),
          j'.val < i'.val →
          liftedVert B (fun k => (⟨(x.1 k, x.2 k), decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
            (hnd_valid s).2.2 i' =
          liftedVert B (fun k => (⟨(x.1 k, x.2 k), decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
            (hnd_valid s).2.2 j' →
          ∃ t : Fin cert.nodes.length,
            (2 * B.numChords - (countPivots (cert.nodes.getD t.val default).rows0 +
              countPivots (cert.nodes.getD t.val default).rows1)) <
            (2 * B.numChords - (countPivots (cert.nodes.getD s.val default).rows0 +
              countPivots (cert.nodes.getD s.val default).rows1)) ∧
            SatIntRows (cert.nodes.getD t.val default).rows0 x.1 ∧
            SatEisRows act₁ (cert.nodes.getD t.val default).rows1 x.2 by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hmain i j h1 h2
        · exact hmain j i h1 h2
      intro i' j' hji hEq
      let nd := cert.nodes.getD s.val default
      let L := walkLen nd.walkPow
      have hL : L = 2 ^ nd.walkPow := walkLen_eq_pow nd.walkPow
      have hi'_L : i'.val < L := by rw [hL]; exact i'.isLt
      have hj'_L : j'.val < L := by rw [hL]; exact j'.isLt
      have hv_eq : walkVert nd.walkBits i'.val = walkVert nd.walkBits j'.val :=
        congrArg (fun p => p.1.val) hEq
      have hg_eq : liftedGroup B _ (hnd_valid s).2.2 i'.val (Nat.le_of_lt i'.isLt) =
          liftedGroup B _ (hnd_valid s).2.2 j'.val (Nat.le_of_lt j'.isLt) :=
        congrArg Prod.snd hEq
      have he_eq : walkExp B cert.q nd.walkBits i'.val = walkExp B cert.q nd.walkBits j'.val := by
        apply walkExp_eq_of_zmod_eq B cert.q nd.walkBits
        rw [← liftedGroup_exp B actP cert.q _ (hnd_valid s).2.2 i'.val (Nat.le_of_lt i'.isLt),
            ← liftedGroup_exp B actP cert.q _ (hnd_valid s).2.2 j'.val (Nat.le_of_lt j'.isLt),
            hg_eq]
      have ht_eq := congrArg SemidirectC3.trans hg_eq
      rw [liftedGroup_trans_gen B hcyc₁ cert.q x.1 x.2 (hnd_valid s).2.2 i'.val (Nat.le_of_lt i'.isLt),
          liftedGroup_trans_gen B hcyc₁ cert.q x.1 x.2 (hnd_valid s).2.2 j'.val (Nat.le_of_lt j'.isLt)] at ht_eq
      have hd0 : evalInt (subVecInt B.numChords
          (genWalkState B cert.q nd.walkBits i'.val).2.1
          (genWalkState B cert.q nd.walkBits j'.val).2.1) x.1 = 0 := by
        unfold evalInt subVecInt
        have hsub : (∑ k : Fin B.numChords,
            getInt ((List.range B.numChords).map (fun m =>
              getInt (genWalkState B cert.q nd.walkBits i'.val).2.1 m -
              getInt (genWalkState B cert.q nd.walkBits j'.val).2.1 m)) k.val • x.1 k) =
            evalInt (genWalkState B cert.q nd.walkBits i'.val).2.1 x.1 -
            evalInt (genWalkState B cert.q nd.walkBits j'.val).2.1 x.1 := by
          unfold evalInt
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [getInt, getD_map_range B.numChords _ 0 k.val k.isLt, sub_zsmul, ← sub_eq_add_neg]
        rw [hsub]
        exact sub_eq_zero.2 (congrArg Prod.fst ht_eq)
      have hd1 : evalEis act₁ (subVecEis B.numChords
          (genWalkState B cert.q nd.walkBits i'.val).2.2
          (genWalkState B cert.q nd.walkBits j'.val).2.2) x.2 = 0 := by
        unfold evalEis subVecEis
        have hsub : (∑ k : Fin B.numChords,
            let c := getEis ((List.range B.numChords).map (fun m =>
              eisSub (getEis (genWalkState B cert.q nd.walkBits i'.val).2.2 m)
                     (getEis (genWalkState B cert.q nd.walkBits j'.val).2.2 m))) k.val
            eisAct act₁ c.1 c.2 (x.2 k)) =
            evalEis act₁ (genWalkState B cert.q nd.walkBits i'.val).2.2 x.2 -
            evalEis act₁ (genWalkState B cert.q nd.walkBits j'.val).2.2 x.2 := by
          unfold evalEis
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [getEis, getD_map_range B.numChords _ eisZero k.val k.isLt, eisSub, eisAct_sub]
        rw [hsub]
        exact sub_eq_zero.2 (congrArg Prod.snd ht_eq)
      -- Extract the checked link from `checkGenNode`:
      have hs := hnd_ok s
      unfold checkGenNode at hs
      simp only [Bool.and_eq_true] at hs
      rcases hs with ⟨_, _, hpairs⟩
      have hpair := (allLt_eq_true_iff _ _).1 ((allLt_eq_true_iff _ _).1 hpairs i'.val hi'_L) j'.val hji
      have htri := genWalkTrace_getD B cert.q nd.walkBits L i'.val (by omega)
      have htrj := genWalkTrace_getD B cert.q nd.walkBits L j'.val (by omega)
      rw [htri, htrj] at hpair
      rw [(genWalkState_len B cert.q nd.walkBits i'.val).1,
          (genWalkState_len B cert.q nd.walkBits j'.val).1, hv_eq, he_eq] at hpair
      simp only [beq_self_eq_true] at hpair
      cases hlk : findLink nd.links i'.val j'.val with
      | none => rw [hlk] at hpair; simp at hpair
      | some childIdx =>
        rw [hlk] at hpair
        by_cases hlt_ch : childIdx < cert.nodes.length
        · have hblt : Nat.blt childIdx cert.nodes.length = true := Nat.blt_eq.mpr hlt_ch
          simp only [hblt, ite_true] at hpair
          have hpair' :
              (checkIntStep B.numChords cert.mask nd.rows0
                  (subVecInt B.numChords (genWalkState B cert.q nd.walkBits i'.val).2.1
                    (genWalkState B cert.q nd.walkBits j'.val).2.1)
                  (cert.nodes.getD childIdx default).rows0 != 0 &&
               checkEisStep B.numChords cert.mask nd.rows1
                  (subVecEis B.numChords (genWalkState B cert.q nd.walkBits i'.val).2.2
                    (genWalkState B cert.q nd.walkBits j'.val).2.2)
                  (cert.nodes.getD childIdx default).rows1 != 0 &&
               (checkIntStep B.numChords cert.mask nd.rows0
                  (subVecInt B.numChords (genWalkState B cert.q nd.walkBits i'.val).2.1
                    (genWalkState B cert.q nd.walkBits j'.val).2.1)
                  (cert.nodes.getD childIdx default).rows0 == 2 ||
                checkEisStep B.numChords cert.mask nd.rows1
                  (subVecEis B.numChords (genWalkState B cert.q nd.walkBits i'.val).2.2
                    (genWalkState B cert.q nd.walkBits j'.val).2.2)
                  (cert.nodes.getD childIdx default).rows1 == 2)) = true := by
            simpa [nd] using hpair
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hpair'
          rcases hpair' with ⟨⟨hs0_ne, hs1_ne⟩, hs0_or_s1⟩
          let t : Fin cert.nodes.length := ⟨childIdx, hlt_ch⟩
          have hst0 := checkIntStep_sound hmask₀ (hnd_valid s).1 (hnd_valid t).1 hsat0 hd0 hs0_ne
          have hst1 := checkEisStep_sound hcyc₁ hmask₁ (hnd_valid s).2.1 (hnd_valid t).2.1 hsat1 hd1 hs1_ne
          have hch_len0 : (cert.nodes.getD t.val default).rows0.length = B.numChords := by
            have hv := (hnd_valid t).1; unfold validIntRows at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
          have hch_len1 : (cert.nodes.getD t.val default).rows1.length = B.numChords := by
            have hv := (hnd_valid t).2.1; unfold validEisRows at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
          have hbd0 : countPivots (cert.nodes.getD t.val default).rows0 ≤ B.numChords :=
            hch_len0 ▸ countPivots_le_length _
          have hbd1 : countPivots (cert.nodes.getD t.val default).rows1 ≤ B.numChords :=
            hch_len1 ▸ countPivots_le_length _
          have hs0_cases := checkIntStep_ne_zero_iff B.numChords cert.mask nd.rows0
            (subVecInt B.numChords (genWalkState B cert.q nd.walkBits i'.val).2.1
              (genWalkState B cert.q nd.walkBits j'.val).2.1)
            (cert.nodes.getD t.val default).rows0 hs0_ne
          have hs1_cases := checkEisStep_ne_zero_iff B.numChords cert.mask nd.rows1
            (subVecEis B.numChords (genWalkState B cert.q nd.walkBits i'.val).2.2
              (genWalkState B cert.q nd.walkBits j'.val).2.2)
            (cert.nodes.getD t.val default).rows1 hs1_ne
          have hpiv_gt : countPivots (cert.nodes.getD s.val default).rows0 +
              countPivots (cert.nodes.getD s.val default).rows1 <
              countPivots (cert.nodes.getD t.val default).rows0 +
              countPivots (cert.nodes.getD t.val default).rows1 := by
            rcases hs0_cases with h01 | h02 <;> rcases hs1_cases with h11 | h12
            · rcases hs0_or_s1 with hc | hc
              · rw [h01] at hc; cases hc
              · rw [h11] at hc; cases hc
            · rw [hst0.2.1 h01, hst1.2.2 h12]; omega
            · rw [hst0.2.2 h02, hst1.2.1 h11]; omega
            · rw [hst0.2.2 h02, hst1.2.2 h12]; omega
          exact ⟨t, by omega, hst0.1, hst1.1⟩
        · have hblt : Nat.blt childIdx cert.nodes.length = false := by
            rw [Bool.eq_false_iff]; exact fun h => hlt_ch (Nat.blt_eq.mp h)
          simp [hblt] at hpair
  }
  -- Step 4: Show `(a₀, a₁)` lies in root region `0` and apply `certObj.sound`!
  refine certObj.sound ⟨0, hpos⟩ (a₀, a₁) ⟨?_, ?_⟩
  · -- Root side 0: `initRows0` is all `none`
    intro i di ri h
    rw [hroot0] at h
    unfold initRows0 at h
    have : (List.replicate B.numChords (none : IntRow)).getD i.val none = none := by
      rw [getD_eq_getElem_of_lt _ _ _ (by simp [i.isLt]), List.getElem_replicate]
    rw [this] at h; cases h
  · -- Root side 1: `initRows1` is empty or pins the first nonzero-exponent coordinate to `0`!
    intro i di ri h
    rw [hroot1] at h
    unfold initRows1 at h
    cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
    | none =>
      rw [hfd] at h
      have : (List.replicate B.numChords (none : EisRow)).getD i.val none = none := by
        rw [getD_eq_getElem_of_lt _ _ _ (by simp [i.isLt]), List.getElem_replicate]
      rw [this] at h; cases h
    | some k =>
      rw [hfd] at h
      rw [getD_map_range B.numChords _ none i.val i.isLt] at h
      by_cases hik : i.val = k
      · simp only [hik, beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        unfold evalEis unitEisVec
        have hterm : ∀ j : Fin B.numChords,
            let c := getEis ((List.range B.numChords).map (fun m => if m == k then eisOne else eisZero)) j.val
            eisAct act₁ c.1 c.2 (a₁ j) = if j = i then a₁ i else 0 := by
          intro j
          dsimp only
          rw [getEis, getD_map_range B.numChords _ eisZero j.val j.isLt]
          by_cases hji : j = i
          · subst hji; simp [hik, eisOne, eisAct_one]
          · have hne : j.val ≠ k := by rw [← hik]; exact Fin.val_ne_of_ne hji
            have hbeq : (j.val == k) = false := beq_false_of_ne hne
            simp [hji, hbeq, eisZero, eisAct_zero_left]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        -- Now prove `a₁ i = 0` from `ht₁` and `hcanon`!
        have hqdig : BaseKind.qDigit cert.q k = 1 := hcanon.2 k hfd
        have hdec_i : decodeQ B.numChords cert.q i = 1 := by
          unfold decodeQ
          rw [hik, hqdig]
          rfl
        have hk_lt : k < B.numChords := hik ▸ i.isLt
        have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik
        have hzero := ht₁ k hfd hk_lt
        dsimp only [a₁]
        rw [hdec_i, hi_eq]
        simpa [actP, C3Action.prod_pow, C3Action.pow_one, C3Action.prod] using hzero
      · have hbeq : (i.val == k) = false := beq_false_of_ne hik
        simp [hbeq] at h

end Soundness

end EGLinearC3
