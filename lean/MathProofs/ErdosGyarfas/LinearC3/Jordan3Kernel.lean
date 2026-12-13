import MathProofs.ErdosGyarfas.LinearC3.FpKernel

/-!
# Characteristic `3` Jordan-3 certificate kernel (`Jordan3Kernel`)

Verifies per-quotient-vector flat-table collision certificates for characteristic `3`
using `exists_jordan3_embedding` (embedding any `3`-torsion `C₃`-module into the
regular `3 × 3` Jordan block `J₃(x, y, z) = (x + y, y + z, z)` on `A³`).

Instead of chaining `restrictMod3` three times on intermediate tables, each collision link
carries the `1`–`3` new pivot witnesses `(p, c0, c1, c2)` and verifies directly in `O(d²)`
against `nd.rows` and `ch.rows` using `evalFp_reduceFp`.
-/

namespace EGLinearC3

/-! ## Computable Jordan-3 walk tracer and direct `O(d²)` step checker -/

def addJ3Step (sign e idx : ℕ) (f0 f1 f2 : List ℕ) : List ℕ × List ℕ × List ℕ :=
  let b := 3 * idx
  if e == 0 then
    (addAtFp 3 f0 b sign,
     addAtFp 3 f1 (b + 1) sign,
     addAtFp 3 f2 (b + 2) sign)
  else if e == 1 then
    (addAtFp 3 (addAtFp 3 f0 b sign) (b + 1) sign,
     addAtFp 3 (addAtFp 3 f1 (b + 1) sign) (b + 2) sign,
     addAtFp 3 f2 (b + 2) sign)
  else
    (addAtFp 3 (addAtFp 3 (addAtFp 3 f0 b sign) (b + 1) (2 * sign)) (b + 2) sign,
     addAtFp 3 (addAtFp 3 f1 (b + 1) sign) (b + 2) (2 * sign),
     addAtFp 3 f2 (b + 2) sign)

def j3WalkStep (B : BaseKind) (q walkBits k : ℕ)
    (st : ℕ × List ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List ℕ × List ℕ :=
  let (e, f0, f1, f2) := st
  let u := walkVert walkBits k
  let v := walkVert walkBits (k + 1)
  if u < v then
    match B.chordIdxOrdered u v with
    | some idx =>
        let (f0', f1', f2') := addJ3Step 1 e idx f0 f1 f2
        ((e + BaseKind.qDigit q idx) % 3, f0', f1', f2')
    | none => (e, f0, f1, f2)
  else
    match B.chordIdxOrdered v u with
    | some idx =>
        let e' := (e + 3 - BaseKind.qDigit q idx) % 3
        let (f0', f1', f2') := addJ3Step 2 e' idx f0 f1 f2
        (e', f0', f1', f2')
    | none => (e, f0, f1, f2)

def j3WalkState (B : BaseKind) (q walkBits : ℕ) : ℕ → ℕ × List ℕ × List ℕ × List ℕ
  | 0 =>
      let z := List.replicate (3 * B.numChords) 0
      (0, z, z, z)
  | k + 1 => j3WalkStep B q walkBits k (j3WalkState B q walkBits k)

def j3WalkTraceGo (B : BaseKind) (q walkBits : ℕ) :
    ℕ → ℕ → ℕ × List ℕ × List ℕ × List ℕ →
      List (ℕ × ℕ × List ℕ × List ℕ × List ℕ) →
      List (ℕ × ℕ × List ℕ × List ℕ × List ℕ)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, k, st, acc =>
      let st' := j3WalkStep B q walkBits k st
      j3WalkTraceGo B q walkBits fuel (k + 1) st'
        ((walkVert walkBits (k + 1), st'.1, st'.2.1, st'.2.2.1, st'.2.2.2) :: acc)

def j3WalkTrace (B : BaseKind) (q walkBits L : ℕ) :
    List (ℕ × ℕ × List ℕ × List ℕ × List ℕ) :=
  let z := List.replicate (3 * B.numChords) 0
  j3WalkTraceGo B q walkBits L 0 (0, z, z, z) [(walkVert walkBits 0, 0, z, z, z)]

def initJordanRows (r q : ℕ) : List FpRow :=
  let d := 3 * r
  match BaseKind.firstNonzeroDigit r q with
  | none => List.replicate d none
  | some k =>
      (List.range d).map (fun i =>
        if i == 3 * k then some (unitFpVec d (3 * k))
        else if i == 3 * k + 1 then some (unitFpVec d (3 * k + 1))
        else none)

/-- Look up `(childIdx, pivs)` for collision pair `(i, j)` in a Jordan-3 link list,
where `key = i + 32 * (j + 32 * childIdx)` and each `e ∈ pivs` encodes
`p + 16 * (c0 + 4 * (c1 + 4 * c2))`. -/
def findJ3Link : List (ℕ × List ℕ) → ℕ → ℕ → Option (ℕ × List ℕ)
  | [], _, _ => none
  | (key, pivs) :: rest, i, j =>
      if key % 32 == i && (key / 32) % 32 == j then some (key / 1024, pivs)
      else findJ3Link rest i j

/-- Linear combination `(c0 * d0 + c1 * d1 + c2 * d2) mod 3`. -/
def linComb3 (d c0 c1 c2 : ℕ) (d0 d1 d2 : List ℕ) : List ℕ :=
  (List.range d).map (fun j => (c0 * getFp d0 j + c1 * getFp d1 j + c2 * getFp d2 j) % 3)

/-- Sum `∑_{e ∈ pivs} ri[p] * rows'[p][j]` for verifying old pivot updates. -/
def sumNewEntry (ri : List ℕ) (rows' : List FpRow) (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: rest =>
      let p := e % 16
      match rows'.getD p none with
      | none => sumNewEntry ri rows' j rest
      | some rp => getFp ri p * getFp rp j + sumNewEntry ri rows' j rest

/-- Direct `O(d²)` verifier for a Jordan-3 multi-pivot collision transition. -/
def checkJ3Step (d : ℕ) (rows : List FpRow) (d0 d1 d2 : List ℕ)
    (rows' : List FpRow) (pivs : List ℕ) : Bool :=
  Nat.blt 0 pivs.length &&
  pivs.all (fun e =>
    let p := e % 16
    let c0 := (e / 16) % 4
    let c1 := (e / 64) % 4
    let c2 := (e / 256) % 4
    Nat.blt p d &&
    match rows.getD p none, rows'.getD p none with
    | none, some rNew =>
        let comb := linComb3 d c0 c1 c2 d0 d1 d2
        allLt d (fun j => reduceFpEntry 3 d rows comb j == getFp rNew j)
    | _, _ => false) &&
  allLt d (fun i =>
    match rows.getD i none, rows'.getD i none with
    | none, none => true
    | none, some _ => pivs.any (fun e => e % 16 == i)
    | some ri, some ri' =>
        allLt d (fun j => (getFp ri' j + sumNewEntry ri rows' j pivs) % 3 == getFp ri j % 3)
    | some _, none => false)

structure Jordan3Node where
  walkPow : ℕ
  walkBits : ℕ
  rows : List FpRow
  links : List (ℕ × List ℕ)

instance : Inhabited Jordan3Node := ⟨⟨2, 0, [], []⟩⟩

structure Jordan3Cert where
  q : ℕ
  nodes : List Jordan3Node

def checkJordan3Node (B : BaseKind) (q : ℕ) (nodes : List Jordan3Node) (nd : Jordan3Node) : Bool :=
  let d := 3 * B.numChords
  let L := walkLen nd.walkPow
  validFpRows d nd.rows &&
  walkValid B nd.walkPow nd.walkBits &&
  let tr := j3WalkTrace B q nd.walkBits L
  let (_, eL, f0L, f1L, f2L) := tr.getD L (0, 0, [], [], [])
  eL == 0 &&
  (firstNonzeroFp d (reduceFp 3 d nd.rows f0L)).isNone &&
  (firstNonzeroFp d (reduceFp 3 d nd.rows f1L)).isNone &&
  (firstNonzeroFp d (reduceFp 3 d nd.rows f2L)).isNone &&
  allLt L (fun i =>
    let (vi, ei, f0i, f1i, f2i) := tr.getD i (0, 0, [], [], [])
    allLt i (fun j =>
      let (vj, ej, f0j, f1j, f2j) := tr.getD j (0, 0, [], [], [])
      if vi == vj && ei == ej then
        match findJ3Link nd.links i j with
        | none => false
        | some (childIdx, pivs) =>
            if Nat.blt childIdx nodes.length then
              let ch := nodes.getD childIdx default
              checkJ3Step d nd.rows (subVecFp 3 d f0i f0j) (subVecFp 3 d f1i f1j)
                (subVecFp 3 d f2i f2j) ch.rows pivs
            else false
      else true))

def checkJordan3Cert (B : BaseKind) (cert : Jordan3Cert) : Bool :=
  Nat.blt 0 cert.nodes.length &&
  let root := cert.nodes.getD 0 default
  root.rows == initJordanRows B.numChords cert.q &&
  allLt cert.nodes.length (fun s =>
    checkJordan3Node B cert.q cert.nodes (cert.nodes.getD s default))

/-! ## Soundness proof -/

section Soundness

/-- Flatten `x : Fin r → A × A × A` into `Fin (3 * r) → A`. -/
def flatten3 {r : ℕ} {A : Type*} (x : Fin r → A × A × A) (idx : Fin (3 * r)) : A :=
  let i : Fin r := ⟨idx.val / 3, by omega⟩
  match idx.val % 3 with
  | 0 => (x i).1
  | 1 => (x i).2.1
  | _ => (x i).2.2

private theorem flatten3_zero {r : ℕ} {A : Type*} (x : Fin r → A × A × A)
    (i : ℕ) (hi : i < r) :
    flatten3 x ⟨3 * i, by omega⟩ = (x ⟨i, hi⟩).1 := by
  unfold flatten3
  have h1 : (3 * i) / 3 = i := by omega
  have h2 : (3 * i) % 3 = 0 := by omega
  simp [h1, h2]

private theorem flatten3_one {r : ℕ} {A : Type*} (x : Fin r → A × A × A)
    (i : ℕ) (hi : i < r) :
    flatten3 x ⟨3 * i + 1, by omega⟩ = (x ⟨i, hi⟩).2.1 := by
  unfold flatten3
  have h1 : (3 * i + 1) / 3 = i := by omega
  have h2 : (3 * i + 1) % 3 = 1 := by omega
  simp [h1, h2]

private theorem flatten3_two {r : ℕ} {A : Type*} (x : Fin r → A × A × A)
    (i : ℕ) (hi : i < r) :
    flatten3 x ⟨3 * i + 2, by omega⟩ = (x ⟨i, hi⟩).2.2 := by
  unfold flatten3
  have h1 : (3 * i + 2) / 3 = i := by omega
  have h2 : (3 * i + 2) % 3 = 2 := by omega
  simp [h1, h2]

private theorem getD_eq_getElem_j3 {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem evalFp_linComb3 {d : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, 3 • a = 0) (c0 c1 c2 : ℕ) (d0 d1 d2 : List ℕ) (x : Fin d → A) :
    evalFp (linComb3 d c0 c1 c2 d0 d1 d2) x =
      c0 • evalFp d0 x + c1 • evalFp d1 x + c2 • evalFp d2 x := by
  unfold evalFp linComb3
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getFp, getD_map_range_fp d _ 0 j.val j.isLt, nsmul_mod_eq htor,
      add_nsmul, add_nsmul, mul_nsmul', mul_nsmul', mul_nsmul']

private theorem sum_sumNewEntry_eq_zero {d : ℕ} {A : Type*} [AddCommGroup A]
    (ri : List ℕ) (rows' : List FpRow) (x : Fin d → A)
    (pivs : List ℕ)
    (hpivs : ∀ e ∈ pivs, ∀ rp, rows'.getD (e % 16) none = some rp → evalFp rp x = 0) :
    ∑ j : Fin d, (sumNewEntry ri rows' j.val pivs) • x j = 0 := by
  induction pivs with
  | nil => simp [sumNewEntry]
  | cons e rest ih =>
    have ih' := ih (fun e' he' => hpivs e' (List.mem_cons_of_mem e he'))
    have hstep : ∀ j : Fin d,
        (sumNewEntry ri rows' j.val (e :: rest)) • x j =
        (match rows'.getD (e % 16) none with
         | none => 0
         | some rp => (getFp ri (e % 16) * getFp rp j.val) • x j) +
        (sumNewEntry ri rows' j.val rest) • x j := by
      intro j
      change (match rows'.getD (e % 16) none with
              | none => sumNewEntry ri rows' j.val rest
              | some rp => getFp ri (e % 16) * getFp rp j.val + sumNewEntry ri rows' j.val rest) • x j = _
      cases rows'.getD (e % 16) none with
      | none => simp
      | some rp => rw [add_nsmul]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ih', add_zero]
    cases h : rows'.getD (e % 16) none with
    | none => simp
    | some rp =>
      have hev : evalFp rp x = 0 := hpivs e List.mem_cons_self rp h
      have hsc : (∑ j : Fin d, (getFp ri (e % 16) * getFp rp j.val) • x j) =
          getFp ri (e % 16) • evalFp rp x := by
        unfold evalFp
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_nsmul']
      rw [hsc, hev, smul_zero]

/-- Soundness of the direct `O(d²)` Jordan-3 step verifier. -/
theorem checkJ3Step_sound {d : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, 3 • a = 0)
    {rows rows' : List FpRow}
    (hval : validFpRows d rows = true) (hval' : validFpRows d rows' = true)
    {d0 d1 d2 : List ℕ} {pivs : List ℕ} {x : Fin d → A}
    (hsat : SatFpRows rows x)
    (hd0 : evalFp d0 x = 0) (hd1 : evalFp d1 x = 0) (hd2 : evalFp d2 x = 0)
    (hstep : checkJ3Step d rows d0 d1 d2 rows' pivs = true) :
    SatFpRows rows' x ∧ fpCountPivots rows < fpCountPivots rows' := by
  have hlen : rows.length = d := by
    unfold validFpRows at hval; simp only [Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1
  have hlen' : rows'.length = d := by
    unfold validFpRows at hval'; simp only [Bool.and_eq_true, beq_iff_eq] at hval'; exact hval'.1
  unfold checkJ3Step at hstep
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, allLt_eq_true_iff] at hstep
  rcases hstep with ⟨⟨hpivs_pos, hpivs_ok⟩, hall_ok⟩
  -- Every pivot listed in `pivs` satisfies `evalFp rNew x = 0`, `rows[p] = none`, `rows'[p] = some rNew`.
  have hpiv_sat : ∀ e ∈ pivs,
      e % 16 < d ∧ rows.getD (e % 16) none = none ∧
      ∃ rNew, rows'.getD (e % 16) none = some rNew ∧ evalFp rNew x = 0 := by
    intro e he
    have hok := hpivs_ok e he
    rcases hok with ⟨hp_lt, hmatch⟩
    cases hr : rows.getD (e % 16) none with
    | some _ => rw [hr] at hmatch; simp at hmatch
    | none =>
      rw [hr] at hmatch
      cases hr' : rows'.getD (e % 16) none with
      | none => rw [hr'] at hmatch; simp at hmatch
      | some rNew =>
        rw [hr'] at hmatch
        have hred_eq := (allLt_eq_true_iff d _).1 hmatch
        set c0 := (e / 16) % 4
        set c1 := (e / 64) % 4
        set c2 := (e / 256) % 4
        set comb := linComb3 d c0 c1 c2 d0 d1 d2
        have hcomb0 : evalFp comb x = 0 := by
          rw [evalFp_linComb3 htor, hd0, hd1, hd2]
          simp
        have hred0 : evalFp (reduceFp 3 d rows comb) x = 0 := by
          rw [evalFp_reduceFp (by omega : 0 < 3) htor hval comb hsat, hcomb0]
        have heq_eval : evalFp rNew x = evalFp (reduceFp 3 d rows comb) x := by
          unfold evalFp reduceFp
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold getFp
          rw [getD_map_range_fp d _ 0 j.val j.isLt]
          have hj : reduceFpEntry 3 d rows comb j.val = getFp rNew j.val :=
            beq_iff_eq.1 (hred_eq j.val j.isLt)
          rw [hj]; rfl
        exact ⟨hp_lt, rfl, rNew, rfl, heq_eval.trans hred0⟩
  have hpiv_zero : ∀ e ∈ pivs, ∀ rp, rows'.getD (e % 16) none = some rp → evalFp rp x = 0 := by
    intro e he rp hrp
    rcases hpiv_sat e he with ⟨_, _, rNew, hrNew, hev⟩
    rw [hrNew] at hrp; cases hrp; exact hev
  constructor
  · -- Prove `SatFpRows rows' x`.
    intro i cs hcs
    have hi := hall_ok i.val i.isLt
    cases hri : rows.getD i.val none with
    | none =>
      rw [hri, hcs] at hi
      simp only [List.any_eq_true, beq_iff_eq] at hi
      rcases hi with ⟨e, he, hep⟩
      rw [← hep] at hcs
      exact hpiv_zero e he cs hcs
    | some ri =>
      rw [hri, hcs] at hi
      have hforall := (allLt_eq_true_iff d _).1 hi
      have hri0 : evalFp ri x = 0 := hsat i ri hri
      have hsum0 := sum_sumNewEntry_eq_zero ri rows' x pivs hpiv_zero
      have hcomb : evalFp cs x + ∑ j : Fin d, (sumNewEntry ri rows' j.val pivs) • x j =
          evalFp ri x := by
        unfold evalFp
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (getFp cs j.val + sumNewEntry ri rows' j.val pivs) % 3 = getFp ri j.val % 3 :=
          beq_iff_eq.1 (hforall j.val j.isLt)
        rw [← add_nsmul, ← nsmul_mod_eq htor, hj, nsmul_mod_eq htor]
      rw [hsum0, add_zero, hri0] at hcomb
      exact hcomb
  · -- Prove `fpCountPivots rows < fpCountPivots rows'`.
    rw [fpCountPivots_eq_sum rows, fpCountPivots_eq_sum rows']
    have hsum_eq : ∀ (l : List FpRow) (hl : l.length = d),
        (∑ i : Fin l.length, if (l.getD i.val none).isSome then 1 else 0) =
        ∑ i : Fin d, if (l.getD i.val none).isSome then 1 else 0 := by
      intro l hl; subst hl; rfl
    rw [hsum_eq rows hlen, hsum_eq rows' hlen']
    cases pivs with
    | nil => simp at hpivs_pos
    | cons e0 rest =>
      rcases hpiv_sat e0 List.mem_cons_self with ⟨hp0_lt, hr0_none, r0, hr0_some, _⟩
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨e0 % 16, hp0_lt⟩, Finset.mem_univ _, ?_⟩
      · have hi := hall_ok i.val i.isLt
        cases h1 : rows.getD i.val none <;> cases h2 : rows'.getD i.val none
        · simp
        · simp
        · rw [h1, h2] at hi; simp at hi
        · simp
      · change (if (rows.getD (e0 % 16) none).isSome then 1 else 0) <
            (if (rows'.getD (e0 % 16) none).isSome then 1 else 0)
        rw [hr0_none, hr0_some]
        simp

private theorem j3WalkTrace_getD (B : BaseKind) (q walkBits L : ℕ) :
    ∀ k ≤ L, (j3WalkTrace B q walkBits L).getD k (0, 0, [], [], []) =
      let (e, f0, f1, f2) := j3WalkState B q walkBits k
      (walkVert walkBits k, e, f0, f1, f2) := by
  have hgo : ∀ (fuel k : ℕ) (acc : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ)),
      acc.length = k + 1 →
      (∀ t ≤ k, acc.reverse.getD t (0, 0, [], [], []) =
        let (e, f0, f1, f2) := j3WalkState B q walkBits t
        (walkVert walkBits t, e, f0, f1, f2)) →
      ∀ t ≤ k + fuel,
        (j3WalkTraceGo B q walkBits fuel k (j3WalkState B q walkBits k) acc).getD
          t (0, 0, [], [], []) =
          let (et, f0t, f1t, f2t) := j3WalkState B q walkBits t
          (walkVert walkBits t, et, f0t, f1t, f2t) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k acc _ hacc t ht
      simpa [j3WalkTraceGo] using hacc t ht
    | succ fuel ih =>
      intro k acc hlen hacc t ht
      unfold j3WalkTraceGo
      dsimp only
      set st1 := j3WalkState B q walkBits (k + 1)
      change (j3WalkTraceGo B q walkBits fuel (k + 1) st1
        ((walkVert walkBits (k + 1), st1.1, st1.2.1, st1.2.2.1, st1.2.2.2) :: acc)).getD
        t (0, 0, [], [], []) = _
      refine ih (k + 1) ((walkVert walkBits (k + 1), st1.1, st1.2.1, st1.2.2.1, st1.2.2.2) :: acc)
        (by simp [hlen]) ?_ t (by omega)
      intro s hs
      rw [List.reverse_cons]
      by_cases hsk : s ≤ k
      · have hlt : s < acc.reverse.length := by simp [hlen]; omega
        rw [getD_eq_getElem_j3 _ _ _ (by simp [hlen]; omega),
            List.getElem_append_left hlt,
            ← getD_eq_getElem_j3 _ _ _ hlt]
        exact hacc s hsk
      · have hseq : s = k + 1 := by omega
        subst hseq
        rw [getD_eq_getElem_j3 _ _ _ (by simp [hlen]),
            List.getElem_append_right (by simp [hlen])]
        simp [hlen, st1]
  intro k hk
  let z := List.replicate (3 * B.numChords) 0
  exact hgo L 0 [(walkVert walkBits 0, 0, z, z, z)]
    rfl (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0
      rfl) k (by omega)

private theorem length_addJ3Step (sign e idx : ℕ) (f0 f1 f2 : List ℕ) :
    (addJ3Step sign e idx f0 f1 f2).1.length = f0.length ∧
    (addJ3Step sign e idx f0 f1 f2).2.1.length = f1.length ∧
    (addJ3Step sign e idx f0 f1 f2).2.2.length = f2.length := by
  unfold addJ3Step
  split_ifs <;> simp [length_addAtFp]

private theorem j3WalkState_len (B : BaseKind) (q walkBits k : ℕ) :
    (j3WalkState B q walkBits k).1 = walkExp B q walkBits k ∧
    (j3WalkState B q walkBits k).2.1.length = 3 * B.numChords ∧
    (j3WalkState B q walkBits k).2.2.1.length = 3 * B.numChords ∧
    (j3WalkState B q walkBits k).2.2.2.length = 3 * B.numChords := by
  induction k with
  | zero => simp [j3WalkState, walkExp]
  | succ k ih =>
    rcases ih with ⟨he, h0, h1, h2⟩
    unfold j3WalkState j3WalkStep walkExp stepExp
    dsimp only
    rw [he]
    split_ifs
    · cases B.chordIdxOrdered (walkVert walkBits k) (walkVert walkBits (k + 1)) with
      | none => exact ⟨rfl, h0, h1, h2⟩
      | some idx =>
        have hl := length_addJ3Step 1 (walkExp B q walkBits k) idx
          (j3WalkState B q walkBits k).2.1 (j3WalkState B q walkBits k).2.2.1
          (j3WalkState B q walkBits k).2.2.2
        exact ⟨rfl, hl.1.trans h0, hl.2.1.trans h1, hl.2.2.trans h2⟩
    · cases B.chordIdxOrdered (walkVert walkBits (k + 1)) (walkVert walkBits k) with
      | none => exact ⟨rfl, h0, h1, h2⟩
      | some idx =>
        have hl := length_addJ3Step 2 ((walkExp B q walkBits k + 3 - BaseKind.qDigit q idx) % 3) idx
          (j3WalkState B q walkBits k).2.1 (j3WalkState B q walkBits k).2.2.1
          (j3WalkState B q walkBits k).2.2.2
        exact ⟨rfl, hl.1.trans h0, hl.2.1.trans h1, hl.2.2.trans h2⟩

private theorem eval_addJ3Step {r : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, 3 • a = 0)
    (sign e idx : ℕ) (he : e < 3) (hidx : idx < r)
    (f0 f1 f2 : List ℕ) (h0 : f0.length = 3 * r) (h1 : f1.length = 3 * r) (h2 : f2.length = 3 * r)
    (x : Fin r → A × A × A) :
    let (f0', f1', f2') := addJ3Step sign e idx f0 f1 f2
    (evalFp f0' (flatten3 x), evalFp f1' (flatten3 x), evalFp f2' (flatten3 x)) =
      (evalFp f0 (flatten3 x), evalFp f1 (flatten3 x), evalFp f2 (flatten3 x)) +
      sign • (jordan3Action htor).pow (e : ZMod 3) (x ⟨idx, hidx⟩) := by
  have hlt0 : 3 * idx < 3 * r := by omega
  have hlt1 : 3 * idx + 1 < 3 * r := by omega
  have hlt2 : 3 * idx + 2 < 3 * r := by omega
  interval_cases e
  · simp only [addJ3Step, beq_self_eq_true, ite_true]
    rw [evalFp_addAtFp htor f0 (3 * idx) sign h0 hlt0,
        evalFp_addAtFp htor f1 (3 * idx + 1) sign h1 hlt1,
        evalFp_addAtFp htor f2 (3 * idx + 2) sign h2 hlt2,
        flatten3_zero x idx hidx, flatten3_one x idx hidx, flatten3_two x idx hidx]
    simp [C3Action.pow_zero]
    rfl
  · dsimp only [addJ3Step]
    simp only [beq_iff_eq, one_ne_zero, ite_false, ite_true]
    rw [evalFp_addAtFp htor _ (3 * idx + 1) sign (by rw [length_addAtFp, h0]) hlt1,
        evalFp_addAtFp htor f0 (3 * idx) sign h0 hlt0,
        evalFp_addAtFp htor _ (3 * idx + 2) sign (by rw [length_addAtFp, h1]) hlt2,
        evalFp_addAtFp htor f1 (3 * idx + 1) sign h1 hlt1,
        evalFp_addAtFp htor f2 (3 * idx + 2) sign h2 hlt2,
        flatten3_zero x idx hidx, flatten3_one x idx hidx, flatten3_two x idx hidx]
    ext
    · change evalFp f0 (flatten3 x) + sign • (x ⟨idx, hidx⟩).1 + sign • (x ⟨idx, hidx⟩).2.1 =
        evalFp f0 (flatten3 x) + sign • ((x ⟨idx, hidx⟩).1 + (x ⟨idx, hidx⟩).2.1)
      rw [smul_add]; abel
    · change evalFp f1 (flatten3 x) + sign • (x ⟨idx, hidx⟩).2.1 + sign • (x ⟨idx, hidx⟩).2.2 =
        evalFp f1 (flatten3 x) + sign • ((x ⟨idx, hidx⟩).2.1 + (x ⟨idx, hidx⟩).2.2)
      rw [smul_add]; abel
    · rfl
  · dsimp only [addJ3Step]
    simp only [beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false]
    rw [evalFp_addAtFp htor _ (3 * idx + 2) sign (by rw [length_addAtFp, length_addAtFp, h0]) hlt2,
        evalFp_addAtFp htor _ (3 * idx + 1) (2 * sign) (by rw [length_addAtFp, h0]) hlt1,
        evalFp_addAtFp htor f0 (3 * idx) sign h0 hlt0,
        evalFp_addAtFp htor _ (3 * idx + 2) (2 * sign) (by rw [length_addAtFp, h1]) hlt2,
        evalFp_addAtFp htor f1 (3 * idx + 1) sign h1 hlt1,
        evalFp_addAtFp htor f2 (3 * idx + 2) sign h2 hlt2,
        flatten3_zero x idx hidx, flatten3_one x idx hidx, flatten3_two x idx hidx]
    ext
    · change evalFp f0 (flatten3 x) + sign • (x ⟨idx, hidx⟩).1 + (2 * sign) • (x ⟨idx, hidx⟩).2.1 +
          sign • (x ⟨idx, hidx⟩).2.2 =
        evalFp f0 (flatten3 x) +
          sign • (((x ⟨idx, hidx⟩).1 + (x ⟨idx, hidx⟩).2.1) +
                  ((x ⟨idx, hidx⟩).2.1 + (x ⟨idx, hidx⟩).2.2))
      rw [smul_add, smul_add, smul_add, show 2 * sign = sign + sign by omega, add_nsmul]
      abel
    · change evalFp f1 (flatten3 x) + sign • (x ⟨idx, hidx⟩).2.1 + (2 * sign) • (x ⟨idx, hidx⟩).2.2 =
        evalFp f1 (flatten3 x) +
          sign • (((x ⟨idx, hidx⟩).2.1 + (x ⟨idx, hidx⟩).2.2) + (x ⟨idx, hidx⟩).2.2)
      rw [smul_add, smul_add, show 2 * sign = sign + sign by omega, add_nsmul]
      abel
    · rfl

private theorem liftedGroup_trans_j3 (B : BaseKind) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, 3 • a = 0)
    (q : ℕ) (a : Fin B.numChords → A × A × A)
    {walkPow walkBits : ℕ} (hvalid : walkValid B walkPow walkBits = true) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ walkPow),
      let g := liftedGroup B
        (fun i => (⟨a i, decodeQ B.numChords q i⟩ : SemidirectC3 (jordan3Action htor)))
        hvalid k hk
      let (_, f0, f1, f2) := j3WalkState B q walkBits k
      g.trans = (evalFp f0 (flatten3 a), evalFp f1 (flatten3 a), evalFp f2 (flatten3 a)) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only [liftedGroup, j3WalkState]
    ext <;> simp [evalFp, getFp]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hlen := j3WalkState_len B q walkBits k
    have hexp_k := liftedGroup_exp B (jordan3Action htor) q a hvalid k (by omega)
    have hexp_lt : walkExp B q walkBits k < 3 := walkExp_lt B q walkBits k
    dsimp only [liftedGroup, j3WalkState, j3WalkStep, gaugedVoltage]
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
        have hev := eval_addJ3Step htor 1 (walkExp B q walkBits k) idx hexp_lt hidx_lt
          (j3WalkState B q walkBits k).2.1 (j3WalkState B q walkBits k).2.2.1
          (j3WalkState B q walkBits k).2.2.2 hlen.2.1 hlen.2.2.1 hlen.2.2.2 a
        dsimp only at hev
        rw [one_smul] at hev
        exact hev.symm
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
        have htor3 : ∀ x : A × A × A, 3 • x = 0 := fun x => by
          ext <;> exact htor _
        have hneg2 : ∀ x : A × A × A, 2 • x = -x := fun x =>
          nsmul_neg_of_tor (by omega : 0 < 3) htor3 x
        have hev := eval_addJ3Step htor 2 en idx hen_lt hidx_lt
          (j3WalkState B q walkBits k).2.1 (j3WalkState B q walkBits k).2.2.1
          (j3WalkState B q walkBits k).2.2.2 hlen.2.1 hlen.2.2.1 hlen.2.2.2 a
        dsimp only at hev
        rw [hneg2] at hev
        rw [SemidirectC3.inv_trans, map_neg, ← (jordan3Action htor).pow_add, hen_zmod]
        exact hev.symm

/-- Main soundness theorem for a characteristic `3` Jordan-3 certificate. -/
theorem checkJordan3Cert_sound (B : BaseKind) {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, 3 • a = 0) (act : C3Action A)
    (cert : Jordan3Cert) (hcheck : checkJordan3Cert B cert = true)
    (hcanon : BaseKind.IsCanonicalQ B.numChords cert.q)
    (a : Fin B.numChords → A) :
    HasSmallDyadicCycle
      (voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)))
        (gaugedVoltage_symm B _)).Adj 32 := by
  obtain ⟨f, hf_inj, hconj⟩ := exists_jordan3_embedding htor act
  let actJ : C3Action (A × A × A) := jordan3Action htor
  let a' : Fin B.numChords → A × A × A := fun i => f.toAddMonoidHom (a i)
  refine hasSmallDyadicCycle_of_injective_hom (gaugedVoltage_symm B _)
    (SemidirectC3.mapHom f) (SemidirectC3.mapHom_injective f hf_inj) ?_ ?_
  · intro u v huv; rw [gaugedVoltage_symm B _ u v huv, map_inv]
  have hlift_emb :
      voltageLift B.graph
        (fun u v => SemidirectC3.mapHom f
          (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)) u v))
        (by intro u v huv; rw [gaugedVoltage_symm B _ u v huv, map_inv]) =
      voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a' i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actJ)))
        (gaugedVoltage_symm B _) := by
    ext ⟨u, g⟩ ⟨v, h⟩
    simp only [voltageLift]
    apply and_congr_right
    intro _
    have hmap : SemidirectC3.mapHom f
        (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)) u v) =
        gaugedVoltage B (fun i => (⟨a' i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actJ)) u v := by
      unfold gaugedVoltage
      split_ifs
      · cases B.chordIdxFin u.val v.val with
        | none => exact map_one _
        | some i => rfl
      · cases B.chordIdxFin v.val u.val with
        | none => exact map_one _
        | some i => rw [map_inv]; rfl
    rw [hmap]
  rw [hlift_emb]
  obtain ⟨t, ht⟩ : ∃ t : A × A × A, ∀ k, BaseKind.firstNonzeroDigit B.numChords cert.q = some k →
      (hk : k < B.numChords) →
      ((a' ⟨k, hk⟩ + t - actJ.toFun t).1 = 0 ∧ (a' ⟨k, hk⟩ + t - actJ.toFun t).2.1 = 0) := by
    cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
    | none => exact ⟨0, fun _ h => by cases h⟩
    | some k =>
      have hk : k < B.numChords := List.mem_range.1 (List.mem_of_find?_eq_some hfd)
      obtain ⟨t, ht1, ht2⟩ := hconj (a' ⟨k, hk⟩)
      exact ⟨t, fun k' hk' _ => by cases hk'; exact ⟨ht1, ht2⟩⟩
  refine hasSmallDyadicCycle_of_gauged_conj B actJ a' (decodeQ B.numChords cert.q) t ?_
  let a'' : Fin B.numChords → A × A × A := fun i =>
    a' i + t - actJ.pow (decodeQ B.numChords cert.q i) t
  unfold checkJordan3Cert at hcheck
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, allLt_eq_true_iff] at hcheck
  rcases hcheck with ⟨hpos, hroot, hnodes_ok⟩
  have hnd_valid : ∀ s : Fin cert.nodes.length,
      let nd := cert.nodes.getD s.val default
      validFpRows (3 * B.numChords) nd.rows = true ∧
      walkValid B nd.walkPow nd.walkBits = true := by
    intro s
    have hs := hnodes_ok s.val s.isLt
    unfold checkJordan3Node at hs
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨⟨hv, hwalk⟩, _⟩
    exact ⟨hv, hwalk⟩
  let adj : (Fin B.numChords → A × A × A) →
      (Fin B.numVerts × SemidirectC3 actJ) → (Fin B.numVerts × SemidirectC3 actJ) → Prop :=
    fun x => (voltageLift B.graph
      (gaugedVoltage B (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actJ)))
      (gaugedVoltage_symm B _)).Adj
  let certObj : Certificate (I := Fin cert.nodes.length) adj 32 := {
    region := fun s x =>
      let nd := cert.nodes.getD s.val default
      SatFpRows nd.rows (flatten3 x)
    rank := fun s =>
      let nd := cert.nodes.getD s.val default
      3 * B.numChords - fpCountPivots nd.rows
    power := fun s => (cert.nodes.getD s.val default).walkPow
    vertex := fun s x k =>
      liftedVert B (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actJ))
        (hnd_valid s).2 k
    minPower := fun s => (walkValid_bounds (hnd_valid s).2).1
    maxLength := fun s => by
      have hle : (cert.nodes.getD s.val default).walkPow ≤ 5 :=
        (walkValid_bounds (hnd_valid s).2).2.1
      calc 2 ^ (cert.nodes.getD s.val default).walkPow ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hle
        _ = 32 := rfl
    closes := by
      intro s x hsat
      have hs := hnodes_ok s.val s.isLt
      unfold checkJordan3Node at hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨_, ⟨⟨⟨heL_raw, h0L_raw⟩, h1L_raw⟩, h2L_raw⟩, _⟩
      let nd := cert.nodes.getD s.val default
      have hL_eq : walkLen nd.walkPow = 2 ^ nd.walkPow := walkLen_eq_pow nd.walkPow
      have htrL := j3WalkTrace_getD B cert.q nd.walkBits (walkLen nd.walkPow)
        (walkLen nd.walkPow) (le_refl _)
      have heL : (j3WalkState B cert.q nd.walkBits (walkLen nd.walkPow)).1 = 0 := by
        simpa only [nd, htrL] using heL_raw
      have h0L : (firstNonzeroFp (3 * B.numChords)
          (reduceFp 3 (3 * B.numChords) nd.rows
            (j3WalkState B cert.q nd.walkBits (walkLen nd.walkPow)).2.1)).isNone = true := by
        simpa only [nd, htrL] using h0L_raw
      have h1L : (firstNonzeroFp (3 * B.numChords)
          (reduceFp 3 (3 * B.numChords) nd.rows
            (j3WalkState B cert.q nd.walkBits (walkLen nd.walkPow)).2.2.1)).isNone = true := by
        simpa only [nd, htrL] using h1L_raw
      have h2L : (firstNonzeroFp (3 * B.numChords)
          (reduceFp 3 (3 * B.numChords) nd.rows
            (j3WalkState B cert.q nd.walkBits (walkLen nd.walkPow)).2.2.2)).isNone = true := by
        simpa only [nd, htrL] using h2L_raw
      apply liftedVert_closes B
        (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actJ))
        (hnd_valid s).2
      apply SemidirectC3.ext
      · have htr := liftedGroup_trans_j3 B htor cert.q x (hnd_valid s).2 (2 ^ nd.walkPow) (le_refl _)
        dsimp only at htr
        rw [htr]
        have hred0 := evalFp_eq_zero_of_firstNonzeroFp_isNone h0L (flatten3 x)
        rw [evalFp_reduceFp (by omega : 0 < 3) htor (hnd_valid s).1 _ hsat] at hred0
        have hred1 := evalFp_eq_zero_of_firstNonzeroFp_isNone h1L (flatten3 x)
        rw [evalFp_reduceFp (by omega : 0 < 3) htor (hnd_valid s).1 _ hsat] at hred1
        have hred2 := evalFp_eq_zero_of_firstNonzeroFp_isNone h2L (flatten3 x)
        rw [evalFp_reduceFp (by omega : 0 < 3) htor (hnd_valid s).1 _ hsat] at hred2
        rw [hL_eq] at hred0 hred1 hred2
        ext
        · exact hred0
        · exact hred1
        · exact hred2
      · rw [liftedGroup_exp B actJ cert.q x (hnd_valid s).2 (2 ^ nd.walkPow) (le_refl _)]
        change (walkExp B cert.q nd.walkBits (2 ^ nd.walkPow) : ZMod 3) = 0
        rw [← hL_eq, ← (j3WalkState_len B cert.q nd.walkBits (walkLen nd.walkPow)).1, heL]
        rfl
    collision := by
      intro s x hsat i j hne hcoll
      let nd := cert.nodes.getD s.val default
      have hord : (j.val < i.val ∧
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actJ))
              (hnd_valid s).2 i =
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actJ))
              (hnd_valid s).2 j) ∨
          (i.val < j.val ∧
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actJ))
              (hnd_valid s).2 j =
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actJ))
              (hnd_valid s).2 i) := by
        have hvne : i.val ≠ j.val := Fin.val_ne_of_ne hne
        by_cases hji : j.val < i.val
        · exact Or.inl ⟨hji, hcoll⟩
        · exact Or.inr ⟨by omega, hcoll.symm⟩
      suffices hmain : ∀ (i' j' : Fin (2 ^ (cert.nodes.getD s.val default).walkPow)),
          j'.val < i'.val →
          liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actJ))
            (hnd_valid s).2 i' =
          liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actJ))
            (hnd_valid s).2 j' →
          ∃ t' : Fin cert.nodes.length,
            3 * B.numChords - fpCountPivots (cert.nodes.getD t'.val default).rows <
            3 * B.numChords - fpCountPivots (cert.nodes.getD s.val default).rows ∧
            SatFpRows (cert.nodes.getD t'.val default).rows (flatten3 x) by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hmain i j h1 h2
        · exact hmain j i h1 h2
      intro i' j' hlt hcol'
      have hv_eq : walkVert nd.walkBits i'.val = walkVert nd.walkBits j'.val :=
        congrArg (fun p => p.1.val) hcol'
      have hg_eq :
          liftedGroup B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actJ))
            (hnd_valid s).2 i'.val (Nat.le_of_lt i'.isLt) =
          liftedGroup B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actJ))
            (hnd_valid s).2 j'.val (Nat.le_of_lt j'.isLt) :=
        congrArg Prod.snd hcol'
      have he_eq : walkExp B cert.q nd.walkBits i'.val = walkExp B cert.q nd.walkBits j'.val := by
        have hgi := liftedGroup_exp B actJ cert.q x (hnd_valid s).2 i'.val (Nat.le_of_lt i'.isLt)
        have hgj := liftedGroup_exp B actJ cert.q x (hnd_valid s).2 j'.val (Nat.le_of_lt j'.isLt)
        have hez : (walkExp B cert.q nd.walkBits i'.val : ZMod 3) =
            (walkExp B cert.q nd.walkBits j'.val : ZMod 3) := by
          rw [← hgi, ← hgj, hg_eq]
        have hi3 := walkExp_lt B cert.q nd.walkBits i'.val
        have hj3 := walkExp_lt B cert.q nd.walkBits j'.val
        have hval := congrArg ZMod.val hez
        rw [ZMod.val_natCast_of_lt hi3, ZMod.val_natCast_of_lt hj3] at hval
        exact hval
      have hti := liftedGroup_trans_j3 B htor cert.q x (hnd_valid s).2 i'.val (Nat.le_of_lt i'.isLt)
      have htj := liftedGroup_trans_j3 B htor cert.q x (hnd_valid s).2 j'.val (Nat.le_of_lt j'.isLt)
      dsimp only at hti htj
      have htrans_eq :
          (evalFp (j3WalkState B cert.q nd.walkBits i'.val).2.1 (flatten3 x),
           evalFp (j3WalkState B cert.q nd.walkBits i'.val).2.2.1 (flatten3 x),
           evalFp (j3WalkState B cert.q nd.walkBits i'.val).2.2.2 (flatten3 x)) =
          (evalFp (j3WalkState B cert.q nd.walkBits j'.val).2.1 (flatten3 x),
           evalFp (j3WalkState B cert.q nd.walkBits j'.val).2.2.1 (flatten3 x),
           evalFp (j3WalkState B cert.q nd.walkBits j'.val).2.2.2 (flatten3 x)) := by
        rw [← hti, ← htj, hg_eq]
      have hd0 : evalFp (subVecFp 3 (3 * B.numChords)
          (j3WalkState B cert.q nd.walkBits i'.val).2.1
          (j3WalkState B cert.q nd.walkBits j'.val).2.1) (flatten3 x) = 0 := by
        rw [evalFp_subVecFp (by omega : 0 < 3) htor, (Prod.mk.inj htrans_eq).1, sub_self]
      have hd1 : evalFp (subVecFp 3 (3 * B.numChords)
          (j3WalkState B cert.q nd.walkBits i'.val).2.2.1
          (j3WalkState B cert.q nd.walkBits j'.val).2.2.1) (flatten3 x) = 0 := by
        rw [evalFp_subVecFp (by omega : 0 < 3) htor,
          (Prod.mk.inj (Prod.mk.inj htrans_eq).2).1, sub_self]
      have hd2 : evalFp (subVecFp 3 (3 * B.numChords)
          (j3WalkState B cert.q nd.walkBits i'.val).2.2.2
          (j3WalkState B cert.q nd.walkBits j'.val).2.2.2) (flatten3 x) = 0 := by
        rw [evalFp_subVecFp (by omega : 0 < 3) htor,
          (Prod.mk.inj (Prod.mk.inj htrans_eq).2).2, sub_self]
      have hs := hnodes_ok s.val s.isLt
      unfold checkJordan3Node at hs
      simp only [Bool.and_eq_true] at hs
      rcases hs with ⟨_, _, hpairs_raw⟩
      have hpairs := (allLt_eq_true_iff _ _).1 hpairs_raw
      have hL_eq : walkLen nd.walkPow = 2 ^ nd.walkPow := walkLen_eq_pow nd.walkPow
      have hi_ltL : i'.val < walkLen nd.walkPow := by rw [hL_eq]; exact i'.isLt
      have hpair := (allLt_eq_true_iff _ _).1 (hpairs i'.val hi_ltL) j'.val hlt
      have htri := j3WalkTrace_getD B cert.q nd.walkBits (walkLen nd.walkPow)
        i'.val (Nat.le_of_lt hi_ltL)
      have htrj := j3WalkTrace_getD B cert.q nd.walkBits (walkLen nd.walkPow)
        j'.val (Nat.le_of_lt (Nat.lt_trans hlt hi_ltL))
      dsimp only [nd] at htri htrj
      rw [htri, htrj] at hpair
      have hsti : (j3WalkState B cert.q (cert.nodes.getD s.val default).walkBits i'.val).1 =
          walkExp B cert.q (cert.nodes.getD s.val default).walkBits i'.val :=
        (j3WalkState_len B cert.q nd.walkBits i'.val).1
      have hstj : (j3WalkState B cert.q (cert.nodes.getD s.val default).walkBits j'.val).1 =
          walkExp B cert.q (cert.nodes.getD s.val default).walkBits j'.val :=
        (j3WalkState_len B cert.q nd.walkBits j'.val).1
      dsimp only at hpair
      rw [hsti, hstj] at hpair
      dsimp only [nd] at hv_eq he_eq
      rw [hv_eq, he_eq] at hpair
      simp only [beq_self_eq_true, and_self, ite_true] at hpair
      cases hlk : findJ3Link nd.links i'.val j'.val with
      | none => rw [hlk] at hpair; simp at hpair
      | some res =>
        rcases res with ⟨childIdx, pivs⟩
        rw [hlk] at hpair
        by_cases hlt_ch : childIdx < cert.nodes.length
        · have hblt : Nat.blt childIdx cert.nodes.length = true := Nat.blt_eq.mpr hlt_ch
          simp only [hblt, ite_true] at hpair
          let t' : Fin cert.nodes.length := ⟨childIdx, hlt_ch⟩
          have hst := checkJ3Step_sound htor (hnd_valid s).1 (hnd_valid t').1
            hsat hd0 hd1 hd2 hpair
          have hch_len : (cert.nodes.getD t'.val default).rows.length = 3 * B.numChords := by
            have hv := (hnd_valid t').1; unfold validFpRows at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
          have hbd : fpCountPivots (cert.nodes.getD t'.val default).rows ≤ 3 * B.numChords :=
            hch_len ▸ fpCountPivots_le_length (cert.nodes.getD t'.val default).rows
          have hlt_piv : fpCountPivots (cert.nodes.getD s.val default).rows <
              fpCountPivots (cert.nodes.getD t'.val default).rows := hst.2
          exact ⟨t', by omega, hst.1⟩
        · have hblt : Nat.blt childIdx cert.nodes.length = false := by
            rw [Bool.eq_false_iff]; exact fun h => hlt_ch (Nat.blt_eq.mp h)
          simp [hblt] at hpair
  }
  refine certObj.sound ⟨0, hpos⟩ a'' ?_
  intro idx cs hcs
  rw [hroot] at hcs
  unfold initJordanRows at hcs
  cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
  | none =>
    rw [hfd] at hcs
    have : (List.replicate (3 * B.numChords) (none : FpRow)).getD idx.val none = none := by
      rw [getD_eq_getElem_j3 _ _ _ (by simp [idx.isLt]), List.getElem_replicate]
    rw [this] at hcs; cases hcs
  | some k =>
    rw [hfd] at hcs
    rw [getD_map_range_fp (3 * B.numChords) _ none idx.val idx.isLt] at hcs
    have hk_lt : k < B.numChords := List.mem_range.1 (List.mem_of_find?_eq_some hfd)
    have hqdig : BaseKind.qDigit cert.q k = 1 := hcanon.2 k hfd
    have hdec_k : decodeQ B.numChords cert.q ⟨k, hk_lt⟩ = 1 := by
      unfold decodeQ; dsimp only; rw [hqdig]; rfl
    have hzero := ht k hfd hk_lt
    by_cases h0 : idx.val = 3 * k
    · simp only [h0, beq_self_eq_true, ite_true, Option.some.injEq] at hcs
      subst hcs
      unfold evalFp unitFpVec
      have hterm : ∀ j : Fin (3 * B.numChords),
          getFp ((List.range (3 * B.numChords)).map (fun m => if m == 3 * k then 1 else 0)) j.val •
            flatten3 a'' j = if j = idx then flatten3 a'' idx else 0 := by
        intro j
        rw [getFp, getD_map_range_fp (3 * B.numChords) _ 0 j.val j.isLt]
        by_cases hji : j = idx
        · subst hji; simp [h0]
        · have hne : j.val ≠ 3 * k := by rw [← h0]; exact Fin.val_ne_of_ne hji
          have hbeq : (j.val == 3 * k) = false := beq_false_of_ne hne
          simp [hji, hbeq]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      have hidx_eq : idx = ⟨3 * k, by omega⟩ := Fin.ext h0
      rw [hidx_eq, flatten3_zero a'' k hk_lt]
      dsimp only [a'']
      rw [hdec_k, C3Action.pow_one]
      exact hzero.1
    · have hbeq0 : (idx.val == 3 * k) = false := beq_false_of_ne h0
      simp only [hbeq0, Bool.false_eq_true, ite_false] at hcs
      by_cases h1 : idx.val = 3 * k + 1
      · simp only [h1, beq_self_eq_true, ite_true, Option.some.injEq] at hcs
        subst hcs
        unfold evalFp unitFpVec
        have hterm : ∀ j : Fin (3 * B.numChords),
            getFp ((List.range (3 * B.numChords)).map (fun m => if m == 3 * k + 1 then 1 else 0)) j.val •
              flatten3 a'' j = if j = idx then flatten3 a'' idx else 0 := by
          intro j
          rw [getFp, getD_map_range_fp (3 * B.numChords) _ 0 j.val j.isLt]
          by_cases hji : j = idx
          · subst hji; simp [h1]
          · have hne : j.val ≠ 3 * k + 1 := by rw [← h1]; exact Fin.val_ne_of_ne hji
            have hbeq : (j.val == 3 * k + 1) = false := beq_false_of_ne hne
            simp [hji, hbeq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        have hidx_eq : idx = ⟨3 * k + 1, by omega⟩ := Fin.ext h1
        rw [hidx_eq, flatten3_one a'' k hk_lt]
        dsimp only [a'']
        rw [hdec_k, C3Action.pow_one]
        exact hzero.2
      · have hbeq1 : (idx.val == 3 * k + 1) = false := beq_false_of_ne h1
        simp [hbeq1] at hcs

end Soundness

end EGLinearC3
