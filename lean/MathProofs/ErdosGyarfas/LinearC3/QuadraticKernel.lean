import MathProofs.ErdosGyarfas.LinearC3.FpKernel

/-!
# Characteristics `2` and `5` quadratic-field certificate kernel (`QuadraticKernel`)

Verifies per-quotient-vector flat-table collision certificates for `p ∈ {2, 5}` where
`z² + z + 1` is irreducible over `𝔽_p`:
- Side 0 (`fixedSubgroup act`, `T = id`): `FpRow` table over `𝔽_p` (`FpKernel`).
- Side 1 (`compSubgroup act`, `I + T + T² = 0`): `QuadRow` table over `𝔽_p[z]/(z² + z + 1)`
  (`EisModP p`), using pure `Nat` arithmetic modulo `p` and zero field inversions.
-/

namespace EGLinearC3

/-! ## Computable `𝔽_p[z]/(z² + z + 1)` arithmetic and row-table checker -/

abbrev Quad := ℕ × ℕ
abbrev QuadRow := Option (List Quad)

def quadZero : Quad := (0, 0)
def quadOne : Quad := (1, 0)

def quadAdd (p : ℕ) (x y : Quad) : Quad :=
  ((x.1 + y.1) % p, (x.2 + y.2) % p)

def quadNeg (p : ℕ) (x : Quad) : Quad :=
  (((p - 1) * x.1) % p, ((p - 1) * x.2) % p)

def quadSub (p : ℕ) (x y : Quad) : Quad :=
  ((x.1 + (p - 1) * y.1) % p, (x.2 + (p - 1) * y.2) % p)

def quadMul (p : ℕ) (x y : Quad) : Quad :=
  ((x.1 * y.1 + (p - 1) * (x.2 * y.2)) % p,
   (x.1 * y.2 + x.2 * y.1 + (p - 1) * (x.2 * y.2)) % p)

def quadPow (p e : ℕ) : Quad :=
  if e == 0 then (1, 0)
  else if e == 1 then (0, 1)
  else (p - 1, p - 1)

def getQuad (l : List Quad) (i : ℕ) : Quad := l.getD i quadZero

def addAtQuad (p : ℕ) : List Quad → ℕ → Quad → List Quad
  | [], _, _ => []
  | x :: xs, 0, v => quadAdd p x v :: xs
  | x :: xs, n + 1, v => x :: addAtQuad p xs n v

def subVecQuad (p r : ℕ) (a b : List Quad) : List Quad :=
  (List.range r).map (fun j => quadSub p (getQuad a j) (getQuad b j))

def unitQuadVec (r k : ℕ) : List Quad :=
  (List.range r).map (fun j => if j == k then quadOne else quadZero)

def initQuadRowsPinned (r q : ℕ) : List QuadRow :=
  match BaseKind.firstNonzeroDigit r q with
  | none => List.replicate r none
  | some k => (List.range r).map (fun i => if i == k then some (unitQuadVec r k) else none)

def validQuadRows (r : ℕ) (rows : List QuadRow) : Bool :=
  rows.length == r &&
  allLt r (fun i =>
    match rows.getD i none with
    | none => true
    | some cs =>
        cs.length == r && getQuad cs i == quadOne &&
        allLt r (fun j =>
          if j == i then true
          else match rows.getD j none with
               | none => true
               | some _ => getQuad cs j == quadZero))

def reduceQuadEntry (p r : ℕ) (rows : List QuadRow) (v : List Quad) (j : ℕ) : Quad :=
  match rows.getD j none with
  | some _ => quadZero
  | none =>
      let rec go : ℕ → Quad → Quad
        | 0, acc => acc
        | i + 1, acc =>
            match rows.getD i none with
            | none => go i acc
            | some ri =>
                let pr := quadMul p (getQuad v i) (getQuad ri j)
                go i (acc.1 + pr.1, acc.2 + pr.2)
      let s := go r quadZero
      (((getQuad v j).1 + (p - 1) * s.1) % p, ((getQuad v j).2 + (p - 1) * s.2) % p)

def reduceQuad (p r : ℕ) (rows : List QuadRow) (v : List Quad) : List Quad :=
  (List.range r).map (reduceQuadEntry p r rows v)

def firstNonzeroQuad (r : ℕ) (v : List Quad) : Option ℕ :=
  (List.range r).find? (fun i => getQuad v i != quadZero)

def checkQuadStep (p r : ℕ) (rows : List QuadRow) (d : List Quad) (rows' : List QuadRow) : ℕ :=
  let red := reduceQuad p r rows d
  match firstNonzeroQuad r red with
  | none => if rows == rows' then 1 else 0
  | some piv =>
      match rows.getD piv none, rows'.getD piv none with
      | none, some rNew =>
          let u := getQuad red piv
          if (u.1 != 0 || u.2 != 0) && Nat.blt u.1 p && Nat.blt u.2 p then
            let okNew := allLt r (fun j => quadMul p u (getQuad rNew j) == getQuad red j)
            let okOld := allLt r (fun i =>
              if i == piv then true
              else match rows.getD i none, rows'.getD i none with
                   | none, none => true
                   | some ri, some ri' =>
                       let c := getQuad ri piv
                       allLt r (fun j =>
                         quadAdd p (getQuad ri' j) (quadMul p c (getQuad rNew j)) ==
                           ((getQuad ri j).1 % p, (getQuad ri j).2 % p))
                   | _, _ => false)
            if okNew && okOld then 2 else 0
          else 0
      | _, _ => 0

def quadWalkStep (B : BaseKind) (p q walkBits k : ℕ)
    (st : ℕ × List ℕ × List Quad) : ℕ × List ℕ × List Quad :=
  let (e, f0, f1) := st
  let u := walkVert walkBits k
  let v := walkVert walkBits (k + 1)
  if u < v then
    match B.chordIdxOrdered u v with
    | some idx =>
        ((e + BaseKind.qDigit q idx) % 3,
         addAtFp p f0 idx 1,
         addAtQuad p f1 idx (quadPow p e))
    | none => (e, f0, f1)
  else
    match B.chordIdxOrdered v u with
    | some idx =>
        let e' := (e + 3 - BaseKind.qDigit q idx) % 3
        (e',
         addAtFp p f0 idx (p - 1),
         addAtQuad p f1 idx (quadNeg p (quadPow p e')))
    | none => (e, f0, f1)

def quadWalkState (B : BaseKind) (p q walkBits : ℕ) : ℕ → ℕ × List ℕ × List Quad
  | 0 => (0, List.replicate B.numChords 0, List.replicate B.numChords quadZero)
  | k + 1 => quadWalkStep B p q walkBits k (quadWalkState B p q walkBits k)

def quadWalkTraceGo (B : BaseKind) (p q walkBits : ℕ) :
    ℕ → ℕ → ℕ × List ℕ × List Quad →
      List (ℕ × ℕ × List ℕ × List Quad) → List (ℕ × ℕ × List ℕ × List Quad)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, k, st, acc =>
      let st' := quadWalkStep B p q walkBits k st
      quadWalkTraceGo B p q walkBits fuel (k + 1) st'
        ((walkVert walkBits (k + 1), st'.1, st'.2.1, st'.2.2) :: acc)

def quadWalkTrace (B : BaseKind) (p q walkBits L : ℕ) : List (ℕ × ℕ × List ℕ × List Quad) :=
  let f0 := List.replicate B.numChords 0
  let f1 := List.replicate B.numChords quadZero
  quadWalkTraceGo B p q walkBits L 0 (0, f0, f1) [(walkVert walkBits 0, 0, f0, f1)]

structure QuadNode where
  walkPow : ℕ
  walkBits : ℕ
  rows0 : List FpRow
  rows1 : List QuadRow
  links : List ℕ

instance : Inhabited QuadNode := ⟨⟨2, 0, [], [], []⟩⟩

structure QuadCert where
  q : ℕ
  nodes : List QuadNode

def checkQuadNode (B : BaseKind) (p q : ℕ) (nodes : List QuadNode) (nd : QuadNode) : Bool :=
  let r := B.numChords
  let L := walkLen nd.walkPow
  validFpRows r nd.rows0 &&
  validQuadRows r nd.rows1 &&
  walkValid B nd.walkPow nd.walkBits &&
  let tr := quadWalkTrace B p q nd.walkBits L
  let (_, eL, f0L, f1L) := tr.getD L (0, 0, [], [])
  eL == 0 &&
  (firstNonzeroFp r (reduceFp p r nd.rows0 f0L)).isNone &&
  (firstNonzeroQuad r (reduceQuad p r nd.rows1 f1L)).isNone &&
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
              let s0 := checkFpStep p r nd.rows0 (subVecFp p r f0i f0j) ch.rows0
              let s1 := checkQuadStep p r nd.rows1 (subVecQuad p r f1i f1j) ch.rows1
              s0 != 0 && s1 != 0 && (s0 == 2 || s1 == 2)
            else false
      else true))

def checkQuadCert (B : BaseKind) (p : ℕ) (cert : QuadCert) : Bool :=
  let r := B.numChords
  Nat.blt 0 cert.nodes.length &&
  let root := cert.nodes.getD 0 default
  root.rows0 == initFpRows r &&
  root.rows1 == initQuadRowsPinned r cert.q &&
  allLt cert.nodes.length (fun s =>
    checkQuadNode B p cert.q cert.nodes (cert.nodes.getD s default))

/-! ## Semantic evaluation and soundness proof -/

section Soundness

def evalQuad {p r : ℕ} {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    (cs : List Quad) (x : Fin r → A₁) : A₁ :=
  ∑ j : Fin r, em.smul (getQuad cs j.val).1 (getQuad cs j.val).2 (x j)

def SatQuadRows {p r : ℕ} {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    (rows : List QuadRow) (x : Fin r → A₁) : Prop :=
  ∀ i : Fin r, ∀ cs, rows.getD i.val none = some cs → evalQuad em cs x = 0

private theorem getD_eq_getElem_q {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem getQuad_addAtQuad (p : ℕ) (l : List Quad) (idx : ℕ) (v : Quad) (j : ℕ)
    (hidx : idx < l.length) :
    getQuad (addAtQuad p l idx v) j = if j = idx then quadAdd p (getQuad l j) v else getQuad l j := by
  induction l generalizing idx j with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => simp [addAtQuad, getQuad]
      | succ j => simp [addAtQuad, getQuad]
    | succ idx =>
      cases j with
      | zero => simp [addAtQuad, getQuad]
      | succ j =>
        simp only [addAtQuad, getQuad, List.getD_cons_succ]
        have := ih idx j (by simpa using hidx)
        simpa [getQuad] using this

private theorem length_addAtQuad (p : ℕ) (l : List Quad) (idx : ℕ) (v : Quad) :
    (addAtQuad p l idx v).length = l.length := by
  induction l generalizing idx with
  | nil => rfl
  | cons x xs ih => cases idx <;> simp [addAtQuad, ih]

private theorem smul_quadAdd {p : ℕ} {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    (a b : Quad) (m : A₁) :
    em.smul (quadAdd p a b).1 (quadAdd p a b).2 m = em.smul a.1 a.2 m + em.smul b.1 b.2 m := by
  unfold quadAdd
  dsimp only
  rw [em.smul_mod, em.smul_add_left]

private theorem smul_quadNeg {p : ℕ} (hp : 0 < p) {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    (a : Quad) (m : A₁) :
    em.smul (quadNeg p a).1 (quadNeg p a).2 m = -em.smul a.1 a.2 m := by
  unfold quadNeg
  dsimp only
  rw [em.smul_mod]
  unfold EisModP.smul
  rw [mul_nsmul', mul_nsmul', nsmul_neg_of_tor hp em.tor, nsmul_neg_of_tor hp em.tor]
  abel

private theorem smul_quadSub {p : ℕ} (hp : 0 < p) {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    (a b : Quad) (m : A₁) :
    em.smul (quadSub p a b).1 (quadSub p a b).2 m = em.smul a.1 a.2 m - em.smul b.1 b.2 m := by
  unfold quadSub
  dsimp only
  rw [em.smul_mod, em.smul_add_left]
  have hneg : em.smul ((p - 1) * b.1) ((p - 1) * b.2) m = -em.smul b.1 b.2 m := by
    rw [← em.smul_mod]
    exact smul_quadNeg hp em b m
  rw [hneg, sub_eq_add_neg]

private theorem smul_quadMul {p : ℕ} (hp : 0 < p) {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    (a b : Quad) (m : A₁) :
    em.smul (quadMul p a b).1 (quadMul p a b).2 m = em.smul a.1 a.2 (em.smul b.1 b.2 m) :=
  (em.smul_mul_mod hp a.1 a.2 b.1 b.2 m).symm

private theorem smul_sum {p : ℕ} {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    {ι : Type*} (s : Finset ι) (a b : ℕ) (f : ι → A₁) :
    em.smul a b (∑ i ∈ s, f i) = ∑ i ∈ s, em.smul a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [em.smul_zero_right]
  | insert x s hx ih => rw [Finset.sum_insert hx, em.smul_map_add, ih, Finset.sum_insert hx]

private theorem smul_sum_left {p : ℕ} {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (m : A₁) :
    em.smul (∑ i ∈ s, f i) (∑ i ∈ s, g i) m = ∑ i ∈ s, em.smul (f i) (g i) m := by
  unfold EisModP.smul
  rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]

private theorem evalQuad_subVecQuad {p r : ℕ} (hp : 0 < p) {A₁ : Type*} [AddCommGroup A₁]
    (em : EisModP p A₁) (a b : List Quad) (x : Fin r → A₁) :
    evalQuad em (subVecQuad p r a b) x = evalQuad em a x - evalQuad em b x := by
  unfold evalQuad subVecQuad
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getQuad, getD_map_range_fp r _ quadZero j.val j.isLt, smul_quadSub hp em]

private theorem evalQuad_addAtQuad {p r : ℕ} {A₁ : Type*} [AddCommGroup A₁] (em : EisModP p A₁)
    (l : List Quad) (idx : ℕ) (v : Quad) (hlen : l.length = r) (hidx : idx < r) (x : Fin r → A₁) :
    evalQuad em (addAtQuad p l idx v) x = evalQuad em l x + em.smul v.1 v.2 (x ⟨idx, hidx⟩) := by
  unfold evalQuad
  have hterm : ∀ j : Fin r,
      let c := getQuad (addAtQuad p l idx v) j.val
      em.smul c.1 c.2 (x j) =
      em.smul (getQuad l j.val).1 (getQuad l j.val).2 (x j) +
        if j = ⟨idx, hidx⟩ then em.smul v.1 v.2 (x j) else 0 := by
    intro j
    dsimp only
    rw [getQuad_addAtQuad p l idx v j.val (hlen ▸ hidx)]
    by_cases hj : j = ⟨idx, hidx⟩
    · subst hj
      simp only [ite_true, smul_quadAdd]
    · have hne : j.val ≠ idx := Fin.val_ne_of_ne hj
      simp [hj, hne]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem firstNonzeroQuad_isNone_imp {r : ℕ} {v : List Quad}
    (h : (firstNonzeroQuad r v).isNone = true) : ∀ j < r, getQuad v j = quadZero := by
  intro j hj
  unfold firstNonzeroQuad at h
  cases hf : (List.range r).find? (fun i => getQuad v i != quadZero) with
  | some _ => rw [hf] at h; simp at h
  | none =>
    have hfalse := List.find?_eq_none.1 hf j (List.mem_range.2 hj)
    simp only [bne_iff_ne, ne_eq, not_not] at hfalse
    exact hfalse

private theorem firstNonzeroQuad_eq_some_imp {r : ℕ} {v : List Quad} {piv : ℕ}
    (h : firstNonzeroQuad r v = some piv) : piv < r ∧ getQuad v piv ≠ quadZero := by
  unfold firstNonzeroQuad at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨List.mem_range.1 hmem, bne_iff_ne.1 hpred⟩

private theorem evalQuad_eq_zero_of_firstNonzeroQuad_isNone {p r : ℕ} {A₁ : Type*}
    [AddCommGroup A₁] (em : EisModP p A₁) {v : List Quad}
    (h : (firstNonzeroQuad r v).isNone = true) (x : Fin r → A₁) :
    evalQuad em v x = 0 := by
  unfold evalQuad
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [firstNonzeroQuad_isNone_imp h j.val j.isLt, quadZero, em.smul_zero_left]

private theorem reduceQuadEntry_go_eq (p r : ℕ) (rows : List QuadRow) (v : List Quad) (j : ℕ) :
    ∀ k ≤ r, ∀ acc : Quad,
      ((reduceQuadEntry.go p rows v j k acc).1 =
        acc.1 + ∑ i : Fin r, if i.val < k then
          match rows.getD i.val none with
          | none => 0
          | some ri => (quadMul p (getQuad v i.val) (getQuad ri j)).1
        else 0) ∧
      ((reduceQuadEntry.go p rows v j k acc).2 =
        acc.2 + ∑ i : Fin r, if i.val < k then
          match rows.getD i.val none with
          | none => 0
          | some ri => (quadMul p (getQuad v i.val) (getQuad ri j)).2
        else 0) := by
  intro k
  induction k with
  | zero => intro _ acc; simp [reduceQuadEntry.go]
  | succ k ih =>
    intro hk acc
    unfold reduceQuadEntry.go
    have hsplit : ∀ f : ℕ → ℕ,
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
          · have hieq : i = ⟨k, by omega⟩ := Fin.ext heq; simp [hieq]
          · have hne : i ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
            simp [hik, hne, show ¬ (i.val < k + 1) by omega]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    cases hrow : rows.getD k none with
    | none =>
      dsimp only
      rcases ih (by omega) acc with ⟨h1, h2⟩
      have hs1 := hsplit (fun m => match rows.getD m none with
        | none => 0 | some ri => (quadMul p (getQuad v m) (getQuad ri j)).1)
      have hs2 := hsplit (fun m => match rows.getD m none with
        | none => 0 | some ri => (quadMul p (getQuad v m) (getQuad ri j)).2)
      exact ⟨by rw [h1, hs1, hrow, add_zero], by rw [h2, hs2, hrow, add_zero]⟩
    | some ri =>
      dsimp only
      rcases ih (by omega) (acc.1 + (quadMul p (getQuad v k) (getQuad ri j)).1,
        acc.2 + (quadMul p (getQuad v k) (getQuad ri j)).2) with ⟨h1, h2⟩
      have hs1 := hsplit (fun m => match rows.getD m none with
        | none => 0 | some ri => (quadMul p (getQuad v m) (getQuad ri j)).1)
      have hs2 := hsplit (fun m => match rows.getD m none with
        | none => 0 | some ri => (quadMul p (getQuad v m) (getQuad ri j)).2)
      exact ⟨by rw [h1, hs1, hrow]; dsimp only; ring, by rw [h2, hs2, hrow]; dsimp only; ring⟩

/-- Key reduction identity over `𝔽_p[z]/(z² + z + 1)`. -/
theorem evalQuad_reduceQuad {p r : ℕ} (hp : 0 < p) {A₁ : Type*} [AddCommGroup A₁]
    (em : EisModP p A₁) {rows : List QuadRow} (hval : validQuadRows r rows = true)
    (v : List Quad) {x : Fin r → A₁} (hsat : SatQuadRows em rows x) :
    evalQuad em (reduceQuad p r rows v) x = evalQuad em v x := by
  have hval' := hval
  unfold validQuadRows at hval'
  simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hval'
  rcases hval' with ⟨_, hrows_ok⟩
  have hpiv_eq : ∀ i : Fin r, ∀ ri, rows.getD i.val none = some ri →
      em.smul (getQuad v i.val).1 (getQuad v i.val).2 (x i) +
        ∑ j : Fin r, (if (rows.getD j.val none).isNone then
          let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
          em.smul pr.1 pr.2 (x j) else 0) = 0 := by
    intro i ri hri
    have hri_ok := hrows_ok i.val i.isLt
    rw [hri] at hri_ok
    simp only [Bool.and_eq_true, beq_iff_eq, allLt_eq_true_iff] at hri_ok
    have hdiag : getQuad ri i.val = quadOne := hri_ok.1.2
    have hoff : ∀ j : Fin r, j ≠ i → (rows.getD j.val none).isSome → getQuad ri j.val = quadZero := by
      intro j hne hsome
      have hj := hri_ok.2 j.val j.isLt
      have hne' : j.val ≠ i.val := Fin.val_ne_of_ne hne
      simp only [hne', ite_false] at hj
      cases h : rows.getD j.val none with
      | none => rw [h] at hsome; simp at hsome
      | some _ => rw [h] at hj; exact beq_iff_eq.1 hj
    have hev : evalQuad em ri x = 0 := hsat i ri hri
    have hsplit_ri : evalQuad em ri x = x i +
        ∑ j : Fin r, if (rows.getD j.val none).isNone then
          em.smul (getQuad ri j.val).1 (getQuad ri j.val).2 (x j) else 0 := by
      unfold evalQuad
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, quadOne, em.smul_one]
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
        rw [hoff j hne (by rw [h]; rfl), quadZero, em.smul_zero_left]
    rw [hsplit_ri] at hev
    have hsc := congrArg (em.smul (getQuad v i.val).1 (getQuad v i.val).2) hev
    rw [em.smul_zero_right, em.smul_map_add, smul_sum] at hsc
    refine Eq.trans ?_ hsc
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact smul_quadMul hp em (getQuad v i.val) (getQuad ri j.val) (x j)
    · exact (em.smul_zero_right _ _).symm
  have hred : evalQuad em (reduceQuad p r rows v) x =
      ∑ j : Fin r, if (rows.getD j.val none).isNone then
        em.smul (getQuad v j.val).1 (getQuad v j.val).2 (x j) -
          ∑ i : Fin r, match rows.getD i.val none with
            | none => (0 : A₁)
            | some ri =>
                let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
                em.smul pr.1 pr.2 (x j)
      else 0 := by
    unfold evalQuad reduceQuad
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getQuad, getD_map_range_fp r _ quadZero j.val j.isLt]
    unfold reduceQuadEntry
    cases h : rows.getD j.val none with
    | some _ => simp [quadZero, em.smul_zero_left]
    | none =>
      simp only [Option.isNone_none, ite_true]
      have hgo := reduceQuadEntry_go_eq p r rows v j.val r (le_refl r) quadZero
      rcases hgo with ⟨hgo1, hgo2⟩
      simp only [quadZero, zero_add, Fin.is_lt, ite_true] at hgo1 hgo2
      rw [show quadZero = (0, 0) from rfl, hgo1, hgo2, em.smul_mod, em.smul_add_left]
      have hneg : em.smul
          ((p - 1) * ∑ i : Fin r, match rows.getD i.val none with
            | none => 0
            | some ri => (quadMul p (getQuad v i.val) (getQuad ri j.val)).1)
          ((p - 1) * ∑ i : Fin r, match rows.getD i.val none with
            | none => 0
            | some ri => (quadMul p (getQuad v i.val) (getQuad ri j.val)).2) (x j) =
          -(∑ i : Fin r, match rows.getD i.val none with
            | none => (0 : A₁)
            | some ri =>
                let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
                em.smul pr.1 pr.2 (x j)) := by
        have h1 := smul_quadNeg hp em
          (∑ i : Fin r, match rows.getD i.val none with
            | none => 0
            | some ri => (quadMul p (getQuad v i.val) (getQuad ri j.val)).1,
           ∑ i : Fin r, match rows.getD i.val none with
            | none => 0
            | some ri => (quadMul p (getQuad v i.val) (getQuad ri j.val)).2) (x j)
        unfold quadNeg at h1
        dsimp only at h1
        rw [em.smul_mod] at h1
        rw [h1, smul_sum_left]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        cases rows.getD i.val none with
        | none => exact em.smul_zero_left _
        | some _ => rfl
      rw [hneg, sub_eq_add_neg]
  rw [hred]
  have hswap : (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ∑ i : Fin r, match rows.getD i.val none with
          | none => (0 : A₁)
          | some ri =>
              let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
              em.smul pr.1 pr.2 (x j)
      else 0) =
      ∑ i : Fin r, match rows.getD i.val none with
        | none => (0 : A₁)
        | some ri =>
            ∑ j : Fin r, if (rows.getD j.val none).isNone then
              let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
              em.smul pr.1 pr.2 (x j) else 0 := by
    trans (∑ j : Fin r, ∑ i : Fin r,
      if (rows.getD j.val none).isNone then
        match rows.getD i.val none with
        | none => (0 : A₁)
        | some ri =>
            let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
            em.smul pr.1 pr.2 (x j)
      else 0)
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases rows.getD i.val none with
      | none => simp
      | some _ => rfl
  have hsplit_lhs : (∑ j : Fin r, if (rows.getD j.val none).isNone then
        em.smul (getQuad v j.val).1 (getQuad v j.val).2 (x j) -
          ∑ i : Fin r, match rows.getD i.val none with
            | none => (0 : A₁)
            | some ri =>
                let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
                em.smul pr.1 pr.2 (x j)
      else 0) =
      (∑ j : Fin r, if (rows.getD j.val none).isNone then
        em.smul (getQuad v j.val).1 (getQuad v j.val).2 (x j) else 0) -
      (∑ j : Fin r, if (rows.getD j.val none).isNone then
        ∑ i : Fin r, match rows.getD i.val none with
          | none => (0 : A₁)
          | some ri =>
              let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
              em.smul pr.1 pr.2 (x j)
      else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit_lhs, hswap]
  have hpiv_sum : (∑ i : Fin r, match rows.getD i.val none with
        | none => (0 : A₁)
        | some ri =>
            ∑ j : Fin r, if (rows.getD j.val none).isNone then
              let pr := quadMul p (getQuad v i.val) (getQuad ri j.val)
              em.smul pr.1 pr.2 (x j) else 0) =
      -(∑ i : Fin r, if (rows.getD i.val none).isSome then
        em.smul (getQuad v i.val).1 (getQuad v i.val).2 (x i) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : rows.getD i.val none with
    | none => simp
    | some ri =>
      simp only [Option.isSome_some, ite_true]
      exact eq_neg_of_add_eq_zero_right (hpiv_eq i ri h)
  rw [hpiv_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
  unfold evalQuad
  refine Finset.sum_congr rfl fun j _ => ?_
  cases rows.getD j.val none <;> simp

private theorem checkQuadStep_ne_zero_iff (p r : ℕ) (rows : List QuadRow) (d : List Quad)
    (rows' : List QuadRow) :
    checkQuadStep p r rows d rows' ≠ 0 →
      checkQuadStep p r rows d rows' = 1 ∨ checkQuadStep p r rows d rows' = 2 := by
  unfold checkQuadStep
  dsimp only
  cases firstNonzeroQuad r (reduceQuad p r rows d) with
  | none => split_ifs <;> simp
  | some piv =>
    dsimp only
    cases rows.getD piv none with
    | some _ => simp
    | none =>
      cases rows'.getD piv none with
      | none => simp
      | some rNew =>
        dsimp only
        split_ifs <;> simp

/-- Soundness of `checkQuadStep` for `p ∈ {2, 5}`. -/
theorem checkQuadStep_sound {p r : ℕ} (hp : p = 2 ∨ p = 5) {A₁ : Type*} [AddCommGroup A₁]
    (em : EisModP p A₁) {rows rows' : List QuadRow}
    (hval : validQuadRows r rows = true) (hval' : validQuadRows r rows' = true)
    {d : List Quad} {x : Fin r → A₁}
    (hsat : SatQuadRows em rows x) (hd : evalQuad em d x = 0)
    (hstep : checkQuadStep p r rows d rows' ≠ 0) :
    SatQuadRows em rows' x ∧
    (checkQuadStep p r rows d rows' = 1 → fpCountPivots rows' = fpCountPivots rows) ∧
    (checkQuadStep p r rows d rows' = 2 → fpCountPivots rows' = fpCountPivots rows + 1) := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> omega
  have hlen : rows.length = r := by
    unfold validQuadRows at hval
    simp only [Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1
  have hlen' : rows'.length = r := by
    unfold validQuadRows at hval'
    simp only [Bool.and_eq_true, beq_iff_eq] at hval'; exact hval'.1
  unfold checkQuadStep at hstep ⊢
  dsimp only at hstep ⊢
  generalize hfn : firstNonzeroQuad r (reduceQuad p r rows d) = fn at hstep ⊢
  cases fn with
  | none =>
    dsimp only at hstep ⊢
    by_cases heq : (rows == rows') = true
    · simp only [heq, ite_true] at hstep ⊢
      have hr : rows = rows' := beq_iff_eq.1 heq
      subst hr
      exact ⟨hsat, fun _ => rfl, (fun h => by cases h)⟩
    · have hf : (rows == rows') = false := Bool.eq_false_iff.2 heq
      simp only [hf, Bool.false_eq_true, ite_false] at hstep
      exact absurd rfl hstep
  | some piv =>
    dsimp only at hstep ⊢
    have hpiv_lt : piv < r := (firstNonzeroQuad_eq_some_imp hfn).1
    generalize hrp : rows.getD piv none = rp at hstep ⊢
    cases rp with
    | some _ => dsimp only at hstep; exact absurd rfl hstep
    | none =>
      generalize hrp' : rows'.getD piv none = rp' at hstep ⊢
      cases rp' with
      | none => dsimp only at hstep; exact absurd rfl hstep
      | some rNew =>
        dsimp only at hstep ⊢
        set red := reduceQuad p r rows d
        set u := getQuad red piv
        by_cases hu : ((u.1 != 0 || u.2 != 0) && Nat.blt u.1 p && Nat.blt u.2 p) = true
        · simp only [hu, ite_true] at hstep ⊢
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Nat.blt_eq] at hu
          rcases hu with ⟨⟨hunz, hu1⟩, hu2⟩
          set okNew := allLt r (fun j => quadMul p u (getQuad rNew j) == getQuad red j)
          set okOld := allLt r (fun i =>
            if i == piv then true
            else match rows.getD i none, rows'.getD i none with
                 | none, none => true
                 | some ri, some ri' =>
                     let c := getQuad ri piv
                     allLt r (fun j =>
                       quadAdd p (getQuad ri' j) (quadMul p c (getQuad rNew j)) ==
                         ((getQuad ri j).1 % p, (getQuad ri j).2 % p))
                 | _, _ => false)
          by_cases hok : (okNew && okOld) = true
          · simp only [hok, ite_true] at hstep ⊢
            simp only [Bool.and_eq_true] at hok
            rcases hok with ⟨hokNew, hokOld⟩
            have hokNew' := (allLt_eq_true_iff r _).1 hokNew
            have hokOld' := (allLt_eq_true_iff r _).1 hokOld
            have hred0 : evalQuad em red x = 0 := by
              rw [evalQuad_reduceQuad hp0 em hval d hsat, hd]
            have hrNew0 : evalQuad em rNew x = 0 := by
              apply em.smul_eq_zero_imp hp hu1 hu2 hunz
              unfold evalQuad at hred0 ⊢
              rw [smul_sum, ← hred0]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj : quadMul p u (getQuad rNew j.val) = getQuad red j.val :=
                beq_iff_eq.1 (hokNew' j.val j.isLt)
              rw [← smul_quadMul hp0 em u (getQuad rNew j.val) (x j), hj]
            refine ⟨?_, (fun h => by cases h), fun _ => ?_⟩
            · intro i cs hcs
              by_cases hip : i.val = piv
              · rw [hip, hrp'] at hcs
                cases hcs
                exact hrNew0
              · have hi := hokOld' i.val i.isLt
                have hbeq : (i.val == piv) = false := beq_false_of_ne hip
                simp only [hbeq, Bool.false_eq_true, ite_false] at hi
                cases hri : rows.getD i.val none with
                | none => rw [hri, hcs] at hi; simp at hi
                | some ri =>
                  rw [hri, hcs] at hi
                  have hforall := (allLt_eq_true_iff r _).1 hi
                  have hri0 : evalQuad em ri x = 0 := hsat i ri hri
                  have hcomb : evalQuad em cs x +
                      em.smul (getQuad ri piv).1 (getQuad ri piv).2 (evalQuad em rNew x) =
                      evalQuad em ri x := by
                    unfold evalQuad
                    rw [smul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    have hj : quadAdd p (getQuad cs j.val) (quadMul p (getQuad ri piv) (getQuad rNew j.val)) =
                        ((getQuad ri j.val).1 % p, (getQuad ri j.val).2 % p) :=
                      beq_iff_eq.1 (hforall j.val j.isLt)
                    rw [← smul_quadMul hp0 em, ← smul_quadAdd em, hj]
                    exact em.smul_mod _ _ _
                  rw [hrNew0, em.smul_zero_right, add_zero, hri0] at hcomb
                  exact hcomb
            · rw [fpCountPivots_eq_sum rows', fpCountPivots_eq_sum rows]
              have hsum_eq : ∀ (l : List QuadRow) (hl : l.length = r),
                  (∑ i : Fin l.length, if (l.getD i.val none).isSome then 1 else 0) =
                  ∑ i : Fin r, if (l.getD i.val none).isSome then 1 else 0 := by
                intro l hl; subst hl; rfl
              rw [hsum_eq rows' hlen', hsum_eq rows hlen]
              let pivF : Fin r := ⟨piv, hpiv_lt⟩
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pivF),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ pivF)]
              have hp1 : (rows'.getD pivF.val none).isSome = true := by
                change (rows'.getD piv none).isSome = true; rw [hrp']; rfl
              have hp0' : (rows.getD pivF.val none).isSome = false := by
                change (rows.getD piv none).isSome = false; rw [hrp]; rfl
              simp only [hp1, hp0', ite_true, Bool.false_eq_true, ite_false, zero_add]
              have hrest : (∑ i ∈ Finset.univ.erase pivF,
                  if (rows'.getD i.val none).isSome then 1 else 0) =
                  ∑ i ∈ Finset.univ.erase pivF,
                    if (rows.getD i.val none).isSome then 1 else 0 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne : i.val ≠ piv := Fin.val_ne_of_ne (Finset.mem_erase.1 hi).1
                have hiok := hokOld' i.val i.isLt
                have hbeq : (i.val == piv) = false := beq_false_of_ne hne
                simp only [hbeq, Bool.false_eq_true, ite_false] at hiok
                cases h1 : rows.getD i.val none <;> cases h2 : rows'.getD i.val none
                · rfl
                · rw [h1, h2] at hiok; simp at hiok
                · rw [h1, h2] at hiok; simp at hiok
                · rfl
              rw [hrest, add_comm]
          · have hokf : (okNew && okOld) = false := Bool.eq_false_iff.2 hok
            simp only [hokf, Bool.false_eq_true, ite_false] at hstep
            exact absurd rfl hstep
        · have huf : ((u.1 != 0 || u.2 != 0) && Nat.blt u.1 p && Nat.blt u.2 p) = false :=
            Bool.eq_false_iff.2 hu
          simp only [huf, Bool.false_eq_true, ite_false] at hstep
          exact absurd rfl hstep

private theorem quadWalkTrace_getD (B : BaseKind) (p q walkBits L : ℕ) :
    ∀ k ≤ L, (quadWalkTrace B p q walkBits L).getD k (0, 0, [], []) =
      let (e, f0, f1) := quadWalkState B p q walkBits k
      (walkVert walkBits k, e, f0, f1) := by
  have hgo : ∀ (fuel k : ℕ) (acc : List (ℕ × ℕ × List ℕ × List Quad)),
      acc.length = k + 1 →
      (∀ t ≤ k, acc.reverse.getD t (0, 0, [], []) =
        let (e, f0, f1) := quadWalkState B p q walkBits t
        (walkVert walkBits t, e, f0, f1)) →
      ∀ t ≤ k + fuel,
        (quadWalkTraceGo B p q walkBits fuel k (quadWalkState B p q walkBits k) acc).getD
          t (0, 0, [], []) =
          let (et, f0t, f1t) := quadWalkState B p q walkBits t
          (walkVert walkBits t, et, f0t, f1t) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k acc _ hacc t ht
      simpa [quadWalkTraceGo] using hacc t ht
    | succ fuel ih =>
      intro k acc hlen hacc t ht
      unfold quadWalkTraceGo
      dsimp only
      set st1 := quadWalkState B p q walkBits (k + 1)
      change (quadWalkTraceGo B p q walkBits fuel (k + 1) st1
        ((walkVert walkBits (k + 1), st1.1, st1.2.1, st1.2.2) :: acc)).getD
        t (0, 0, [], []) = _
      refine ih (k + 1) ((walkVert walkBits (k + 1), st1.1, st1.2.1, st1.2.2) :: acc)
        (by simp [hlen]) ?_ t (by omega)
      intro s hs
      rw [List.reverse_cons]
      by_cases hsk : s ≤ k
      · have hlt : s < acc.reverse.length := by simp [hlen]; omega
        rw [getD_eq_getElem_q _ _ _ (by simp [hlen]; omega),
            List.getElem_append_left hlt,
            ← getD_eq_getElem_q _ _ _ hlt]
        exact hacc s hsk
      · have hseq : s = k + 1 := by omega
        subst hseq
        rw [getD_eq_getElem_q _ _ _ (by simp [hlen]),
            List.getElem_append_right (by simp [hlen])]
        simp [hlen, st1]
  intro k hk
  let f0 := List.replicate B.numChords 0
  let f1 := List.replicate B.numChords quadZero
  exact hgo L 0 [(walkVert walkBits 0, 0, f0, f1)]
    rfl (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0
      rfl) k (by omega)

private theorem quadWalkState_len (B : BaseKind) (p q walkBits k : ℕ) :
    (quadWalkState B p q walkBits k).1 = walkExp B q walkBits k ∧
    (quadWalkState B p q walkBits k).2.1.length = B.numChords ∧
    (quadWalkState B p q walkBits k).2.2.length = B.numChords := by
  induction k with
  | zero => simp [quadWalkState, walkExp]
  | succ k ih =>
    rcases ih with ⟨he, h0, h1⟩
    unfold quadWalkState quadWalkStep walkExp stepExp
    dsimp only
    rw [he]
    split_ifs
    · cases B.chordIdxOrdered (walkVert walkBits k) (walkVert walkBits (k + 1)) with
      | none => exact ⟨rfl, h0, h1⟩
      | some idx => exact ⟨rfl, by rw [length_addAtFp, h0], by rw [length_addAtQuad, h1]⟩
    · cases B.chordIdxOrdered (walkVert walkBits (k + 1)) (walkVert walkBits k) with
      | none => exact ⟨rfl, h0, h1⟩
      | some idx => exact ⟨rfl, by rw [length_addAtFp, h0], by rw [length_addAtQuad, h1]⟩

private theorem quadPow_act {p : ℕ} (hp : 0 < p) {A₁ : Type*} [AddCommGroup A₁]
    (em : EisModP p A₁) (act₁ : C3Action A₁) (hZ : act₁.toFun = em.Z)
    (e : ℕ) (he : e < 3) (y : A₁) :
    em.smul (quadPow p e).1 (quadPow p e).2 y = act₁.pow (e : ZMod 3) y := by
  interval_cases e
  · simp [quadPow, em.smul_one, C3Action.pow_zero]
  · simp [quadPow, EisModP.smul, C3Action.pow_one, hZ]
  · simp only [quadPow, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
      EisModP.smul, Nat.cast_ofNat, C3Action.pow_two, hZ]
    rw [nsmul_neg_of_tor hp em.tor, nsmul_neg_of_tor hp em.tor]
    have h := eq_neg_of_add_eq_zero_right (em.poly y)
    rw [h]; abel

private theorem liftedGroup_trans_quad (B : BaseKind) {p : ℕ} (hp0 : 0 < p)
    {A₀ A₁ : Type*} [AddCommGroup A₀] [AddCommGroup A₁]
    (htor₀ : ∀ a : A₀, p • a = 0) (em₁ : EisModP p A₁) (act₁ : C3Action A₁)
    (hZ : act₁.toFun = em₁.Z)
    (q : ℕ) (a₀ : Fin B.numChords → A₀) (a₁ : Fin B.numChords → A₁)
    {walkPow walkBits : ℕ} (hvalid : walkValid B walkPow walkBits = true) :
    let actP : C3Action (A₀ × A₁) := (C3Action.trivial A₀).prod act₁
    ∀ (k : ℕ) (hk : k ≤ 2 ^ walkPow),
      let g := liftedGroup B
        (fun i => (⟨(a₀ i, a₁ i), decodeQ B.numChords q i⟩ : SemidirectC3 actP))
        hvalid k hk
      let (_, f0, f1) := quadWalkState B p q walkBits k
      g.trans = (evalFp f0 a₀, evalQuad em₁ f1 a₁) := by
  intro actP k
  induction k with
  | zero =>
    intro _
    dsimp only [liftedGroup, quadWalkState]
    ext
    · simp [evalFp, getFp]
    · simp [evalQuad, getQuad, quadZero, em₁.smul_zero_left]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hlen := quadWalkState_len B p q walkBits k
    have hexp_k := liftedGroup_exp B actP q (fun i => (a₀ i, a₁ i)) hvalid k (by omega)
    have hexp_lt : walkExp B q walkBits k < 3 := walkExp_lt B q walkBits k
    dsimp only [liftedGroup, quadWalkState, quadWalkStep, gaugedVoltage]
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
        · simp only [Prod.fst_add, actP, C3Action.prod_pow, C3Action.trivial_pow]
          rw [evalFp_addAtFp htor₀ _ idx 1 hlen.2.1 hidx_lt a₀, one_smul]
        · simp only [Prod.snd_add, actP, C3Action.prod_pow]
          rw [evalQuad_addAtQuad em₁ _ idx _ hlen.2.2 hidx_lt a₁,
              quadPow_act hp0 em₁ act₁ hZ _ hexp_lt]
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
        · simp only [Prod.fst_add, actP, C3Action.prod_pow, C3Action.trivial_pow,
            SemidirectC3.inv_trans, Prod.fst_neg]
          rw [evalFp_addAtFp htor₀ _ idx (p - 1) hlen.2.1 hidx_lt a₀,
              nsmul_neg_of_tor hp0 htor₀]
        · simp only [Prod.snd_add, actP, C3Action.prod_pow, SemidirectC3.inv_trans, Prod.snd_neg]
          rw [map_neg, ← act₁.pow_add, hen_zmod,
              evalQuad_addAtQuad em₁ _ idx _ hlen.2.2 hidx_lt a₁,
              smul_quadNeg hp0 em₁, quadPow_act hp0 em₁ act₁ hZ _ hen_lt]

/-- Main soundness theorem for a characteristic `p ∈ {2, 5}` quadratic certificate. -/
theorem checkQuadCert_sound (B : BaseKind) {p : ℕ} (hp : p = 2 ∨ p = 5)
    {A : Type*} [AddCommGroup A] (htor : ∀ a : A, p • a = 0) (act : C3Action A)
    (cert : QuadCert) (hcheck : checkQuadCert B p cert = true)
    (hcanon : BaseKind.IsCanonicalQ B.numChords cert.q)
    (a : Fin B.numChords → A) :
    HasSmallDyadicCycle
      (voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)))
        (gaugedVoltage_symm B _)).Adj 32 := by
  have hp_prime : Nat.Prime p := by rcases hp with rfl | rfl <;> decide
  have h3 : MulBij A 3 := mulBij_three_of_tor_two_or_five hp htor
  obtain ⟨f, hf_inj, hconj⟩ := exists_split_of_mulBij_three act h3
  let A₀ := fixedSubgroup act
  let A₁ := compSubgroup act
  let act₁ : C3Action A₁ := compAction act
  have htor₀ : ∀ x : A₀, p • x = 0 := fun x => by ext; exact htor x.1
  let em₁ : EisModP p A₁ := {
    tor := fun x => by ext; exact htor x.1
    Z := act₁.toFun
    poly := fun x => by ext; exact x.2
  }
  let actP : C3Action (A₀ × A₁) := (C3Action.trivial A₀).prod act₁
  let a' : Fin B.numChords → A₀ × A₁ := fun i => f.toAddMonoidHom (a i)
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
    ext ⟨u, g⟩ ⟨v, h⟩
    simp only [voltageLift]
    apply and_congr_right
    intro _
    have hmap : SemidirectC3.mapHom f
        (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)) u v) =
        gaugedVoltage B (fun i => (⟨a' i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actP)) u v := by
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
  -- Conjugate on `A₁` to zero the `A₁`-component of the first nonzero-exponent chord.
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : A₁, ∀ k, BaseKind.firstNonzeroDigit B.numChords cert.q = some k →
      (hk : k < B.numChords) → (a' ⟨k, hk⟩).2 + t₁ - act₁.toFun t₁ = 0 := by
    cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
    | none => exact ⟨0, fun _ h => by cases h⟩
    | some k =>
      have hk : k < B.numChords := List.mem_range.1 (List.mem_of_find?_eq_some hfd)
      obtain ⟨t₁, ht₁⟩ := hconj (a' ⟨k, hk⟩).2
      exact ⟨t₁, fun k' hk' _ => by cases hk'; exact ht₁⟩
  refine hasSmallDyadicCycle_of_gauged_conj B actP a' (decodeQ B.numChords cert.q) (0, t₁) ?_
  let a₀ : Fin B.numChords → A₀ := fun i =>
    (a' i + (0, t₁) - actP.pow (decodeQ B.numChords cert.q i) (0, t₁)).1
  let a₁ : Fin B.numChords → A₁ := fun i =>
    (a' i + (0, t₁) - actP.pow (decodeQ B.numChords cert.q i) (0, t₁)).2
  have ha_eq : ∀ i, a' i + (0, t₁) - actP.pow (decodeQ B.numChords cert.q i) (0, t₁) =
      (a₀ i, a₁ i) := fun _ => rfl
  simp_rw [ha_eq]
  unfold checkQuadCert at hcheck
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, allLt_eq_true_iff] at hcheck
  rcases hcheck with ⟨hpos, ⟨hroot0, hroot1⟩, hnodes_ok⟩
  have hnd_valid : ∀ s : Fin cert.nodes.length,
      let nd := cert.nodes.getD s.val default
      validFpRows B.numChords nd.rows0 = true ∧
      validQuadRows B.numChords nd.rows1 = true ∧
      walkValid B nd.walkPow nd.walkBits = true := by
    intro s
    have hs := hnodes_ok s.val s.isLt
    unfold checkQuadNode at hs
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨⟨⟨hv0, hv1⟩, hwalk⟩, _⟩
    exact ⟨hv0, hv1, hwalk⟩
  let adj : (Fin B.numChords → A₀ × A₁) →
      (Fin B.numVerts × SemidirectC3 actP) → (Fin B.numVerts × SemidirectC3 actP) → Prop :=
    fun x => (voltageLift B.graph
      (gaugedVoltage B (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actP)))
      (gaugedVoltage_symm B _)).Adj
  let certObj : Certificate (I := Fin cert.nodes.length) adj 32 := {
    region := fun s x =>
      let nd := cert.nodes.getD s.val default
      SatFpRows nd.rows0 (fun i => (x i).1) ∧ SatQuadRows em₁ nd.rows1 (fun i => (x i).2)
    rank := fun s =>
      let nd := cert.nodes.getD s.val default
      2 * B.numChords - (fpCountPivots nd.rows0 + fpCountPivots nd.rows1)
    power := fun s => (cert.nodes.getD s.val default).walkPow
    vertex := fun s x k =>
      liftedVert B (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actP))
        (hnd_valid s).2.2 k
    minPower := fun s => (walkValid_bounds (hnd_valid s).2.2).1
    maxLength := fun s => by
      have hle : (cert.nodes.getD s.val default).walkPow ≤ 5 :=
        (walkValid_bounds (hnd_valid s).2.2).2.1
      calc 2 ^ (cert.nodes.getD s.val default).walkPow ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hle
        _ = 32 := rfl
    closes := by
      intro s x hreg
      rcases hreg with ⟨hsat0, hsat1⟩
      have hs := hnodes_ok s.val s.isLt
      unfold checkQuadNode at hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨_, ⟨⟨heL_raw, h0L_raw⟩, h1L_raw⟩, _⟩
      let nd := cert.nodes.getD s.val default
      have hL_eq : walkLen nd.walkPow = 2 ^ nd.walkPow := walkLen_eq_pow nd.walkPow
      have htrL := quadWalkTrace_getD B p cert.q nd.walkBits (walkLen nd.walkPow)
        (walkLen nd.walkPow) (le_refl _)
      have heL : (quadWalkState B p cert.q nd.walkBits (walkLen nd.walkPow)).1 = 0 := by
        simpa only [nd, htrL] using heL_raw
      have h0L : (firstNonzeroFp B.numChords
          (reduceFp p B.numChords nd.rows0
            (quadWalkState B p cert.q nd.walkBits (walkLen nd.walkPow)).2.1)).isNone = true := by
        simpa only [nd, htrL] using h0L_raw
      have h1L : (firstNonzeroQuad B.numChords
          (reduceQuad p B.numChords nd.rows1
            (quadWalkState B p cert.q nd.walkBits (walkLen nd.walkPow)).2.2)).isNone = true := by
        simpa only [nd, htrL] using h1L_raw
      apply liftedVert_closes B
        (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 actP))
        (hnd_valid s).2.2
      apply SemidirectC3.ext
      · have htr := liftedGroup_trans_quad B hp_prime.pos htor₀ em₁ act₁ rfl cert.q
          (fun i => (x i).1) (fun i => (x i).2) (hnd_valid s).2.2 (2 ^ nd.walkPow) (le_refl _)
        dsimp only at htr
        rw [htr]
        have hred0 := evalFp_eq_zero_of_firstNonzeroFp_isNone h0L (fun i => (x i).1)
        rw [evalFp_reduceFp hp_prime.pos htor₀ (hnd_valid s).1 _ hsat0] at hred0
        have hred1 := evalQuad_eq_zero_of_firstNonzeroQuad_isNone em₁ h1L (fun i => (x i).2)
        rw [evalQuad_reduceQuad hp_prime.pos em₁ (hnd_valid s).2.1 _ hsat1] at hred1
        rw [hL_eq] at hred0 hred1
        exact Prod.ext hred0 hred1
      · rw [liftedGroup_exp B actP cert.q x (hnd_valid s).2.2 (2 ^ nd.walkPow) (le_refl _)]
        change (walkExp B cert.q nd.walkBits (2 ^ nd.walkPow) : ZMod 3) = 0
        rw [← hL_eq, ← (quadWalkState_len B p cert.q nd.walkBits (walkLen nd.walkPow)).1, heL]
        rfl
    collision := by
      intro s x hreg i j hne hcoll
      rcases hreg with ⟨hsat0, hsat1⟩
      let nd := cert.nodes.getD s.val default
      have hord : (j.val < i.val ∧
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
              (hnd_valid s).2.2 i =
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
              (hnd_valid s).2.2 j) ∨
          (i.val < j.val ∧
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
              (hnd_valid s).2.2 j =
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
              (hnd_valid s).2.2 i) := by
        have hvne : i.val ≠ j.val := Fin.val_ne_of_ne hne
        by_cases hji : j.val < i.val
        · exact Or.inl ⟨hji, hcoll⟩
        · exact Or.inr ⟨by omega, hcoll.symm⟩
      suffices hmain : ∀ (i' j' : Fin (2 ^ (cert.nodes.getD s.val default).walkPow)),
          j'.val < i'.val →
          liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
            (hnd_valid s).2.2 i' =
          liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
            (hnd_valid s).2.2 j' →
          ∃ t' : Fin cert.nodes.length,
            2 * B.numChords -
              (fpCountPivots (cert.nodes.getD t'.val default).rows0 +
               fpCountPivots (cert.nodes.getD t'.val default).rows1) <
            2 * B.numChords -
              (fpCountPivots (cert.nodes.getD s.val default).rows0 +
               fpCountPivots (cert.nodes.getD s.val default).rows1) ∧
            SatFpRows (cert.nodes.getD t'.val default).rows0 (fun k => (x k).1) ∧
            SatQuadRows em₁ (cert.nodes.getD t'.val default).rows1 (fun k => (x k).2) by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hmain i j h1 h2
        · exact hmain j i h1 h2
      intro i' j' hlt hcol'
      have hv_eq : walkVert nd.walkBits i'.val = walkVert nd.walkBits j'.val :=
        congrArg (fun p => p.1.val) hcol'
      have hg_eq :
          liftedGroup B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
            (hnd_valid s).2.2 i'.val (Nat.le_of_lt i'.isLt) =
          liftedGroup B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 actP))
            (hnd_valid s).2.2 j'.val (Nat.le_of_lt j'.isLt) :=
        congrArg Prod.snd hcol'
      have he_eq : walkExp B cert.q nd.walkBits i'.val = walkExp B cert.q nd.walkBits j'.val := by
        have hgi := liftedGroup_exp B actP cert.q x (hnd_valid s).2.2 i'.val (Nat.le_of_lt i'.isLt)
        have hgj := liftedGroup_exp B actP cert.q x (hnd_valid s).2.2 j'.val (Nat.le_of_lt j'.isLt)
        have hez : (walkExp B cert.q nd.walkBits i'.val : ZMod 3) =
            (walkExp B cert.q nd.walkBits j'.val : ZMod 3) := by
          rw [← hgi, ← hgj, hg_eq]
        have hi3 := walkExp_lt B cert.q nd.walkBits i'.val
        have hj3 := walkExp_lt B cert.q nd.walkBits j'.val
        have hval := congrArg ZMod.val hez
        rw [ZMod.val_natCast_of_lt hi3, ZMod.val_natCast_of_lt hj3] at hval
        exact hval
      have hti := liftedGroup_trans_quad B hp_prime.pos htor₀ em₁ act₁ rfl cert.q
        (fun k => (x k).1) (fun k => (x k).2) (hnd_valid s).2.2 i'.val (Nat.le_of_lt i'.isLt)
      have htj := liftedGroup_trans_quad B hp_prime.pos htor₀ em₁ act₁ rfl cert.q
        (fun k => (x k).1) (fun k => (x k).2) (hnd_valid s).2.2 j'.val (Nat.le_of_lt j'.isLt)
      dsimp only at hti htj
      have htrans_eq :
          (evalFp (quadWalkState B p cert.q nd.walkBits i'.val).2.1 (fun k => (x k).1),
           evalQuad em₁ (quadWalkState B p cert.q nd.walkBits i'.val).2.2 (fun k => (x k).2)) =
          (evalFp (quadWalkState B p cert.q nd.walkBits j'.val).2.1 (fun k => (x k).1),
           evalQuad em₁ (quadWalkState B p cert.q nd.walkBits j'.val).2.2 (fun k => (x k).2)) := by
        rw [← hti, ← htj, hg_eq]
      have hd0 : evalFp (subVecFp p B.numChords
          (quadWalkState B p cert.q nd.walkBits i'.val).2.1
          (quadWalkState B p cert.q nd.walkBits j'.val).2.1) (fun k => (x k).1) = 0 := by
        rw [evalFp_subVecFp hp_prime.pos htor₀, (Prod.mk.inj htrans_eq).1, sub_self]
      have hd1 : evalQuad em₁ (subVecQuad p B.numChords
          (quadWalkState B p cert.q nd.walkBits i'.val).2.2
          (quadWalkState B p cert.q nd.walkBits j'.val).2.2) (fun k => (x k).2) = 0 := by
        rw [evalQuad_subVecQuad hp_prime.pos em₁, (Prod.mk.inj htrans_eq).2, sub_self]
      have hs := hnodes_ok s.val s.isLt
      unfold checkQuadNode at hs
      simp only [Bool.and_eq_true] at hs
      rcases hs with ⟨_, _, hpairs_raw⟩
      have hpairs := (allLt_eq_true_iff _ _).1 hpairs_raw
      have hL_eq : walkLen nd.walkPow = 2 ^ nd.walkPow := walkLen_eq_pow nd.walkPow
      have hi_ltL : i'.val < walkLen nd.walkPow := by rw [hL_eq]; exact i'.isLt
      have hpair := (allLt_eq_true_iff _ _).1 (hpairs i'.val hi_ltL) j'.val hlt
      have htri := quadWalkTrace_getD B p cert.q nd.walkBits (walkLen nd.walkPow)
        i'.val (Nat.le_of_lt hi_ltL)
      have htrj := quadWalkTrace_getD B p cert.q nd.walkBits (walkLen nd.walkPow)
        j'.val (Nat.le_of_lt (Nat.lt_trans hlt hi_ltL))
      dsimp only [nd] at htri htrj
      rw [htri, htrj] at hpair
      have hsti : (quadWalkState B p cert.q (cert.nodes.getD s.val default).walkBits i'.val).1 =
          walkExp B cert.q (cert.nodes.getD s.val default).walkBits i'.val :=
        (quadWalkState_len B p cert.q nd.walkBits i'.val).1
      have hstj : (quadWalkState B p cert.q (cert.nodes.getD s.val default).walkBits j'.val).1 =
          walkExp B cert.q (cert.nodes.getD s.val default).walkBits j'.val :=
        (quadWalkState_len B p cert.q nd.walkBits j'.val).1
      dsimp only at hpair
      rw [hsti, hstj] at hpair
      dsimp only [nd] at hv_eq he_eq
      rw [hv_eq, he_eq] at hpair
      simp only [beq_self_eq_true, and_self, ite_true] at hpair
      cases hlk : findLink nd.links i'.val j'.val with
      | none => rw [hlk] at hpair; simp at hpair
      | some childIdx =>
        rw [hlk] at hpair
        by_cases hlt_ch : childIdx < cert.nodes.length
        · have hblt : Nat.blt childIdx cert.nodes.length = true := Nat.blt_eq.mpr hlt_ch
          simp only [hblt, ite_true] at hpair
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hpair
          rcases hpair with ⟨⟨hs0_ne, hs1_ne⟩, h2_or⟩
          let t' : Fin cert.nodes.length := ⟨childIdx, hlt_ch⟩
          have hst0 := checkFpStep_sound hp_prime htor₀ (hnd_valid s).1 (hnd_valid t').1 hsat0 hd0 hs0_ne
          have hst1 := checkQuadStep_sound hp em₁ (hnd_valid s).2.1 (hnd_valid t').2.1 hsat1 hd1 hs1_ne
          have hlen0 : (cert.nodes.getD t'.val default).rows0.length = B.numChords := by
            have hv := (hnd_valid t').1; unfold validFpRows at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
          have hlen1 : (cert.nodes.getD t'.val default).rows1.length = B.numChords := by
            have hv := (hnd_valid t').2.1; unfold validQuadRows at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
          have hbd0 := hlen0 ▸ fpCountPivots_le_length (cert.nodes.getD t'.val default).rows0
          have hbd1 := hlen1 ▸ fpCountPivots_le_length (cert.nodes.getD t'.val default).rows1
          have hc0 := checkFpStep_ne_zero_iff p B.numChords nd.rows0 _ _ hs0_ne
          have hc1 := checkQuadStep_ne_zero_iff p B.numChords nd.rows1 _ _ hs1_ne
          have hpiv_gt :
              fpCountPivots (cert.nodes.getD s.val default).rows0 +
              fpCountPivots (cert.nodes.getD s.val default).rows1 <
              fpCountPivots (cert.nodes.getD t'.val default).rows0 +
              fpCountPivots (cert.nodes.getD t'.val default).rows1 := by
            rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
            · rcases h2_or with hc | hc
              · rw [h0] at hc; cases hc
              · rw [h1] at hc; cases hc
            · rw [hst0.2.1 h0, hst1.2.2 h1]; omega
            · rw [hst0.2.2 h0, hst1.2.1 h1]; omega
            · rw [hst0.2.2 h0, hst1.2.2 h1]; omega
          exact ⟨t', by omega, hst0.1, hst1.1⟩
        · have hblt : Nat.blt childIdx cert.nodes.length = false := by
            rw [Bool.eq_false_iff]; exact fun h => hlt_ch (Nat.blt_eq.mp h)
          simp [hblt] at hpair
  }
  refine certObj.sound ⟨0, hpos⟩ (fun i => (a₀ i, a₁ i)) ⟨?_, ?_⟩
  · intro i cs hcs
    rw [hroot0] at hcs
    unfold initFpRows at hcs
    have : (List.replicate B.numChords (none : FpRow)).getD i.val none = none := by
      rw [getD_eq_getElem_q _ _ _ (by simp [i.isLt]), List.getElem_replicate]
    rw [this] at hcs; cases hcs
  · intro i cs hcs
    rw [hroot1] at hcs
    unfold initQuadRowsPinned at hcs
    cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
    | none =>
      rw [hfd] at hcs
      have : (List.replicate B.numChords (none : QuadRow)).getD i.val none = none := by
        rw [getD_eq_getElem_q _ _ _ (by simp [i.isLt]), List.getElem_replicate]
      rw [this] at hcs; cases hcs
    | some k =>
      rw [hfd] at hcs
      rw [getD_map_range_fp B.numChords _ none i.val i.isLt] at hcs
      by_cases hik : i.val = k
      · simp only [hik, beq_self_eq_true, ite_true, Option.some.injEq] at hcs
        subst hcs
        unfold evalQuad unitQuadVec
        have hterm : ∀ j : Fin B.numChords,
            let c := getQuad ((List.range B.numChords).map (fun m => if m == k then quadOne else quadZero)) j.val
            em₁.smul c.1 c.2 (a₁ j) = if j = i then a₁ i else 0 := by
          intro j
          dsimp only
          rw [getQuad, getD_map_range_fp B.numChords _ quadZero j.val j.isLt]
          by_cases hji : j = i
          · subst hji; simp [hik, quadOne, em₁.smul_one]
          · have hne : j.val ≠ k := by rw [← hik]; exact Fin.val_ne_of_ne hji
            have hbeq : (j.val == k) = false := beq_false_of_ne hne
            simp [hji, hbeq, quadZero, em₁.smul_zero_left]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        have hqdig : BaseKind.qDigit cert.q k = 1 := hcanon.2 k hfd
        have hdec_i : decodeQ B.numChords cert.q i = 1 := by
          unfold decodeQ; rw [hik, hqdig]; rfl
        have hk_lt : k < B.numChords := hik ▸ i.isLt
        have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik
        have hzero := ht₁ k hfd hk_lt
        dsimp only [a₁]
        rw [hdec_i, hi_eq]
        simpa [actP, C3Action.prod_pow, C3Action.pow_one, C3Action.prod] using hzero
      · have hbeq : (i.val == k) = false := beq_false_of_ne hik
        simp [hbeq] at hcs

end Soundness

end EGLinearC3
