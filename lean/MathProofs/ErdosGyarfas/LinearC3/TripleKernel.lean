import MathProofs.ErdosGyarfas.LinearC3.FpKernel

/-!
# Split-prime triple-eigenspace certificate kernel (`TripleKernel`)

Verifies per-quotient-vector flat-table collision certificates for characteristics
`p ∈ {7, 13, 19, 31}` where `z³ - 1 = (z - 1)(z - ω)(z - ω²)` splits completely over `𝔽_p`,
using `exists_triple_embedding` and three `FpRow` tables from `FpKernel`.
-/

namespace EGLinearC3

/-! ## Computable triple-block walk tracer and certificate checker -/

def triplePow (p ω e : ℕ) : ℕ :=
  if e == 0 then 1
  else if e == 1 then ω % p
  else (ω * ω) % p

def tripleWalkStep (B : BaseKind) (p q walkBits k : ℕ)
    (st : ℕ × List ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List ℕ × List ℕ :=
  let (e, f0, f1, f2) := st
  let u := walkVert walkBits k
  let v := walkVert walkBits (k + 1)
  let ω := splitOmega p
  let ω2 := (ω * ω) % p
  if u < v then
    match B.chordIdxOrdered u v with
    | some idx =>
        ((e + BaseKind.qDigit q idx) % 3,
         addAtFp p f0 idx 1,
         addAtFp p f1 idx (triplePow p ω e),
         addAtFp p f2 idx (triplePow p ω2 e))
    | none => (e, f0, f1, f2)
  else
    match B.chordIdxOrdered v u with
    | some idx =>
        let e' := (e + 3 - BaseKind.qDigit q idx) % 3
        (e',
         addAtFp p f0 idx (p - 1),
         addAtFp p f1 idx ((p - 1) * triplePow p ω e'),
         addAtFp p f2 idx ((p - 1) * triplePow p ω2 e'))
    | none => (e, f0, f1, f2)

def tripleWalkState (B : BaseKind) (p q walkBits : ℕ) : ℕ → ℕ × List ℕ × List ℕ × List ℕ
  | 0 =>
      let z := List.replicate B.numChords 0
      (0, z, z, z)
  | k + 1 => tripleWalkStep B p q walkBits k (tripleWalkState B p q walkBits k)

def tripleWalkTraceGo (B : BaseKind) (p q walkBits : ℕ) :
    ℕ → ℕ → ℕ × List ℕ × List ℕ × List ℕ →
      List (ℕ × ℕ × List ℕ × List ℕ × List ℕ) →
      List (ℕ × ℕ × List ℕ × List ℕ × List ℕ)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, k, st, acc =>
      let st' := tripleWalkStep B p q walkBits k st
      tripleWalkTraceGo B p q walkBits fuel (k + 1) st'
        ((walkVert walkBits (k + 1), st'.1, st'.2.1, st'.2.2.1, st'.2.2.2) :: acc)

def tripleWalkTrace (B : BaseKind) (p q walkBits L : ℕ) :
    List (ℕ × ℕ × List ℕ × List ℕ × List ℕ) :=
  let z := List.replicate B.numChords 0
  tripleWalkTraceGo B p q walkBits L 0 (0, z, z, z) [(walkVert walkBits 0, 0, z, z, z)]

structure TripleNode where
  walkPow : ℕ
  walkBits : ℕ
  rows0 : List FpRow
  rows1 : List FpRow
  rows2 : List FpRow
  links : List ℕ

instance : Inhabited TripleNode := ⟨⟨2, 0, [], [], [], []⟩⟩

structure TripleCert where
  q : ℕ
  nodes : List TripleNode

def checkTripleNode (B : BaseKind) (p q : ℕ) (nodes : List TripleNode) (nd : TripleNode) : Bool :=
  let r := B.numChords
  let L := walkLen nd.walkPow
  validFpRows r nd.rows0 &&
  validFpRows r nd.rows1 &&
  validFpRows r nd.rows2 &&
  walkValid B nd.walkPow nd.walkBits &&
  let tr := tripleWalkTrace B p q nd.walkBits L
  let (_, eL, f0L, f1L, f2L) := tr.getD L (0, 0, [], [], [])
  eL == 0 &&
  (firstNonzeroFp r (reduceFp p r nd.rows0 f0L)).isNone &&
  (firstNonzeroFp r (reduceFp p r nd.rows1 f1L)).isNone &&
  (firstNonzeroFp r (reduceFp p r nd.rows2 f2L)).isNone &&
  allLt L (fun i =>
    let (vi, ei, f0i, f1i, f2i) := tr.getD i (0, 0, [], [], [])
    allLt i (fun j =>
      let (vj, ej, f0j, f1j, f2j) := tr.getD j (0, 0, [], [], [])
      if vi == vj && ei == ej then
        match findLink nd.links i j with
        | none => false
        | some childIdx =>
            if Nat.blt childIdx nodes.length then
              let ch := nodes.getD childIdx default
              let s0 := checkFpStep p r nd.rows0 (subVecFp p r f0i f0j) ch.rows0
              let s1 := checkFpStep p r nd.rows1 (subVecFp p r f1i f1j) ch.rows1
              let s2 := checkFpStep p r nd.rows2 (subVecFp p r f2i f2j) ch.rows2
              s0 != 0 && s1 != 0 && s2 != 0 && (s0 == 2 || s1 == 2 || s2 == 2)
            else false
      else true))

def checkTripleCert (B : BaseKind) (p : ℕ) (cert : TripleCert) : Bool :=
  let r := B.numChords
  Nat.blt 0 cert.nodes.length &&
  let root := cert.nodes.getD 0 default
  root.rows0 == initFpRows r &&
  root.rows1 == initFpRowsPinned r cert.q &&
  root.rows2 == initFpRowsPinned r cert.q &&
  allLt cert.nodes.length (fun s =>
    checkTripleNode B p cert.q cert.nodes (cert.nodes.getD s default))

/-! ## Soundness proof -/

section Soundness

private theorem getD_eq_getElem_tr {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem tripleWalkTrace_getD (B : BaseKind) (p q walkBits L : ℕ) :
    ∀ k ≤ L, (tripleWalkTrace B p q walkBits L).getD k (0, 0, [], [], []) =
      let (e, f0, f1, f2) := tripleWalkState B p q walkBits k
      (walkVert walkBits k, e, f0, f1, f2) := by
  have hgo : ∀ (fuel k : ℕ) (acc : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ)),
      acc.length = k + 1 →
      (∀ t ≤ k, acc.reverse.getD t (0, 0, [], [], []) =
        let (e, f0, f1, f2) := tripleWalkState B p q walkBits t
        (walkVert walkBits t, e, f0, f1, f2)) →
      ∀ t ≤ k + fuel,
        (tripleWalkTraceGo B p q walkBits fuel k (tripleWalkState B p q walkBits k) acc).getD
          t (0, 0, [], [], []) =
          let (et, f0t, f1t, f2t) := tripleWalkState B p q walkBits t
          (walkVert walkBits t, et, f0t, f1t, f2t) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k acc _ hacc t ht
      simpa [tripleWalkTraceGo] using hacc t ht
    | succ fuel ih =>
      intro k acc hlen hacc t ht
      unfold tripleWalkTraceGo
      dsimp only
      set st1 := tripleWalkState B p q walkBits (k + 1)
      change (tripleWalkTraceGo B p q walkBits fuel (k + 1) st1
        ((walkVert walkBits (k + 1), st1.1, st1.2.1, st1.2.2.1, st1.2.2.2) :: acc)).getD
        t (0, 0, [], [], []) = _
      refine ih (k + 1) ((walkVert walkBits (k + 1), st1.1, st1.2.1, st1.2.2.1, st1.2.2.2) :: acc)
        (by simp [hlen]) ?_ t (by omega)
      intro s hs
      rw [List.reverse_cons]
      by_cases hsk : s ≤ k
      · have hlt : s < acc.reverse.length := by simp [hlen]; omega
        rw [getD_eq_getElem_tr _ _ _ (by simp [hlen]; omega),
            List.getElem_append_left hlt,
            ← getD_eq_getElem_tr _ _ _ hlt]
        exact hacc s hsk
      · have hseq : s = k + 1 := by omega
        subst hseq
        rw [getD_eq_getElem_tr _ _ _ (by simp [hlen]),
            List.getElem_append_right (by simp [hlen])]
        simp [hlen, st1]
  intro k hk
  let z := List.replicate B.numChords 0
  exact hgo L 0 [(walkVert walkBits 0, 0, z, z, z)]
    rfl (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0
      rfl) k (by omega)

private theorem tripleWalkState_len (B : BaseKind) (p q walkBits k : ℕ) :
    (tripleWalkState B p q walkBits k).1 = walkExp B q walkBits k ∧
    (tripleWalkState B p q walkBits k).2.1.length = B.numChords ∧
    (tripleWalkState B p q walkBits k).2.2.1.length = B.numChords ∧
    (tripleWalkState B p q walkBits k).2.2.2.length = B.numChords := by
  induction k with
  | zero => simp [tripleWalkState, walkExp]
  | succ k ih =>
    rcases ih with ⟨he, h0, h1, h2⟩
    unfold tripleWalkState tripleWalkStep walkExp stepExp
    dsimp only
    rw [he]
    split_ifs
    · cases B.chordIdxOrdered (walkVert walkBits k) (walkVert walkBits (k + 1)) with
      | none => exact ⟨rfl, h0, h1, h2⟩
      | some idx =>
        exact ⟨rfl, by rw [length_addAtFp, h0], by rw [length_addAtFp, h1],
          by rw [length_addAtFp, h2]⟩
    · cases B.chordIdxOrdered (walkVert walkBits (k + 1)) (walkVert walkBits k) with
      | none => exact ⟨rfl, h0, h1, h2⟩
      | some idx =>
        exact ⟨rfl, by rw [length_addAtFp, h0], by rw [length_addAtFp, h1],
          by rw [length_addAtFp, h2]⟩

private theorem scalarAction_pow_eq {p ω : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) (hcube : (ω * ω * ω) % p = 1)
    (e : ℕ) (he : e < 3) (a : A) :
    (scalarAction htor hcube).pow (e : ZMod 3) a = (triplePow p ω e) • a := by
  interval_cases e
  · simp [triplePow, C3Action.pow_zero]
  · simp only [triplePow, Nat.cast_one, C3Action.pow_one]
    change ω • a = (ω % p) • a
    exact (nsmul_mod_eq htor ω a).symm
  · simp only [triplePow, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
      Nat.cast_ofNat, C3Action.pow_two]
    change ω • (ω • a) = ((ω * ω) % p) • a
    rw [← mul_nsmul', nsmul_mod_eq htor]

private theorem evalFp_addAtFp {p r : ℕ} {A : Type*} [AddCommGroup A]
    (htor : ∀ a : A, p • a = 0) (l : List ℕ) (idx v : ℕ)
    (hlen : l.length = r) (hidx : idx < r) (x : Fin r → A) :
    evalFp (addAtFp p l idx v) x = evalFp l x + v • x ⟨idx, hidx⟩ := by
  unfold evalFp
  have hterm : ∀ j : Fin r,
      getFp (addAtFp p l idx v) j.val • x j =
      getFp l j.val • x j + if j = ⟨idx, hidx⟩ then v • x j else 0 := by
    intro j
    rw [getFp_addAtFp p l idx v j.val (hlen ▸ hidx)]
    by_cases hj : j = ⟨idx, hidx⟩
    · subst hj
      simp only [ite_true]
      rw [nsmul_mod_eq htor, add_nsmul]
    · have hne : j.val ≠ idx := Fin.val_ne_of_ne hj
      simp [hj, hne]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem liftedGroup_trans_triple (B : BaseKind) {p : ℕ}
    (hp0 : 0 < p) {A : Type*} [AddCommGroup A] (htor : ∀ a : A, p • a = 0)
    (hcube1 : (splitOmega p * splitOmega p * splitOmega p) % p = 1)
    (hcube2 : (((splitOmega p * splitOmega p) % p) * ((splitOmega p * splitOmega p) % p) *
      ((splitOmega p * splitOmega p) % p)) % p = 1)
    (q : ℕ) (a₀ a₁ a₂ : Fin B.numChords → A)
    {walkPow walkBits : ℕ} (hvalid : walkValid B walkPow walkBits = true) :
    let act₃ : C3Action (A × A × A) :=
      (C3Action.trivial A).prod ((scalarAction htor hcube1).prod (scalarAction htor hcube2))
    ∀ (k : ℕ) (hk : k ≤ 2 ^ walkPow),
      let g := liftedGroup B
        (fun i => (⟨(a₀ i, a₁ i, a₂ i), decodeQ B.numChords q i⟩ : SemidirectC3 act₃))
        hvalid k hk
      let (_, f0, f1, f2) := tripleWalkState B p q walkBits k
      g.trans = (evalFp f0 a₀, evalFp f1 a₁, evalFp f2 a₂) := by
  intro act₃ k
  induction k with
  | zero =>
    intro _
    dsimp only [liftedGroup, tripleWalkState]
    ext <;> simp [evalFp, getFp]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hlen := tripleWalkState_len B p q walkBits k
    have hexp_k := liftedGroup_exp B act₃ q (fun i => (a₀ i, a₁ i, a₂ i)) hvalid k (by omega)
    have hexp_lt : walkExp B q walkBits k < 3 := walkExp_lt B q walkBits k
    dsimp only [liftedGroup, tripleWalkState, tripleWalkStep, gaugedVoltage]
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
        · simp only [Prod.fst_add, act₃, C3Action.prod_pow, C3Action.trivial_pow]
          rw [evalFp_addAtFp htor _ idx 1 hlen.2.1 hidx_lt a₀, one_smul]
        · simp only [Prod.snd_add, Prod.fst_add, act₃, C3Action.prod_pow]
          rw [scalarAction_pow_eq htor hcube1 _ hexp_lt,
              evalFp_addAtFp htor _ idx _ hlen.2.2.1 hidx_lt a₁]
        · simp only [Prod.snd_add, act₃, C3Action.prod_pow]
          rw [scalarAction_pow_eq htor hcube2 _ hexp_lt,
              evalFp_addAtFp htor _ idx _ hlen.2.2.2 hidx_lt a₂]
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
        · simp only [Prod.fst_add, act₃, C3Action.prod_pow, C3Action.trivial_pow,
            SemidirectC3.inv_trans, Prod.fst_neg]
          rw [evalFp_addAtFp htor _ idx (p - 1) hlen.2.1 hidx_lt a₀, nsmul_neg_of_tor hp0 htor]
        · simp only [Prod.snd_add, Prod.fst_add, act₃, C3Action.prod_pow,
            SemidirectC3.inv_trans, Prod.snd_neg, Prod.fst_neg]
          rw [map_neg, ← (scalarAction htor hcube1).pow_add, hen_zmod,
              scalarAction_pow_eq htor hcube1 _ hen_lt,
              evalFp_addAtFp htor _ idx _ hlen.2.2.1 hidx_lt a₁, mul_nsmul',
              nsmul_neg_of_tor hp0 htor]
        · simp only [Prod.snd_add, act₃, C3Action.prod_pow,
            SemidirectC3.inv_trans, Prod.snd_neg]
          rw [map_neg, ← (scalarAction htor hcube2).pow_add, hen_zmod,
              scalarAction_pow_eq htor hcube2 _ hen_lt,
              evalFp_addAtFp htor _ idx _ hlen.2.2.2 hidx_lt a₂, mul_nsmul',
              nsmul_neg_of_tor hp0 htor]

/-- Main soundness theorem for a split-prime (`p ∈ {7, 13, 19, 31}`) certificate. -/
theorem checkTripleCert_sound (B : BaseKind) {p : ℕ}
    (hp : p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31)
    {A : Type*} [AddCommGroup A] (htor : ∀ a : A, p • a = 0) (act : C3Action A)
    (cert : TripleCert) (hcheck : checkTripleCert B p cert = true)
    (hcanon : BaseKind.IsCanonicalQ B.numChords cert.q)
    (a : Fin B.numChords → A) :
    HasSmallDyadicCycle
      (voltageLift B.graph
        (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)))
        (gaugedVoltage_symm B _)).Adj 32 := by
  have hp_prime : Nat.Prime p := by
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hcube1 : (splitOmega p * splitOmega p * splitOmega p) % p = 1 := by
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hcube2 : (((splitOmega p * splitOmega p) % p) * ((splitOmega p * splitOmega p) % p) *
      ((splitOmega p * splitOmega p) % p)) % p = 1 := by
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨f, hf_inj, hconj⟩ := exists_triple_embedding hp htor act
  let act₃ : C3Action (A × A × A) :=
    (C3Action.trivial A).prod ((scalarAction htor hcube1).prod (scalarAction htor hcube2))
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
        (gaugedVoltage B (fun i => (⟨a' i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act₃)))
        (gaugedVoltage_symm B _) := by
    ext ⟨u, g⟩ ⟨v, h⟩
    simp only [voltageLift]
    apply and_congr_right
    intro _
    have hmap : SemidirectC3.mapHom f
        (gaugedVoltage B (fun i => (⟨a i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act)) u v) =
        gaugedVoltage B (fun i => (⟨a' i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act₃)) u v := by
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
  -- Conjugate by `(0, t₁, t₂)` to zero `a₁ k` and `a₂ k` at the first nonzero chord `k`.
  have hconj_ex : ∃ t : A × A × A,
      ∀ k, BaseKind.firstNonzeroDigit B.numChords cert.q = some k → (hk : k < B.numChords) →
        ((a' ⟨k, hk⟩).2.1 + t.2.1 - (splitOmega p) • t.2.1 = 0 ∧
         (a' ⟨k, hk⟩).2.2 + t.2.2 - ((splitOmega p * splitOmega p) % p) • t.2.2 = 0) := by
    cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
    | none => exact ⟨0, fun _ h => by cases h⟩
    | some k =>
      by_cases hk : k < B.numChords
      · obtain ⟨t₁, t₂, ht₁, ht₂⟩ := hconj (a' ⟨k, hk⟩).2.1 (a' ⟨k, hk⟩).2.2
        refine ⟨(0, t₁, t₂), fun k' hk' _ => ?_⟩
        cases hk'
        exact ⟨ht₁, ht₂⟩
      · exact ⟨0, fun k' hk' hk'' => by cases hk'; exact absurd hk'' hk⟩
  obtain ⟨t, ht⟩ := hconj_ex
  refine hasSmallDyadicCycle_of_gauged_conj B act₃ a' (decodeQ B.numChords cert.q) t ?_
  let a'' : Fin B.numChords → A × A × A := fun i =>
    a' i + t - act₃.pow (decodeQ B.numChords cert.q i) t
  let a₀ : Fin B.numChords → A := fun i => (a'' i).1
  let a₁ : Fin B.numChords → A := fun i => (a'' i).2.1
  let a₂ : Fin B.numChords → A := fun i => (a'' i).2.2
  have ha_eq : ∀ i, a' i + t - act₃.pow (decodeQ B.numChords cert.q i) t =
      (a₀ i, a₁ i, a₂ i) := fun _ => rfl
  simp_rw [ha_eq]
  -- Extract check hypotheses
  unfold checkTripleCert at hcheck
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, allLt_eq_true_iff] at hcheck
  rcases hcheck with ⟨hpos, ⟨⟨hroot0, hroot1⟩, hroot2⟩, hnodes_ok⟩
  have hnd_valid : ∀ s : Fin cert.nodes.length,
      let nd := cert.nodes.getD s.val default
      validFpRows B.numChords nd.rows0 = true ∧
      validFpRows B.numChords nd.rows1 = true ∧
      validFpRows B.numChords nd.rows2 = true ∧
      walkValid B nd.walkPow nd.walkBits = true := by
    intro s
    have hs := hnodes_ok s.val s.isLt
    unfold checkTripleNode at hs
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hwalk⟩, _⟩
    exact ⟨hv0, hv1, hv2, hwalk⟩
  -- Build `Certificate`
  let adj : (Fin B.numChords → A × A × A) →
      (Fin B.numVerts × SemidirectC3 act₃) → (Fin B.numVerts × SemidirectC3 act₃) → Prop :=
    fun x => (voltageLift B.graph
      (gaugedVoltage B (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act₃)))
      (gaugedVoltage_symm B _)).Adj
  let certObj : Certificate (I := Fin cert.nodes.length) adj 32 := {
    region := fun s x =>
      let nd := cert.nodes.getD s.val default
      SatFpRows nd.rows0 (fun i => (x i).1) ∧
      SatFpRows nd.rows1 (fun i => (x i).2.1) ∧
      SatFpRows nd.rows2 (fun i => (x i).2.2)
    rank := fun s =>
      let nd := cert.nodes.getD s.val default
      3 * B.numChords -
        (fpCountPivots nd.rows0 + fpCountPivots nd.rows1 + fpCountPivots nd.rows2)
    power := fun s => (cert.nodes.getD s.val default).walkPow
    vertex := fun s x k =>
      liftedVert B (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act₃))
        (hnd_valid s).2.2.2 k
    minPower := fun s => (walkValid_bounds (hnd_valid s).2.2.2).1
    maxLength := fun s => by
      have hle : (cert.nodes.getD s.val default).walkPow ≤ 5 :=
        (walkValid_bounds (hnd_valid s).2.2.2).2.1
      calc 2 ^ (cert.nodes.getD s.val default).walkPow ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hle
        _ = 32 := rfl
    closes := by
      intro s x hreg
      rcases hreg with ⟨hsat0, hsat1, hsat2⟩
      have hs := hnodes_ok s.val s.isLt
      unfold checkTripleNode at hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      rcases hs with ⟨_, ⟨⟨⟨heL_raw, h0L_raw⟩, h1L_raw⟩, h2L_raw⟩, _⟩
      let nd := cert.nodes.getD s.val default
      have hL_eq : walkLen nd.walkPow = 2 ^ nd.walkPow := walkLen_eq_pow nd.walkPow
      have htrL := tripleWalkTrace_getD B p cert.q nd.walkBits (walkLen nd.walkPow)
        (walkLen nd.walkPow) (le_refl _)
      have heL : (tripleWalkState B p cert.q nd.walkBits (walkLen nd.walkPow)).1 = 0 := by
        simpa only [nd, htrL] using heL_raw
      have h0L : (firstNonzeroFp B.numChords
          (reduceFp p B.numChords nd.rows0
            (tripleWalkState B p cert.q nd.walkBits (walkLen nd.walkPow)).2.1)).isNone = true := by
        simpa only [nd, htrL] using h0L_raw
      have h1L : (firstNonzeroFp B.numChords
          (reduceFp p B.numChords nd.rows1
            (tripleWalkState B p cert.q nd.walkBits (walkLen nd.walkPow)).2.2.1)).isNone = true := by
        simpa only [nd, htrL] using h1L_raw
      have h2L : (firstNonzeroFp B.numChords
          (reduceFp p B.numChords nd.rows2
            (tripleWalkState B p cert.q nd.walkBits (walkLen nd.walkPow)).2.2.2)).isNone = true := by
        simpa only [nd, htrL] using h2L_raw
      apply liftedVert_closes B
        (fun i => (⟨x i, decodeQ B.numChords cert.q i⟩ : SemidirectC3 act₃))
        (hnd_valid s).2.2.2
      apply SemidirectC3.ext
      · have htr := liftedGroup_trans_triple B hp_prime.pos htor hcube1 hcube2 cert.q
          (fun i => (x i).1) (fun i => (x i).2.1) (fun i => (x i).2.2)
          (hnd_valid s).2.2.2 (2 ^ nd.walkPow) (le_refl _)
        dsimp only at htr
        rw [htr]
        have hred0 := evalFp_eq_zero_of_firstNonzeroFp_isNone h0L (fun i => (x i).1)
        rw [evalFp_reduceFp hp_prime.pos htor (hnd_valid s).1 _ hsat0] at hred0
        have hred1 := evalFp_eq_zero_of_firstNonzeroFp_isNone h1L (fun i => (x i).2.1)
        rw [evalFp_reduceFp hp_prime.pos htor (hnd_valid s).2.1 _ hsat1] at hred1
        have hred2 := evalFp_eq_zero_of_firstNonzeroFp_isNone h2L (fun i => (x i).2.2)
        rw [evalFp_reduceFp hp_prime.pos htor (hnd_valid s).2.2.1 _ hsat2] at hred2
        rw [hL_eq] at hred0 hred1 hred2
        ext
        · exact hred0
        · exact hred1
        · exact hred2
      · rw [liftedGroup_exp B act₃ cert.q x (hnd_valid s).2.2.2 (2 ^ nd.walkPow) (le_refl _)]
        change (walkExp B cert.q nd.walkBits (2 ^ nd.walkPow) : ZMod 3) = 0
        rw [← hL_eq, ← (tripleWalkState_len B p cert.q nd.walkBits (walkLen nd.walkPow)).1, heL]
        rfl
    collision := by
      intro s x hreg i j hne hcoll
      rcases hreg with ⟨hsat0, hsat1, hsat2⟩
      let nd := cert.nodes.getD s.val default
      have hord : (j.val < i.val ∧
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 act₃))
              (hnd_valid s).2.2.2 i =
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 act₃))
              (hnd_valid s).2.2.2 j) ∨
          (i.val < j.val ∧
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 act₃))
              (hnd_valid s).2.2.2 j =
            liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 act₃))
              (hnd_valid s).2.2.2 i) := by
        have hvne : i.val ≠ j.val := Fin.val_ne_of_ne hne
        by_cases hji : j.val < i.val
        · exact Or.inl ⟨hji, hcoll⟩
        · exact Or.inr ⟨by omega, hcoll.symm⟩
      suffices hmain : ∀ (i' j' : Fin (2 ^ (cert.nodes.getD s.val default).walkPow)),
          j'.val < i'.val →
          liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 act₃))
            (hnd_valid s).2.2.2 i' =
          liftedVert B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 act₃))
            (hnd_valid s).2.2.2 j' →
          ∃ t' : Fin cert.nodes.length,
            3 * B.numChords -
              (fpCountPivots (cert.nodes.getD t'.val default).rows0 +
               fpCountPivots (cert.nodes.getD t'.val default).rows1 +
               fpCountPivots (cert.nodes.getD t'.val default).rows2) <
            3 * B.numChords -
              (fpCountPivots (cert.nodes.getD s.val default).rows0 +
               fpCountPivots (cert.nodes.getD s.val default).rows1 +
               fpCountPivots (cert.nodes.getD s.val default).rows2) ∧
            SatFpRows (cert.nodes.getD t'.val default).rows0 (fun k => (x k).1) ∧
            SatFpRows (cert.nodes.getD t'.val default).rows1 (fun k => (x k).2.1) ∧
            SatFpRows (cert.nodes.getD t'.val default).rows2 (fun k => (x k).2.2) by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hmain i j h1 h2
        · exact hmain j i h1 h2
      intro i' j' hlt hcol'
      have hv_eq : walkVert nd.walkBits i'.val = walkVert nd.walkBits j'.val := by
        have h1 := congrArg (fun p => p.1.val) hcol'
        exact h1
      have hg_eq :
          liftedGroup B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 act₃))
            (hnd_valid s).2.2.2 i'.val (Nat.le_of_lt i'.isLt) =
          liftedGroup B (fun k => (⟨x k, decodeQ B.numChords cert.q k⟩ : SemidirectC3 act₃))
            (hnd_valid s).2.2.2 j'.val (Nat.le_of_lt j'.isLt) := by
        have h2 := congrArg Prod.snd hcol'
        simpa [liftedVert] using h2
      have he_eq : walkExp B cert.q nd.walkBits i'.val = walkExp B cert.q nd.walkBits j'.val := by
        have hgi := liftedGroup_exp B act₃ cert.q x (hnd_valid s).2.2.2 i'.val (Nat.le_of_lt i'.isLt)
        have hgj := liftedGroup_exp B act₃ cert.q x (hnd_valid s).2.2.2 j'.val (Nat.le_of_lt j'.isLt)
        have hez : (walkExp B cert.q nd.walkBits i'.val : ZMod 3) =
            (walkExp B cert.q nd.walkBits j'.val : ZMod 3) := by
          rw [← hgi, ← hgj, hg_eq]
        have hi3 := walkExp_lt B cert.q nd.walkBits i'.val
        have hj3 := walkExp_lt B cert.q nd.walkBits j'.val
        have hval := congrArg ZMod.val hez
        rw [ZMod.val_natCast_of_lt hi3, ZMod.val_natCast_of_lt hj3] at hval
        exact hval
      have hti := liftedGroup_trans_triple B hp_prime.pos htor hcube1 hcube2 cert.q
        (fun k => (x k).1) (fun k => (x k).2.1) (fun k => (x k).2.2)
        (hnd_valid s).2.2.2 i'.val (Nat.le_of_lt i'.isLt)
      have htj := liftedGroup_trans_triple B hp_prime.pos htor hcube1 hcube2 cert.q
        (fun k => (x k).1) (fun k => (x k).2.1) (fun k => (x k).2.2)
        (hnd_valid s).2.2.2 j'.val (Nat.le_of_lt j'.isLt)
      dsimp only at hti htj
      have htrans_eq :
          (evalFp (tripleWalkState B p cert.q nd.walkBits i'.val).2.1 (fun k => (x k).1),
           evalFp (tripleWalkState B p cert.q nd.walkBits i'.val).2.2.1 (fun k => (x k).2.1),
           evalFp (tripleWalkState B p cert.q nd.walkBits i'.val).2.2.2 (fun k => (x k).2.2)) =
          (evalFp (tripleWalkState B p cert.q nd.walkBits j'.val).2.1 (fun k => (x k).1),
           evalFp (tripleWalkState B p cert.q nd.walkBits j'.val).2.2.1 (fun k => (x k).2.1),
           evalFp (tripleWalkState B p cert.q nd.walkBits j'.val).2.2.2 (fun k => (x k).2.2)) := by
        rw [← hti, ← htj, hg_eq]
      have hd0 : evalFp (subVecFp p B.numChords
          (tripleWalkState B p cert.q nd.walkBits i'.val).2.1
          (tripleWalkState B p cert.q nd.walkBits j'.val).2.1) (fun k => (x k).1) = 0 := by
        rw [evalFp_subVecFp hp_prime.pos htor, (Prod.mk.inj htrans_eq).1, sub_self]
      have hd1 : evalFp (subVecFp p B.numChords
          (tripleWalkState B p cert.q nd.walkBits i'.val).2.2.1
          (tripleWalkState B p cert.q nd.walkBits j'.val).2.2.1) (fun k => (x k).2.1) = 0 := by
        rw [evalFp_subVecFp hp_prime.pos htor, (Prod.mk.inj (Prod.mk.inj htrans_eq).2).1, sub_self]
      have hd2 : evalFp (subVecFp p B.numChords
          (tripleWalkState B p cert.q nd.walkBits i'.val).2.2.2
          (tripleWalkState B p cert.q nd.walkBits j'.val).2.2.2) (fun k => (x k).2.2) = 0 := by
        rw [evalFp_subVecFp hp_prime.pos htor, (Prod.mk.inj (Prod.mk.inj htrans_eq).2).2, sub_self]
      have hs := hnodes_ok s.val s.isLt
      unfold checkTripleNode at hs
      simp only [Bool.and_eq_true] at hs
      rcases hs with ⟨_, _, hpairs_raw⟩
      have hpairs := (allLt_eq_true_iff _ _).1 hpairs_raw
      have hL_eq : walkLen nd.walkPow = 2 ^ nd.walkPow := walkLen_eq_pow nd.walkPow
      have hi_ltL : i'.val < walkLen nd.walkPow := by rw [hL_eq]; exact i'.isLt
      have hpair := (allLt_eq_true_iff _ _).1 (hpairs i'.val hi_ltL) j'.val hlt
      have htri := tripleWalkTrace_getD B p cert.q nd.walkBits (walkLen nd.walkPow)
        i'.val (Nat.le_of_lt hi_ltL)
      have htrj := tripleWalkTrace_getD B p cert.q nd.walkBits (walkLen nd.walkPow)
        j'.val (Nat.le_of_lt (Nat.lt_trans hlt hi_ltL))
      dsimp only [nd] at htri htrj
      rw [htri, htrj] at hpair
      have hsti : (tripleWalkState B p cert.q (cert.nodes.getD s.val default).walkBits i'.val).1 =
          walkExp B cert.q (cert.nodes.getD s.val default).walkBits i'.val :=
        (tripleWalkState_len B p cert.q nd.walkBits i'.val).1
      have hstj : (tripleWalkState B p cert.q (cert.nodes.getD s.val default).walkBits j'.val).1 =
          walkExp B cert.q (cert.nodes.getD s.val default).walkBits j'.val :=
        (tripleWalkState_len B p cert.q nd.walkBits j'.val).1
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
          rcases hpair with ⟨⟨⟨hs0_ne, hs1_ne⟩, hs2_ne⟩, h2_or⟩
          let t' : Fin cert.nodes.length := ⟨childIdx, hlt_ch⟩
          have hst0 := checkFpStep_sound hp_prime htor (hnd_valid s).1 (hnd_valid t').1 hsat0 hd0 hs0_ne
          have hst1 := checkFpStep_sound hp_prime htor (hnd_valid s).2.1 (hnd_valid t').2.1 hsat1 hd1 hs1_ne
          have hst2 := checkFpStep_sound hp_prime htor (hnd_valid s).2.2.1 (hnd_valid t').2.2.1 hsat2 hd2 hs2_ne
          have hlen0 : (cert.nodes.getD t'.val default).rows0.length = B.numChords := by
            have hv := (hnd_valid t').1; unfold validFpRows at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
          have hlen1 : (cert.nodes.getD t'.val default).rows1.length = B.numChords := by
            have hv := (hnd_valid t').2.1; unfold validFpRows at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
          have hlen2 : (cert.nodes.getD t'.val default).rows2.length = B.numChords := by
            have hv := (hnd_valid t').2.2.1; unfold validFpRows at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
          have hbd0 := hlen0 ▸ fpCountPivots_le_length (cert.nodes.getD t'.val default).rows0
          have hbd1 := hlen1 ▸ fpCountPivots_le_length (cert.nodes.getD t'.val default).rows1
          have hbd2 := hlen2 ▸ fpCountPivots_le_length (cert.nodes.getD t'.val default).rows2
          have hc0 := checkFpStep_ne_zero_iff p B.numChords nd.rows0 _ _ hs0_ne
          have hc1 := checkFpStep_ne_zero_iff p B.numChords nd.rows1 _ _ hs1_ne
          have hc2 := checkFpStep_ne_zero_iff p B.numChords nd.rows2 _ _ hs2_ne
          have hpiv_gt :
              fpCountPivots (cert.nodes.getD s.val default).rows0 +
              fpCountPivots (cert.nodes.getD s.val default).rows1 +
              fpCountPivots (cert.nodes.getD s.val default).rows2 <
              fpCountPivots (cert.nodes.getD t'.val default).rows0 +
              fpCountPivots (cert.nodes.getD t'.val default).rows1 +
              fpCountPivots (cert.nodes.getD t'.val default).rows2 := by
            rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
            · rcases h2_or with (hc | hc) | hc
              · rw [h0] at hc; cases hc
              · rw [h1] at hc; cases hc
              · rw [h2] at hc; cases hc
            · rw [hst0.2.1 h0, hst1.2.1 h1, hst2.2.2 h2]; omega
            · rw [hst0.2.1 h0, hst1.2.2 h1, hst2.2.1 h2]; omega
            · rw [hst0.2.1 h0, hst1.2.2 h1, hst2.2.2 h2]; omega
            · rw [hst0.2.2 h0, hst1.2.1 h1, hst2.2.1 h2]; omega
            · rw [hst0.2.2 h0, hst1.2.1 h1, hst2.2.2 h2]; omega
            · rw [hst0.2.2 h0, hst1.2.2 h1, hst2.2.1 h2]; omega
            · rw [hst0.2.2 h0, hst1.2.2 h1, hst2.2.2 h2]; omega
          exact ⟨t', by omega, hst0.1, hst1.1, hst2.1⟩
        · have hblt : Nat.blt childIdx cert.nodes.length = false := by
            rw [Bool.eq_false_iff]; exact fun h => hlt_ch (Nat.blt_eq.mp h)
          simp [hblt] at hpair
  }
  refine certObj.sound ⟨0, hpos⟩ (fun i => (a₀ i, a₁ i, a₂ i)) ⟨?_, ?_, ?_⟩
  · intro i cs hcs
    rw [hroot0] at hcs
    unfold initFpRows at hcs
    have : (List.replicate B.numChords (none : FpRow)).getD i.val none = none := by
      rw [getD_eq_getElem_tr _ _ _ (by simp [i.isLt]), List.getElem_replicate]
    rw [this] at hcs; cases hcs
  · intro i cs hcs
    rw [hroot1] at hcs
    unfold initFpRowsPinned at hcs
    cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
    | none =>
      rw [hfd] at hcs
      have : (List.replicate B.numChords (none : FpRow)).getD i.val none = none := by
        rw [getD_eq_getElem_tr _ _ _ (by simp [i.isLt]), List.getElem_replicate]
      rw [this] at hcs; cases hcs
    | some k =>
      rw [hfd] at hcs
      rw [getD_map_range_fp B.numChords _ none i.val i.isLt] at hcs
      by_cases hik : i.val = k
      · simp only [hik, beq_self_eq_true, ite_true, Option.some.injEq] at hcs
        subst hcs
        unfold evalFp unitFpVec
        have hterm : ∀ j : Fin B.numChords,
            getFp ((List.range B.numChords).map (fun m => if m == k then 1 else 0)) j.val • a₁ j =
            if j = i then a₁ i else 0 := by
          intro j
          rw [getFp, getD_map_range_fp B.numChords _ 0 j.val j.isLt]
          by_cases hji : j = i
          · subst hji; simp [hik]
          · have hne : j.val ≠ k := by rw [← hik]; exact Fin.val_ne_of_ne hji
            have hbeq : (j.val == k) = false := beq_false_of_ne hne
            simp [hji, hbeq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        have hqdig : BaseKind.qDigit cert.q k = 1 := hcanon.2 k hfd
        have hdec_i : decodeQ B.numChords cert.q i = 1 := by
          unfold decodeQ; rw [hik, hqdig]; rfl
        have hk_lt : k < B.numChords := hik ▸ i.isLt
        have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik
        have hzero := (ht k hfd hk_lt).1
        dsimp only [a₁, a'']
        rw [hdec_i, hi_eq]
        simpa [act₃, C3Action.prod_pow, C3Action.pow_one, C3Action.prod, scalarAction] using hzero
      · have hbeq : (i.val == k) = false := beq_false_of_ne hik
        simp [hbeq] at hcs
  · intro i cs hcs
    rw [hroot2] at hcs
    unfold initFpRowsPinned at hcs
    cases hfd : BaseKind.firstNonzeroDigit B.numChords cert.q with
    | none =>
      rw [hfd] at hcs
      have : (List.replicate B.numChords (none : FpRow)).getD i.val none = none := by
        rw [getD_eq_getElem_tr _ _ _ (by simp [i.isLt]), List.getElem_replicate]
      rw [this] at hcs; cases hcs
    | some k =>
      rw [hfd] at hcs
      rw [getD_map_range_fp B.numChords _ none i.val i.isLt] at hcs
      by_cases hik : i.val = k
      · simp only [hik, beq_self_eq_true, ite_true, Option.some.injEq] at hcs
        subst hcs
        unfold evalFp unitFpVec
        have hterm : ∀ j : Fin B.numChords,
            getFp ((List.range B.numChords).map (fun m => if m == k then 1 else 0)) j.val • a₂ j =
            if j = i then a₂ i else 0 := by
          intro j
          rw [getFp, getD_map_range_fp B.numChords _ 0 j.val j.isLt]
          by_cases hji : j = i
          · subst hji; simp [hik]
          · have hne : j.val ≠ k := by rw [← hik]; exact Fin.val_ne_of_ne hji
            have hbeq : (j.val == k) = false := beq_false_of_ne hne
            simp [hji, hbeq]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        have hqdig : BaseKind.qDigit cert.q k = 1 := hcanon.2 k hfd
        have hdec_i : decodeQ B.numChords cert.q i = 1 := by
          unfold decodeQ; rw [hik, hqdig]; rfl
        have hk_lt : k < B.numChords := hik ▸ i.isLt
        have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik
        have hzero := (ht k hfd hk_lt).2
        dsimp only [a₂, a'']
        rw [hdec_i, hi_eq]
        simpa [act₃, C3Action.prod_pow, C3Action.pow_one, C3Action.prod, scalarAction] using hzero
      · have hbeq : (i.val == k) = false := beq_false_of_ne hik
        simp [hbeq] at hcs

end Soundness

end EGLinearC3
