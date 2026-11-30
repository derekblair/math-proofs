module

public import D6.CNFCore_D6

/-!
# D6.CNFSemantics_D6

Pure-`Init` (zero Mathlib) soundness and satisfiability-extension lemmas for
`D6.CNFCore_D6`: literal/clause/CNF evaluation, `countTrue`, sequential
cardinality (`atMostSeq`, `atLeastSeq`), lexicographic (`lexGeEnc`), and
`chainBlocks_ext`.
-/

namespace D6

@[expose] public section

theorem evalLit_pos {a : Nat → Bool} {n : Nat} (hn : 0 < n) :
    evalLit a (Int.ofNat n) = a n := by
  unfold evalLit
  have hpos : (0 : Int) < Int.ofNat n := by change (0 : Int) < (n : Int); omega
  rw [if_pos hpos]
  rfl

theorem evalLit_neg {a : Nat → Bool} {n : Nat} (hn : 0 < n) :
    evalLit a (-Int.ofNat n) = !(a n) := by
  unfold evalLit
  have hnot : ¬ ((0 : Int) < -Int.ofNat n) := by change ¬ ((0 : Int) < -(n : Int)); omega
  rw [if_neg hnot, Int.natAbs_neg]
  rfl

theorem evalLit_negLit {a : Nat → Bool} {l : Lit} (hl : l ≠ 0) :
    evalLit a (-l) = !(evalLit a l) := by
  unfold evalLit
  rw [Int.natAbs_neg]
  by_cases h : (0 : Int) < l
  · have hnot : ¬ ((0 : Int) < -l) := Int.not_lt.mpr (Int.le_of_lt (Int.neg_neg_iff_pos.mpr h))
    rw [if_pos h, if_neg hnot]
  · have hle : l ≤ (0 : Int) := Int.not_lt.mp h
    have hlt : l < (0 : Int) := Int.lt_iff_le_and_ne.mpr ⟨hle, hl⟩
    have hpos : (0 : Int) < -l := Int.neg_pos_of_neg hlt
    rw [if_neg h, if_pos hpos]
    simp [Bool.not_not]

theorem evalClause_nil {a : Nat → Bool} : evalClause a [] = false := rfl

theorem evalClause_cons {a : Nat → Bool} {l : Lit} {c : Clause} :
    evalClause a (l :: c) = (evalLit a l || evalClause a c) := rfl

theorem evalClause_iff {a : Nat → Bool} {c : Clause} :
    evalClause a c = true ↔ ∃ l ∈ c, evalLit a l = true := by
  simp [evalClause, List.any_eq_true]

theorem evalCNF_nil {a : Nat → Bool} : evalCNF a [] = true := rfl

theorem evalCNF_cons {a : Nat → Bool} {c : Clause} {f : CNF} :
    evalCNF a (c :: f) = (evalClause a c && evalCNF a f) := rfl

theorem evalCNF_append {a : Nat → Bool} {f g : CNF} :
    evalCNF a (f ++ g) = (evalCNF a f && evalCNF a g) := by
  simp [evalCNF, List.all_append]

theorem evalCNF_iff {a : Nat → Bool} {f : CNF} :
    evalCNF a f = true ↔ ∀ c ∈ f, evalClause a c = true := by
  simp [evalCNF, List.all_eq_true]

theorem evalLit_eq_of_agree {a a' : Nat → Bool} {top : Nat} {l : Lit}
    (hl : ValidLitLt top l) (hag : ∀ v < top, a' v = a v) :
    evalLit a' l = evalLit a l := by
  unfold evalLit
  rw [hag l.natAbs hl.2]

theorem evalClause_eq_of_agree {a a' : Nat → Bool} {top : Nat} {c : Clause}
    (hc : ∀ l ∈ c, ValidLitLt top l) (hag : ∀ v < top, a' v = a v) :
    evalClause a' c = evalClause a c := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [evalClause_cons]
    rw [evalLit_eq_of_agree (hc l List.mem_cons_self) hag,
        ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))]

theorem evalCNF_eq_of_agree {a a' : Nat → Bool} {top : Nat} {f : CNF}
    (hf : ValidCNFLt top f) (hag : ∀ v < top, a' v = a v) :
    evalCNF a' f = evalCNF a f := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    simp only [evalCNF_cons]
    have hfirst := evalClause_eq_of_agree (hf c List.mem_cons_self).2 hag
    have hrest := ih (fun d hd => hf d (List.mem_cons_of_mem _ hd))
    rw [hfirst, hrest]

theorem countTrue_nil (a : Nat → Bool) : countTrue a [] = 0 := rfl

theorem countTrue_cons (a : Nat → Bool) (x : Lit) (xs : List Lit) :
    countTrue a (x :: xs) = (if evalLit a x then 1 else 0) + countTrue a xs := rfl

theorem countTrue_append (a : Nat → Bool) (xs ys : List Lit) :
    countTrue a (xs ++ ys) = countTrue a xs + countTrue a ys := by
  induction xs with
  | nil => simp [countTrue]
  | cons x rest ih =>
    simp only [List.cons_append, countTrue_cons, ih]
    omega

theorem countTrue_le_length (a : Nat → Bool) (xs : List Lit) :
    countTrue a xs ≤ xs.length := by
  induction xs with
  | nil => simp [countTrue]
  | cons x rest ih =>
    simp only [countTrue_cons, List.length_cons]
    split <;> omega

theorem countTrue_eq_of_agree {a a' : Nat → Bool} {top : Nat} {xs : List Lit}
    (hxs : ∀ l ∈ xs, ValidLitLt top l) (hag : ∀ v < top, a' v = a v) :
    countTrue a' xs = countTrue a xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [countTrue_cons]
    rw [evalLit_eq_of_agree (hxs x List.mem_cons_self) hag,
        ih (fun l hl => hxs l (List.mem_cons_of_mem _ hl))]

theorem countTrue_take_succ (a : Nat → Bool) (xs : List Lit) (i : Nat) (hi : i < xs.length) :
    countTrue a (xs.take (i + 1)) =
      countTrue a (xs.take i) + (if evalLit a xs[i] then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, countTrue_append,
      countTrue_cons, countTrue_nil]
  omega

theorem countTrue_take_mono (a : Nat → Bool) (xs : List Lit) {p q : Nat} (hpq : p ≤ q) :
    countTrue a (xs.take p) ≤ countTrue a (xs.take q) := by
  induction q generalizing p with
  | zero =>
    have hp : p = 0 := by omega
    subst hp
    exact Nat.le_refl _
  | succ q' ih =>
    cases Nat.eq_or_lt_of_le hpq with
    | inl heq =>
      subst heq
      exact Nat.le_refl _
    | inr hlt =>
      have hp_le : p ≤ q' := by omega
      have ih1 := ih hp_le
      by_cases hq : q' < xs.length
      · rw [countTrue_take_succ a xs q' hq]
        omega
      · have h1 : xs.take (q' + 1) = xs := List.take_of_length_le (by omega)
        have h2 : xs.take q' = xs := List.take_of_length_le (by omega)
        simpa [h1, h2] using ih1

theorem countTrue_zero_iff_all_false {a : Nat → Bool} {xs : List Lit} :
    countTrue a xs = 0 ↔ ∀ l ∈ xs, evalLit a l = false := by
  induction xs with
  | nil => simp [countTrue]
  | cons x rest ih =>
    simp only [countTrue_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      split at h
      · omega
      · rename_i hf
        exact ⟨Bool.eq_false_iff.mpr hf, ih.mp (by omega)⟩
    · rintro ⟨hx, hrest⟩
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih.mpr hrest

private theorem seqVarLit_ne_zero {base k r c : Nat} (hb : 0 < base) :
    seqVarLit base k r c ≠ 0 := by
  unfold seqVarLit
  intro h
  have : base + r * k + c = 0 := Int.ofNat.inj h
  omega

private theorem lexVarLit_ne_zero {base k : Nat} (hb : 0 < base) :
    lexVarLit base k ≠ 0 := by
  unfold lexVarLit
  intro h
  have : base + k = 0 := Int.ofNat.inj h
  omega

private theorem div_mul_add_lt {base k m i j : Nat} (hk : 0 < k) (hi : i < m) (hj : j < k) :
    base ≤ base + i * k + j ∧
    base + i * k + j < base + m * k ∧
    (base + i * k + j - base) / k = i ∧
    (base + i * k + j - base) % k = j := by
  have hsub : base + i * k + j - base = i * k + j := by omega
  have h1 : i + 1 ≤ m := hi
  have h2 : (i + 1) * k ≤ m * k := Nat.mul_le_mul_right k h1
  rw [Nat.succ_mul] at h2
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hsub, Nat.add_comm (i * k) j, Nat.mul_comm i k, Nat.add_mul_div_left j i hk,
        Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [hsub, Nat.add_comm (i * k) j, Nat.mul_comm i k, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hj]

private theorem zip_range_mem_iff {lits : List Lit} {i : Nat} {l : Lit} :
    (i, l) ∈ (List.range lits.length).zip lits ↔
      ∃ hi : i < lits.length, lits[i] = l := by
  rw [List.mem_iff_getElem]
  simp only [List.length_zip, List.length_range, Nat.min_self, List.getElem_zip,
    List.getElem_range]
  constructor
  · rintro ⟨n, hn, heq⟩
    injection heq with h1 h2
    subst h1; subst h2
    exact ⟨hn, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl⟩

theorem atMostSeq_ext {a : Nat → Bool} {lits : List Lit} {k base : Nat}
    (hbase : 0 < base) (hlits : ∀ l ∈ lits, ValidLitLt base l)
    (hcnt : countTrue a lits ≤ k) :
    ∃ a' : Nat → Bool, (∀ v < base, a' v = a v) ∧ evalCNF a' (atMostSeq lits k base).1 = true := by
  unfold atMostSeq
  by_cases hmk : lits.length ≤ k
  · simp only [hmk, ↓reduceIte]
    exact ⟨a, fun _ _ => rfl, rfl⟩
  · by_cases hk0 : k == 0
    · simp only [hmk, ↓reduceIte, hk0]
      have hk_eq : k = 0 := beq_iff_eq.mp hk0
      subst hk_eq
      have hall_f := countTrue_zero_iff_all_false.mp (Nat.le_zero.mp hcnt)
      refine ⟨a, fun _ _ => rfl, evalCNF_iff.mpr fun c hc => ?_⟩
      simp only [List.mem_map] at hc
      obtain ⟨l, hl, rfl⟩ := hc
      exact evalClause_iff.mpr ⟨-l, List.mem_cons_self, by
        rw [evalLit_negLit (hlits l hl).1, hall_f l hl]; rfl⟩
    · rw [if_neg hmk, if_neg hk0]
      dsimp only
      have hk : 0 < k := by
        cases k with
        | zero => simp at hk0
        | succ k' => exact Nat.succ_pos k'
      let m := lits.length
      let a' : Nat → Bool := fun v =>
        if base ≤ v ∧ v < base + (m - 1) * k then
          let idx := v - base
          decide (idx % k < countTrue a (lits.take (idx / k + 1)))
        else a v
      have hag : ∀ v < base, a' v = a v := by
        intro v hv
        simp only [a']
        have hnot : ¬ (base ≤ v ∧ v < base + (m - 1) * k) := by omega
        simp [hnot]
      have ha_seq : ∀ {i j : Nat}, i + 1 < m → j < k →
          evalLit a' (seqVarLit base k i j) =
            decide (j < countTrue a (lits.take (i + 1))) := by
        intro i j him hj
        have hs := div_mul_add_lt (base := base) (m := m - 1) (i := i) hk (by omega) hj
        have hpos : 0 < base + i * k + j := by omega
        unfold seqVarLit
        rw [evalLit_pos hpos]
        dsimp only [a']
        rw [if_pos ⟨hs.1, hs.2.1⟩, hs.2.2.1, hs.2.2.2]
      refine ⟨a', hag, evalCNF_iff.mpr fun c hc => ?_⟩
      simp only [List.mem_flatMap] at hc
      obtain ⟨⟨i, l⟩, hil, hcstep⟩ := hc
      obtain ⟨hi, rfl⟩ := zip_range_mem_iff.mp hil
      have hlvalid := hlits lits[i] (List.getElem_mem hi)
      have hlit_eq : evalLit a' lits[i] = evalLit a lits[i] := evalLit_eq_of_agree hlvalid hag
      unfold atMostSeqStep at hcstep
      simp only [List.mem_append] at hcstep
      rcases hcstep with (h1 | h2) | h3
      · split at h1
        · rename_i him
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          subst h1
          apply evalClause_iff.mpr
          by_cases hval : evalLit a lits[i] = true
          · refine ⟨seqVarLit base k i 0, by simp, ?_⟩
            rw [ha_seq him hk]
            have hstep := countTrue_take_succ a lits i hi
            simp only [hval, ↓reduceIte] at hstep
            exact decide_eq_true (by omega)
          · refine ⟨-lits[i], by simp, ?_⟩
            rw [evalLit_negLit hlvalid.1, hlit_eq, Bool.eq_false_iff.mpr hval]
            rfl
        · simp at h1
      · split at h2
        · rename_i hmid
          simp only [List.mem_append, List.mem_map, List.mem_range] at h2
          rcases h2 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · apply evalClause_iff.mpr
            by_cases hprev : j < countTrue a (lits.take i)
            · refine ⟨seqVarLit base k i j, by simp, ?_⟩
              rw [ha_seq hmid.2 hj]
              have hmono := countTrue_take_mono a lits (p := i) (q := i + 1) (by omega)
              exact decide_eq_true (Nat.lt_of_lt_of_le hprev hmono)
            · refine ⟨-seqVarLit base k (i - 1) j, by simp, ?_⟩
              have hpos : 0 < base + (i - 1) * k + j := by omega
              rw [evalLit_negLit (seqVarLit_ne_zero hbase), ha_seq (by omega) hj]
              have heqi : i - 1 + 1 = i := by omega
              rw [heqi]
              exact congrArg (!·) (decide_eq_false hprev) |>.trans rfl
          · apply evalClause_iff.mpr
            by_cases hval : evalLit a lits[i] = true
            · by_cases hprev : j < countTrue a (lits.take i)
              · refine ⟨seqVarLit base k i (j + 1), by simp, ?_⟩
                rw [ha_seq hmid.2 (by omega)]
                have hstep := countTrue_take_succ a lits i hi
                simp only [hval, ↓reduceIte] at hstep
                exact decide_eq_true (by omega)
              · refine ⟨-seqVarLit base k (i - 1) j, by simp, ?_⟩
                rw [evalLit_negLit (seqVarLit_ne_zero hbase), ha_seq (by omega) (by omega)]
                have heqi : i - 1 + 1 = i := by omega
                rw [heqi]
                simp [hprev]
            · refine ⟨-lits[i], by simp, ?_⟩
              rw [evalLit_negLit hlvalid.1, hlit_eq, Bool.eq_false_iff.mpr hval]
              rfl
        · simp at h2
      · split at h3
        · rename_i hi0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          subst h3
          apply evalClause_iff.mpr
          by_cases hval : evalLit a lits[i] = true
          · refine ⟨-seqVarLit base k (i - 1) (k - 1), by simp, ?_⟩
            rw [evalLit_negLit (seqVarLit_ne_zero hbase), ha_seq (by omega) (by omega)]
            have heqi : i - 1 + 1 = i := by omega
            rw [heqi]
            have hnot : ¬ (k - 1 < countTrue a (lits.take i)) := by
              intro hlt
              have hstep := countTrue_take_succ a lits i hi
              simp only [hval, ↓reduceIte] at hstep
              have hmono := countTrue_take_mono a lits (p := i + 1) (q := lits.length) hi
              rw [List.take_length] at hmono
              omega
            simp [hnot]
          · refine ⟨-lits[i], by simp, ?_⟩
            rw [evalLit_negLit hlvalid.1, hlit_eq, Bool.eq_false_iff.mpr hval]
            rfl
        · simp at h3

private theorem atMostSeq_step_clause_mem {lits : List Lit} {k base i : Nat}
    (hk : 0 < k) (hmk : k < lits.length) (hi : i < lits.length)
    (heval : evalCNF a (atMostSeq lits k base).1 = true) :
    ∀ c ∈ atMostSeqStep base k lits.length i lits[i], evalClause a c = true := by
  have hnot_le : ¬ lits.length ≤ k := by omega
  have hk_ne : (k == 0) = false := by
    cases k with
    | zero => omega
    | succ _ => rfl
  unfold atMostSeq at heval
  simp only [hnot_le, ↓reduceIte, hk_ne, Bool.false_eq_true] at heval
  intro c hc
  apply evalCNF_iff.mp heval
  exact List.mem_flatMap.mpr ⟨(i, lits[i]), zip_range_mem_iff.mpr ⟨hi, rfl⟩, hc⟩

theorem atMostSeq_sound {a : Nat → Bool} {lits : List Lit} {k base : Nat}
    (_hbase : 0 < base) (hlits : ∀ l ∈ lits, l ≠ 0)
    (heval : evalCNF a (atMostSeq lits k base).1 = true) :
    countTrue a lits ≤ k := by
  by_cases hmk : lits.length ≤ k
  · exact Nat.le_trans (countTrue_le_length a lits) hmk
  · have hlt_mk : k < lits.length := by omega
    by_cases hk0 : k == 0
    · have hk_eq : k = 0 := beq_iff_eq.mp hk0
      subst hk_eq
      unfold atMostSeq at heval
      simp only [hmk, ↓reduceIte, beq_self_eq_true] at heval
      apply Nat.le_of_eq
      apply countTrue_zero_iff_all_false.mpr
      intro l hl
      have hc : evalClause a [-l] = true :=
        evalCNF_iff.mp heval [-l] (List.mem_map.mpr ⟨l, hl, rfl⟩)
      simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc
      rw [evalLit_negLit (hlits l hl)] at hc
      exact Bool.eq_false_iff.mpr fun ht => by rw [ht] at hc; simp at hc
    · have hk : 0 < k := by
        cases k with
        | zero => simp at hk0
        | succ k' => exact Nat.succ_pos k'
      have hinv : ∀ p, 1 ≤ p → p ≤ lits.length →
          countTrue a (lits.take p) ≤ k ∧
          (p < lits.length → ∀ j < k, j < countTrue a (lits.take p) →
            a (base + (p - 1) * k + j) = true) := by
        intro p hp1 hpm
        induction p with
        | zero => omega
        | succ p' ih =>
          have hi : p' < lits.length := by omega
          have hlz : lits[p'] ≠ 0 := hlits lits[p'] (List.getElem_mem hi)
          have hstep_cl := atMostSeq_step_clause_mem hk hlt_mk hi heval
          have htake := countTrue_take_succ a lits p' hi
          cases p' with
          | zero =>
            refine ⟨by rw [htake]; simp only [List.take_zero, countTrue_nil, Nat.zero_add]; split <;> omega,
              fun h1m j hj hjc => ?_⟩
            have hj0 : j = 0 := by
              rw [htake] at hjc
              simp only [List.take_zero, countTrue_nil, Nat.zero_add] at hjc
              split at hjc <;> omega
            subst hj0
            have hvt : evalLit a lits[0] = true := by
              rw [htake] at hjc
              simp only [List.take_zero, countTrue_nil, Nat.zero_add] at hjc
              split at hjc
              · assumption
              · omega
            have hc0 : evalClause a [-lits[0], seqVarLit base k 0 0] = true := by
              apply hstep_cl
              unfold atMostSeqStep
              simp [h1m]
            simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc0
            have hneg_f : evalLit a (-lits[0]) = false := by
              rw [evalLit_negLit hlz, hvt]; rfl
            rw [hneg_f, Bool.false_or] at hc0
            unfold seqVarLit at hc0
            rw [evalLit_pos (by omega)] at hc0
            simpa using hc0
          | succ q =>
            have hqp : 1 ≤ q + 1 := by omega
            have ih' := ih hqp (by omega)
            have hprev_le := ih'.1
            have hprev_seq := ih'.2 (by omega)
            have h0i : 0 < q + 1 := Nat.succ_pos q
            by_cases hval : evalLit a lits[q + 1] = true
            · have hlast_not : ¬ (k - 1 < countTrue a (lits.take (q + 1))) := by
                intro hge
                have ha_k1 := hprev_seq (k - 1) (by omega) hge
                have hc_end : evalClause a [-lits[q + 1], -seqVarLit base k q (k - 1)] = true := by
                  apply hstep_cl
                  unfold atMostSeqStep
                  simp [h0i]
                simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc_end
                have hneg1 : evalLit a (-lits[q + 1]) = false := by
                  rw [evalLit_negLit hlz, hval]; rfl
                have hneg2 : evalLit a (-seqVarLit base k q (k - 1)) = false := by
                  unfold seqVarLit
                  rw [evalLit_neg (by omega)]
                  simp only [q.add_sub_cancel] at ha_k1
                  rw [ha_k1]; rfl
                rw [hneg1, hneg2] at hc_end
                simp at hc_end
              have hcnt_lt : countTrue a (lits.take (q + 1)) < k := by omega
              refine ⟨by rw [htake, if_pos hval]; omega, fun h2m j hj hjc => ?_⟩
              cases j with
              | zero =>
                have hc0 : evalClause a [-lits[q + 1], seqVarLit base k (q + 1) 0] = true := by
                  apply hstep_cl
                  unfold atMostSeqStep
                  simp [h2m]
                simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc0
                have hneg1 : evalLit a (-lits[q + 1]) = false := by
                  rw [evalLit_negLit hlz, hval]; rfl
                rw [hneg1, Bool.false_or] at hc0
                unfold seqVarLit at hc0
                rw [evalLit_pos (by omega)] at hc0
                simpa using hc0
              | succ j' =>
                rw [htake, if_pos hval] at hjc
                have hj'_lt : j' < countTrue a (lits.take (q + 1)) := by omega
                have ha_prev := hprev_seq j' (by omega) hj'_lt
                have hc_shift : evalClause a
                    [-lits[q + 1], -seqVarLit base k q j', seqVarLit base k (q + 1) (j' + 1)] = true := by
                  apply hstep_cl
                  unfold atMostSeqStep
                  simp only [List.mem_append]
                  left; right
                  simp only [h0i, h2m, and_self, ↓reduceIte, List.mem_append, List.mem_map,
                    List.mem_range]
                  right
                  exact ⟨j', by omega, by simp⟩
                simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc_shift
                have hneg1 : evalLit a (-lits[q + 1]) = false := by
                  rw [evalLit_negLit hlz, hval]; rfl
                have hneg2 : evalLit a (-seqVarLit base k q j') = false := by
                  unfold seqVarLit
                  rw [evalLit_neg (by omega)]
                  simp only [Nat.add_sub_cancel] at ha_prev
                  rw [ha_prev]; rfl
                rw [hneg1, hneg2, Bool.false_or, Bool.false_or] at hc_shift
                unfold seqVarLit at hc_shift
                rw [evalLit_pos (by omega)] at hc_shift
                simpa using hc_shift
            · refine ⟨by rw [htake, if_neg hval]; omega, fun h2m j hj hjc => ?_⟩
              rw [htake, if_neg hval, Nat.add_zero] at hjc
              have ha_prev := hprev_seq j hj hjc
              have hc_copy : evalClause a [-seqVarLit base k q j, seqVarLit base k (q + 1) j] = true := by
                apply hstep_cl
                unfold atMostSeqStep
                simp only [List.mem_append]
                left; right
                simp only [h0i, h2m, and_self, ↓reduceIte, List.mem_append, List.mem_map,
                  List.mem_range]
                left
                exact ⟨j, hj, by simp⟩
              simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc_copy
              have hneg1 : evalLit a (-seqVarLit base k q j) = false := by
                unfold seqVarLit
                rw [evalLit_neg (by omega)]
                simp only [Nat.add_sub_cancel] at ha_prev
                rw [ha_prev]; rfl
              rw [hneg1, Bool.false_or] at hc_copy
              unfold seqVarLit at hc_copy
              rw [evalLit_pos (by omega)] at hc_copy
              simpa using hc_copy
      have hfin := (hinv lits.length (by omega) (Nat.le_refl _)).1
      simpa [List.take_length] using hfin

theorem atLeastSeq_ext {a : Nat → Bool} {lits : List Lit} {k base : Nat}
    (hbase : 0 < base) (hlits : ∀ l ∈ lits, ValidLitLt base l)
    (hcnt : k ≤ countTrue a lits) :
    ∃ a' : Nat → Bool, (∀ v < base, a' v = a v) ∧ evalCNF a' (atLeastSeq lits k base).1 = true := by
  unfold atLeastSeq
  by_cases hk0 : k == 0
  · simp only [hk0, ↓reduceIte]
    exact ⟨a, fun _ _ => rfl, rfl⟩
  · have hk : 0 < k := by
      cases k with
      | zero => simp at hk0
      | succ k' => exact Nat.succ_pos k'
    have hkm : k ≤ lits.length := Nat.le_trans hcnt (countTrue_le_length a lits)
    have hnot : ¬ lits.length < k := by omega
    rw [if_neg hk0, if_neg hnot]
    dsimp only
    let m := lits.length
    let a' : Nat → Bool := fun v =>
      if base ≤ v ∧ v < base + m * k then
        let idx := v - base
        decide (idx % k + 1 ≤ countTrue a (lits.take (idx / k + 1)))
      else a v
    have hag : ∀ v < base, a' v = a v := by
      intro v hv
      simp only [a']
      have hnot_rng : ¬ (base ≤ v ∧ v < base + m * k) := by omega
      simp [hnot_rng]
    have ha_seq : ∀ {i j : Nat}, i < m → j < k →
        evalLit a' (seqVarLit base k i j) =
          decide (j + 1 ≤ countTrue a (lits.take (i + 1))) := by
      intro i j hi hj
      have hs := div_mul_add_lt (base := base) hk hi hj
      unfold seqVarLit
      rw [evalLit_pos (by omega)]
      simp only [a', hs.1, hs.2.1, and_self, ↓reduceIte, hs.2.2.1, hs.2.2.2]
    refine ⟨a', hag, evalCNF_iff.mpr fun c hc => ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨⟨i, l⟩, hil, hcstep⟩ | rfl
    · obtain ⟨hi, rfl⟩ := zip_range_mem_iff.mp hil
      have hlvalid := hlits lits[i] (List.getElem_mem hi)
      have hlit_eq : evalLit a' lits[i] = evalLit a lits[i] := evalLit_eq_of_agree hlvalid hag
      unfold atLeastSeqStep at hcstep
      split at hcstep
      · rename_i hi0
        have heq0 : i = 0 := by
          cases i with
          | zero => rfl
          | succ _ => simp at hi0
        subst heq0
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hcstep
        rcases hcstep with rfl | ⟨j, hj, rfl⟩
        · apply evalClause_iff.mpr
          by_cases h1 : 1 ≤ countTrue a (lits.take 1)
          · refine ⟨lits[0], by simp, ?_⟩
            rw [hlit_eq]
            have ht1 := countTrue_take_succ a lits 0 hi
            simp only [List.take_zero, countTrue_nil, Nat.zero_add] at ht1
            split at ht1
            · assumption
            · omega
          · refine ⟨-seqVarLit base k 0 0, by simp, ?_⟩
            rw [evalLit_negLit (seqVarLit_ne_zero hbase), ha_seq hi hk]
            simp [h1]
        · apply evalClause_iff.mpr
          refine ⟨-seqVarLit base k 0 (j + 1), by simp, ?_⟩
          rw [evalLit_negLit (seqVarLit_ne_zero hbase), ha_seq hi (by omega)]
          have htake1 : countTrue a (lits.take 1) ≤ 1 := by
            have hct := countTrue_le_length a (lits.take 1)
            have hlen : (lits.take 1).length ≤ 1 := by
              rw [List.length_take]
              exact Nat.min_le_left 1 lits.length
            exact Nat.le_trans hct hlen
          have hnot_le : ¬ (j + 1 + 1 ≤ countTrue a (lits.take 1)) := by omega
          simp [hnot_le]
      · rename_i hi0
        have hipos : 0 < i := by
          cases i with
          | zero => simp at hi0
          | succ _ => exact Nat.succ_pos _
        have hstep_cnt := countTrue_take_succ a lits i hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hcstep
        rcases hcstep with rfl | ⟨j, hj, hc2⟩
        · apply evalClause_iff.mpr
          by_cases h1 : 1 ≤ countTrue a (lits.take (i + 1))
          · by_cases hprev : 1 ≤ countTrue a (lits.take i)
            · refine ⟨seqVarLit base k (i - 1) 0, by simp, ?_⟩
              rw [ha_seq (by omega) hk]
              have heqi : i - 1 + 1 = i := by omega
              rw [heqi]
              exact decide_eq_true hprev
            · refine ⟨lits[i], by simp, ?_⟩
              rw [hlit_eq]
              split at hstep_cnt
              · assumption
              · omega
          · refine ⟨-seqVarLit base k i 0, by simp, ?_⟩
            rw [evalLit_negLit (seqVarLit_ne_zero hbase), ha_seq hi hk]
            simp [h1]
        · rcases hc2 with rfl | rfl
          · apply evalClause_iff.mpr
            by_cases h1 : j + 2 ≤ countTrue a (lits.take (i + 1))
            · refine ⟨seqVarLit base k (i - 1) j, by simp, ?_⟩
              rw [ha_seq (by omega) (by omega)]
              have heqi : i - 1 + 1 = i := by omega
              rw [heqi]
              exact decide_eq_true (by split at hstep_cnt <;> omega)
            · refine ⟨-seqVarLit base k i (j + 1), by simp, ?_⟩
              rw [evalLit_negLit (seqVarLit_ne_zero hbase), ha_seq hi (by omega)]
              have hnot2 : ¬ (j + 1 + 1 ≤ countTrue a (lits.take (i + 1))) := by omega
              simp [hnot2]
          · apply evalClause_iff.mpr
            by_cases h1 : j + 2 ≤ countTrue a (lits.take (i + 1))
            · by_cases hprev : j + 2 ≤ countTrue a (lits.take i)
              · refine ⟨seqVarLit base k (i - 1) (j + 1), by simp, ?_⟩
                rw [ha_seq (by omega) (by omega)]
                have heqi : i - 1 + 1 = i := by omega
                rw [heqi]
                exact decide_eq_true hprev
              · refine ⟨lits[i], by simp, ?_⟩
                rw [hlit_eq]
                split at hstep_cnt
                · assumption
                · omega
            · refine ⟨-seqVarLit base k i (j + 1), by simp, ?_⟩
              rw [evalLit_negLit (seqVarLit_ne_zero hbase), ha_seq hi (by omega)]
              have hnot2 : ¬ (j + 1 + 1 ≤ countTrue a (lits.take (i + 1))) := by omega
              simp [hnot2]
    · apply evalClause_iff.mpr
      refine ⟨seqVarLit base k (m - 1) (k - 1), by dsimp only [m]; simp, ?_⟩
      rw [ha_seq (by omega) (by omega)]
      have hm1 : m - 1 + 1 = m := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hm1, hk1, List.take_length]
      exact decide_eq_true hcnt

theorem atLeastSeq_sound {a : Nat → Bool} {lits : List Lit} {k base : Nat}
    (hbase : 0 < base)
    (heval : evalCNF a (atLeastSeq lits k base).1 = true) :
    k ≤ countTrue a lits := by
  by_cases hk0 : k == 0
  · have : k = 0 := beq_iff_eq.mp hk0
    omega
  · have hk : 0 < k := by
      cases k with
      | zero => simp at hk0
      | succ k' => exact Nat.succ_pos k'
    by_cases hmk : lits.length < k
    · unfold atLeastSeq at heval
      simp only [hk0, hmk, ↓reduceIte] at heval
      simp [evalCNF, evalClause] at heval
    · have hle : k ≤ lits.length := by omega
      unfold atLeastSeq at heval
      simp only [hk0, hmk, ↓reduceIte, Bool.false_eq_true] at heval
      have heval_iff := evalCNF_iff.mp heval
      have hinv : ∀ i, i < lits.length → ∀ j < k,
          a (base + i * k + j) = true → j + 1 ≤ countTrue a (lits.take (i + 1)) := by
        intro i hi
        induction i with
        | zero =>
          intro j hj ha_ij
          have htake1 := countTrue_take_succ a lits 0 hi
          simp only [List.take_zero, countTrue_nil, Nat.zero_add] at htake1
          cases j with
          | zero =>
            have hc : evalClause a [-seqVarLit base k 0 0, lits[0]] = true := by
              apply heval_iff
              simp only [List.mem_append, List.mem_flatMap]
              left
              refine ⟨(0, lits[0]), zip_range_mem_iff.mpr ⟨hi, rfl⟩, ?_⟩
              simp [atLeastSeqStep]
            simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc
            have hneg : evalLit a (-seqVarLit base k 0 0) = false := by
              unfold seqVarLit
              rw [evalLit_neg (by omega)]
              simpa using ha_ij
            rw [hneg, Bool.false_or] at hc
            rw [htake1, if_pos hc]
            omega
          | succ j' =>
            have hc : evalClause a [-seqVarLit base k 0 (j' + 1)] = true := by
              apply heval_iff
              simp only [List.mem_append, List.mem_flatMap]
              left
              refine ⟨(0, lits[0]), zip_range_mem_iff.mpr ⟨hi, rfl⟩, ?_⟩
              simp only [atLeastSeqStep, beq_self_eq_true, ↓reduceIte, List.mem_append,
                List.mem_map, List.mem_range]
              right
              exact ⟨j', by omega, rfl⟩
            simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc
            unfold seqVarLit at hc
            rw [evalLit_neg (by omega)] at hc
            simp only [Nat.zero_mul, Nat.add_zero] at ha_ij hc
            rw [ha_ij] at hc
            simp at hc
        | succ i' ih =>
          have ih' := ih (by omega)
          have htake := countTrue_take_succ a lits (i' + 1) hi
          intro j hj ha_ij
          cases j with
          | zero =>
            have hc : evalClause a
                [-seqVarLit base k (i' + 1) 0, seqVarLit base k i' 0, lits[i' + 1]] = true := by
              apply heval_iff
              simp only [List.mem_append, List.mem_flatMap]
              left
              refine ⟨(i' + 1, lits[i' + 1]), zip_range_mem_iff.mpr ⟨hi, rfl⟩, ?_⟩
              simp [atLeastSeqStep]
            simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc
            have hneg : evalLit a (-seqVarLit base k (i' + 1) 0) = false := by
              unfold seqVarLit
              rw [evalLit_neg (by omega)]
              simpa using ha_ij
            rw [hneg, Bool.false_or] at hc
            cases Bool.or_eq_true_iff.mp hc with
            | inl hprev =>
              unfold seqVarLit at hprev
              rw [evalLit_pos (by omega)] at hprev
              have h1 := ih' 0 hk (by simpa using hprev)
              have hmono := countTrue_take_mono a lits (p := i' + 1) (q := i' + 2) (by omega)
              omega
            | inr hlit =>
              rw [htake, if_pos hlit]
              omega
          | succ j' =>
            have hmem_step : (i' + 1, lits[i' + 1]) ∈ (List.range lits.length).zip lits :=
              zip_range_mem_iff.mpr ⟨hi, rfl⟩
            have hi0 : (i' + 1 == 0) = false := rfl
            have hc1 : evalClause a
                [-seqVarLit base k (i' + 1) (j' + 1), seqVarLit base k i' j'] = true := by
              apply heval_iff
              simp only [List.mem_append, List.mem_flatMap]
              left
              refine ⟨(i' + 1, lits[i' + 1]), hmem_step, ?_⟩
              simp only [atLeastSeqStep, hi0, Bool.false_eq_true, ↓reduceIte,
                List.mem_append, List.mem_flatMap, List.mem_range]
              right
              exact ⟨j', by omega, by simp⟩
            have hc2 : evalClause a
                [-seqVarLit base k (i' + 1) (j' + 1), seqVarLit base k i' (j' + 1),
                  lits[i' + 1]] = true := by
              apply heval_iff
              simp only [List.mem_append, List.mem_flatMap]
              left
              refine ⟨(i' + 1, lits[i' + 1]), hmem_step, ?_⟩
              simp only [atLeastSeqStep, hi0, Bool.false_eq_true, ↓reduceIte,
                List.mem_append, List.mem_flatMap, List.mem_range]
              right
              exact ⟨j', by omega, by simp⟩
            have hneg : evalLit a (-seqVarLit base k (i' + 1) (j' + 1)) = false := by
              unfold seqVarLit
              rw [evalLit_neg (by omega)]
              simpa using ha_ij
            simp only [evalClause_cons, evalClause_nil, Bool.or_false, hneg, Bool.false_or] at hc1 hc2
            have ha_prev_j : a (base + i' * k + j') = true := by
              unfold seqVarLit at hc1
              rw [evalLit_pos (by omega)] at hc1
              simpa using hc1
            have hge1 := ih' j' (by omega) ha_prev_j
            cases Bool.or_eq_true_iff.mp hc2 with
            | inl hprev2 =>
              unfold seqVarLit at hprev2
              rw [evalLit_pos (by omega)] at hprev2
              have hge2 := ih' (j' + 1) hj (by simpa using hprev2)
              have hmono := countTrue_take_mono a lits (p := i' + 1) (q := i' + 2) (by omega)
              omega
            | inr hlit =>
              rw [htake, if_pos hlit]
              omega
      have hc_fin : evalClause a [seqVarLit base k (lits.length - 1) (k - 1)] = true := by
        apply heval_iff
        simp
      simp only [evalClause_cons, evalClause_nil, Bool.or_false] at hc_fin
      unfold seqVarLit at hc_fin
      rw [evalLit_pos (by omega)] at hc_fin
      have hfin := hinv (lits.length - 1) (by omega) (k - 1) (by omega) (by simpa using hc_fin)
      have hm1 : lits.length - 1 + 1 = lits.length := by omega
      rw [hm1, List.take_length] at hfin
      omega

theorem lexGeBool_eq_of_agree {a a' : Nat → Bool} {top : Nat} {xs ys : List Lit}
    (hxs : ∀ l ∈ xs, ValidLitLt top l) (hys : ∀ l ∈ ys, ValidLitLt top l)
    (hag : ∀ v < top, a' v = a v) :
    lexGeBool a' xs ys = lexGeBool a xs ys := by
  induction xs generalizing ys with
  | nil => simp [lexGeBool]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lexGeBool]
    | cons y ys =>
      simp only [lexGeBool]
      rw [evalLit_eq_of_agree (hxs x List.mem_cons_self) hag,
          evalLit_eq_of_agree (hys y List.mem_cons_self) hag]
      split
      · exact ih (fun l hl => hxs l (List.mem_cons_of_mem _ hl))
          (fun l hl => hys l (List.mem_cons_of_mem _ hl))
      · rfl

def prefixEqBool (a : Nat → Bool) (xs ys : List Lit) (r : Nat) : Bool :=
  (xs.take r).map (evalLit a) == (ys.take r).map (evalLit a)

theorem prefixEqBool_zero (a : Nat → Bool) (xs ys : List Lit) :
    prefixEqBool a xs ys 0 = true := by
  simp [prefixEqBool]

theorem prefixEqBool_succ {a : Nat → Bool} {xs ys : List Lit} {k : Nat}
    (hkx : k < xs.length) (hky : k < ys.length) :
    prefixEqBool a xs ys (k + 1) =
      (prefixEqBool a xs ys k && (evalLit a xs[k] == evalLit a ys[k])) := by
  unfold prefixEqBool
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hkx,
      List.getElem?_eq_getElem hky, Option.toList_some, Option.toList_some,
      List.map_append, List.map_append]
  rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil]
  by_cases h1 : (xs.take k).map (evalLit a) = (ys.take k).map (evalLit a)
  · by_cases h2 : evalLit a xs[k] = evalLit a ys[k]
    · simp [h1, h2]
    · have hne : ((xs.take k).map (evalLit a) ++ [evalLit a xs[k]] ==
          (ys.take k).map (evalLit a) ++ [evalLit a ys[k]]) = false :=
        Bool.eq_false_iff.mpr fun h => by
          rw [beq_iff_eq] at h
          have hinj := List.append_inj_right' h (by simp)
          simp at hinj
          exact h2 hinj
      have hb2 : (evalLit a xs[k] == evalLit a ys[k]) = false := beq_false_of_ne h2
      rw [hne, hb2, Bool.and_false]
  · have hne : ((xs.take k).map (evalLit a) ++ [evalLit a xs[k]] ==
          (ys.take k).map (evalLit a) ++ [evalLit a ys[k]]) = false :=
        Bool.eq_false_iff.mpr fun h => by
          rw [beq_iff_eq] at h
          exact h1 (List.append_inj_left' h (by simp))
    have hb1 : ((xs.take k).map (evalLit a) == (ys.take k).map (evalLit a)) = false :=
      beq_false_of_ne h1
    rw [hne, hb1, Bool.false_and]

theorem lexGeBool_at_prefix {a : Nat → Bool}
    (xs ys : List Lit) (k : Nat) (hkx : k < xs.length) (hky : k < ys.length)
    (hlex : lexGeBool a xs ys = true) (hpref : prefixEqBool a xs ys k = true) :
    evalLit a xs[k] = true ∨ evalLit a ys[k] = false := by
  induction xs generalizing ys k with
  | nil => simp at hkx
  | cons x rest ih =>
    cases ys with
    | nil => simp at hky
    | cons y resty =>
      cases k with
      | zero =>
        simp only [lexGeBool] at hlex
        simp only [List.getElem_cons_zero]
        by_cases heq : evalLit a x = evalLit a y
        · cases hx : evalLit a x
          · right; rw [← heq, hx]
          · left; rfl
        · have hb : (evalLit a x == evalLit a y) = false := beq_false_of_ne heq
          rw [hb] at hlex
          simp only [Bool.false_eq_true, ↓reduceIte] at hlex
          left; exact hlex
      | succ k' =>
        have hpref_sub : prefixEqBool a rest resty k' = true ∧ evalLit a x = evalLit a y := by
          unfold prefixEqBool at hpref
          simp only [List.take_succ_cons, List.map_cons, beq_iff_eq, List.cons.injEq] at hpref
          exact ⟨beq_iff_eq.mpr hpref.2, hpref.1⟩
        have hlex_tail : lexGeBool a rest resty = true := by
          simp only [lexGeBool, hpref_sub.2, beq_self_eq_true, ↓reduceIte] at hlex
          exact hlex
        simpa [List.getElem_cons_succ] using
          ih resty k' (by simpa using hkx) (by simpa using hky) hlex_tail hpref_sub.1

private theorem zip_range_pair_mem_iff {xs ys : List Lit} {k : Nat} {x y : Lit}
    (hlen : xs.length = ys.length) :
    (k, (x, y)) ∈ (List.range xs.length).zip (xs.zip ys) ↔
      ∃ hk : k < xs.length, xs[k] = x ∧ ys[k] = y := by
  rw [List.mem_iff_getElem]
  simp only [List.length_zip, List.length_range, hlen, Nat.min_self, List.getElem_zip,
    List.getElem_range]
  constructor
  · rintro ⟨n, hn, heq⟩
    injection heq with h1 h2
    subst h1
    injection h2 with h2a h2b
    subst h2a; subst h2b
    exact ⟨hn, rfl, rfl⟩
  · rintro ⟨hk, rfl, rfl⟩
    exact ⟨k, hk, rfl⟩

theorem lexGeEnc_ext {a : Nat → Bool} {xs ys : List Lit} {base : Nat}
    (hbase : 0 < base) (hlen : xs.length = ys.length)
    (hxs : ∀ l ∈ xs, ValidLitLt base l) (hys : ∀ l ∈ ys, ValidLitLt base l)
    (hlex : lexGeBool a xs ys = true) :
    ∃ a' : Nat → Bool, (∀ v < base, a' v = a v) ∧ evalCNF a' (lexGeEnc xs ys base).1 = true := by
  unfold lexGeEnc
  by_cases hm0 : xs.length == 0
  · simp only [hm0, ↓reduceIte]
    exact ⟨a, fun _ _ => rfl, rfl⟩
  · rw [if_neg hm0]
    dsimp only
    let m := xs.length
    let a' : Nat → Bool := fun v =>
      if base ≤ v ∧ v < base + (m - 1) then
        prefixEqBool a xs ys (v - base + 1)
      else a v
    have hag : ∀ v < base, a' v = a v := by
      intro v hv
      simp only [a']
      have hnot : ¬ (base ≤ v ∧ v < base + (m - 1)) := by omega
      simp [hnot]
    have ha_q : ∀ {k : Nat}, k + 1 < m →
        evalLit a' (lexVarLit base k) = prefixEqBool a xs ys (k + 1) := by
      intro k hk
      unfold lexVarLit
      rw [evalLit_pos (by omega)]
      simp only [a']
      have h1 : base ≤ base + k := by omega
      have h2 : base + k < base + (m - 1) := by omega
      simp only [h1, h2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    refine ⟨a', hag, evalCNF_iff.mpr fun c hc => ?_⟩
    simp only [List.mem_flatMap] at hc
    obtain ⟨⟨k, ⟨x, y⟩⟩, hmem, hcstep⟩ := hc
    obtain ⟨hk, rfl, rfl⟩ := (zip_range_pair_mem_iff hlen).mp hmem
    have hxvalid := hxs xs[k] (List.getElem_mem hk)
    have hyvalid := hys ys[k] (List.getElem_mem (by omega))
    have hxeq : evalLit a' xs[k] = evalLit a xs[k] := evalLit_eq_of_agree hxvalid hag
    have hyeq : evalLit a' ys[k] = evalLit a ys[k] := evalLit_eq_of_agree hyvalid hag
    unfold lexGeEncStep at hcstep
    simp only [List.mem_append] at hcstep
    rcases hcstep with hc1 | hc2
    · split at hc1
      · rename_i hk0
        have heq0 : k = 0 := beq_iff_eq.mp hk0
        subst heq0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
        subst hc1
        apply evalClause_iff.mpr
        cases lexGeBool_at_prefix xs ys 0 hk (by omega) hlex (prefixEqBool_zero a xs ys) with
        | inl hxt => exact ⟨xs[0], by simp, hxeq.trans hxt⟩
        | inr hyf => exact ⟨-ys[0], by simp, by rw [evalLit_negLit hyvalid.1, hyeq, hyf]; rfl⟩
      · rename_i hk0
        have hkpos : 0 < k := by
          cases k with
          | zero => simp at hk0
          | succ _ => exact Nat.succ_pos _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
        subst hc1
        apply evalClause_iff.mpr
        by_cases hpref : prefixEqBool a xs ys k = true
        · cases lexGeBool_at_prefix xs ys k hk (by omega) hlex hpref with
          | inl hxt => exact ⟨xs[k], by simp, hxeq.trans hxt⟩
          | inr hyf => exact ⟨-ys[k], by simp, by rw [evalLit_negLit hyvalid.1, hyeq, hyf]; rfl⟩
        · refine ⟨-lexVarLit base (k - 1), by simp, ?_⟩
          rw [evalLit_negLit (lexVarLit_ne_zero hbase), ha_q (by omega)]
          have heqk : k - 1 + 1 = k := by omega
          rw [heqk]
          simp [hpref]
    · split at hc2
      · rename_i hkm
        split at hc2
        · rename_i hk0
          have heq0 : k = 0 := beq_iff_eq.mp hk0
          subst heq0
          have hps := prefixEqBool_succ (a := a) (xs := xs) (ys := ys) (k := 0) hk (by omega)
          rw [prefixEqBool_zero, Bool.true_and] at hps
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
          rcases hc2 with rfl | rfl
          · apply evalClause_iff.mpr
            cases hx : evalLit a xs[0]
            · exact ⟨-xs[0], by simp, by rw [evalLit_negLit hxvalid.1, hxeq, hx]; rfl⟩
            · cases hy : evalLit a ys[0]
              · exact ⟨-ys[0], by simp, by rw [evalLit_negLit hyvalid.1, hyeq, hy]; rfl⟩
              · refine ⟨lexVarLit base 0, by simp, ?_⟩
                rw [ha_q hkm, hps, hx, hy]; rfl
          · apply evalClause_iff.mpr
            cases hx : evalLit a xs[0]
            · cases hy : evalLit a ys[0]
              · refine ⟨lexVarLit base 0, by simp, ?_⟩
                rw [ha_q hkm, hps, hx, hy]; rfl
              · exact ⟨ys[0], by simp, by rw [hyeq, hy]⟩
            · exact ⟨xs[0], by simp, by rw [hxeq, hx]⟩
        · rename_i hk0
          have hkpos : 0 < k := by
            cases k with
            | zero => simp at hk0
            | succ _ => exact Nat.succ_pos _
          have hps := prefixEqBool_succ (a := a) (xs := xs) (ys := ys) (k := k) hk (by omega)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
          rcases hc2 with rfl | rfl
          · apply evalClause_iff.mpr
            by_cases hpref : prefixEqBool a xs ys k = true
            · cases hx : evalLit a xs[k]
              · exact ⟨-xs[k], by simp, by rw [evalLit_negLit hxvalid.1, hxeq, hx]; rfl⟩
              · cases hy : evalLit a ys[k]
                · exact ⟨-ys[k], by simp, by rw [evalLit_negLit hyvalid.1, hyeq, hy]; rfl⟩
                · refine ⟨lexVarLit base k, by simp, ?_⟩
                  rw [ha_q hkm, hps, hpref, hx, hy]; rfl
            · refine ⟨-lexVarLit base (k - 1), by simp, ?_⟩
              rw [evalLit_negLit (lexVarLit_ne_zero hbase), ha_q (by omega)]
              have heqk : k - 1 + 1 = k := by omega
              rw [heqk]
              simp [hpref]
          · apply evalClause_iff.mpr
            by_cases hpref : prefixEqBool a xs ys k = true
            · cases hx : evalLit a xs[k]
              · cases hy : evalLit a ys[k]
                · refine ⟨lexVarLit base k, by simp, ?_⟩
                  rw [ha_q hkm, hps, hpref, hx, hy]; rfl
                · exact ⟨ys[k], by simp, by rw [hyeq, hy]⟩
              · exact ⟨xs[k], by simp, by rw [hxeq, hx]⟩
            · refine ⟨-lexVarLit base (k - 1), by simp, ?_⟩
              rw [evalLit_negLit (lexVarLit_ne_zero hbase), ha_q (by omega)]
              have heqk : k - 1 + 1 = k := by omega
              rw [heqk]
              simp [hpref]
      · simp at hc2

theorem chainBlocks_ext {α : Type} (xs : List α) (f : α → Nat → CNF × Nat) (top0 : Nat)
    (a0 : Nat → Bool)
    (htop_le : ∀ x top, top ≤ (f x top).2)
    (hvalid : ∀ x ∈ xs, ∀ top, top0 ≤ top → ValidCNFLt (f x top).2 (f x top).1)
    (hext : ∀ x ∈ xs, ∀ (top : Nat) (a : Nat → Bool),
      top0 ≤ top → (∀ v < top0, a v = a0 v) →
      ∃ a', (∀ v < top, a' v = a v) ∧ evalCNF a' (f x top).1 = true) :
    ∀ (top : Nat) (a : Nat → Bool),
      top0 ≤ top → (∀ v < top0, a v = a0 v) →
      ∃ a', (∀ v < top, a' v = a v) ∧ evalCNF a' (chainBlocks xs f top).1 = true := by
  induction xs with
  | nil =>
    intro top a _ _
    exact ⟨a, fun _ _ => rfl, rfl⟩
  | cons x rest ih =>
    intro top a hge hag
    unfold chainBlocks
    dsimp only
    obtain ⟨a1, hag1, hsat1⟩ := hext x List.mem_cons_self top a hge hag
    have hge1 : top0 ≤ (f x top).2 := Nat.le_trans hge (htop_le x top)
    have hag0_1 : ∀ v < top0, a1 v = a0 v := by
      intro v hv
      rw [hag1 v (Nat.lt_of_lt_of_le hv hge), hag v hv]
    have hih := ih
      (fun y hy => hvalid y (List.mem_cons_of_mem _ hy))
      (fun y hy => hext y (List.mem_cons_of_mem _ hy))
      (f x top).2 a1 hge1 hag0_1
    obtain ⟨a2, hag2, hsat2⟩ := hih
    refine ⟨a2, ?_, ?_⟩
    · intro v hv
      rw [hag2 v (Nat.lt_of_lt_of_le hv (htop_le x top)), hag1 v hv]
    · rw [evalCNF_append]
      have h1_agree : evalCNF a2 (f x top).1 = evalCNF a1 (f x top).1 :=
        evalCNF_eq_of_agree (hvalid x List.mem_cons_self top hge) hag2
      rw [h1_agree, hsat1, hsat2]
      rfl

end

end D6
