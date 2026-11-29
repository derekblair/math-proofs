import Mathlib

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TreedepthCompressionCount
open scoped BigOperators

variable {T : Type*} [DecidableEq T]

abbrev positions {n : ℕ} (w : Fin n → T) (t : T) :=
  Finset.univ.filter (fun i => w i = t)

theorem position_type {n : ℕ} {w : Fin n → T} {t : T} (i : positions w t) :
    w i.val = t :=
  (Finset.mem_filter.mp i.property).2

def positionIso {n q : ℕ} {w : Fin n → T} {t : T}
    (h : (positions w t).card = q) :
    Fin q ≃o ↥(positions w t) := (positions w t).orderIsoOfFin h

/-- A lexicographic labeling is required to respect both the quotient type
comparisons and the comparisons inside each labelled fiber. -/
def LexExtension [PartialOrder T] {V : T → Type*} [∀ t, PartialOrder (V t)]
    (n : ℕ) :=
  {e : Fin n ≃ Sigma V //
    (∀ i j, (e i).1 < (e j).1 → i < j) ∧
    (∀ t (i j : Fin n) (x y : V t),
      e i = ⟨t,x⟩ → e j = ⟨t,y⟩ → x < y → i < j)}

/-- Quotient words incorporate their exact per-type multiplicities. -/
def QuotientWords [PartialOrder T] {V : T → Type*} [∀ t, Fintype (V t)] (n : ℕ) :=
  {w : Fin n → T //
    (∀ t, (positions w t).card = Fintype.card (V t)) ∧
    (∀ i j, w i < w j → i < j)}

/-- A labelled local order, with Fin positions in increasing order. -/
def Internal {V : Type*} [Fintype V] [PartialOrder V] :=
  {e : Fin (Fintype.card V) ≃ V // ∀ i j, e i < e j → i < j}

section Model
variable [PartialOrder T] {V : T → Type*} [∀ t, Fintype (V t)] [∀ t, PartialOrder (V t)]


private theorem sigma_transport {t : T} (p : Sigma V) (h : p.1 = t) :
    (⟨t, h ▸ p.2⟩ : Sigma V) = p := by
  cases p
  cases h
  rfl

private theorem sigma_transport_eq {t : T} {x : V t} (p : Sigma V)
    (h : p.1 = t) (e : p = ⟨t,x⟩) : h ▸ p.2 = x := by
  subst p
  rfl

/-- Fiber restriction of an arbitrary global labeling, whose actual word
at position i is the first component of e i. -/
def restrictFiber {n : ℕ} (e : Fin n ≃ Sigma V) (t : T) :
    ↥(positions (fun i => (e i).1) t) ≃ V t where
  toFun i := position_type i ▸ (e i.val).2
  invFun x := ⟨e.symm ⟨t,x⟩, by simp [positions]⟩
  left_inv i := by
    apply Subtype.ext
    change e.symm ⟨t, position_type i ▸ (e i.val).2⟩ = i.val
    apply e.injective
    rw [e.apply_symm_apply]
    exact sigma_transport _ _
  right_inv x := by
    change position_type (⟨e.symm ⟨t,x⟩, _⟩ : ↥(positions (fun i => (e i).1) t)) ▸
      (e (e.symm ⟨t,x⟩)).2 = x
    exact sigma_transport_eq _ _ (e.apply_symm_apply _)

theorem apply_restrictFiber {n : ℕ} (e : Fin n ≃ Sigma V) (t : T)
    (i : positions (fun i => (e i).1) t) :
    e i.val = ⟨t, restrictFiber e t i⟩ := by
  change e i.val = ⟨t, position_type i ▸ (e i.val).2⟩
  exact (sigma_transport _ _).symm

noncomputable def extractWord {n : ℕ} (E : LexExtension (V := V) n) :
    QuotientWords (V := V) n :=
  ⟨fun i => (E.val i).1,
   fun t => by
     classical
     rw [← Fintype.card_coe]
     exact Fintype.card_congr (restrictFiber E.val t),
   E.property.1⟩

noncomputable def extractLocals {n : ℕ} (E : LexExtension (V := V) n) :
    (t : T) → Internal (V := V t) := fun t => by
  let e := positionIso ((extractWord E).property.1 t)
  let f := restrictFiber E.val t
  refine ⟨e.toEquiv.trans f, ?_⟩
  intro i j h
  have hlt := E.property.2 t (e i).val (e j).val (f (e i)) (f (e j))
    (apply_restrictFiber E.val t _) (apply_restrictFiber E.val t _) h
  exact e.lt_iff_lt.mp hlt


private def rawPositions {n : ℕ} (w : Fin n → T) :
    ((t : T) × ↥(positions w t)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun _ => Equiv.subtypeEquivRight
    (fun _ => Finset.mem_filter.trans (by simp)))).trans (Equiv.sigmaFiberEquiv w)

noncomputable def assembleLabel {n : ℕ} (w : QuotientWords (V := V) n)
    (L : (t : T) → Internal (V := V t)) : Fin n ≃ Sigma V :=
  (rawPositions w.val).symm.trans
    (Equiv.sigmaCongrRight (fun t =>
      (positionIso (w.property.1 t)).toEquiv.symm.trans (L t).val))

private theorem assembleLabel_type {n : ℕ} (w : QuotientWords (V := V) n)
    (L : (t : T) → Internal (V := V t)) (i : Fin n) :
    (assembleLabel w L i).1 = w.val i := rfl

private theorem assembleLabel_symm {n : ℕ} (w : QuotientWords (V := V) n)
    (L : (t : T) → Internal (V := V t)) (t : T) (x : V t) :
    (assembleLabel w L).symm ⟨t,x⟩ =
      (positionIso (w.property.1 t) ((L t).val.symm x)).val := rfl

noncomputable def assembleExt {n : ℕ} (w : QuotientWords (V := V) n)
    (L : (t : T) → Internal (V := V t)) : LexExtension (V := V) n := by
  let e := assembleLabel w L
  refine ⟨e, ?_, ?_⟩
  · intro i j h
    exact w.property.2 i j h
  · intro t i j x y hi hj hxy
    have ei : i = (positionIso (w.property.1 t) ((L t).val.symm x)).val := by
      rw [← e.symm_apply_apply i, hi]
      exact assembleLabel_symm w L t x
    have ej : j = (positionIso (w.property.1 t) ((L t).val.symm y)).val := by
      rw [← e.symm_apply_apply j, hj]
      exact assembleLabel_symm w L t y
    rw [ei, ej]
    have hlt := (L t).property ((L t).val.symm x) ((L t).val.symm y) (by simpa using hxy)
    exact (positionIso (w.property.1 t)).lt_iff_lt.mpr hlt

/-- Exact decomposition of labelled lexicographic extensions into a quotient
word of fixed multiplicities and independent local extension orders. -/
noncomputable def decomposition (n : ℕ) : LexExtension (V := V) n ≃
    ((_w : QuotientWords (V := V) n) × ((t : T) → Internal (V := V t))) where
  toFun E := ⟨extractWord E, extractLocals E⟩
  invFun p := assembleExt p.1 p.2
  left_inv E := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    let t := (E.val i).1
    let pi : positions (extractWord E).val t := ⟨i, by simp [extractWord, t]⟩
    change (⟨t,
      restrictFiber E.val t ((positionIso ((extractWord E).property.1 t))
        ((positionIso ((extractWord E).property.1 t)).symm pi))⟩ : Sigma V) = E.val i
    rw [OrderIso.apply_symm_apply]
    exact (apply_restrictFiber E.val t pi).symm
  right_inv p := by
    obtain ⟨w,L⟩ := p
    have he : extractWord (assembleExt w L) = w := by
      apply Subtype.ext
      funext i
      exact assembleLabel_type w L i
    apply Sigma.ext he
    apply heq_of_eq
    funext t
    apply Subtype.ext
    apply Equiv.ext
    intro j
    let E := assembleExt w L
    have hpos :
        (positionIso ((extractWord E).property.1 t) j).val =
          (positionIso (w.property.1 t) j).val := by
      rw [show extractWord E = w from he]
    have hlab : (E.val (positionIso (w.property.1 t) j).val) =
        (⟨t, (L t).val j⟩ : Sigma V) := by
      apply E.val.symm.injective
      rw [E.val.symm_apply_apply]
      change _ = (assembleLabel w L).symm _
      rw [assembleLabel_symm, (L t).val.symm_apply_apply]
    have h := apply_restrictFiber E.val t (positionIso ((extractWord E).property.1 t) j)
    rw [hpos, hlab] at h
    exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq |> Eq.symm


end Model

theorem lex_count_factor [Fintype T] [PartialOrder T] {V : T → Type*}
    [∀ t, Fintype (V t)] [∀ t, PartialOrder (V t)] (n : ℕ) :
    Nat.card (LexExtension (V := V) n) =
      Nat.card (QuotientWords (V := V) n) * ∏ t, Nat.card (Internal (V := V t)) := by
  rw [Nat.card_congr ((decomposition (V := V) n).trans (Equiv.sigmaEquivProd _ _)),
    Nat.card_prod, Nat.card_pi]

/-- Equal-sized module replacements preserve the quotient-word family. -/
def equalSizesWords [PartialOrder T] {V W : T → Type*}
    [∀ t, Fintype (V t)] [∀ t, Fintype (W t)] (sizes : ∀ t, Fintype.card (V t) = Fintype.card (W t))
    (n : ℕ) : QuotientWords (V := V) n ≃ QuotientWords (V := W) n where
  toFun w := ⟨w.val, fun t => (w.property.1 t).trans (sizes t), w.property.2⟩
  invFun w := ⟨w.val, fun t => (w.property.1 t).trans (sizes t).symm, w.property.2⟩
  left_inv w := by cases w; rfl
  right_inv w := by cases w; rfl

/-- Substituting equal-size modules for modules with one internal extension
multiplies the count by the product of the replacement extension counts. -/
theorem replacement_factor [Fintype T] [PartialOrder T] {V W : T → Type*}
    [∀ t, Fintype (V t)] [∀ t, Fintype (W t)]
    [∀ t, PartialOrder (V t)] [∀ t, PartialOrder (W t)]
    (sizes : ∀ t, Fintype.card (V t) = Fintype.card (W t))
    (old_unique : ∀ t, Nat.card (Internal (V := V t)) = 1) (n : ℕ) :
    Nat.card (LexExtension (V := W) n) =
      Nat.card (LexExtension (V := V) n) * ∏ t, Nat.card (Internal (V := W t)) := by
  rw [lex_count_factor, lex_count_factor]
  simp only [old_unique, Finset.prod_const_one, mul_one]
  rw [Nat.card_congr (equalSizesWords sizes n)]

/-- A chain has a unique internal extension. -/
theorem chain_count {V : Type*} [LinearOrder V] [Fintype V] :
    Nat.card (Internal (V := V)) = 1 := by
  classical
  let e : Fin (Fintype.card V) ≃o V :=
    (Finset.univ.orderIsoOfFin (by simp : (Finset.univ : Finset V).card = Fintype.card V)).trans
      { toEquiv := Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
        map_rel_iff' := by intro; rfl }
  letI : Nonempty (Internal (V := V)) := ⟨⟨e.toEquiv, fun _ _ h => e.lt_iff_lt.mp h⟩⟩
  letI : Subsingleton (Internal (V := V)) := ⟨fun x y => by
    have helper (a : Internal (V := V)) : a.val = e.toEquiv := by
      let f := e.toEquiv.trans a.val.symm
      have mono : StrictMono f := by
        intro i j h
        apply a.property
        change a.val (a.val.symm (e i)) < a.val (a.val.symm (e j))
        simpa using e.strictMono h
      have he := mono.eq_id
      apply Equiv.ext
      intro i
      have hi := congrFun he i
      change a.val.symm (e i) = i at hi
      exact (a.val.symm_apply_eq.mp hi).symm
    exact Subtype.ext ((helper x).trans (helper y).symm)⟩
  exact Nat.card_unique

/-- For an antichain, all label permutations are internal extensions. -/
theorem antichain_count {V : Type*} [PartialOrder V] [Fintype V]
    (independent : ∀ x y : V, ¬ x < y) :
    Nat.card (Internal (V := V)) = (Fintype.card V).factorial := by
  classical
  let e := Fintype.equivFin V
  let lb : Internal (V := V) ≃ (Fin (Fintype.card V) ≃ V) :=
    Equiv.subtypeUnivEquiv (fun a i j h => False.elim (independent (a i) (a j) h))
  let perm : (Fin (Fintype.card V) ≃ V) ≃ Equiv.Perm (Fin (Fintype.card V)) :=
    Equiv.equivCongr (Equiv.refl _) e
  rw [Nat.card_congr (lb.trans perm), Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]


/-- If the only strict comparisons are every other vertex below top,
the last position is forced and the other labels freely permute. -/
theorem topStar_count {V : Type*} [PartialOrder V] [Fintype V]
    (top : V) (star : ∀ x y : V, x < y ↔ x ≠ top ∧ y = top) :
    Nat.card (Internal (V := V)) = (Nat.card {x : V // x ≠ top}).factorial := by
  classical
  let B := {x : V // x ≠ top}
  let d := Fintype.card B
  have hcard : Fintype.card V = d+1 :=
    (Fintype.card_congr (Equiv.optionSubtypeNe top).symm).trans Fintype.card_option
  let eFin := (finCongr hcard).trans (finSuccEquiv' (Fin.last d))
  let lastPos := (finCongr hcard).symm (Fin.last d)
  have last_of_eq (i : Fin (Fintype.card V)) : i < lastPos ↔ i ≠ lastPos := by
    have he : Fin.cast hcard lastPos = Fin.last d := (finCongr hcard).apply_symm_apply _
    rw [← Fin.cast_lt_cast hcard, he, Fin.lt_last_iff_ne_last, ← he]
    exact not_congr (finCongr hcard).injective.eq_iff

  have last_max (i : Fin (Fintype.card V)) : i ≤ lastPos :=
    (lt_or_eq_of_le (by
      rw [← Fin.cast_le_cast hcard]
      simpa [lastPos, finCongr] using Fin.le_last (Fin.cast hcard i))).elim le_of_lt le_of_eq
  let transform : (Fin (Fintype.card V) ≃ V) ≃ (Option (Fin d) ≃ V) :=
    Equiv.equivCongr eFin (Equiv.refl V)
  let e : Internal (V := V) ≃ {e : Option (Fin d) ≃ V // e none = top} :=
    transform.subtypeEquiv (fun f => by
      change (∀ i j, f i < f j → i < j) ↔ f lastPos = top
      constructor
      · intro ord
        by_contra ht
        let j := f.symm top
        have hlt : f lastPos < f j := (star _ _).2 ⟨ht, f.apply_symm_apply _⟩
        exact (not_lt_of_ge (last_max j)) (ord _ _ hlt)
      · intro ht i j h
        obtain ⟨hi, hj⟩ := (star _ _).1 h
        have he : j = lastPos := f.injective (hj.trans ht.symm)
        subst j
        exact (last_of_eq i).2 (fun eq => hi (eq ▸ ht)))
  let ep : (Fin d ≃ B) ≃ Equiv.Perm (Fin d) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFin B)
  rw [Nat.card_congr (e.trans ((Equiv.optionSubtype top).trans ep)),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- Above any factorial argument smaller than the prime modulus, reduction
modulo that prime never annihilates the label-permutation factor. -/
theorem factorial_ne_zero_mod_prime {p d : ℕ} (prime : p.Prime) (lt : d < p) :
    (d.factorial : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt lt) ((prime.dvd_factorial).mp ((ZMod.natCast_eq_zero_iff d.factorial p).mp h))


theorem topStar_count_eq_size_minus_one {V : Type*} [PartialOrder V] [Fintype V]
    (top : V) (star : ∀ x y : V, x < y ↔ x ≠ top ∧ y = top) :
    Nat.card (Internal (V := V)) = (Fintype.card V - 1).factorial := by
  classical
  have hcard : Fintype.card V = Fintype.card {x : V // x ≠ top} + 1 :=
    (Fintype.card_congr (Equiv.optionSubtypeNe top).symm).trans Fintype.card_option
  rw [topStar_count top star, Nat.card_eq_fintype_card, hcard, Nat.add_sub_cancel]

/-- The total replacement factor remains invertible modulo a prime larger
than every constituent factorial argument. -/
theorem factorial_product_ne_zero_mod_prime {A : Type*} [Fintype A] {p : ℕ}
    (prime : p.Prime) (d : A → ℕ) (lt : ∀ i, d i < p) :
    ((∏ i, (d i).factorial : ℕ) : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  rw [Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => factorial_ne_zero_mod_prime prime (lt i))

#print axioms topStar_count_eq_size_minus_one
#print axioms factorial_product_ne_zero_mod_prime
#print axioms topStar_count
#print axioms replacement_factor
#print axioms chain_count
#print axioms antichain_count
#print axioms factorial_ne_zero_mod_prime
#print axioms decomposition

#print axioms restrictFiber
#print axioms extractLocals
end TreedepthCompressionCount
