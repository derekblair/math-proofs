import MathProofs.DesignatedAntichainBalance.MarkedNine
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Arbitrary-Cap Side Opening Formula, Regular Central-Neutral Hammocks, and 6-Label Obstruction

Formalizes the full-poset combinatorics of `balance-regular-hammock.md` and
`balance-six-product-obstruction.py`:
- `card_linExt_sumDisjoint`: exact interleaving formula
  `|LinExt (SumDisjoint P Q)| = C(|P| + |Q|, |P|) * |LinExt P| * |LinExt Q|`,
- `card_linExt_prefixPoset_exact`: exact arbitrary-cap side opening formula
  `|LinExt (PrefixPoset D c hconst k)| / |LinExt D| = ∏_{j=1}^k (|D| + j) / (|D| + j - m_j)`
  for any finite poset `D` with color-constant components (`x < y → c x = c y`),
- `IsHammock` and `IsRegularHammock`: full-poset central-neutral hammock structure (`D < N < U`,
  color-constant components on `D` and `U`, and regular omission incidences),
- `hammock_word_count_eq`: exact central binomial convolution
  `wordCount T σ = |LinExt D| * |LinExt N| * |LinExt U| * ∑_{ℓ,q} C(|N| + t - ℓ - q, t - ℓ - q)
  * A_ℓ(σ) * B_q(σ)`,
- `hammock_swap_ratio_le`: Abel summation-by-parts swap-ratio monotonicity for arbitrary caps,
- `regular_hammock_five_balance`: `IsRegularHammock T → 5 ≤ T.card → HasBalanceMargin T (51 / 151)`,
- `regular_hammock_six_balance`: `IsRegularHammock T → 6 ≤ T.card → HasBalanceMargin T (9 / 25)`,
- `six_product_weight_obstruction` and `six_product_weight_not_realizable`: exact 6-label
  product-weight obstruction (`6762 / 19738 > 1 / 3`) and proof that no actual cap-`(2, 2)`
  6-label poset can realize it.
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle

section DisjointSumAndAddTop

private lemma card_linExt_of_orderIso {X Y : Type*} [PartialOrder X] [Fintype X]
    [PartialOrder Y] [Fintype Y] (e : X ≃o Y) :
    Nat.card (LinExt X) = Nat.card (LinExt Y) := by
  have hc : Fintype.card X = Fintype.card Y := Fintype.card_congr e.toEquiv
  refine Nat.card_congr
    { toFun := fun L => ⟨(e.symm.toEquiv.trans L.1).trans (finCongr hc), fun a b hab => by
        change (L.1 (e.symm a)).val < (L.1 (e.symm b)).val; exact L.2 (e.symm.strictMono hab)⟩
      invFun := fun L => ⟨(e.toEquiv.trans L.1).trans (finCongr hc.symm), fun a b hab => by
        change (L.1 (e a)).val < (L.1 (e b)).val; exact L.2 (e.strictMono hab)⟩
      left_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e.symm (e x))).val = (L.1 x).val; rw [e.symm_apply_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e (e.symm x))).val = (L.1 x).val; rw [e.apply_symm_apply] }

/-- Disjoint sum poset `P ⊔ Q` with no comparabilities between `P` and `Q`. -/
@[ext]
structure SumDisjoint (P Q : Type*) where
  val : P ⊕ Q

instance [DecidableEq P] [DecidableEq Q] : DecidableEq (SumDisjoint P Q) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨SumDisjoint.ext, congrArg SumDisjoint.val⟩

instance [Fintype P] [Fintype Q] : Fintype (SumDisjoint P Q) :=
  Fintype.ofEquiv (P ⊕ Q)
    { toFun := SumDisjoint.mk, invFun := SumDisjoint.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

def sumDisjointLe [PartialOrder P] [PartialOrder Q] (a b : SumDisjoint P Q) : Prop :=
  match a.val, b.val with
  | .inl x, .inl y => x ≤ y
  | .inr x, .inr y => x ≤ y
  | _, _ => False

def sumDisjointLt [PartialOrder P] [PartialOrder Q] (a b : SumDisjoint P Q) : Prop :=
  match a.val, b.val with
  | .inl x, .inl y => x < y
  | .inr x, .inr y => x < y
  | _, _ => False

instance [PartialOrder P] [PartialOrder Q] : PartialOrder (SumDisjoint P Q) where
  le := sumDisjointLe
  lt := sumDisjointLt
  le_refl a := by rcases a with ⟨x | x⟩ <;> exact le_rfl
  le_trans a b c hab hbc := by
    rcases a with ⟨xa | xa⟩ <;> rcases b with ⟨xb | xb⟩ <;> rcases c with ⟨xc | xc⟩ <;>
      first | exact le_trans hab hbc | exact False.elim hab | exact False.elim hbc
  le_antisymm a b hab hba := by
    rcases a with ⟨xa | xa⟩ <;> rcases b with ⟨xb | xb⟩ <;>
      first
      | exact SumDisjoint.ext (congrArg Sum.inl (le_antisymm hab hba))
      | exact SumDisjoint.ext (congrArg Sum.inr (le_antisymm hab hba))
      | exact False.elim hab
  lt_iff_le_not_ge a b := by
    rcases a with ⟨xa | xa⟩ <;> rcases b with ⟨xb | xb⟩
    · exact lt_iff_le_not_ge
    · simp [sumDisjointLe, sumDisjointLt]
    · simp [sumDisjointLe, sumDisjointLt]
    · exact lt_iff_le_not_ge

private lemma orderIsoOfFin_lowerCount {ι : Type*} [Fintype ι] {n : ℕ}
    (g : ι → Fin n) (hg : Function.Injective g)
    (S : Finset (Fin n)) (hS : S = Finset.univ.image g) (hSc : S.card = Fintype.card ι) (i : ι) :
    (S.orderIsoOfFin hSc (lowerCountEquiv (fun _ _ h => hg (Fin.ext h)) i)).1 = g i := by
  classical
  let eS := S.orderIsoOfFin hSc
  let hi' : Function.Injective (fun a : ι => (g a).val) := fun _ _ h => hg (Fin.ext h)
  let rnk := lowerCountEquiv hi'
  have hmem : g i ∈ S := hS ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
  let j : Fin (Fintype.card ι) := eS.symm ⟨g i, hmem⟩
  have hj_eq : (eS j).1 = g i := congrArg Subtype.val (eS.apply_symm_apply ⟨g i, hmem⟩)
  suffices h : rnk i = j by rw [h, hj_eq]
  apply Fin.ext
  have h1 : (rnk i).val = (Finset.univ.filter fun a : ι => (g a).val < (g i).val).card := rfl
  have h2 : j.val = (Finset.univ.filter fun c : Fin (Fintype.card ι) => c < j).card := by
    have : (Finset.univ.filter fun c : Fin (Fintype.card ι) => c < j) = Finset.Iio j := by
      ext c; simp
    rw [this, Fin.card_Iio]
  rw [h1, h2]
  refine Finset.card_bij
    (fun a _ => eS.symm ⟨g a, hS ▸ Finset.mem_image_of_mem g (Finset.mem_univ a)⟩)
    (fun a ha => ?_) (fun _ _ _ _ heq => ?_) (fun c hc => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hlt : (⟨g a, hS ▸ Finset.mem_image_of_mem g (Finset.mem_univ a)⟩ : S) < ⟨g i, hmem⟩ := ha
    exact eS.symm.strictMono hlt
  · exact hg (congrArg Subtype.val (eS.symm.injective heq))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hmemc : (eS c).1 ∈ Finset.univ.image g := hS ▸ (eS c).2
    obtain ⟨a, _, haeq⟩ := Finset.mem_image.1 hmemc
    refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : (eS c).1 < (eS j).1 := eS.strictMono hc
      rw [← haeq, hj_eq] at hlt
      exact hlt
    · apply eS.injective
      rw [eS.apply_symm_apply]; exact Subtype.ext haeq

/-- **Disjoint-Sum Linear-Extension Product Formula**:
`|LinExt (SumDisjoint P Q)| = C(|P| + |Q|, |P|) * |LinExt P| * |LinExt Q|`. -/
theorem card_linExt_sumDisjoint {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] :
    Nat.card (LinExt (SumDisjoint P Q)) =
      Nat.choose (Fintype.card P + Fintype.card Q) (Fintype.card P) *
      Nat.card (LinExt P) * Nat.card (LinExt Q) := by
  classical
  let _ : Fintype (LinExt P) := Fintype.ofFinite (LinExt P)
  let _ : Fintype (LinExt Q) := Fintype.ofFinite (LinExt Q)
  let _ : Fintype (LinExt (SumDisjoint P Q)) := Fintype.ofFinite (LinExt (SumDisjoint P Q))
  have hcardS : Fintype.card (SumDisjoint P Q) = Fintype.card P + Fintype.card Q := by
    rw [Fintype.card_congr (Equiv.mk SumDisjoint.val SumDisjoint.mk (fun _ => rfl) (fun _ => rfl))]
    exact Fintype.card_sum
  let FinN := Fin (Fintype.card (SumDisjoint P Q))
  let SubSet := {S : Finset FinN // S.card = Fintype.card P}
  have hcardSub : Fintype.card SubSet =
      Nat.choose (Fintype.card P + Fintype.card Q) (Fintype.card P) := by
    have h1 : Fintype.card SubSet = (Finset.powersetCard (Fintype.card P)
        (Finset.univ : Finset FinN)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, s.2⟩⟩
          invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.1 s.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hcardS]
  let toFun : LinExt (SumDisjoint P Q) → SubSet × LinExt P × LinExt Q := fun L =>
    let S : Finset FinN := Finset.univ.image (fun p : P => L.1 ⟨.inl p⟩)
    have hSc : S.card = Fintype.card P := by
      rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj
        (congrArg SumDisjoint.val (L.1.injective h))), Finset.card_univ]
    let kP : P → ℕ := fun p => (L.1 ⟨.inl p⟩).val
    let kQ : Q → ℕ := fun q => (L.1 ⟨.inr q⟩).val
    have hiP : Function.Injective kP := fun a b h =>
      Sum.inl.inj (congrArg SumDisjoint.val (L.1.injective (Fin.ext h)))
    have hiQ : Function.Injective kQ := fun a b h =>
      Sum.inr.inj (congrArg SumDisjoint.val (L.1.injective (Fin.ext h)))
    let LP : LinExt P := ⟨lowerCountEquiv hiP, fun a b hab =>
      (lowerCountEquiv_lt_iff hiP).2 (L.2 (show (⟨.inl a⟩ : SumDisjoint P Q) < ⟨.inl b⟩ from hab))⟩
    let LQ : LinExt Q := ⟨lowerCountEquiv hiQ, fun a b hab =>
      (lowerCountEquiv_lt_iff hiQ).2 (L.2 (show (⟨.inr a⟩ : SumDisjoint P Q) < ⟨.inr b⟩ from hab))⟩
    (⟨S, hSc⟩, LP, LQ)
  let invFun : SubSet × LinExt P × LinExt Q → LinExt (SumDisjoint P Q) := fun ⟨⟨S, hSc⟩, LP, LQ⟩ =>
    have hScc : (Sᶜ).card = Fintype.card Q := by
      have h1 : (Sᶜ).card = Fintype.card FinN - S.card := Finset.card_compl S
      rw [h1, Fintype.card_fin, hcardS, hSc]; omega
    let eS : Fin (Fintype.card P) ≃o ↥S := S.orderIsoOfFin hSc
    let eSc : Fin (Fintype.card Q) ≃o ↥(Sᶜ) := (Sᶜ).orderIsoOfFin hScc
    let f : SumDisjoint P Q → FinN := fun x =>
      match x.val with
      | .inl p => (eS (LP.1 p)).1
      | .inr q => (eSc (LQ.1 q)).1
    have hfinj : Function.Injective f := by
      intro a b hab
      rcases a with ⟨pa | qa⟩ <;> rcases b with ⟨pb | qb⟩
      · exact SumDisjoint.ext (congrArg Sum.inl (LP.1.injective (eS.injective (Subtype.ext hab))))
      · exfalso
        have hmem : (eS (LP.1 pa)).1 ∈ S := (eS (LP.1 pa)).2
        have hnot : (eSc (LQ.1 qb)).1 ∉ S := Finset.mem_compl.1 (eSc (LQ.1 qb)).2
        have heq : (eS (LP.1 pa)).1 = (eSc (LQ.1 qb)).1 := hab
        exact hnot (heq ▸ hmem)
      · exfalso
        have hmem : (eS (LP.1 pb)).1 ∈ S := (eS (LP.1 pb)).2
        have hnot : (eSc (LQ.1 qa)).1 ∉ S := Finset.mem_compl.1 (eSc (LQ.1 qa)).2
        have heq : (eS (LP.1 pb)).1 = (eSc (LQ.1 qa)).1 := hab.symm
        exact hnot (heq ▸ hmem)
      · exact SumDisjoint.ext (congrArg Sum.inr (LQ.1.injective (eSc.injective (Subtype.ext hab))))
    let eqv : SumDisjoint P Q ≃ FinN :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [FinN]⟩)
    ⟨eqv, fun a b hab => by
      rcases a with ⟨pa | qa⟩ <;> rcases b with ⟨pb | qb⟩
      · exact eS.strictMono (LP.2 hab)
      · exact False.elim hab
      · exact False.elim hab
      · exact eSc.strictMono (LQ.2 hab)⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro L
    apply Subtype.ext; apply Equiv.ext; intro x
    let S : Finset FinN := Finset.univ.image (fun p : P => L.1 ⟨.inl p⟩)
    have hSc : S.card = Fintype.card P := by
      rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj
        (congrArg SumDisjoint.val (L.1.injective h))), Finset.card_univ]
    have hScc : (Sᶜ).card = Fintype.card Q := by
      have h1 : (Sᶜ).card = Fintype.card FinN - S.card := Finset.card_compl S
      rw [h1, Fintype.card_fin, hcardS, hSc]; omega
    have hSc_eq : Sᶜ = Finset.univ.image (fun q : Q => L.1 ⟨.inr q⟩) := by
      ext y
      simp only [Finset.mem_compl, S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hnot
        rcases hz : L.1.symm y with ⟨p | q⟩
        · exfalso; refine hnot ⟨p, ?_⟩
          have := L.1.apply_symm_apply y; rwa [hz] at this
        · refine ⟨q, ?_⟩
          have := L.1.apply_symm_apply y; rwa [hz] at this
      · rintro ⟨q, rfl⟩ ⟨p, hp⟩
        have := congrArg SumDisjoint.val (L.1.injective hp)
        cases this
    rcases x with ⟨p | q⟩
    · exact orderIsoOfFin_lowerCount (fun p : P => L.1 ⟨.inl p⟩)
        (fun a b h => Sum.inl.inj (congrArg SumDisjoint.val (L.1.injective h))) S rfl hSc p
    · exact orderIsoOfFin_lowerCount (fun q : Q => L.1 ⟨.inr q⟩)
        (fun a b h => Sum.inr.inj (congrArg SumDisjoint.val (L.1.injective h))) (Sᶜ) hSc_eq
        hScc q
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨⟨S, hSc⟩, LP, LQ⟩
    have hScc : (Sᶜ).card = Fintype.card Q := by
      have h1 : (Sᶜ).card = Fintype.card FinN - S.card := Finset.card_compl S
      rw [h1, Fintype.card_fin, hcardS, hSc]; omega
    let eS : Fin (Fintype.card P) ≃o ↥S := S.orderIsoOfFin hSc
    let eSc : Fin (Fintype.card Q) ≃o ↥(Sᶜ) := (Sᶜ).orderIsoOfFin hScc
    have hSeq : Finset.univ.image (fun p : P => (invFun (⟨S, hSc⟩, LP, LQ)).1 ⟨.inl p⟩) = S := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, rfl⟩; exact (eS (LP.1 p)).2
      · intro hy
        refine ⟨LP.1.symm (eS.symm ⟨y, hy⟩), ?_⟩
        change (eS (LP.1 (LP.1.symm (eS.symm ⟨y, hy⟩)))).1 = y
        simp
    have hLP : (toFun (invFun (⟨S, hSc⟩, LP, LQ))).2.1 = LP := by
      apply Subtype.ext; apply Equiv.ext; intro p
      apply Fin.ext
      change (Finset.univ.filter fun a : P =>
        ((eS (LP.1 a)).1 : ℕ) < ((eS (LP.1 p)).1 : ℕ)).card = (LP.1 p).val
      have hflt : (Finset.univ.filter fun a : P =>
          ((eS (LP.1 a)).1 : ℕ) < ((eS (LP.1 p)).1 : ℕ)) =
          (Finset.Iio (LP.1 p)).map LP.1.symm.toEmbedding := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_Iio, Equiv.coe_toEmbedding]
        constructor
        · intro hlt
          refine ⟨LP.1 a, ?_, LP.1.symm_apply_apply a⟩
          exact eS.lt_iff_lt.1 hlt
        · rintro ⟨c, hc, rfl⟩
          rw [LP.1.apply_symm_apply]
          exact eS.strictMono hc
      rw [hflt, Finset.card_map, Fin.card_Iio]
    have hLQ : (toFun (invFun (⟨S, hSc⟩, LP, LQ))).2.2 = LQ := by
      apply Subtype.ext; apply Equiv.ext; intro q
      apply Fin.ext
      change (Finset.univ.filter fun a : Q =>
        ((eSc (LQ.1 a)).1 : ℕ) < ((eSc (LQ.1 q)).1 : ℕ)).card = (LQ.1 q).val
      have hflt : (Finset.univ.filter fun a : Q =>
          ((eSc (LQ.1 a)).1 : ℕ) < ((eSc (LQ.1 q)).1 : ℕ)) =
          (Finset.Iio (LQ.1 q)).map LQ.1.symm.toEmbedding := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_Iio, Equiv.coe_toEmbedding]
        constructor
        · intro hlt
          refine ⟨LQ.1 a, ?_, LQ.1.symm_apply_apply a⟩
          exact eSc.lt_iff_lt.1 hlt
        · rintro ⟨c, hc, rfl⟩
          rw [LQ.1.apply_symm_apply]
          exact eSc.strictMono hc
      rw [hflt, Finset.card_map, Fin.card_Iio]
    exact Prod.ext (Subtype.ext hSeq) (Prod.ext hLP hLQ)
  let eqv : LinExt (SumDisjoint P Q) ≃ SubSet × LinExt P × LinExt Q :=
    ⟨toFun, invFun, hleft, hright⟩
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
      hcardSub, ← Nat.card_eq_fintype_card (α := LinExt P),
      ← Nat.card_eq_fintype_card (α := LinExt Q), mul_assoc]

/-- Discrete antichain partial order on a type `X`. -/
@[ext]
structure FlatPoset (X : Type*) where
  val : X

instance [DecidableEq X] : DecidableEq (FlatPoset X) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨FlatPoset.ext, congrArg FlatPoset.val⟩

instance [Fintype X] : Fintype (FlatPoset X) :=
  Fintype.ofEquiv X
    { toFun := FlatPoset.mk, invFun := FlatPoset.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance : PartialOrder (FlatPoset X) where
  le a b := a = b
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h1, h2⟩ => h2 h1.symm⟩

theorem card_linExt_flatPoset {X : Type*} [Fintype X] :
    Nat.card (LinExt (FlatPoset X)) = (Fintype.card X).factorial := by
  classical
  let eF : X ≃ FlatPoset X := ⟨FlatPoset.mk, FlatPoset.val, fun _ => rfl, fun _ => rfl⟩
  have hcard : Fintype.card (FlatPoset X) = Fintype.card X := Fintype.card_congr eF.symm
  let eqv : LinExt (FlatPoset X) ≃ (X ≃ Fin (Fintype.card X)) :=
    { toFun := fun L => (eF.trans L.1).trans (finCongr hcard)
      invFun := fun e => ⟨(eF.symm.trans e).trans (finCongr hcard.symm), fun _ _ h => False.elim h⟩
      left_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 x).val = (L.1 x).val; rfl
      right_inv := fun e => by
        apply Equiv.ext; intro x; apply Fin.ext
        change (e x).val = (e x).val; rfl }
  let eqvP : (X ≃ Fin (Fintype.card X)) ≃ Equiv.Perm (Fin (Fintype.card X)) :=
    Equiv.equivCongr (Fintype.equivFin X) (Equiv.refl _)
  rw [Nat.card_congr (eqv.trans eqvP), Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]

/-- Poset obtained by adjoining a new greatest element `none` strictly above all of `P`. -/
@[ext]
structure AddTop (P : Type*) where
  val : Option P

instance [DecidableEq P] : DecidableEq (AddTop P) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨AddTop.ext, congrArg AddTop.val⟩

instance [Fintype P] : Fintype (AddTop P) :=
  Fintype.ofEquiv (Option P)
    { toFun := AddTop.mk, invFun := AddTop.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

def addTopLe [PartialOrder P] (a b : AddTop P) : Prop :=
  match a.val, b.val with
  | _, none => True
  | some x, some y => x ≤ y
  | none, some _ => False

def addTopLt [PartialOrder P] (a b : AddTop P) : Prop :=
  match a.val, b.val with
  | some _, none => True
  | some x, some y => x < y
  | none, _ => False

instance [PartialOrder P] : PartialOrder (AddTop P) where
  le := addTopLe
  lt := addTopLt
  le_refl a := by rcases a with ⟨none | x⟩; trivial; exact le_rfl
  le_trans a b c hab hbc := by
    rcases a with ⟨none | xa⟩ <;> rcases b with ⟨none | xb⟩ <;> rcases c with ⟨none | xc⟩
    · trivial
    · exact False.elim hbc
    · trivial
    · exact False.elim hab
    · trivial
    · exact False.elim hbc
    · trivial
    · exact le_trans hab hbc
  le_antisymm a b hab hba := by
    rcases a with ⟨none | xa⟩ <;> rcases b with ⟨none | xb⟩
    · rfl
    · exact False.elim hab
    · exact False.elim hba
    · exact AddTop.ext (congrArg some (le_antisymm hab hba))
  lt_iff_le_not_ge a b := by
    rcases a with ⟨none | xa⟩ <;> rcases b with ⟨none | xb⟩
    · simp [addTopLe, addTopLt]
    · simp [addTopLe, addTopLt]
    · simp [addTopLe, addTopLt]
    · exact lt_iff_le_not_ge

theorem card_linExt_addTop {P : Type*} [PartialOrder P] [Fintype P] :
    Nat.card (LinExt (AddTop P)) = Nat.card (LinExt P) := by
  have hcard : Fintype.card (AddTop P) = Fintype.card P + 1 := by
    rw [Fintype.card_congr (Equiv.mk AddTop.val AddTop.mk (fun _ => rfl) (fun _ => rfl))]
    exact Fintype.card_option
  have htop_last : ∀ L : LinExt (AddTop P), (L.1 ⟨none⟩).val = Fintype.card P := by
    intro L
    have hlt_all : ∀ x : P, (L.1 ⟨some x⟩).val < (L.1 ⟨none⟩).val :=
      fun x => L.2 (show (⟨some x⟩ : AddTop P) < ⟨none⟩ from trivial)
    by_contra hne
    have hlt_n : (L.1 ⟨none⟩).val < Fintype.card P := by have := (L.1 ⟨none⟩).isLt; omega
    let lastIdx : Fin (Fintype.card (AddTop P)) := ⟨Fintype.card P, by omega⟩
    rcases hx : L.1.symm lastIdx with ⟨none | x⟩
    · have := congrArg Fin.val (L.1.apply_symm_apply lastIdx)
      rw [hx] at this; exact hne this
    · have h1 := hlt_all x
      have h2 := congrArg Fin.val (L.1.apply_symm_apply lastIdx)
      rw [hx] at h2; dsimp only [lastIdx] at h2; omega
  let toF : LinExt (AddTop P) → LinExt P := fun L =>
    let f : P → Fin (Fintype.card P) := fun x =>
      ⟨(L.1 ⟨some x⟩).val, by
        have h1 : (L.1 ⟨some x⟩).val < (L.1 ⟨none⟩).val :=
          L.2 (show (⟨some x⟩ : AddTop P) < ⟨none⟩ from trivial)
        rw [htop_last L] at h1; exact h1⟩
    have hfinj : Function.Injective f := fun a b h => by
      have hv := congrArg Fin.val h
      dsimp only [f] at hv
      exact Option.some.inj (congrArg AddTop.val (L.1.injective (Fin.ext hv)))
    ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp⟩),
      fun a b hab => by
        change (L.1 ⟨some a⟩).val < (L.1 ⟨some b⟩).val
        exact L.2 (show (⟨some a⟩ : AddTop P) < ⟨some b⟩ from hab)⟩
  let invF : LinExt P → LinExt (AddTop P) := fun L =>
    let f : AddTop P → Fin (Fintype.card (AddTop P)) := fun x =>
      match x.val with
      | none => ⟨Fintype.card P, by omega⟩
      | some p => ⟨(L.1 p).val, by have := (L.1 p).isLt; omega⟩
    have hfinj : Function.Injective f := by
      intro a b h
      rcases a with ⟨none | pa⟩ <;> rcases b with ⟨none | pb⟩
      · rfl
      · exfalso
        have h1 := congrArg Fin.val h; dsimp only [f] at h1
        have := (L.1 pb).isLt; omega
      · exfalso
        have h1 := congrArg Fin.val h; dsimp only [f] at h1
        have := (L.1 pa).isLt; omega
      · have h1 := congrArg Fin.val h; dsimp only [f] at h1
        exact AddTop.ext (congrArg some (L.1.injective (Fin.ext h1)))
    ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp⟩),
      fun a b hab => by
        rcases a with ⟨none | pa⟩ <;> rcases b with ⟨none | pb⟩
        · exact False.elim hab
        · exact False.elim hab
        · change (L.1 pa).val < Fintype.card P; exact (L.1 pa).isLt
        · change (L.1 pa).val < (L.1 pb).val; exact L.2 hab⟩
  refine Nat.card_congr
    { toFun := toF
      invFun := invF
      left_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        rcases x with ⟨none | p⟩
        · exact (htop_last L).symm
        · rfl
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro p; apply Fin.ext; rfl }

/-- Linear-extension count of a finite chain `Fin s` is `1`. -/
theorem card_linExt_fin (s : ℕ) : Nat.card (LinExt (Fin s)) = 1 := by
  let cf : Fin s ≃ Fin (Fintype.card (Fin s)) := finCongr (Fintype.card_fin s).symm
  let L0 : LinExt (Fin s) := ⟨cf, fun _ _ h => h⟩
  have hmono_le : ∀ (e : Equiv.Perm (Fin s)), StrictMono e → ∀ j : Fin s, j.val ≤ (e j).val := by
    intro e hmono j
    have hnat : ∀ n : ℕ, (hn : n < s) → n ≤ (e ⟨n, hn⟩).val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : (e ⟨k, by omega⟩).val < (e ⟨k + 1, hk⟩).val :=
          hmono (show (⟨k, by omega⟩ : Fin s) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
        have hih := ih (by omega)
        omega
    exact hnat j.val j.isLt
  have huniq : ∀ L : LinExt (Fin s), L = L0 := by
    intro L
    let e : Equiv.Perm (Fin s) := L.1.trans cf.symm
    have hmono : StrictMono e := fun _ _ hab => L.2 hab
    have hsymm : StrictMono e.symm := by
      intro a b hab
      by_contra hnot; push Not at hnot
      rcases eq_or_lt_of_le hnot with heq | hgt
      · have := congrArg e heq; simp at this; exact hab.ne this.symm
      · have := hmono hgt; simp at this; exact lt_asymm hab this
    apply Subtype.ext; apply Equiv.ext; intro i; apply Fin.ext
    have h1 := hmono_le e hmono i
    have h2 : (e i).val ≤ i.val := by simpa using hmono_le e.symm hsymm (e i)
    change (e i).val = i.val
    exact le_antisymm h2 h1
  have : Unique (LinExt (Fin s)) := ⟨⟨L0⟩, huniq⟩
  exact Nat.card_unique

end DisjointSumAndAddTop

section PrefixPosetAndExactFormula

/-- Given a finite poset `D`, a coloring `c : D → Finset ℕ` constant on comparable pairs, and a
prefix length `k : ℕ`, `PrefixPoset D c hconst k` is `D` together with an ordered chain
`s_0 < ... < s_{k-1}` where `d < s_j` whenever `d` does not omit all of `{0, ..., j}`. -/
@[ext]
structure PrefixPoset (D : Type*) [PartialOrder D] (c : D → Finset ℕ)
    (hconst : ∀ x y : D, x < y → c x = c y) (k : ℕ) where
  val : D ⊕ Fin k

instance [PartialOrder D] [DecidableEq D] (c : D → Finset ℕ)
    (hconst : ∀ x y : D, x < y → c x = c y) (k : ℕ) :
    DecidableEq (PrefixPoset D c hconst k) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨PrefixPoset.ext, congrArg PrefixPoset.val⟩

instance [PartialOrder D] [Fintype D] (c : D → Finset ℕ)
    (hconst : ∀ x y : D, x < y → c x = c y) (k : ℕ) :
    Fintype (PrefixPoset D c hconst k) :=
  Fintype.ofEquiv (D ⊕ Fin k)
    { toFun := PrefixPoset.mk, invFun := PrefixPoset.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Strict order on `PrefixPoset D c hconst k`. -/
def prefixPosetLt {D : Type*} [PartialOrder D] {c : D → Finset ℕ}
    {hconst : ∀ x y : D, x < y → c x = c y} {k : ℕ}
    (a b : PrefixPoset D c hconst k) : Prop :=
  match a.val, b.val with
  | .inl x, .inl y => x < y
  | .inr i, .inr j => i < j
  | .inl x, .inr j => ∃ a : ℕ, a ≤ j.val ∧ a ∉ c x
  | .inr _, .inl _ => False

instance instPartialOrderPrefixPoset {D : Type*} [PartialOrder D] {c : D → Finset ℕ}
    (hconst : ∀ x y : D, x < y → c x = c y) (k : ℕ) :
    PartialOrder (PrefixPoset D c hconst k) where
  le a b := a = b ∨ prefixPosetLt a b
  lt a b := prefixPosetLt a b
  le_refl _ := Or.inl rfl
  le_trans a b c0 hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · right
        rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩ <;> rcases c0 with ⟨xc | ic⟩
        · exact lt_trans h1 h2
        · obtain ⟨r, hr, hnot⟩ := h2
          exact ⟨r, hr, by rw [hconst xa xb h1]; exact hnot⟩
        · exact False.elim h2
        · obtain ⟨r, hr, hnot⟩ := h1
          exact ⟨r, hr.trans (le_of_lt h2), hnot⟩
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h2
        · exact lt_trans h1 h2
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩
        · exact lt_asymm h1 h2
        · exact h2
        · exact h1
        · exact lt_asymm h1 h2
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (heq | h2)
      · subst heq
        rcases b with ⟨x | i⟩
        · simp only [prefixPosetLt] at h; exact lt_irrefl x h
        · simp only [prefixPosetLt] at h; exact lt_irrefl i h
      · rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩
        · exact lt_asymm h h2
        · exact h2
        · exact h
        · exact lt_asymm h h2
    · rintro ⟨rfl | h, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact h

private lemma card_linExt_prefixPoset_zero {D : Type*} [PartialOrder D] [Fintype D]
    (c : D → Finset ℕ) (hconst : ∀ x y : D, x < y → c x = c y) :
    Nat.card (LinExt (PrefixPoset D c hconst 0)) = Nat.card (LinExt D) := by
  let e0 : D ≃ PrefixPoset D c hconst 0 :=
    { toFun := fun d => ⟨.inl d⟩
      invFun := fun x => match x.val with | .inl d => d | .inr j => Fin.elim0 j
      left_inv := fun _ => rfl
      right_inv := fun x => by rcases x with ⟨d | j⟩; rfl; exact Fin.elim0 j }
  have hcard0 : Fintype.card (PrefixPoset D c hconst 0) = Fintype.card D :=
    Fintype.card_congr e0.symm
  refine Nat.card_congr
    { toFun := fun L => ⟨(e0.trans L.1).trans (finCongr hcard0), fun a b hab => by
        change (L.1 ⟨.inl a⟩).val < (L.1 ⟨.inl b⟩).val
        exact L.2 (show (⟨.inl a⟩ : PrefixPoset D c hconst 0) < ⟨.inl b⟩ from hab)⟩
      invFun := fun L => ⟨(e0.symm.trans L.1).trans (finCongr hcard0.symm), fun a b hab => by
        rcases a with ⟨xa | ia⟩
        · rcases b with ⟨xb | ib⟩
          · change (L.1 xa).val < (L.1 xb).val; exact L.2 hab
          · exact Fin.elim0 ib
        · exact Fin.elim0 ia⟩
      left_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        rcases x with ⟨d | j⟩; rfl; exact Fin.elim0 j
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro d; apply Fin.ext; rfl }

/-- Exact bijection factoring color-constant components of `PrefixPoset D c hconst k` against the
flat antichain `PrefixPoset (FlatPoset D) (fun x => c x.val) _ k`. -/
theorem card_linExt_prefixPoset_eq_flat {D : Type*} [PartialOrder D] [Fintype D] [DecidableEq D]
    (c : D → Finset ℕ) (hconst : ∀ x y : D, x < y → c x = c y) (k : ℕ) :
    let cF : FlatPoset D → Finset ℕ := fun x => c x.val
    let hcF : ∀ x y : FlatPoset D, x < y → cF x = cF y := fun _ _ h => False.elim h
    Nat.card (LinExt (PrefixPoset D c hconst k)) * (Fintype.card D).factorial =
      Nat.card (LinExt D) * Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF k)) := by
  classical
  intro cF hcF
  let Colors := Finset.univ.image c
  let Fiber (O : Colors) := {d : D // c d = O.1}
  let G := ∀ O : Colors, Equiv.Perm (Fiber O)
  let FibExt := ∀ O : Colors, LinExt (Fiber O)
  have hg_col : ∀ (g : G) (x : D) (O : Colors) (hx : c x = O.1),
      (g ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩ ⟨x, rfl⟩).1 =
        (g O ⟨x, hx⟩).1 := by
    intro g x O hx; cases O; dsimp only at hx; subst hx; rfl
  have hgsymm_col : ∀ (g : G) (x : D) (O : Colors) (hx : c x = O.1),
      ((g ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩).symm ⟨x, rfl⟩).1 =
        ((g O).symm ⟨x, hx⟩).1 := by
    intro g x O hx; cases O; dsimp only at hx; subst hx; rfl
  have hbi : ∀ m : ℕ,
      Nat.card (LinExt (PrefixPoset D c hconst m)) * Nat.card G =
        Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF m)) * Nat.card FibExt := by
    intro m
    have hcard_eq : Fintype.card (PrefixPoset D c hconst m) =
        Fintype.card (PrefixPoset (FlatPoset D) cF hcF m) :=
      Fintype.card_congr
        { toFun := fun x => match x.val with | .inl d => ⟨.inl ⟨d⟩⟩ | .inr j => ⟨.inr j⟩
          invFun := fun x => match x.val with | .inl d => ⟨.inl d.val⟩ | .inr j => ⟨.inr j⟩
          left_inv := fun x => by rcases x with ⟨d | j⟩ <;> rfl
          right_inv := fun x => by rcases x with ⟨⟨d⟩ | j⟩ <;> rfl }
    let permAct (g : G) : PrefixPoset (FlatPoset D) cF hcF m ≃ PrefixPoset D c hconst m :=
      { toFun := fun x => match x.val with
          | .inl d => ⟨.inl (g ⟨c d.val, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
              ⟨d.val, rfl⟩).1⟩
          | .inr j => ⟨.inr j⟩
        invFun := fun x => match x.val with
          | .inl d => ⟨.inl ⟨((g ⟨c d, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩).symm
              ⟨d, rfl⟩).1⟩⟩
          | .inr j => ⟨.inr j⟩
        left_inv := fun x => by
          rcases x with ⟨d | j⟩
          · rcases d with ⟨d⟩
            let O : Colors := ⟨c d, Finset.mem_image_of_mem c (Finset.mem_univ d)⟩
            let gd : Fiber O := g O ⟨d, rfl⟩
            have h1 := hgsymm_col g gd.1 O gd.2
            have h2 : ((g O).symm gd).1 = d :=
              congrArg Subtype.val ((g O).symm_apply_apply ⟨d, rfl⟩)
            exact PrefixPoset.ext (congrArg Sum.inl (FlatPoset.ext (h1.trans h2)))
          · rfl
        right_inv := fun x => by
          rcases x with ⟨d | j⟩
          · let O : Colors := ⟨c d, Finset.mem_image_of_mem c (Finset.mem_univ d)⟩
            let gd : Fiber O := (g O).symm ⟨d, rfl⟩
            have h1 := hg_col g gd.1 O gd.2
            have h2 : (g O gd).1 = d :=
              congrArg Subtype.val ((g O).apply_symm_apply ⟨d, rfl⟩)
            exact PrefixPoset.ext (congrArg Sum.inl (h1.trans h2))
          · rfl }
    let restrD (L : LinExt (PrefixPoset D c hconst m)) (O : Colors) : LinExt (Fiber O) :=
      let key : Fiber O → ℕ := fun d => (L.1 ⟨.inl d.1⟩).val
      have hi : Function.Injective key := fun a b h =>
        Subtype.ext (Sum.inl.inj (congrArg PrefixPoset.val (L.1.injective (Fin.ext h))))
      ⟨lowerCountEquiv hi, fun a b hab =>
        (lowerCountEquiv_lt_iff hi).2 (L.2 (show (⟨.inl a.1⟩ : PrefixPoset D c hconst m) <
          ⟨.inl b.1⟩ from hab))⟩
    let restrF (L : LinExt (PrefixPoset (FlatPoset D) cF hcF m)) (O : Colors) :
        Fiber O ≃ Fin (Fintype.card (Fiber O)) :=
      let key : Fiber O → ℕ := fun d => (L.1 ⟨.inl ⟨d.1⟩⟩).val
      have hi : Function.Injective key := fun a b h =>
        Subtype.ext (congrArg FlatPoset.val
          (Sum.inl.inj (congrArg PrefixPoset.val (L.1.injective (Fin.ext h)))))
      lowerCountEquiv hi
    let toF : LinExt (PrefixPoset D c hconst m) × G →
        LinExt (PrefixPoset (FlatPoset D) cF hcF m) × FibExt := fun ⟨L, g⟩ =>
      let Lf : LinExt (PrefixPoset (FlatPoset D) cF hcF m) :=
        ⟨((permAct g).trans L.1).trans (finCongr hcard_eq), fun a b hab => by
          change (L.1 (permAct g a)).val < (L.1 (permAct g b)).val
          rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩
          · exact False.elim hab
          · rcases xa with ⟨xa⟩
            obtain ⟨r, hr, hnot⟩ := hab
            let O : Colors := ⟨c xa, Finset.mem_image_of_mem c (Finset.mem_univ xa)⟩
            have hcol : c (g O ⟨xa, rfl⟩).1 = c xa := (g O ⟨xa, rfl⟩).2
            exact L.2 (show (⟨.inl (g O ⟨xa, rfl⟩).1⟩ : PrefixPoset D c hconst m) < ⟨.inr ib⟩ from
              ⟨r, hr, by rw [hcol]; exact hnot⟩)
          · exact False.elim hab
          · exact L.2 (show (⟨.inr ia⟩ : PrefixPoset D c hconst m) < ⟨.inr ib⟩ from hab)⟩
      (Lf, restrD L)
    let invF : LinExt (PrefixPoset (FlatPoset D) cF hcF m) × FibExt →
        LinExt (PrefixPoset D c hconst m) × G := fun ⟨Lf, fibs⟩ =>
      let g : G := fun O => (restrF Lf O).trans (fibs O).1.symm
      let L : LinExt (PrefixPoset D c hconst m) :=
        ⟨((permAct g).symm.trans Lf.1).trans (finCongr hcard_eq.symm), fun a b hab => by
          change (Lf.1 ((permAct g).symm a)).val < (Lf.1 ((permAct g).symm b)).val
          rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩
          · have hcol : c xa = c xb := hconst xa xb hab
            let O : Colors := ⟨c xa, Finset.mem_image_of_mem c (Finset.mem_univ xa)⟩
            let ya : Fiber O := ⟨xa, rfl⟩
            let yb : Fiber O := ⟨xb, hcol.symm⟩
            have hlt_fib : (fibs O).1 ya < (fibs O).1 yb := (fibs O).2 hab
            have hlt_rk : restrF Lf O ((g O).symm ya) < restrF Lf O ((g O).symm yb) := by
              have hsimp : ∀ y : Fiber O, restrF Lf O ((g O).symm y) = (fibs O).1 y := fun y => by
                simp [g]
              rw [hsimp ya, hsimp yb]; exact hlt_fib
            have hkey := (lowerCountEquiv_lt_iff (f := fun d : Fiber O =>
              (Lf.1 ⟨.inl ⟨d.1⟩⟩).val) (fun x y h => Subtype.ext (congrArg FlatPoset.val
                (Sum.inl.inj (congrArg PrefixPoset.val (Lf.1.injective (Fin.ext h))))))).1 hlt_rk
            have heq_b : ((g ⟨c xb, Finset.mem_image_of_mem c (Finset.mem_univ xb)⟩).symm
                ⟨xb, rfl⟩).1 = ((g O).symm yb).1 := hgsymm_col g xb O hcol.symm
            change (Lf.1 ⟨.inl ⟨((g O).symm ya).1⟩⟩).val <
              (Lf.1 ⟨.inl ⟨((g ⟨c xb, Finset.mem_image_of_mem c (Finset.mem_univ xb)⟩).symm
                ⟨xb, rfl⟩).1⟩⟩).val
            rw [heq_b]; exact hkey
          · obtain ⟨r, hr, hnot⟩ := hab
            let O : Colors := ⟨c xa, Finset.mem_image_of_mem c (Finset.mem_univ xa)⟩
            have hcol : c ((g O).symm ⟨xa, rfl⟩).1 = c xa := ((g O).symm ⟨xa, rfl⟩).2
            exact Lf.2
              (show (⟨.inl ⟨((g O).symm ⟨xa, rfl⟩).1⟩⟩ : PrefixPoset (FlatPoset D) cF hcF m) <
              ⟨.inr ib⟩ from ⟨r, hr, by change r ∉ c _; rw [hcol]; exact hnot⟩)
          · exact False.elim hab
          · exact Lf.2 (show (⟨.inr ia⟩ : PrefixPoset (FlatPoset D) cF hcF m) < ⟨.inr ib⟩ from hab)⟩
      (L, g)
    have hleft : Function.LeftInverse invF toF := by
      rintro ⟨L, g⟩
      have hg_eq : (invF (toF (L, g))).2 = g := by
        funext O; ext d
        have hcomp : ∀ x y : Fiber O,
            ((toF (L, g)).1.1 ⟨.inl ⟨x.1⟩⟩).val < ((toF (L, g)).1.1 ⟨.inl ⟨y.1⟩⟩).val ↔
            (L.1 ⟨.inl (g O x).1⟩).val < (L.1 ⟨.inl (g O y).1⟩).val := by
          intro x y
          have hfx : permAct g ⟨.inl ⟨x.1⟩⟩ = ⟨.inl (g O x).1⟩ :=
            PrefixPoset.ext (congrArg Sum.inl (hg_col g x.1 O x.2))
          have hfy : permAct g ⟨.inl ⟨y.1⟩⟩ = ⟨.inl (g O y).1⟩ :=
            PrefixPoset.ext (congrArg Sum.inl (hg_col g y.1 O y.2))
          change (L.1 (permAct g ⟨.inl ⟨x.1⟩⟩)).val < (L.1 (permAct g ⟨.inl ⟨y.1⟩⟩)).val ↔ _
          rw [hfx, hfy]
        have hrk : restrF (toF (L, g)).1 O d = (restrD L O).1 (g O d) := by
          apply Fin.ext
          change (Finset.univ.filter fun a : Fiber O =>
            ((toF (L, g)).1.1 ⟨.inl ⟨a.1⟩⟩).val < ((toF (L, g)).1.1 ⟨.inl ⟨d.1⟩⟩).val).card =
            (Finset.univ.filter fun b : Fiber O =>
              (L.1 ⟨.inl b.1⟩).val < (L.1 ⟨.inl (g O d).1⟩).val).card
          refine Finset.card_bij (fun a _ => g O a) (fun a ha => ?_)
            (fun _ _ _ _ h => (g O).injective h) (fun b hb => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact (hcomp a d).1 ha
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            refine ⟨(g O).symm b, ?_, Equiv.apply_symm_apply _ _⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hcomp, Equiv.apply_symm_apply]; exact hb
        dsimp only [invF, toF]
        change ((restrF (toF (L, g)).1 O).trans (restrD L O).1.symm d).1 = (g O d).1
        rw [Equiv.trans_apply, hrk, Equiv.symm_apply_apply]
      refine Prod.ext ?_ hg_eq
      apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
      change (L.1 (permAct g ((permAct (invF (toF (L, g))).2).symm x))).val = (L.1 x).val
      rw [hg_eq, (permAct g).apply_symm_apply]
    have hright : Function.RightInverse invF toF := by
      rintro ⟨Lf, fibs⟩
      let g : G := fun O => (restrF Lf O).trans (fibs O).1.symm
      have hLf : (toF (invF (Lf, fibs))).1 = Lf := by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (Lf.1 ((permAct g).symm (permAct g x))).val = (Lf.1 x).val
        rw [(permAct g).symm_apply_apply]
      refine Prod.ext hLf ?_
      funext O; apply Subtype.ext; apply Equiv.ext; intro d; apply Fin.ext
      change (Finset.univ.filter fun a : Fiber O =>
        ((invF (Lf, fibs)).1.1 ⟨.inl a.1⟩).val < ((invF (Lf, fibs)).1.1 ⟨.inl d.1⟩).val).card =
        ((fibs O).1 d).val
      have hflt : (Finset.univ.filter fun a : Fiber O =>
          ((invF (Lf, fibs)).1.1 ⟨.inl a.1⟩).val < ((invF (Lf, fibs)).1.1 ⟨.inl d.1⟩).val) =
          (Finset.Iio ((fibs O).1 d)).map (fibs O).1.symm.toEmbedding := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_Iio,
          Equiv.coe_toEmbedding]
        have hpa : ∀ y : Fiber O, ((permAct g).symm ⟨.inl y.1⟩) = ⟨.inl ⟨((g O).symm y).1⟩⟩ :=
          fun y => PrefixPoset.ext (congrArg Sum.inl (FlatPoset.ext (hgsymm_col g y.1 O y.2)))
        have hiff : ((invF (Lf, fibs)).1.1 ⟨.inl a.1⟩).val <
            ((invF (Lf, fibs)).1.1 ⟨.inl d.1⟩).val ↔ (fibs O).1 a < (fibs O).1 d := by
          change (Lf.1 ((permAct g).symm ⟨.inl a.1⟩)).val <
            (Lf.1 ((permAct g).symm ⟨.inl d.1⟩)).val ↔ _
          rw [hpa a, hpa d]
          have hkey := (lowerCountEquiv_lt_iff (f := fun y : Fiber O =>
            (Lf.1 ⟨.inl ⟨y.1⟩⟩).val) (fun x y h => Subtype.ext (congrArg FlatPoset.val
              (Sum.inl.inj (congrArg PrefixPoset.val (Lf.1.injective (Fin.ext h))))))
            (i := (g O).symm a) (j := (g O).symm d)).symm
          have hga : restrF Lf O ((g O).symm a) = (fibs O).1 a := by simp [g]
          have hgd : restrF Lf O ((g O).symm d) = (fibs O).1 d := by simp [g]
          exact hkey.trans (by rw [hga, hgd])
        rw [hiff]
        exact ⟨fun h => ⟨(fibs O).1 a, h, (fibs O).1.symm_apply_apply a⟩,
          fun ⟨r, hr, hre⟩ => by rw [← hre, (fibs O).1.apply_symm_apply]; exact hr⟩
      rw [hflt, Finset.card_map, Fin.card_Iio]
    have hcard_prod := Nat.card_congr (Equiv.mk toF invF hleft hright)
    rwa [Nat.card_prod, Nat.card_prod] at hcard_prod
  have hk := hbi k
  have h0 := hbi 0
  have hD0 : Nat.card (LinExt (PrefixPoset D c hconst 0)) = Nat.card (LinExt D) :=
    card_linExt_prefixPoset_zero c hconst
  have hF0 : Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF 0)) =
      (Fintype.card D).factorial := by
    rw [card_linExt_prefixPoset_zero cF hcF, card_linExt_flatPoset]
  rw [hD0, hF0] at h0
  have hG_pos : 0 < Nat.card G := by
    rw [Nat.card_pos_iff]; exact ⟨⟨fun _ => Equiv.refl _⟩, Finite.of_fintype G⟩
  have hmul :
      Nat.card (LinExt (PrefixPoset D c hconst k)) * (Fintype.card D).factorial * Nat.card G =
      Nat.card (LinExt D) * Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF k)) *
        Nat.card G := by
    calc Nat.card (LinExt (PrefixPoset D c hconst k)) * (Fintype.card D).factorial * Nat.card G
        = (Nat.card (LinExt (PrefixPoset D c hconst k)) * Nat.card G) *
            (Fintype.card D).factorial := by ring
      _ = (Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF k)) * Nat.card FibExt) *
            (Fintype.card D).factorial := by rw [hk]
      _ = Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF k)) *
            ((Fintype.card D).factorial * Nat.card FibExt) := by ring
      _ = Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF k)) *
            (Nat.card (LinExt D) * Nat.card G) := by rw [← h0]
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_right hG_pos hmul

/-- Exact step recurrence for the flat antichain `PrefixPoset (FlatPoset D) cF hcF k`. -/
theorem card_linExt_prefixPoset_flat_succ {D : Type*} [Fintype D] [DecidableEq D]
    (c : D → Finset ℕ) (k : ℕ) :
    let cF : FlatPoset D → Finset ℕ := fun x => c x.val
    let hcF : ∀ x y : FlatPoset D, x < y → cF x = cF y := fun _ _ h => False.elim h
    let m : ℕ := (Finset.univ.filter fun d : D => ∀ a < k + 1, a ∈ c d).card
    Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF (k + 1))) * (Fintype.card D + k + 1 - m) =
      (Fintype.card D + k + 1) * Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF k)) := by
  classical
  intro cF hcF m
  let Iso := {d : D // ∀ a < k + 1, a ∈ c d}
  let Act := {d : D // ¬ ∀ a < k + 1, a ∈ c d}
  let cA : FlatPoset Act → Finset ℕ := fun x => c x.val.1
  let hcA : ∀ x y : FlatPoset Act, x < y → cA x = cA y := fun _ _ h => False.elim h
  have hm_card : Fintype.card Iso = m := Fintype.card_subtype _
  have hact_card : Fintype.card Act = Fintype.card D - m := by
    have hsum : Fintype.card Iso + Fintype.card Act = Fintype.card D := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact Finset.card_filter_add_card_filter_not _
    omega
  have hm_le : m ≤ Fintype.card D := by
    rw [← hm_card]; exact Fintype.card_subtype_le _
  let B := PrefixPoset (FlatPoset Act) cA hcA k
  have hB_card : Fintype.card B = Fintype.card D - m + k := by
    rw [Fintype.card_congr
            (Equiv.mk PrefixPoset.val PrefixPoset.mk (fun _ => rfl) (fun _ => rfl)),
        Fintype.card_sum, Fintype.card_fin]
    have hf : Fintype.card (FlatPoset Act) = Fintype.card Act :=
      Fintype.card_congr ⟨FlatPoset.val, FlatPoset.mk, fun _ => rfl, fun _ => rfl⟩
    rw [hf, hact_card]
  have hiso_k :
      PrefixPoset (FlatPoset D) cF hcF k ≃o SumDisjoint B (FlatPoset Iso) := by
    let toF : PrefixPoset (FlatPoset D) cF hcF k → SumDisjoint B (FlatPoset Iso) := fun x =>
      match x.val with
      | .inl d =>
          if h : ∀ a < k + 1, a ∈ c d.val then ⟨.inr ⟨⟨d.val, h⟩⟩⟩
          else ⟨.inl ⟨.inl ⟨⟨d.val, h⟩⟩⟩⟩
      | .inr j => ⟨.inl ⟨.inr j⟩⟩
    let invF : SumDisjoint B (FlatPoset Iso) → PrefixPoset (FlatPoset D) cF hcF k := fun y =>
      match y.val with
      | .inl ⟨.inl a⟩ => ⟨.inl ⟨a.val.1⟩⟩
      | .inl ⟨.inr j⟩ => ⟨.inr j⟩
      | .inr i => ⟨.inl ⟨i.val.1⟩⟩
    have hl : Function.LeftInverse invF toF := by
      intro x; rcases x with ⟨d | j⟩
      · rcases d with ⟨d⟩; dsimp only [toF]; split_ifs <;> rfl
      · rfl
    have hr : Function.RightInverse invF toF := by
      intro y; rcases y with ⟨⟨a | j⟩ | i⟩
      · rcases a with ⟨⟨a, ha⟩⟩; dsimp only [toF, invF]; simp only [ha, ↓reduceDIte]
      · rfl
      · rcases i with ⟨⟨i, hi⟩⟩; dsimp only [toF, invF]; split_ifs; rfl
    refine ⟨⟨toF, invF, hl, hr⟩, ?_⟩
    intro a b
    constructor
    · intro hab
      rcases eq_or_lt_of_le hab with heq | hlt
      · exact (hl.injective heq).le
      · refine Or.inr ?_
        rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩
        · change sumDisjointLt (toF ⟨.inl xa⟩) (toF ⟨.inl xb⟩) at hlt
          dsimp only [toF] at hlt; split_ifs at hlt <;> exact False.elim hlt
        · change sumDisjointLt (toF ⟨.inl xa⟩) (toF ⟨.inr ib⟩) at hlt
          dsimp only [toF] at hlt; split_ifs at hlt with h
          · exact False.elim hlt
          · exact hlt
        · change sumDisjointLt (toF ⟨.inr ia⟩) (toF ⟨.inl xb⟩) at hlt
          dsimp only [toF] at hlt; split_ifs at hlt <;> exact False.elim hlt
        · exact hlt
    · intro hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · refine le_of_lt ?_
        rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩
        · exact False.elim hlt
        · change sumDisjointLt (toF ⟨.inl xa⟩) (toF ⟨.inr ib⟩)
          dsimp only [toF]; split_ifs with h
          · exfalso; obtain ⟨r, hr, hnot⟩ := hlt
            exact hnot (h r (by have := ib.isLt; omega))
          · exact hlt
        · exact False.elim hlt
        · exact hlt
  have hiso_k1 :
      PrefixPoset (FlatPoset D) cF hcF (k + 1) ≃o SumDisjoint (AddTop B) (FlatPoset Iso) := by
    let toF : PrefixPoset (FlatPoset D) cF hcF (k + 1) → SumDisjoint (AddTop B) (FlatPoset Iso) :=
      fun x =>
      match x.val with
      | .inl d =>
          if h : ∀ a < k + 1, a ∈ c d.val then ⟨.inr ⟨⟨d.val, h⟩⟩⟩
          else ⟨.inl ⟨some ⟨.inl ⟨⟨d.val, h⟩⟩⟩⟩⟩
      | .inr j =>
          if hj : j.val < k then ⟨.inl ⟨some ⟨.inr ⟨j.val, hj⟩⟩⟩⟩
          else ⟨.inl ⟨none⟩⟩
    let invF : SumDisjoint (AddTop B) (FlatPoset Iso) → PrefixPoset (FlatPoset D) cF hcF (k + 1) :=
      fun y =>
      match y.val with
      | .inl ⟨none⟩ => ⟨.inr ⟨k, Nat.lt_succ_self k⟩⟩
      | .inl ⟨some ⟨.inl a⟩⟩ => ⟨.inl ⟨a.val.1⟩⟩
      | .inl ⟨some ⟨.inr j⟩⟩ => ⟨.inr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩⟩
      | .inr i => ⟨.inl ⟨i.val.1⟩⟩
    have hl : Function.LeftInverse invF toF := by
      intro x; rcases x with ⟨d | j⟩
      · rcases d with ⟨d⟩; dsimp only [toF]; split_ifs <;> rfl
      · dsimp only [toF]; split_ifs with hj
        · rfl
        · dsimp only [invF]
          exact PrefixPoset.ext (congrArg Sum.inr
            (Fin.ext (by dsimp only; have := j.isLt; omega)))
    have hr : Function.RightInverse invF toF := by
      intro y; rcases y with ⟨⟨none | b⟩ | i⟩
      · simp [toF, invF]
      · rcases b with ⟨a | j⟩
        · rcases a with ⟨⟨a, ha⟩⟩; dsimp only [toF, invF]; simp only [ha, ↓reduceDIte]
        · simp [toF, invF, j.isLt]
      · rcases i with ⟨⟨i, hi⟩⟩; dsimp only [toF, invF]; split_ifs; rfl
    refine ⟨⟨toF, invF, hl, hr⟩, ?_⟩
    intro a b
    constructor
    · intro hab
      rcases eq_or_lt_of_le hab with heq | hlt
      · exact (hl.injective heq).le
      · refine Or.inr ?_
        rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩
        · change sumDisjointLt (toF ⟨.inl xa⟩) (toF ⟨.inl xb⟩) at hlt
          dsimp only [toF] at hlt; split_ifs at hlt <;> exact False.elim hlt
        · change sumDisjointLt (toF ⟨.inl xa⟩) (toF ⟨.inr ib⟩) at hlt
          dsimp only [toF] at hlt; split_ifs at hlt with h1 h2
          · exact False.elim hlt
          · exact False.elim hlt
          · exact hlt
          · push Not at h1; obtain ⟨r, hr, hnot⟩ := h1
            have hib : ib.val = k := by have := ib.isLt; omega
            exact ⟨r, by omega, hnot⟩
        · change sumDisjointLt (toF ⟨.inr ia⟩) (toF ⟨.inl xb⟩) at hlt
          dsimp only [toF] at hlt; split_ifs at hlt <;> exact False.elim hlt
        · change sumDisjointLt (toF ⟨.inr ia⟩) (toF ⟨.inr ib⟩) at hlt
          dsimp only [toF] at hlt; split_ifs at hlt with h1 h2
          · exact hlt
          · have hib : ib.val = k := by have := ib.isLt; omega
            change ia.val < ib.val; omega
          · exact False.elim hlt
          · exact False.elim hlt
    · intro hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · refine le_of_lt ?_
        rcases a with ⟨xa | ia⟩ <;> rcases b with ⟨xb | ib⟩
        · exact False.elim hlt
        · change sumDisjointLt (toF ⟨.inl xa⟩) (toF ⟨.inr ib⟩)
          dsimp only [toF]; split_ifs with h1 h2
          · exfalso; obtain ⟨r, hr, hnot⟩ := hlt
            exact hnot (h1 r (by have := ib.isLt; omega))
          · exfalso; obtain ⟨r, hr, hnot⟩ := hlt
            exact hnot (h1 r (by have := ib.isLt; omega))
          · exact hlt
          · trivial
        · exact False.elim hlt
        · change sumDisjointLt (toF ⟨.inr ia⟩) (toF ⟨.inr ib⟩)
          dsimp only [toF]; split_ifs with h1 h2
          · exact hlt
          · trivial
          · exfalso; have := ia.isLt; have := ib.isLt; change ia.val < ib.val at hlt; omega
          · exfalso; have := ia.isLt; have := ib.isLt; change ia.val < ib.val at hlt; omega
  have hIso_flat : Fintype.card (FlatPoset Iso) = m := by
    rw [Fintype.card_congr ⟨FlatPoset.val, FlatPoset.mk, fun _ => rfl, fun _ => rfl⟩, hm_card]
  have hk0 : Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF k)) =
      Nat.choose (Fintype.card D + k) (Fintype.card D - m + k) *
      Nat.card (LinExt B) * m.factorial := by
    rw [card_linExt_of_orderIso hiso_k, card_linExt_sumDisjoint, card_linExt_flatPoset,
        hB_card, hIso_flat, hm_card]
    have hsum : Fintype.card D - m + k + m = Fintype.card D + k := by omega
    rw [hsum]
  have hk1 : Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF (k + 1))) =
      Nat.choose (Fintype.card D + k + 1) (Fintype.card D - m + k + 1) *
      Nat.card (LinExt B) * m.factorial := by
    rw [card_linExt_of_orderIso hiso_k1, card_linExt_sumDisjoint, card_linExt_addTop,
        card_linExt_flatPoset, hIso_flat, hm_card]
    have hAT : Fintype.card (AddTop B) = Fintype.card D - m + k + 1 := by
      rw [Fintype.card_congr (Equiv.mk AddTop.val AddTop.mk (fun _ => rfl) (fun _ => rfl)),
          Fintype.card_option, hB_card]
    have hsum : Fintype.card D - m + k + 1 + m = Fintype.card D + k + 1 := by omega
    rw [hAT, hsum]
  rw [hk0, hk1]
  have hch : Nat.choose (Fintype.card D + k + 1) (Fintype.card D - m + k + 1) *
      (Fintype.card D + k + 1 - m) =
      (Fintype.card D + k + 1) * Nat.choose (Fintype.card D + k) (Fintype.card D - m + k) := by
    have h1 := Nat.add_one_mul_choose_eq (Fintype.card D + k) (Fintype.card D - m + k)
    have hsub : Fintype.card D - m + k + 1 = Fintype.card D + k + 1 - m := by omega
    rw [← hsub]; linarith
  calc Nat.choose (Fintype.card D + k + 1) (Fintype.card D - m + k + 1) *
        Nat.card (LinExt B) * m.factorial * (Fintype.card D + k + 1 - m)
      = (Nat.choose (Fintype.card D + k + 1) (Fintype.card D - m + k + 1) *
          (Fintype.card D + k + 1 - m)) * (Nat.card (LinExt B) * m.factorial) := by ring
    _ = ((Fintype.card D + k + 1) * Nat.choose (Fintype.card D + k) (Fintype.card D - m + k)) *
          (Nat.card (LinExt B) * m.factorial) := by rw [hch]
    _ = _ := by ring

/-- **Arbitrary-Cap Exact Side Opening Formula** (`balance-regular-hammock.md`):
for any finite poset `D` with color-constant components (`x < y → c x = c y`) and any `k : ℕ`,
`|LinExt (PrefixPoset D c hconst k)| / |LinExt D| = ∏_{j=0}^{k-1} (|D|+j+1)/(|D|+j+1-m_{j+1})`. -/
theorem card_linExt_prefixPoset_exact {D : Type*} [PartialOrder D] [Fintype D] [DecidableEq D]
    (c : D → Finset ℕ) (hconst : ∀ x y : D, x < y → c x = c y) (k : ℕ) :
    let m (r : ℕ) : ℕ := (Finset.univ.filter fun d : D => ∀ a < r, a ∈ c d).card
    (Nat.card (LinExt (PrefixPoset D c hconst k)) : ℝ) / (Nat.card (LinExt D) : ℝ) =
      ∏ j : Fin k, ((Fintype.card D + j.val + 1 : ℕ) : ℝ) /
        ((Fintype.card D + j.val + 1 - m (j.val + 1) : ℕ) : ℝ) := by
  classical
  intro m
  let cF : FlatPoset D → Finset ℕ := fun x => c x.val
  let hcF : ∀ x y : FlatPoset D, x < y → cF x = cF y := fun _ _ h => False.elim h
  have hflat_ratio : ∀ n : ℕ,
      (Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF n)) : ℝ) /
        ((Fintype.card D).factorial : ℝ) =
      ∏ j : Fin n, ((Fintype.card D + j.val + 1 : ℕ) : ℝ) /
        ((Fintype.card D + j.val + 1 - m (j.val + 1) : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have hfac_pos : (0 : ℝ) < ((Fintype.card D).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (Fintype.card D)
      have h0 : Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF 0)) =
          (Fintype.card D).factorial := by
        rw [card_linExt_prefixPoset_zero cF hcF, card_linExt_flatPoset]
      rw [h0, div_self hfac_pos.ne', Fin.prod_univ_zero]
    | succ r ih =>
      have hstep := card_linExt_prefixPoset_flat_succ c r
      have hm_le : m (r + 1) ≤ Fintype.card D := by
        dsimp only [m]; exact (Finset.card_filter_le _ _).trans (by simp)
      have hden_pos : (0 : ℝ) < ((Fintype.card D + r + 1 - m (r + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < Fintype.card D + r + 1 - m (r + 1) by omega)
      have hfac_pos : (0 : ℝ) < ((Fintype.card D).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (Fintype.card D)
      have hstepR :
          (Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF (r + 1))) : ℝ) *
            ((Fintype.card D + r + 1 - m (r + 1) : ℕ) : ℝ) =
          ((Fintype.card D + r + 1 : ℕ) : ℝ) *
            (Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF r)) : ℝ) := by
        exact_mod_cast hstep
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih, div_mul_div_comm, div_eq_div_iff hfac_pos.ne' (mul_pos hfac_pos hden_pos).ne']
      nlinarith [hstepR]
  have heq := card_linExt_prefixPoset_eq_flat c hconst k
  have heqR :
      (Nat.card (LinExt (PrefixPoset D c hconst k)) : ℝ) * ((Fintype.card D).factorial : ℝ) =
      (Nat.card (LinExt D) : ℝ) *
        (Nat.card (LinExt (PrefixPoset (FlatPoset D) cF hcF k)) : ℝ) := by
    exact_mod_cast heq
  have hD_pos : (0 : ℝ) < (Nat.card (LinExt D) : ℝ) := by
    exact_mod_cast card_linExt_pos (α := D)
  have hfac_pos : (0 : ℝ) < ((Fintype.card D).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card D)
  rw [← hflat_ratio k, div_eq_div_iff hD_pos.ne' hfac_pos.ne']
  linarith

/-- Number of linear extensions of `PrefixPoset D c hconst (ℓ + 1)` in which the last slot `s_ℓ` is
NOT the maximum element equals
`|LinExt (PrefixPoset D c hconst (ℓ + 1))| - |LinExt (PrefixPoset D c hconst ℓ)|`. -/
theorem card_linExt_prefixPoset_excursion {D : Type*} [PartialOrder D] [Fintype D] [DecidableEq D]
    (c : D → Finset ℕ) (hconst : ∀ x y : D, x < y → c x = c y) (ℓ : ℕ) :
    Nat.card {L : LinExt (PrefixPoset D c hconst (ℓ + 1)) //
      ∃ d : D, L.Before ⟨.inr ⟨ℓ, Nat.lt_succ_self ℓ⟩⟩ ⟨.inl d⟩} +
      Nat.card (LinExt (PrefixPoset D c hconst ℓ)) =
      Nat.card (LinExt (PrefixPoset D c hconst (ℓ + 1))) := by
  classical
  let _ : Fintype (LinExt (PrefixPoset D c hconst (ℓ + 1))) :=
    Fintype.ofFinite (LinExt (PrefixPoset D c hconst (ℓ + 1)))
  let lastSlot : PrefixPoset D c hconst (ℓ + 1) := ⟨.inr ⟨ℓ, Nat.lt_succ_self ℓ⟩⟩
  let P_exc (L : LinExt (PrefixPoset D c hconst (ℓ + 1))) : Prop :=
    ∃ d : D, L.Before lastSlot ⟨.inl d⟩
  have hpart : Nat.card {L : LinExt (PrefixPoset D c hconst (ℓ + 1)) // P_exc L} +
      Nat.card {L : LinExt (PrefixPoset D c hconst (ℓ + 1)) // ¬ P_exc L} =
      Nat.card (LinExt (PrefixPoset D c hconst (ℓ + 1))) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not _
  rw [← hpart]
  congr 1
  have hcard1 : Fintype.card (PrefixPoset D c hconst (ℓ + 1)) =
      Fintype.card (PrefixPoset D c hconst ℓ) + 1 := by
    have hA : Fintype.card (PrefixPoset D c hconst (ℓ + 1)) = Fintype.card D + (ℓ + 1) := by
      rw [Fintype.card_congr
            (Equiv.mk PrefixPoset.val PrefixPoset.mk (fun _ => rfl) (fun _ => rfl)),
          Fintype.card_sum, Fintype.card_fin]
    have hB : Fintype.card (PrefixPoset D c hconst ℓ) = Fintype.card D + ℓ := by
      rw [Fintype.card_congr
            (Equiv.mk PrefixPoset.val PrefixPoset.mk (fun _ => rfl) (fun _ => rfl)),
          Fintype.card_sum, Fintype.card_fin]
    omega
  have hneg_last : ∀ L : LinExt (PrefixPoset D c hconst (ℓ + 1)), ¬ P_exc L →
      (L.1 lastSlot).val = Fintype.card (PrefixPoset D c hconst ℓ) := by
    intro L hno
    have hall : ∀ x : PrefixPoset D c hconst (ℓ + 1), x ≠ lastSlot →
        (L.1 x).val < (L.1 lastSlot).val := by
      intro x hne
      rcases x with ⟨d | j⟩
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact hne (L.1.injective (Fin.ext heq)).symm
        · exact hno ⟨d, hgt⟩
      · have hjlt : j.val < ℓ := by
          have := j.isLt
          have hne' : j ≠ ⟨ℓ, Nat.lt_succ_self ℓ⟩ := fun h => hne (by rw [h])
          have : j.val ≠ ℓ := fun h => hne' (Fin.ext h)
          omega
        exact L.2 (show (⟨.inr j⟩ : PrefixPoset D c hconst (ℓ + 1)) < lastSlot from hjlt)
    by_contra hne
    have hlt_m : (L.1 lastSlot).val < Fintype.card (PrefixPoset D c hconst ℓ) := by
      have := (L.1 lastSlot).isLt; omega
    let maxIdx : Fin (Fintype.card (PrefixPoset D c hconst (ℓ + 1))) :=
      ⟨Fintype.card (PrefixPoset D c hconst ℓ), by omega⟩
    let y := L.1.symm maxIdx
    have hy_val : (L.1 y).val = Fintype.card (PrefixPoset D c hconst ℓ) :=
      congrArg Fin.val (L.1.apply_symm_apply maxIdx)
    by_cases hyl : y = lastSlot
    · rw [hyl] at hy_val; exact hne hy_val
    · have := hall y hyl; omega
  let emb : PrefixPoset D c hconst ℓ → PrefixPoset D c hconst (ℓ + 1) := fun x =>
    match x.val with
    | .inl d => ⟨.inl d⟩
    | .inr j => ⟨.inr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    rcases a with ⟨da | ja⟩ <;> rcases b with ⟨db | jb⟩
    · exact PrefixPoset.ext (congrArg Sum.inl (Sum.inl.inj (congrArg PrefixPoset.val h)))
    · cases h
    · cases h
    · dsimp only [emb] at h
      have h1 := Sum.inr.inj (congrArg PrefixPoset.val h)
      have hv := congrArg Fin.val h1
      exact PrefixPoset.ext (congrArg Sum.inr (Fin.ext hv))
  have hemb_ne : ∀ x, emb x ≠ lastSlot := by
    intro x h
    rcases x with ⟨d | j⟩
    · dsimp only [emb, lastSlot] at h; cases h
    · have hv : j.val = ℓ := congrArg Fin.val (Sum.inr.inj (congrArg PrefixPoset.val h))
      have := j.isLt; omega
  let toF : LinExt (PrefixPoset D c hconst ℓ) →
      {L : LinExt (PrefixPoset D c hconst (ℓ + 1)) // ¬ P_exc L} := fun L =>
    let f : PrefixPoset D c hconst (ℓ + 1) → Fin (Fintype.card (PrefixPoset D c hconst (ℓ + 1))) :=
      fun x =>
      match x.val with
      | .inl d => ⟨(L.1 ⟨.inl d⟩).val, by have := (L.1 ⟨.inl d⟩).isLt; omega⟩
      | .inr j =>
          if hj : j.val < ℓ then
            ⟨(L.1 ⟨.inr ⟨j.val, hj⟩⟩).val, by have := (L.1 ⟨.inr ⟨j.val, hj⟩⟩).isLt; omega⟩
          else ⟨Fintype.card (PrefixPoset D c hconst ℓ), by omega⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      have hval := congrArg Fin.val hab
      rcases a with ⟨da | ja⟩ <;> rcases b with ⟨db | jb⟩
      · exact PrefixPoset.ext (congrArg Sum.inl (Sum.inl.inj (congrArg PrefixPoset.val
          (L.1.injective (Fin.ext hval)))))
      · dsimp only [f] at hval; split_ifs at hval with hjb
        · exfalso; have := congrArg PrefixPoset.val (L.1.injective (Fin.ext hval)); cases this
        · exfalso; have := (L.1 ⟨.inl da⟩).isLt; dsimp only at hval; omega
      · dsimp only [f] at hval; split_ifs at hval with hja
        · exfalso; have := congrArg PrefixPoset.val (L.1.injective (Fin.ext hval)); cases this
        · exfalso; have := (L.1 ⟨.inl db⟩).isLt; dsimp only at hval; omega
      · dsimp only [f] at hval
        by_cases hja : ja.val < ℓ <;> by_cases hjb : jb.val < ℓ <;>
          simp only [hja, hjb, ↓reduceDIte] at hval
        · have h1 := L.1.injective (Fin.ext hval)
          have h2 := Sum.inr.inj (congrArg PrefixPoset.val h1)
          have hv := congrArg Fin.val h2
          exact PrefixPoset.ext (congrArg Sum.inr (Fin.ext hv))
        · exfalso; have := (L.1 ⟨.inr ⟨ja.val, hja⟩⟩).isLt; omega
        · exfalso; have := (L.1 ⟨.inr ⟨jb.val, hjb⟩⟩).isLt; omega
        · exact PrefixPoset.ext
            (congrArg Sum.inr (Fin.ext (by have := ja.isLt; have := jb.isLt; omega)))
    let L' : LinExt (PrefixPoset D c hconst (ℓ + 1)) :=
      ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp⟩),
        fun a b hab => by
          rcases a with ⟨da | ja⟩ <;> rcases b with ⟨db | jb⟩
          · exact L.2 (show (⟨.inl da⟩ : PrefixPoset D c hconst ℓ) < ⟨.inl db⟩ from hab)
          · change (f ⟨.inl da⟩).val < (f ⟨.inr jb⟩).val
            dsimp only [f]; split_ifs with hjb
            · exact L.2
                (show (⟨.inl da⟩ : PrefixPoset D c hconst ℓ) < ⟨.inr ⟨jb.val, hjb⟩⟩ from hab)
            · exact (L.1 ⟨.inl da⟩).isLt
          · exact False.elim hab
          · change (f ⟨.inr ja⟩).val < (f ⟨.inr jb⟩).val
            dsimp only [f]; split_ifs with hja hjb
            · exact L.2 (show (⟨.inr ⟨ja.val, hja⟩⟩ : PrefixPoset D c hconst ℓ) <
                ⟨.inr ⟨jb.val, hjb⟩⟩ from hab)
            · exact (L.1 ⟨.inr ⟨ja.val, hja⟩⟩).isLt
            · exfalso; change ja.val < jb.val at hab; omega
            · exfalso; have := ja.isLt; have := jb.isLt; change ja.val < jb.val at hab; omega⟩
    ⟨L', fun ⟨d, hd⟩ => by
      change (f lastSlot).val < (f ⟨.inl d⟩).val at hd
      dsimp only [f, lastSlot] at hd
      have hnot : ¬ (ℓ < ℓ) := lt_irrefl ℓ
      simp only [hnot, ↓reduceDIte] at hd
      have := (L.1 ⟨.inl d⟩).isLt; omega⟩
  let invF : {L : LinExt (PrefixPoset D c hconst (ℓ + 1)) // ¬ P_exc L} →
      LinExt (PrefixPoset D c hconst ℓ) := fun ⟨L, hno⟩ =>
    let f : PrefixPoset D c hconst ℓ → Fin (Fintype.card (PrefixPoset D c hconst ℓ)) := fun x =>
      ⟨(L.1 (emb x)).val, by
        have hlt : (L.1 (emb x)).val < (L.1 lastSlot).val := by
          rcases x with ⟨d | j⟩
          · by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · exact hemb_ne ⟨.inl d⟩ (L.1.injective (Fin.ext heq.symm))
            · exact hno ⟨d, hgt⟩
          · exact L.2 (show emb ⟨.inr j⟩ < lastSlot from j.isLt)
        rw [hneg_last L hno] at hlt; exact hlt⟩
    have hfinj : Function.Injective f := fun a b h => by
      have hv := congrArg Fin.val h
      dsimp only [f] at hv
      exact hemb_inj (L.1.injective (Fin.ext hv))
    ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp⟩),
      fun a b hab => by
        change (L.1 (emb a)).val < (L.1 (emb b)).val
        refine L.2 ?_
        rcases a with ⟨da | ja⟩ <;> rcases b with ⟨db | jb⟩
        · exact hab
        · exact hab
        · exact False.elim hab
        · exact hab⟩
  refine Nat.card_congr
    { toFun := toF
      invFun := invF
      left_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        rcases x with ⟨d | j⟩
        · rfl
        · dsimp only [invF, toF, emb, Equiv.ofBijective_apply]
          simp [j.isLt]
      right_inv := fun ⟨L, hno⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        rcases x with ⟨d | j⟩
        · rfl
        · dsimp only [toF, invF, emb, Equiv.ofBijective_apply]
          by_cases hj : j.val < ℓ
          · simp [hj]
          · simp [hj]
            have hjeq : (⟨.inr j⟩ : PrefixPoset D c hconst (ℓ + 1)) = lastSlot :=
              PrefixPoset.ext (congrArg Sum.inr (Fin.ext (by dsimp only; have := j.isLt; omega)))
            rw [hjeq, hneg_last L hno] }

end PrefixPosetAndExactFormula

section HammockDecomposition

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- A designated antichain `T` forms a `(p, r)` central-neutral hammock if it has side caps `(p, r)`
with `p + r < |T|`, strict block separation `D < N < U` and `D < U`, and color-constant exterior
components on `D` and `U`. -/
def IsHammock (T : Finset α) (p r : ℕ) : Prop :=
  IsDesignatedAntichain T ∧ HasSideCaps T p r ∧ p + r < T.card ∧
  (∀ d ∈ lowerDist T, ∀ n ∈ neutral T, d < n) ∧
  (∀ n ∈ neutral T, ∀ u ∈ upperDist T, n < u) ∧
  (∀ d ∈ lowerDist T, ∀ u ∈ upperDist T, d < u) ∧
  (∀ d₁ ∈ lowerDist T, ∀ d₂ ∈ lowerDist T, d₁ < d₂ → omissionSet T d₁ = omissionSet T d₂) ∧
  (∀ u₁ ∈ upperDist T, ∀ u₂ ∈ upperDist T, u₁ < u₂ → omissionSet T u₁ = omissionSet T u₂)

/-- A cap-`(2, 2)` central-neutral hammock with equal omission incidences on each side separately
(`balance-regular-hammock.md`). -/
def IsRegularHammock (T : Finset α) : Prop :=
  IsHammock T 2 2 ∧
  (∃ mL : ℕ, ∀ t ∈ T, ((lowerDist T).filter fun d => t ∈ omissionSet T d).card = mL) ∧
  (∃ mU : ℕ, ∀ t ∈ T, ((upperDist T).filter fun u => t ∈ omissionSet T u).card = mU)

/-- Number of linear extensions of `α` inducing a fixed linear ordering `σ : Fin T.card ≃ T`
on `T`. -/
noncomputable def wordCount (T : Finset α) (σ : Fin T.card ≃ T) : ℕ :=
  Nat.card {L : LinExt α // ∀ a b : Fin T.card, a < b → L.Before (σ a).1 (σ b).1}

/-- Prefix-truncated lower opening factor `A^{≤k}(σ)` for `IsHammock T p r`. -/
noncomputable def hammockLowerFactor (T : Finset α) (σ : Fin T.card ≃ T) (k : ℕ) : ℝ :=
  let M := (lowerDist T).card
  let m (r : ℕ) : ℕ :=
    ((lowerDist T).filter fun d => ∀ a : Fin T.card, a.val < r → (σ a).1 ∈ omissionSet T d).card
  ∏ j : Fin k, ((M + j.val + 1 : ℕ) : ℝ) / ((M + j.val + 1 - m (j.val + 1) : ℕ) : ℝ)

/-- Prefix-truncated upper opening factor `B^{≤k}(σ)` (reversed order on `U`). -/
noncomputable def hammockUpperFactor (T : Finset α) (σ : Fin T.card ≃ T) (k : ℕ) : ℝ :=
  let M := (upperDist T).card
  let m (r : ℕ) : ℕ :=
    ((upperDist T).filter fun u =>
      ∀ a : Fin T.card, a.val < r → (σ a.rev).1 ∈ omissionSet T u).card
  ∏ j : Fin k, ((M + j.val + 1 : ℕ) : ℝ) / ((M + j.val + 1 - m (j.val + 1) : ℕ) : ℝ)

/-- Exact lower excursion weight `A_ℓ(σ) = A^{≤ℓ}(σ) - A^{≤ℓ-1}(σ)` (with `A_0 = 1`). -/
noncomputable def hammockLowerExact (T : Finset α) (σ : Fin T.card ≃ T) : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 => hammockLowerFactor T σ (ℓ + 1) - hammockLowerFactor T σ ℓ

/-- Exact upper excursion weight `B_q(σ) = B^{≤q}(σ) - B^{≤q-1}(σ)` (with `B_0 = 1`). -/
noncomputable def hammockUpperExact (T : Finset α) (σ : Fin T.card ≃ T) : ℕ → ℝ
  | 0 => 1
  | q + 1 => hammockUpperFactor T σ (q + 1) - hammockUpperFactor T σ q

lemma hammockLowerFactor_zero (T : Finset α) (σ : Fin T.card ≃ T) :
    hammockLowerFactor T σ 0 = 1 := by
  simp [hammockLowerFactor]

lemma hammockUpperFactor_zero (T : Finset α) (σ : Fin T.card ≃ T) :
    hammockUpperFactor T σ 0 = 1 := by
  simp [hammockUpperFactor]

/-- **Exact Hammock Word-Count Convolution Formula** (`balance-regular-hammock.md`):
for any `(p, r)` central-neutral hammock `T` and any ordering `σ : Fin T.card ≃ T`,
`wordCount T σ = |LinExt D| * |LinExt N| * |LinExt U| * ∑_{ℓ=0}^p ∑_{q=0}^r C(g+t-ℓ-q, t-ℓ-q)
* A_ℓ(σ) * B_q(σ)`. -/
theorem hammock_word_count_eq {T : Finset α} {p r : ℕ} (hH : IsHammock T p r)
    (σ : Fin T.card ≃ T) :
    let D := {x : α // x ∈ lowerDist T}
    let N := {x : α // x ∈ neutral T}
    let U := {x : α // x ∈ upperDist T}
    (wordCount T σ : ℝ) =
      (Nat.card (LinExt D) : ℝ) * (Nat.card (LinExt N) : ℝ) * (Nat.card (LinExt U) : ℝ) *
      ∑ ℓ : Fin (p + 1), ∑ q : Fin (r + 1),
        (Nat.choose ((neutral T).card + T.card - ℓ.val - q.val) (T.card - ℓ.val - q.val) : ℝ) *
        hammockLowerExact T σ ℓ.val * hammockUpperExact T σ q.val := by
  classical
  intro D N U
  obtain ⟨hT, hcaps, hpr, hDN, hNU, hDU, hDc, hUc⟩ := hH
  let t := T.card
  let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
  let _ : Fintype (LinExt D) := Fintype.ofFinite (LinExt D)
  let _ : Fintype (LinExt N) := Fintype.ofFinite (LinExt N)
  let _ : Fintype (LinExt U) := Fintype.ofFinite (LinExt U)
  let cL : D → Finset ℕ := fun d =>
    (Finset.univ.filter fun a : Fin t => (σ a).1 ∈ omissionSet T d.1).image Fin.val
  let cU : Uᵒᵈ → Finset ℕ := fun u =>
    (Finset.univ.filter fun a : Fin t =>
      (σ a.rev).1 ∈ omissionSet T (OrderDual.ofDual u).1).image Fin.val
  have hcL_const : ∀ x y : D, x < y → cL x = cL y := by
    intro x y hxy
    have hom := hDc x.1 x.2 y.1 y.2 hxy
    simp only [cL, hom]
  have hcU_const : ∀ x y : Uᵒᵈ, x < y → cU x = cU y := by
    intro x y hxy
    have hlt : (OrderDual.ofDual y).1 < (OrderDual.ofDual x).1 := hxy
    have hom := hUc _ (OrderDual.ofDual y).2 _ (OrderDual.ofDual x).2 hlt
    simp only [cU, hom]
  let OrdSet := {L : LinExt α // ∀ a b : Fin t, a < b → L.Before (σ a).1 (σ b).1}
  have hd_before_p : ∀ (L : OrdSet) (d : D), L.1.Before d.1 (σ ⟨p, by omega⟩).1 := by
    intro L d
    by_contra hnot
    have hsub : (Finset.univ.filter fun a : Fin t => a.val ≤ p).image (fun a => (σ a).1) ⊆
        omissionSet T d.1 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      by_contra hno
      have hlt : d.1 < (σ a).1 := lt_of_mem_lowerDist_not_mem_omission hT d.2 (σ a).2 hno
      rcases eq_or_lt_of_le ha with heq | hlt_a
      · have : a = ⟨p, by omega⟩ := Fin.ext heq
        rw [this] at hlt; exact hnot (L.1.2 hlt)
      · exact hnot (L.1.before_trans (L.1.2 hlt) (L.2 a ⟨p, by omega⟩ hlt_a))
    have hc_img : ((Finset.univ.filter fun a : Fin t => a.val ≤ p).image (fun a => (σ a).1)).card =
        p + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => σ.injective (Subtype.ext h))]
      have hflt : (Finset.univ.filter fun a : Fin t => a.val ≤ p) =
          Finset.Iic (⟨p, by omega⟩ : Fin t) := by ext a; simp [Fin.le_def]
      rw [hflt, Fin.card_Iic]
    have hle := (Finset.card_le_card hsub).trans (hcaps.1 d.1 d.2)
    omega
  have hu_after_r : ∀ (L : OrdSet) (u : U),
      L.1.Before (σ ⟨t - 1 - r, by omega⟩).1 u.1 := by
    intro L u
    by_contra hnot
    have hsub : (Finset.univ.filter fun a : Fin t => t - 1 - r ≤ a.val).image (fun a => (σ a).1) ⊆
        omissionSet T u.1 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      by_contra hno
      have hlt : (σ a).1 < u.1 := lt_of_mem_upperDist_not_mem_omission hT u.2 (σ a).2 hno
      rcases eq_or_lt_of_le ha with heq | hlt_a
      · have : a = ⟨t - 1 - r, by omega⟩ := Fin.ext heq.symm
        rw [this] at hlt; exact hnot (L.1.2 hlt)
      · exact hnot (L.1.before_trans (L.2 ⟨t - 1 - r, by omega⟩ a hlt_a) (L.1.2 hlt))
    have hc_img : ((Finset.univ.filter fun a : Fin t => t - 1 - r ≤ a.val).image
        (fun a => (σ a).1)).card = r + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => σ.injective (Subtype.ext h))]
      have hflt : (Finset.univ.filter fun a : Fin t => t - 1 - r ≤ a.val) =
          Finset.Ici (⟨t - 1 - r, by omega⟩ : Fin t) := by ext a; simp [Fin.le_def]
      rw [hflt, Fin.card_Ici]; dsimp only; omega
    have hle := (Finset.card_le_card hsub).trans (hcaps.2 u.1 u.2)
    omega
  let leftExc (L : OrdSet) : Fin (p + 1) :=
    ⟨(Finset.univ.filter fun a : Fin t => ∃ d : D, L.1.Before (σ a).1 d.1).card, by
      have hsub : (Finset.univ.filter fun a : Fin t => ∃ d : D, L.1.Before (σ a).1 d.1) ⊆
          Finset.Iio (⟨p, by omega⟩ : Fin t) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def] at ha ⊢
        obtain ⟨d, hd⟩ := ha
        by_contra hge; push Not at hge
        have hbp := hd_before_p L d
        rcases eq_or_lt_of_le hge with heq | hgt
        · have : a = ⟨p, by omega⟩ := Fin.ext heq.symm
          rw [this] at hd; exact L.1.before_asymm hd hbp
        · exact L.1.before_asymm (L.1.before_trans (L.2 ⟨p, by omega⟩ a hgt) hd) hbp
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hle; dsimp only at hle; omega⟩
  let rightExc (L : OrdSet) : Fin (r + 1) :=
    ⟨(Finset.univ.filter fun a : Fin t => ∃ u : U, L.1.Before u.1 (σ a.rev).1).card, by
      have hsub : (Finset.univ.filter fun a : Fin t => ∃ u : U, L.1.Before u.1 (σ a.rev).1) ⊆
          Finset.Iio (⟨r, by omega⟩ : Fin t) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def] at ha ⊢
        obtain ⟨u, hu⟩ := ha
        by_contra hge; push Not at hge
        have hbu := hu_after_r L u
        have hrev_le : a.rev.val ≤ t - 1 - r := by
          simp only [Fin.val_rev]; have := a.isLt; omega
        rcases eq_or_lt_of_le hrev_le with heq | hlt
        · have : a.rev = ⟨t - 1 - r, by omega⟩ := Fin.ext heq
          rw [this] at hu; exact L.1.before_asymm hu hbu
        · exact L.1.before_asymm (L.1.before_trans hu (L.2 a.rev ⟨t - 1 - r, by omega⟩ hlt)) hbu
      have hle := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hle; dsimp only at hle; omega⟩
  have hleft_iff : ∀ (L : OrdSet) (a : Fin t),
      (∃ d : D, L.1.Before (σ a).1 d.1) ↔ a.val < (leftExc L).val := by
    intro L a
    have hdown : ∀ b c : Fin t, b < c → (∃ d : D, L.1.Before (σ c).1 d.1) →
        ∃ d : D, L.1.Before (σ b).1 d.1 :=
      fun b c hbc ⟨d, hd⟩ => ⟨d, L.1.before_trans (L.2 b c hbc) hd⟩
    let S := Finset.univ.filter fun x : Fin t => ∃ d : D, L.1.Before (σ x).1 d.1
    have hS_eq : S = Finset.univ.filter fun x : Fin t => x.val < S.card := by
      by_contra hne
      have hmin : ∃ x : Fin t, (x ∈ S ∧ ¬ x.val < S.card) ∨ (x ∉ S ∧ x.val < S.card) := by
        by_contra hall; push Not at hall
        apply hne; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx := hall x
        exact ⟨fun h => hx.1 h, fun h => by_contra fun hn => not_le_of_gt h (hx.2 hn)⟩
      rcases hmin with ⟨x, ⟨hxS, hge⟩ | ⟨hxN, hlt⟩⟩
      · have hsub : Finset.Iic x ⊆ S := by
          intro y hy; simp only [Finset.mem_Iic] at hy
          rcases eq_or_lt_of_le hy with rfl | hlt
          · exact hxS
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hdown y x hlt (Finset.mem_filter.1 hxS).2⟩
        have := Finset.card_le_card hsub; rw [Fin.card_Iic] at this; omega
      · have hsub : S ⊆ Finset.Iio x := by
          intro y hy; simp only [Finset.mem_Iio]
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact hxN hy
          · exact hxN (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdown x y hgt
              (Finset.mem_filter.1 hy).2⟩)
        have := Finset.card_le_card hsub; rw [Fin.card_Iio] at this; omega
    have hmem : a ∈ S ↔ a.val < (leftExc L).val := by
      rw [hS_eq]; simp [leftExc, S]
    simpa [S] using hmem
  have hright_iff : ∀ (L : OrdSet) (a : Fin t),
      (∃ u : U, L.1.Before u.1 (σ a.rev).1) ↔ a.val < (rightExc L).val := by
    intro L a
    have hdown : ∀ b c : Fin t, b < c → (∃ u : U, L.1.Before u.1 (σ c.rev).1) →
        ∃ u : U, L.1.Before u.1 (σ b.rev).1 :=
      fun b c hbc ⟨u, hu⟩ => ⟨u, L.1.before_trans hu (L.2 c.rev b.rev (Fin.rev_lt_rev.2 hbc))⟩
    let S := Finset.univ.filter fun x : Fin t => ∃ u : U, L.1.Before u.1 (σ x.rev).1
    have hS_eq : S = Finset.univ.filter fun x : Fin t => x.val < S.card := by
      by_contra hne
      have hmin : ∃ x : Fin t, (x ∈ S ∧ ¬ x.val < S.card) ∨ (x ∉ S ∧ x.val < S.card) := by
        by_contra hall; push Not at hall
        apply hne; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx := hall x
        exact ⟨fun h => hx.1 h, fun h => by_contra fun hn => not_le_of_gt h (hx.2 hn)⟩
      rcases hmin with ⟨x, ⟨hxS, hge⟩ | ⟨hxN, hlt⟩⟩
      · have hsub : Finset.Iic x ⊆ S := by
          intro y hy; simp only [Finset.mem_Iic] at hy
          rcases eq_or_lt_of_le hy with rfl | hlt
          · exact hxS
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hdown y x hlt (Finset.mem_filter.1 hxS).2⟩
        have := Finset.card_le_card hsub; rw [Fin.card_Iic] at this; omega
      · have hsub : S ⊆ Finset.Iio x := by
          intro y hy; simp only [Finset.mem_Iio]
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact hxN hy
          · exact hxN (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdown x y hgt
              (Finset.mem_filter.1 hy).2⟩)
        have := Finset.card_le_card hsub; rw [Fin.card_Iio] at this; omega
    have hmem : a ∈ S ↔ a.val < (rightExc L).val := by
      rw [hS_eq]; simp [rightExc, S]
    simpa [S] using hmem
  have hLBlock_gen : ∀ k : ℕ, k ≤ t →
      (Nat.card {L : LinExt (PrefixPoset D cL hcL_const k) //
        ∀ h : 0 < k, ∃ d : D, L.Before ⟨.inr ⟨k - 1, by omega⟩⟩ ⟨.inl d⟩} : ℝ) =
      (Nat.card (LinExt D) : ℝ) * hammockLowerExact T σ k := by
    have hfactor_eq : ∀ k : ℕ, k ≤ t →
        (Nat.card (LinExt (PrefixPoset D cL hcL_const k)) : ℝ) =
          (Nat.card (LinExt D) : ℝ) * hammockLowerFactor T σ k := by
      intro k hkt
      have hpos : (0 : ℝ) < (Nat.card (LinExt D) : ℝ) := by
        exact_mod_cast card_linExt_pos (α := D)
      have hex := card_linExt_prefixPoset_exact cL hcL_const k
      rw [div_eq_iff hpos.ne'] at hex
      rw [hex, mul_comm]; congr 1
      unfold hammockLowerFactor
      have hMc : Fintype.card D = (lowerDist T).card := Fintype.card_coe _
      refine Finset.prod_congr rfl fun j _ => ?_
      have hm_eq : (Finset.univ.filter fun d : D => ∀ a < j.val + 1, a ∈ cL d).card =
          ((lowerDist T).filter fun d =>
            ∀ a : Fin T.card, a.val < j.val + 1 → (σ a).1 ∈ omissionSet T d).card := by
        refine Finset.card_bij (fun d _ => d.1) (fun d hd => ?_) (fun _ _ _ _ h => Subtype.ext h)
          (fun d hd => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          refine ⟨d.2, fun a ha => ?_⟩
          have hmem := hd a.val ha
          simp only [cL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          obtain ⟨b, hb, hba⟩ := hmem
          have : b = a := Fin.ext hba
          rwa [← this]
        · simp only [Finset.mem_filter] at hd
          refine ⟨⟨d, hd.1⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          simp only [cL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          have hat : a < t := by have := j.isLt; omega
          exact ⟨⟨a, hat⟩, hd.2 ⟨a, hat⟩ ha, rfl⟩
      dsimp only; rw [hMc, hm_eq]
    intro k hk
    cases k with
    | zero =>
      have he1 : {L : LinExt (PrefixPoset D cL hcL_const 0) //
          ∀ h : 0 < 0, ∃ d : D, L.Before ⟨.inr ⟨0 - 1, by omega⟩⟩ ⟨.inl d⟩} ≃
          LinExt (PrefixPoset D cL hcL_const 0) :=
        { toFun := fun x => x.1
          invFun := fun L => ⟨L, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr he1, card_linExt_prefixPoset_zero cL hcL_const]
      simp [hammockLowerExact]
    | succ k' =>
      have hexc := card_linExt_prefixPoset_excursion cL hcL_const k'
      have heqv : {L : LinExt (PrefixPoset D cL hcL_const (k' + 1)) //
          ∀ h : 0 < k' + 1, ∃ d : D, L.Before ⟨.inr ⟨k' + 1 - 1, by omega⟩⟩ ⟨.inl d⟩} ≃
          {L : LinExt (PrefixPoset D cL hcL_const (k' + 1)) //
          ∃ d : D, L.Before ⟨.inr ⟨k', Nat.lt_succ_self k'⟩⟩ ⟨.inl d⟩} :=
        { toFun := fun x => ⟨x.1, x.2 (Nat.succ_pos k')⟩
          invFun := fun x => ⟨x.1, fun _ => x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hnat : (Nat.card {L : LinExt (PrefixPoset D cL hcL_const (k' + 1)) //
          ∀ h : 0 < k' + 1, ∃ d : D, L.Before ⟨.inr ⟨k' + 1 - 1, by omega⟩⟩ ⟨.inl d⟩} : ℝ) +
          (Nat.card (LinExt (PrefixPoset D cL hcL_const k')) : ℝ) =
          (Nat.card (LinExt (PrefixPoset D cL hcL_const (k' + 1))) : ℝ) := by
        rw [Nat.card_congr heqv]; exact_mod_cast hexc
      have hf1 := hfactor_eq (k' + 1) hk
      have hf0 := hfactor_eq k' (by omega)
      dsimp only [hammockLowerExact]
      linarith
  have hRBlock_gen : ∀ k : ℕ, k ≤ t →
      (Nat.card {L : LinExt (PrefixPoset Uᵒᵈ cU hcU_const k) //
        ∀ h : 0 < k, ∃ u : Uᵒᵈ, L.Before ⟨.inr ⟨k - 1, by omega⟩⟩ ⟨.inl u⟩} : ℝ) =
      (Nat.card (LinExt U) : ℝ) * hammockUpperExact T σ k := by
    have hU_dual : Nat.card (LinExt Uᵒᵈ) = Nat.card (LinExt U) :=
      (Nat.card_congr linExtDualEquiv).symm
    have hfactor_eq : ∀ k : ℕ, k ≤ t →
        (Nat.card (LinExt (PrefixPoset Uᵒᵈ cU hcU_const k)) : ℝ) =
          (Nat.card (LinExt U) : ℝ) * hammockUpperFactor T σ k := by
      intro k hkt
      have hpos : (0 : ℝ) < (Nat.card (LinExt Uᵒᵈ) : ℝ) := by
        exact_mod_cast card_linExt_pos (α := Uᵒᵈ)
      have hex := card_linExt_prefixPoset_exact cU hcU_const k
      rw [div_eq_iff hpos.ne'] at hex
      rw [hex, hU_dual, mul_comm]; congr 1
      unfold hammockUpperFactor
      have hMc : Fintype.card Uᵒᵈ = (upperDist T).card := by
        rw [Fintype.card_orderDual, Fintype.card_coe]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hm_eq : (Finset.univ.filter fun u : Uᵒᵈ => ∀ a < j.val + 1, a ∈ cU u).card =
          ((upperDist T).filter fun u =>
            ∀ a : Fin T.card, a.val < j.val + 1 → (σ a.rev).1 ∈ omissionSet T u).card := by
        refine Finset.card_bij (fun u _ => (OrderDual.ofDual u).1)
          (fun u hu => ?_) (fun _ _ _ _ h => OrderDual.ofDual.injective (Subtype.ext h))
          (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          refine ⟨(OrderDual.ofDual u).2, fun a ha => ?_⟩
          have hmem := hu a.val ha
          simp only [cU, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          obtain ⟨b, hb, hba⟩ := hmem
          have : b = a := Fin.ext hba
          rwa [← this]
        · simp only [Finset.mem_filter] at hu
          refine ⟨OrderDual.toDual ⟨u, hu.1⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          simp only [cU, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          have hat : a < t := by have := j.isLt; omega
          exact ⟨⟨a, hat⟩, hu.2 ⟨a, hat⟩ ha, rfl⟩
      dsimp only; rw [hMc, hm_eq]
    intro k hk
    cases k with
    | zero =>
      have he1 : {L : LinExt (PrefixPoset Uᵒᵈ cU hcU_const 0) //
          ∀ h : 0 < 0, ∃ u : Uᵒᵈ, L.Before ⟨.inr ⟨0 - 1, by omega⟩⟩ ⟨.inl u⟩} ≃
          LinExt (PrefixPoset Uᵒᵈ cU hcU_const 0) :=
        { toFun := fun x => x.1
          invFun := fun L => ⟨L, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr he1, card_linExt_prefixPoset_zero cU hcU_const, hU_dual]
      simp [hammockUpperExact]
    | succ k' =>
      have hexc := card_linExt_prefixPoset_excursion cU hcU_const k'
      have heqv : {L : LinExt (PrefixPoset Uᵒᵈ cU hcU_const (k' + 1)) //
          ∀ h : 0 < k' + 1, ∃ u : Uᵒᵈ, L.Before ⟨.inr ⟨k' + 1 - 1, by omega⟩⟩ ⟨.inl u⟩} ≃
          {L : LinExt (PrefixPoset Uᵒᵈ cU hcU_const (k' + 1)) //
          ∃ u : Uᵒᵈ, L.Before ⟨.inr ⟨k', Nat.lt_succ_self k'⟩⟩ ⟨.inl u⟩} :=
        { toFun := fun x => ⟨x.1, x.2 (Nat.succ_pos k')⟩
          invFun := fun x => ⟨x.1, fun _ => x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hnat : (Nat.card {L : LinExt (PrefixPoset Uᵒᵈ cU hcU_const (k' + 1)) //
          ∀ h : 0 < k' + 1, ∃ u : Uᵒᵈ, L.Before ⟨.inr ⟨k' + 1 - 1, by omega⟩⟩ ⟨.inl u⟩} : ℝ) +
          (Nat.card (LinExt (PrefixPoset Uᵒᵈ cU hcU_const k')) : ℝ) =
          (Nat.card (LinExt (PrefixPoset Uᵒᵈ cU hcU_const (k' + 1))) : ℝ) := by
        rw [Nat.card_congr heqv]; exact_mod_cast hexc
      have hf1 := hfactor_eq (k' + 1) hk
      have hf0 := hfactor_eq k' (by omega)
      dsimp only [hammockUpperExact]
      linarith
  have hslice_card : ∀ (ℓ : Fin (p + 1)) (q : Fin (r + 1)),
      (Nat.card {L : OrdSet // leftExc L = ℓ ∧ rightExc L = q} : ℝ) =
      (Nat.card (LinExt D) : ℝ) * (Nat.card (LinExt N) : ℝ) * (Nat.card (LinExt U) : ℝ) *
        (Nat.choose ((neutral T).card + t - ℓ.val - q.val) (t - ℓ.val - q.val) : ℝ) *
        hammockLowerExact T σ ℓ.val * hammockUpperExact T σ q.val := by
    intro ℓ q
    let LBlock := {L : LinExt (PrefixPoset D cL hcL_const ℓ.val) //
      ∀ h : 0 < ℓ.val, ∃ d : D, L.Before ⟨.inr ⟨ℓ.val - 1, by omega⟩⟩ ⟨.inl d⟩}
    let MBlock := LinExt (SumDisjoint N (Fin (t - ℓ.val - q.val)))
    let RBlock := {L : LinExt (PrefixPoset Uᵒᵈ cU hcU_const q.val) //
      ∀ h : 0 < q.val, ∃ u : Uᵒᵈ, L.Before ⟨.inr ⟨q.val - 1, by omega⟩⟩ ⟨.inl u⟩}
    have hLBlock_card : (Nat.card LBlock : ℝ) =
        (Nat.card (LinExt D) : ℝ) * hammockLowerExact T σ ℓ.val :=
      hLBlock_gen ℓ.val (by have := ℓ.isLt; omega)
    have hRBlock_card : (Nat.card RBlock : ℝ) =
        (Nat.card (LinExt U) : ℝ) * hammockUpperExact T σ q.val :=
      hRBlock_gen q.val (by have := q.isLt; omega)
    have hMBlock_card : (Nat.card MBlock : ℝ) =
        (Nat.card (LinExt N) : ℝ) *
          (Nat.choose ((neutral T).card + t - ℓ.val - q.val) (t - ℓ.val - q.val) : ℝ) := by
      have h1 : Nat.card MBlock =
          Nat.choose ((neutral T).card + (t - ℓ.val - q.val)) (neutral T).card *
          Nat.card (LinExt N) * 1 := by
        dsimp only [MBlock]
        rw [card_linExt_sumDisjoint, card_linExt_fin, Fintype.card_coe, Fintype.card_fin]
      have hch : Nat.choose ((neutral T).card + (t - ℓ.val - q.val)) (neutral T).card =
          Nat.choose ((neutral T).card + t - ℓ.val - q.val) (t - ℓ.val - q.val) := by
        have hle : ℓ.val + q.val ≤ t := by have := ℓ.isLt; have := q.isLt; omega
        have heq1 : (neutral T).card + (t - ℓ.val - q.val) =
            (neutral T).card + t - ℓ.val - q.val := by omega
        rw [heq1, ← Nat.choose_symm (by omega : t - ℓ.val - q.val ≤
            (neutral T).card + t - ℓ.val - q.val)]
        congr 1; omega
      rw [h1, hch, mul_one, mul_comm]; push_cast; rfl
    let nL := Fintype.card (PrefixPoset D cL hcL_const ℓ.val)
    let nM := Fintype.card (SumDisjoint N (Fin (t - ℓ.val - q.val)))
    let nR := Fintype.card (PrefixPoset Uᵒᵈ cU hcU_const q.val)
    have hcard_blocks : nL + nM + nR = Fintype.card α := by
      have hL : nL = (lowerDist T).card + ℓ.val := by
        dsimp only [nL]
        rw [Fintype.card_congr
            (Equiv.mk PrefixPoset.val PrefixPoset.mk (fun _ => rfl) (fun _ => rfl)),
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      have hM : nM = (neutral T).card + (t - ℓ.val - q.val) := by
        dsimp only [nM]
        rw [Fintype.card_congr
              (Equiv.mk SumDisjoint.val SumDisjoint.mk (fun _ => rfl) (fun _ => rfl)),
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      have hR : nR = (upperDist T).card + q.val := by
        dsimp only [nR]
        rw [Fintype.card_congr
            (Equiv.mk PrefixPoset.val PrefixPoset.mk (fun _ => rfl) (fun _ => rfl)),
            Fintype.card_sum, Fintype.card_orderDual, Fintype.card_coe, Fintype.card_fin]
      have hpart_α : (lowerDist T).card + (neutral T).card + (upperDist T).card + t =
          Fintype.card α := by
        have hd1 : Disjoint (lowerDist T) (neutral T) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨_, y, hy, hxy⟩ := mem_lowerDist.1 hx1
          exact ((mem_neutral.1 hx2).2 y hy).1 hxy.le
        have hd2 : Disjoint (lowerDist T ∪ neutral T) (upperDist T) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_union.1 hx1 with h1 | h2
          · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) h1 hx2
          · obtain ⟨_, y, hy, hyx⟩ := mem_upperDist.1 hx2
            exact ((mem_neutral.1 h2).2 y hy).2 hyx.le
        have hd3 : Disjoint (lowerDist T ∪ neutral T ∪ upperDist T) T := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_union.1 hx1 with h12 | h3
          · rcases Finset.mem_union.1 h12 with h1 | h2
            · exact (mem_lowerDist.1 h1).1 hx2
            · exact (mem_neutral.1 h2).1 hx2
          · exact (mem_upperDist.1 h3).1 hx2
        have hun : lowerDist T ∪ neutral T ∪ upperDist T ∪ T = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hxT : x ∈ T
          · exact Or.inr hxT
          · rcases mem_outsider_cases hxT with h1 | h2 | h3
            · exact Or.inl (Or.inl (Or.inl h1))
            · exact Or.inl (Or.inr h2)
            · exact Or.inl (Or.inl (Or.inr h3))
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
            Finset.card_union_of_disjoint hd1, Finset.card_univ] at hc
        exact hc
      have hle : ℓ.val + q.val ≤ t := by have := ℓ.isLt; have := q.isLt; omega
      rw [hL, hM, hR]; omega
    let mapL : PrefixPoset D cL hcL_const ℓ.val → α := fun x =>
      match x.val with
      | .inl d => d.1
      | .inr j => (σ ⟨j.val, by have := j.isLt; have := ℓ.isLt; omega⟩).1
    let mapM : SumDisjoint N (Fin (t - ℓ.val - q.val)) → α := fun x =>
      match x.val with
      | .inl n => n.1
      | .inr j => (σ ⟨ℓ.val + j.val, by have := j.isLt; have := ℓ.isLt; have := q.isLt; omega⟩).1
    let mapR : PrefixPoset Uᵒᵈ cU hcU_const q.val → α := fun x =>
      match x.val with
      | .inl u => (OrderDual.ofDual u).1
      | .inr j => (σ (⟨j.val, by have := j.isLt; have := q.isLt; omega⟩ : Fin t).rev).1
    have hmapL_inj : Function.Injective mapL := by
      intro a b h
      rcases a with ⟨da | ja⟩ <;> rcases b with ⟨db | jb⟩
      · exact PrefixPoset.ext (congrArg Sum.inl (Subtype.ext h))
      · exfalso; dsimp only [mapL] at h; exact (mem_lowerDist.1 da.2).1 (h ▸ (σ _).2)
      · exfalso; dsimp only [mapL] at h; exact (mem_lowerDist.1 db.2).1 (h.symm ▸ (σ _).2)
      · dsimp only [mapL] at h
        have h1 := σ.injective (Subtype.ext h)
        have hv := congrArg Fin.val h1
        exact PrefixPoset.ext (congrArg Sum.inr (Fin.ext hv))
    have hmapM_inj : Function.Injective mapM := by
      intro a b h
      rcases a with ⟨na | ja⟩ <;> rcases b with ⟨nb | jb⟩
      · exact SumDisjoint.ext (congrArg Sum.inl (Subtype.ext h))
      · exfalso; dsimp only [mapM] at h; exact (mem_neutral.1 na.2).1 (h ▸ (σ _).2)
      · exfalso; dsimp only [mapM] at h; exact (mem_neutral.1 nb.2).1 (h.symm ▸ (σ _).2)
      · dsimp only [mapM] at h
        have h1 : ℓ.val + ja.val = ℓ.val + jb.val := congrArg Fin.val (σ.injective (Subtype.ext h))
        exact SumDisjoint.ext (congrArg Sum.inr (Fin.ext (by omega)))
    have hmapR_inj : Function.Injective mapR := by
      intro a b h
      rcases a with ⟨ua | ja⟩ <;> rcases b with ⟨ub | jb⟩
      · exact PrefixPoset.ext (congrArg Sum.inl (OrderDual.ofDual.injective (Subtype.ext h)))
      · exfalso; dsimp only [mapR] at h
        exact (mem_upperDist.1 (OrderDual.ofDual ua).2).1 (h ▸ (σ _).2)
      · exfalso; dsimp only [mapR] at h
        exact (mem_upperDist.1 (OrderDual.ofDual ub).2).1 (h.symm ▸ (σ _).2)
      · dsimp only [mapR] at h
        have h1 := Fin.rev_injective (σ.injective (Subtype.ext h))
        have hv := congrArg Fin.val h1
        exact PrefixPoset.ext (congrArg Sum.inr (Fin.ext hv))
    have hblock_sep : ∀ (L : {L : OrdSet // leftExc L = ℓ ∧ rightExc L = q}),
        (∀ a : PrefixPoset D cL hcL_const ℓ.val, ∀ b : SumDisjoint N (Fin (t - ℓ.val - q.val)),
          L.1.1.Before (mapL a) (mapM b)) ∧
        (∀ b : SumDisjoint N (Fin (t - ℓ.val - q.val)), ∀ c : PrefixPoset Uᵒᵈ cU hcU_const q.val,
          L.1.1.Before (mapM b) (mapR c)) ∧
        (∀ a : PrefixPoset D cL hcL_const ℓ.val, ∀ c : PrefixPoset Uᵒᵈ cU hcU_const q.val,
          L.1.1.Before (mapL a) (mapR c)) := by
      intro ⟨L, hℓL, hqL⟩
      have hLM : ∀ a b, L.1.Before (mapL a) (mapM b) := by
        intro a b
        rcases a with ⟨d | ja⟩ <;> rcases b with ⟨n | jb⟩
        · exact L.1.2 (hDN d.1 d.2 n.1 n.2)
        · by_contra hnot
          have hne_dj : d.1 ≠ (σ ⟨ℓ.val + jb.val,
              by have := jb.isLt; have := ℓ.isLt; have := q.isLt; omega⟩).1 :=
            fun h => (mem_lowerDist.1 d.2).1 (h ▸ (σ _).2)
          have hbef : L.1.Before (σ ⟨ℓ.val + jb.val,
              by have := jb.isLt; have := ℓ.isLt; have := q.isLt; omega⟩).1 d.1 :=
            (L.1.before_or_before hne_dj).resolve_left hnot
          have hlt := (hleft_iff L ⟨ℓ.val + jb.val,
            by have := jb.isLt; have := ℓ.isLt; have := q.isLt; omega⟩).1 ⟨d, hbef⟩
          rw [hℓL] at hlt; dsimp only at hlt; omega
        · obtain ⟨d, hd⟩ := (hleft_iff L ⟨ja.val, by have := ja.isLt; have := ℓ.isLt; omega⟩).2
            (by rw [hℓL]; exact ja.isLt)
          exact L.1.before_trans hd (L.1.2 (hDN d.1 d.2 n.1 n.2))
        · exact L.2 ⟨ja.val, by have := ja.isLt; have := ℓ.isLt; omega⟩
            ⟨ℓ.val + jb.val, by have := jb.isLt; have := ℓ.isLt; have := q.isLt; omega⟩
            (by change ja.val < ℓ.val + jb.val; have := ja.isLt; omega)
      have hMR : ∀ b c, L.1.Before (mapM b) (mapR c) := by
        intro b c
        rcases b with ⟨n | jb⟩ <;> rcases c with ⟨u | jc⟩
        · exact L.1.2 (hNU n.1 n.2 (OrderDual.ofDual u).1 (OrderDual.ofDual u).2)
        · obtain ⟨u, hu⟩ := (hright_iff L ⟨jc.val, by have := jc.isLt; have := q.isLt; omega⟩).2
            (by rw [hqL]; exact jc.isLt)
          exact L.1.before_trans (L.1.2 (hNU n.1 n.2 u.1 u.2)) hu
        · by_contra hnot
          have hne_ju : (σ ⟨ℓ.val + jb.val,
              by have := jb.isLt; have := ℓ.isLt; have := q.isLt; omega⟩).1 ≠
              (OrderDual.ofDual u).1 :=
            fun h => (mem_upperDist.1 (OrderDual.ofDual u).2).1 (h.symm ▸ (σ _).2)
          have hbef : L.1.Before (OrderDual.ofDual u).1
              (σ ⟨ℓ.val + jb.val,
                by have := jb.isLt; have := ℓ.isLt; have := q.isLt; omega⟩).1 :=
            (L.1.before_or_before hne_ju).resolve_left hnot
          let idx : Fin t := ⟨ℓ.val + jb.val,
            by have := jb.isLt; have := ℓ.isLt; have := q.isLt; omega⟩
          have hrev_eq : idx.rev.rev = idx := Fin.rev_rev idx
          have hlt := (hright_iff L idx.rev).1 ⟨OrderDual.ofDual u, by rwa [hrev_eq]⟩
          rw [hqL] at hlt
          simp only [idx, Fin.val_rev] at hlt; have := jb.isLt; omega
        · exact L.2 ⟨ℓ.val + jb.val, by have := jb.isLt; have := ℓ.isLt; have := q.isLt; omega⟩
            (⟨jc.val, by have := jc.isLt; have := q.isLt; omega⟩ : Fin t).rev
            (by change ℓ.val + jb.val < t - (jc.val + 1); have := jb.isLt; have := jc.isLt; omega)
      have hLR : ∀ a c, L.1.Before (mapL a) (mapR c) := by
        intro a c
        exact L.1.before_trans (hLM a ⟨.inr ⟨0, by have := ℓ.isLt; have := q.isLt; omega⟩⟩)
          (hMR ⟨.inr ⟨0, by have := ℓ.isLt; have := q.isLt; omega⟩⟩ c)
      exact ⟨hLM, hMR, hLR⟩
    have hblock_ranges : ∀ (L : {L : OrdSet // leftExc L = ℓ ∧ rightExc L = q}),
        (∀ a : PrefixPoset D cL hcL_const ℓ.val, (L.1.1.1 (mapL a)).val < nL) ∧
        (∀ b : SumDisjoint N (Fin (t - ℓ.val - q.val)),
          nL ≤ (L.1.1.1 (mapM b)).val ∧ (L.1.1.1 (mapM b)).val < nL + nM) ∧
        (∀ c : PrefixPoset Uᵒᵈ cU hcU_const q.val, nL + nM ≤ (L.1.1.1 (mapR c)).val) := by
      intro L
      obtain ⟨hLM, hMR, hLR⟩ := hblock_sep L
      let imL := Finset.univ.image (fun a => L.1.1.1 (mapL a))
      let imM := Finset.univ.image (fun b => L.1.1.1 (mapM b))
      let imR := Finset.univ.image (fun c => L.1.1.1 (mapR c))
      have hcL : imL.card = nL := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => hmapL_inj (L.1.1.1.injective h)),
            Finset.card_univ]
      have hcM : imM.card = nM := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => hmapM_inj (L.1.1.1.injective h)),
            Finset.card_univ]
      have hcR : imR.card = nR := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => hmapR_inj (L.1.1.1.injective h)),
            Finset.card_univ]
      have hdisjLM : Disjoint imL imM := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hz1
        obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hz2
        exact (hLM a b).ne hb.symm
      have hdisjMR : Disjoint imM imR := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hz1
        obtain ⟨c, _, hc⟩ := Finset.mem_image.1 hz2
        exact (hMR b c).ne hc.symm
      have hdisjLR : Disjoint imL imR := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hz1
        obtain ⟨c, _, hc⟩ := Finset.mem_image.1 hz2
        exact (hLR a c).ne hc.symm
      have hcov : imL ∪ imM ∪ imR = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisjLR, hdisjMR⟩),
            Finset.card_union_of_disjoint hdisjLM, hcL, hcM, hcR, Fintype.card_fin, hcard_blocks]
      refine ⟨fun a => ?_, fun b => ⟨?_, ?_⟩, fun c => ?_⟩
      · have hsub : Finset.Iic (L.1.1.1 (mapL a)) ⊆ imL := by
          intro z hz
          have hzU : z ∈ imL ∪ imM ∪ imR := hcov.symm ▸ Finset.mem_univ z
          rcases Finset.mem_union.1 hzU with h12 | h3
          · rcases Finset.mem_union.1 h12 with h1 | h2
            · exact h1
            · exfalso; obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 h2
              exact not_lt_of_ge (Finset.mem_Iic.1 hz) (hLM a b)
          · exfalso; obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 h3
            exact not_lt_of_ge (Finset.mem_Iic.1 hz) (hLR a c)
        have := Finset.card_le_card hsub; rw [Fin.card_Iic, hcL] at this; omega
      · have hsub : imL ⊆ Finset.Iio (L.1.1.1 (mapM b)) := by
          intro z hz; obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.mem_Iio.2 (hLM a b)
        have := Finset.card_le_card hsub; rw [Fin.card_Iio, hcL] at this; exact this
      · have hsub : Finset.Iic (L.1.1.1 (mapM b)) ⊆ imL ∪ imM := by
          intro z hz
          have hzU : z ∈ imL ∪ imM ∪ imR := hcov.symm ▸ Finset.mem_univ z
          rcases Finset.mem_union.1 hzU with h12 | h3
          · exact h12
          · exfalso; obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 h3
            exact not_lt_of_ge (Finset.mem_Iic.1 hz) (hMR b c)
        have := Finset.card_le_card hsub
        rw [Fin.card_Iic, Finset.card_union_of_disjoint hdisjLM, hcL, hcM] at this; omega
      · have hsub : imL ∪ imM ⊆ Finset.Iio (L.1.1.1 (mapR c)) := by
          intro z hz; rcases Finset.mem_union.1 hz with h1 | h2
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1; exact Finset.mem_Iio.2 (hLR a c)
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 h2; exact Finset.mem_Iio.2 (hMR b c)
        have := Finset.card_le_card hsub
        rw [Fin.card_Iio, Finset.card_union_of_disjoint hdisjLM, hcL, hcM] at this; exact this
    let toB : {L : OrdSet // leftExc L = ℓ ∧ rightExc L = q} → LBlock × MBlock × RBlock :=
      fun L =>
      have hrg := hblock_ranges L
      let fL : PrefixPoset D cL hcL_const ℓ.val → Fin nL :=
        fun a => ⟨(L.1.1.1 (mapL a)).val, hrg.1 a⟩
      let fM : SumDisjoint N (Fin (t - ℓ.val - q.val)) → Fin nM :=
        fun b => ⟨(L.1.1.1 (mapM b)).val - nL, by have := hrg.2.1 b; omega⟩
      let fR : PrefixPoset Uᵒᵈ cU hcU_const q.val → Fin nR :=
        fun c => ⟨Fintype.card α - 1 - (L.1.1.1 (mapR c)).val, by
          have := hrg.2.2 c; have := (L.1.1.1 (mapR c)).isLt; omega⟩
      have hiL : Function.Injective fL := fun a b h => by
        have hv := congrArg Fin.val h; dsimp only [fL] at hv
        exact hmapL_inj (L.1.1.1.injective (Fin.ext hv))
      have hiM : Function.Injective fM := fun a b h => by
        have h1 := congrArg Fin.val h; dsimp only [fM] at h1
        have ha := (hrg.2.1 a).1; have hb := (hrg.2.1 b).1
        exact hmapM_inj (L.1.1.1.injective (Fin.ext (by omega)))
      have hiR : Function.Injective fR := fun a b h => by
        have h1 := congrArg Fin.val h; dsimp only [fR] at h1
        have ha := (L.1.1.1 (mapR a)).isLt; have hb := (L.1.1.1 (mapR b)).isLt
        exact hmapR_inj (L.1.1.1.injective (Fin.ext (by omega)))
      let eL : LinExt (PrefixPoset D cL hcL_const ℓ.val) :=
        ⟨Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).2 ⟨hiL, by simp [nL]⟩),
          fun a b hab => by
            change (L.1.1.1 (mapL a)).val < (L.1.1.1 (mapL b)).val
            rcases a with ⟨da | ja⟩ <;> rcases b with ⟨db | jb⟩
            · exact L.1.1.2 hab
            · obtain ⟨idx, hidx_le, hidx_no⟩ := hab
              have hidx_lt : idx < t := by have := jb.isLt; have := ℓ.isLt; omega
              have hno : (σ ⟨idx, hidx_lt⟩).1 ∉ omissionSet T da.1 := by
                intro hmem; apply hidx_no
                simp only [cL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨⟨idx, hidx_lt⟩, hmem, rfl⟩
              have hlt := lt_of_mem_lowerDist_not_mem_omission hT da.2 (σ ⟨idx, hidx_lt⟩).2 hno
              rcases eq_or_lt_of_le hidx_le with heq | hlt_i
              · have : (⟨idx, hidx_lt⟩ : Fin t) =
                    ⟨jb.val, by have := jb.isLt; have := ℓ.isLt; omega⟩ := Fin.ext heq
                rw [this] at hlt; exact L.1.1.2 hlt
              · exact L.1.1.before_trans (L.1.1.2 hlt)
                  (L.1.2 ⟨idx, hidx_lt⟩ ⟨jb.val, by have := jb.isLt; have := ℓ.isLt; omega⟩ hlt_i)
            · exact False.elim hab
            · exact L.1.2 ⟨ja.val, by have := ja.isLt; have := ℓ.isLt; omega⟩
                ⟨jb.val, by have := jb.isLt; have := ℓ.isLt; omega⟩ hab⟩
      let eM : MBlock :=
        ⟨Equiv.ofBijective fM ((Fintype.bijective_iff_injective_and_card fM).2 ⟨hiM, by simp [nM]⟩),
          fun a b hab => by
            have ha := (hrg.2.1 a).1; have hb := (hrg.2.1 b).1
            change (L.1.1.1 (mapM a)).val - nL < (L.1.1.1 (mapM b)).val - nL
            have hlt : (L.1.1.1 (mapM a)).val < (L.1.1.1 (mapM b)).val := by
              rcases a with ⟨na | ja⟩ <;> rcases b with ⟨nb | jb⟩
              · exact L.1.1.2 hab
              · exact False.elim hab
              · exact False.elim hab
              · have hjlt : ja.val < jb.val := hab
                exact L.1.2 _ _ (by change ℓ.val + ja.val < ℓ.val + jb.val; omega)
            omega⟩
      let eR : LinExt (PrefixPoset Uᵒᵈ cU hcU_const q.val) :=
        ⟨Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).2 ⟨hiR, by simp [nR]⟩),
          fun a b hab => by
            have ha := (L.1.1.1 (mapR a)).isLt; have hb := (L.1.1.1 (mapR b)).isLt
            change Fintype.card α - 1 - (L.1.1.1 (mapR a)).val <
              Fintype.card α - 1 - (L.1.1.1 (mapR b)).val
            have hgt : (L.1.1.1 (mapR b)).val < (L.1.1.1 (mapR a)).val := by
              rcases a with ⟨ua | ja⟩ <;> rcases b with ⟨ub | jb⟩
              · exact L.1.1.2 (show (OrderDual.ofDual ub).1 < (OrderDual.ofDual ua).1 from hab)
              · obtain ⟨idx, hidx_le, hidx_no⟩ := hab
                have hidx_lt : idx < t := by have := jb.isLt; have := q.isLt; omega
                have hno : (σ (⟨idx, hidx_lt⟩ : Fin t).rev).1 ∉
                    omissionSet T (OrderDual.ofDual ua).1 := by
                  intro hmem; apply hidx_no
                  simp only [cU, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨⟨idx, hidx_lt⟩, hmem, rfl⟩
                have hlt := lt_of_mem_upperDist_not_mem_omission hT (OrderDual.ofDual ua).2
                  (σ (⟨idx, hidx_lt⟩ : Fin t).rev).2 hno
                rcases eq_or_lt_of_le hidx_le with heq | hlt_i
                · have : (⟨idx, hidx_lt⟩ : Fin t) =
                      ⟨jb.val, by have := jb.isLt; have := q.isLt; omega⟩ := Fin.ext heq
                  rw [this] at hlt; exact L.1.1.2 hlt
                · exact L.1.1.before_trans
                    (L.1.2 (⟨jb.val, by have := jb.isLt; have := q.isLt; omega⟩ : Fin t).rev
                      (⟨idx, hidx_lt⟩ : Fin t).rev (Fin.rev_lt_rev.2 hlt_i)) (L.1.1.2 hlt)
              · exact False.elim hab
              · exact L.1.2 (⟨jb.val, by have := jb.isLt; have := q.isLt; omega⟩ : Fin t).rev
                  (⟨ja.val, by have := ja.isLt; have := q.isLt; omega⟩ : Fin t).rev
                  (Fin.rev_lt_rev.2 hab)
            omega⟩
      have heL_exc : ∀ h : 0 < ℓ.val, ∃ d : D, eL.Before ⟨.inr ⟨ℓ.val - 1, by omega⟩⟩ ⟨.inl d⟩ := by
        intro h
        obtain ⟨d, hd⟩ := (hleft_iff L.1 ⟨ℓ.val - 1, by have := ℓ.isLt; omega⟩).2
          (by rw [L.2.1]; dsimp only; omega)
        exact ⟨d, hd⟩
      have heR_exc : ∀ h : 0 < q.val,
          ∃ u : Uᵒᵈ, eR.Before ⟨.inr ⟨q.val - 1, by omega⟩⟩ ⟨.inl u⟩ := by
        intro h
        obtain ⟨u, hu⟩ := (hright_iff L.1 ⟨q.val - 1, by have := q.isLt; omega⟩).2
          (by rw [L.2.2]; dsimp only; omega)
        refine ⟨OrderDual.toDual u, ?_⟩
        change Fintype.card α - 1 - (L.1.1.1 (σ (⟨q.val - 1, _⟩ : Fin t).rev).1).val <
          Fintype.card α - 1 - (L.1.1.1 u.1).val
        have h1 := (L.1.1.1 (σ (⟨q.val - 1, by have := q.isLt; omega⟩ : Fin t).rev).1).isLt
        have h2 := (L.1.1.1 u.1).isLt
        change (L.1.1.1 u.1).val < _ at hu
        omega
      (⟨eL, heL_exc⟩, eM, ⟨eR, heR_exc⟩)
    let invFVal (eL : LinExt (PrefixPoset D cL hcL_const ℓ.val)) (eM : MBlock)
        (eR : LinExt (PrefixPoset Uᵒᵈ cU hcU_const q.val)) (x : α) : Fin (Fintype.card α) :=
      if hD : x ∈ lowerDist T then
        ⟨(eL.1 ⟨.inl ⟨x, hD⟩⟩).val, by have := (eL.1 ⟨.inl ⟨x, hD⟩⟩).isLt; omega⟩
      else if hN : x ∈ neutral T then
        ⟨nL + (eM.1 ⟨.inl ⟨x, hN⟩⟩).val, by have := (eM.1 ⟨.inl ⟨x, hN⟩⟩).isLt; omega⟩
      else if hU : x ∈ upperDist T then
        ⟨Fintype.card α - 1 - (eR.1 ⟨.inl (OrderDual.toDual ⟨x, hU⟩)⟩).val, by
          have := (eR.1 ⟨.inl (OrderDual.toDual ⟨x, hU⟩)⟩).isLt; omega⟩
      else if hT_x : x ∈ T then
        let a := σ.symm ⟨x, hT_x⟩
        if h1 : a.val < ℓ.val then
          ⟨(eL.1 ⟨.inr ⟨a.val, h1⟩⟩).val, by have := (eL.1 ⟨.inr ⟨a.val, h1⟩⟩).isLt; omega⟩
        else if h2 : a.val < t - q.val then
          ⟨nL + (eM.1 ⟨.inr ⟨a.val - ℓ.val, by omega⟩⟩).val, by
            have := (eM.1 ⟨.inr ⟨a.val - ℓ.val, by omega⟩⟩).isLt; omega⟩
        else
          ⟨Fintype.card α - 1 - (eR.1 ⟨.inr ⟨a.rev.val, by
            simp only [Fin.val_rev]; have := a.isLt; omega⟩⟩).val, by
            have := (eR.1 ⟨.inr ⟨a.rev.val,
              by simp only [Fin.val_rev]; have := a.isLt; omega⟩⟩).isLt
            omega⟩
      else
        False.elim (by rcases mem_outsider_cases hT_x with h | h | h <;> tauto)
    have hf_L : ∀ eL eM eR (a : PrefixPoset D cL hcL_const ℓ.val),
        (invFVal eL eM eR (mapL a)).val = (eL.1 a).val := by
      intro eL eM eR a; rcases a with ⟨d | j⟩
      · simp [invFVal, mapL, d.2]
      · have hjT : (σ ⟨j.val, by have := j.isLt; have := ℓ.isLt; omega⟩).1 ∈ T := (σ _).2
        have hnotD : (σ ⟨j.val, by have := j.isLt; have := ℓ.isLt; omega⟩).1 ∉ lowerDist T :=
          fun h => (mem_lowerDist.1 h).1 hjT
        have hnotN : (σ ⟨j.val, by have := j.isLt; have := ℓ.isLt; omega⟩).1 ∉ neutral T :=
          fun h => (mem_neutral.1 h).1 hjT
        have hnotU : (σ ⟨j.val, by have := j.isLt; have := ℓ.isLt; omega⟩).1 ∉ upperDist T :=
          fun h => (mem_upperDist.1 h).1 hjT
        simp only [invFVal, mapL, hnotD, hnotN, hnotU, hjT, ↓reduceDIte]
        have hsym : (σ.symm ⟨(σ ⟨j.val, by have := j.isLt; have := ℓ.isLt; omega⟩).1, hjT⟩).val =
            j.val := congrArg Fin.val (σ.symm_apply_apply _)
        have h1 : (σ.symm ⟨(σ ⟨j.val, by have := j.isLt; have := ℓ.isLt; omega⟩).1, hjT⟩).val <
            ℓ.val := by rw [hsym]; exact j.isLt
        simp only [h1, ↓reduceDIte]
        have heq : (⟨.inr ⟨(σ.symm ⟨(σ ⟨j.val, _⟩).1, hjT⟩).val, h1⟩⟩ :
            PrefixPoset D cL hcL_const ℓ.val) = ⟨.inr j⟩ :=
          PrefixPoset.ext (congrArg Sum.inr (Fin.ext hsym))
        rw [heq]
    have hf_M : ∀ eL eM eR (b : SumDisjoint N (Fin (t - ℓ.val - q.val))),
        (invFVal eL eM eR (mapM b)).val = nL + (eM.1 b).val := by
      intro eL eM eR b; rcases b with ⟨n | j⟩
      · have hnotD : n.1 ∉ lowerDist T := fun h => by
          obtain ⟨_, y, hy, hny⟩ := mem_lowerDist.1 h
          exact ((mem_neutral.1 n.2).2 y hy).1 hny.le
        simp [invFVal, mapM, hnotD, n.2]
      · have hjT : (σ ⟨ℓ.val + j.val,
            by have := j.isLt; have := ℓ.isLt; have := q.isLt; omega⟩).1 ∈ T := (σ _).2
        have hnotD : (σ ⟨ℓ.val + j.val, _⟩).1 ∉ lowerDist T := fun h => (mem_lowerDist.1 h).1 hjT
        have hnotN : (σ ⟨ℓ.val + j.val, _⟩).1 ∉ neutral T := fun h => (mem_neutral.1 h).1 hjT
        have hnotU : (σ ⟨ℓ.val + j.val, _⟩).1 ∉ upperDist T := fun h => (mem_upperDist.1 h).1 hjT
        simp only [invFVal, mapM, hnotD, hnotN, hnotU, hjT, ↓reduceDIte]
        have hsym : (σ.symm ⟨(σ ⟨ℓ.val + j.val,
            by have := j.isLt; have := ℓ.isLt; have := q.isLt; omega⟩).1, hjT⟩).val =
            ℓ.val + j.val := congrArg Fin.val (σ.symm_apply_apply _)
        have h1 : ¬ ((σ.symm ⟨(σ ⟨ℓ.val + j.val, _⟩).1, hjT⟩).val < ℓ.val) := by
          rw [hsym]; omega
        have h2 : (σ.symm ⟨(σ ⟨ℓ.val + j.val, _⟩).1, hjT⟩).val < t - q.val := by
          rw [hsym]; have := j.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        have heq : (⟨.inr ⟨(σ.symm ⟨(σ ⟨ℓ.val + j.val, _⟩).1, hjT⟩).val - ℓ.val, by omega⟩⟩ :
            SumDisjoint N (Fin (t - ℓ.val - q.val))) = ⟨.inr j⟩ :=
          SumDisjoint.ext (congrArg Sum.inr (Fin.ext (by dsimp only; omega)))
        rw [heq]
    have hf_R : ∀ eL eM eR (c : PrefixPoset Uᵒᵈ cU hcU_const q.val),
        (invFVal eL eM eR (mapR c)).val = Fintype.card α - 1 - (eR.1 c).val := by
      intro eL eM eR c; rcases c with ⟨u | j⟩
      · have huU : (OrderDual.ofDual u).1 ∈ upperDist T := (OrderDual.ofDual u).2
        have hnotD : (OrderDual.ofDual u).1 ∉ lowerDist T := fun h =>
          Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) h huU
        have hnotN : (OrderDual.ofDual u).1 ∉ neutral T := fun h => by
          obtain ⟨_, y, hy, hyu⟩ := mem_upperDist.1 huU
          exact ((mem_neutral.1 h).2 y hy).2 hyu.le
        simp only [invFVal, mapR, hnotD, hnotN, huU, ↓reduceDIte]
        rfl
      · let a0 : Fin t := (⟨j.val, by have := j.isLt; have := q.isLt; omega⟩ : Fin t).rev
        have hjT : (σ a0).1 ∈ T := (σ a0).2
        have hnotD : (σ a0).1 ∉ lowerDist T := fun h => (mem_lowerDist.1 h).1 hjT
        have hnotN : (σ a0).1 ∉ neutral T := fun h => (mem_neutral.1 h).1 hjT
        have hnotU : (σ a0).1 ∉ upperDist T := fun h => (mem_upperDist.1 h).1 hjT
        change (invFVal eL eM eR (σ a0).1).val = Fintype.card α - 1 - (eR.1 ⟨.inr j⟩).val
        simp only [invFVal, hnotD, hnotN, hnotU, hjT, ↓reduceDIte]
        have hsym : σ.symm ⟨(σ a0).1, hjT⟩ = a0 := σ.symm_apply_apply a0
        have hval : (σ.symm ⟨(σ a0).1, hjT⟩).val = t - (j.val + 1) := by
          rw [hsym]; simp only [a0, Fin.val_rev]; rfl
        have h1 : ¬ ((σ.symm ⟨(σ a0).1, hjT⟩).val < ℓ.val) := by
          rw [hval]; have := j.isLt; have := ℓ.isLt; have := q.isLt; omega
        have h2 : ¬ ((σ.symm ⟨(σ a0).1, hjT⟩).val < t - q.val) := by
          rw [hval]; have := j.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        have hrev_lt : (σ.symm ⟨(σ a0).1, hjT⟩).rev.val < q.val := by
          simp only [Fin.val_rev]; rw [hval]; change t - (t - (j.val + 1) + 1) < q.val
          have := j.isLt; have := q.isLt; omega
        have heq : (⟨.inr ⟨(σ.symm ⟨(σ a0).1, hjT⟩).rev.val, hrev_lt⟩⟩ :
            PrefixPoset Uᵒᵈ cU hcU_const q.val) = ⟨.inr j⟩ :=
          PrefixPoset.ext (congrArg Sum.inr (Fin.ext (by dsimp only; rw [hsym]; simp [a0])))
        rw [heq]
    have hdecomp : ∀ x : α,
        (∃ a, mapL a = x) ∨ (∃ b, mapM b = x) ∨ (∃ c, mapR c = x) := by
      intro x
      by_cases hxT : x ∈ T
      · let a := σ.symm ⟨x, hxT⟩
        have hxa : (σ a).1 = x := congrArg Subtype.val (σ.apply_symm_apply ⟨x, hxT⟩)
        by_cases h1 : a.val < ℓ.val
        · exact Or.inl ⟨⟨.inr ⟨a.val, h1⟩⟩, hxa⟩
        · by_cases h2 : a.val < t - q.val
          · refine Or.inr (Or.inl ⟨⟨.inr ⟨a.val - ℓ.val, by omega⟩⟩, ?_⟩)
            have heq : (⟨ℓ.val + (a.val - ℓ.val), by have := a.isLt; omega⟩ : Fin t) = a :=
              Fin.ext (by dsimp only; omega)
            change (σ ⟨ℓ.val + (a.val - ℓ.val), _⟩).1 = x
            rw [heq]; exact hxa
          · refine Or.inr (Or.inr ⟨⟨.inr ⟨a.rev.val, by simp; have := a.isLt; omega⟩⟩, ?_⟩)
            have heq : (⟨a.rev.val, by simp; have := a.isLt; omega⟩ : Fin t).rev = a := by
              apply Fin.ext; simp; have := a.isLt; omega
            change (σ (⟨a.rev.val, _⟩ : Fin t).rev).1 = x
            rw [heq]; exact hxa
      · rcases mem_outsider_cases hxT with hD | hU | hN
        · exact Or.inl ⟨⟨.inl ⟨x, hD⟩⟩, rfl⟩
        · exact Or.inr (Or.inr ⟨⟨.inl (OrderDual.toDual ⟨x, hU⟩)⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨.inl ⟨x, hN⟩⟩, rfl⟩)
    let invB : LBlock × MBlock × RBlock →
        {L : OrdSet // leftExc L = ℓ ∧ rightExc L = q} := fun ⟨⟨eL, heL⟩, eM, ⟨eR, heR⟩⟩ =>
      let f := invFVal eL eM eR
      have hfL := hf_L eL eM eR
      have hfM := hf_M eL eM eR
      have hfR := hf_R eL eM eR
      have hfinj : Function.Injective f := by
        intro x y hxy
        have hval := congrArg Fin.val hxy
        rcases hdecomp x with ⟨ax, rfl⟩ | ⟨bx, rfl⟩ | ⟨cx, rfl⟩ <;>
          rcases hdecomp y with ⟨ay, rfl⟩ | ⟨by_, rfl⟩ | ⟨cy, rfl⟩
        · rw [hfL, hfL] at hval; exact congrArg mapL (eL.1.injective (Fin.ext hval))
        · rw [hfL, hfM] at hval; have := (eL.1 ax).isLt; omega
        · rw [hfL, hfR] at hval; have := (eL.1 ax).isLt; have := (eR.1 cy).isLt; omega
        · rw [hfM, hfL] at hval; have := (eL.1 ay).isLt; omega
        · rw [hfM, hfM] at hval
          exact congrArg mapM (eM.1.injective (Fin.ext (by omega)))
        · rw [hfM, hfR] at hval; have := (eM.1 bx).isLt; have := (eR.1 cy).isLt; omega
        · rw [hfR, hfL] at hval; have := (eL.1 ay).isLt; have := (eR.1 cx).isLt; omega
        · rw [hfR, hfM] at hval; have := (eM.1 by_).isLt; have := (eR.1 cx).isLt; omega
        · rw [hfR, hfR] at hval
          have ha := (eR.1 cx).isLt; have hb := (eR.1 cy).isLt
          exact congrArg mapR (eR.1.injective (Fin.ext (by omega)))
      have hf_mono : StrictMono f := by
        intro x y hxy
        change (f x).val < (f y).val
        rcases hdecomp x with ⟨ax, rfl⟩ | ⟨bx, rfl⟩ | ⟨cx, rfl⟩ <;>
          rcases hdecomp y with ⟨ay, rfl⟩ | ⟨by_, rfl⟩ | ⟨cy, rfl⟩
        · rw [hfL, hfL]
          rcases ax with ⟨dx | jx⟩ <;> rcases ay with ⟨dy | jy⟩
          · exact eL.2 (show (⟨.inl dx⟩ : PrefixPoset D cL hcL_const ℓ.val) < ⟨.inl dy⟩ from hxy)
          · have hno : jy.val ∉ cL dx := by
              intro hmem
              simp only [cL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              obtain ⟨b, hb, hbj⟩ := hmem
              have : b = ⟨jy.val, by have := jy.isLt; have := ℓ.isLt; omega⟩ := Fin.ext hbj
              rw [this] at hb
              exact (mem_omissionSet.1 hb).2.1 hxy.le
            exact eL.2 (show (⟨.inl dx⟩ : PrefixPoset D cL hcL_const ℓ.val) < ⟨.inr jy⟩ from
              ⟨jy.val, le_rfl, hno⟩)
          · exfalso
            have hT1 : (σ ⟨jx.val, by have := jx.isLt; have := ℓ.isLt; omega⟩).1 ∈ T := (σ _).2
            obtain ⟨_, t2, ht2, hd2⟩ := mem_lowerDist.1 dy.2
            exact hT.not_le hT1 ht2 (hxy.trans hd2).ne (hxy.trans hd2).le
          · exfalso
            exact hT.not_le (σ _).2 (σ _).2 hxy.ne hxy.le
        · rw [hfL, hfM]; have := (eL.1 ax).isLt; omega
        · rw [hfL, hfR]; have := (eL.1 ax).isLt; have := (eR.1 cy).isLt; omega
        · exfalso
          rcases bx with ⟨nx | jx⟩ <;> rcases ay with ⟨dy | jy⟩
          · exact not_le_of_mem_neutral_lowerDist nx.2 dy.2 hxy.le
          · exact ((mem_neutral.1 nx.2).2 _ (σ _).2).1 hxy.le
          · obtain ⟨_, t2, ht2, hd2⟩ := mem_lowerDist.1 dy.2
            exact hT.not_le (σ _).2 ht2 (hxy.trans hd2).ne (hxy.trans hd2).le
          · exact hT.not_le (σ _).2 (σ _).2 hxy.ne hxy.le
        · rw [hfM, hfM]
          rcases bx with ⟨nx | jx⟩ <;> rcases by_ with ⟨ny | jy⟩
          · have hlt : (eM.1 ⟨.inl nx⟩).val < (eM.1 ⟨.inl ny⟩).val :=
              eM.2 (show (⟨.inl nx⟩ : SumDisjoint N (Fin (t - ℓ.val - q.val))) < ⟨.inl ny⟩ from hxy)
            omega
          · exfalso; exact ((mem_neutral.1 nx.2).2 _ (σ _).2).1 hxy.le
          · exfalso; exact ((mem_neutral.1 ny.2).2 _ (σ _).2).2 hxy.le
          · exfalso; exact hT.not_le (σ _).2 (σ _).2 hxy.ne hxy.le
        · rw [hfM, hfR]; have := (eM.1 bx).isLt; have := (eR.1 cy).isLt; omega
        · exfalso
          rcases cx with ⟨ux | jx⟩ <;> rcases ay with ⟨dy | jy⟩
          · exact not_le_of_mem_upperDist_lowerDist hT (OrderDual.ofDual ux).2 dy.2 hxy.le
          · obtain ⟨_, t2, ht2, hu2⟩ := mem_upperDist.1 (OrderDual.ofDual ux).2
            exact hT.not_le ht2 (σ _).2 (hu2.trans hxy).ne (hu2.trans hxy).le
          · obtain ⟨_, t2, ht2, hd2⟩ := mem_lowerDist.1 dy.2
            exact hT.not_le (σ _).2 ht2 (hxy.trans hd2).ne (hxy.trans hd2).le
          · exact hT.not_le (σ _).2 (σ _).2 hxy.ne hxy.le
        · exfalso
          rcases cx with ⟨ux | jx⟩ <;> rcases by_ with ⟨ny | jy⟩
          · exact not_le_of_mem_upperDist_neutral (OrderDual.ofDual ux).2 ny.2 hxy.le
          · obtain ⟨_, t2, ht2, hu2⟩ := mem_upperDist.1 (OrderDual.ofDual ux).2
            exact hT.not_le ht2 (σ _).2 (hu2.trans hxy).ne (hu2.trans hxy).le
          · exact ((mem_neutral.1 ny.2).2 _ (σ _).2).2 hxy.le
          · exact hT.not_le (σ _).2 (σ _).2 hxy.ne hxy.le
        · rw [hfR, hfR]
          have h1 := (eR.1 cx).isLt; have h2 := (eR.1 cy).isLt
          suffices hlt : (eR.1 cy).val < (eR.1 cx).val by omega
          rcases cx with ⟨ux | jx⟩ <;> rcases cy with ⟨uy | jy⟩
          · exact eR.2 (show (⟨.inl uy⟩ : PrefixPoset Uᵒᵈ cU hcU_const q.val) < ⟨.inl ux⟩ from hxy)
          · exfalso
            obtain ⟨_, t2, ht2, hu2⟩ := mem_upperDist.1 (OrderDual.ofDual ux).2
            exact hT.not_le ht2 (σ _).2 (hu2.trans hxy).ne (hu2.trans hxy).le
          · have hno : jx.val ∉ cU uy := by
              intro hmem
              simp only [cU, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              obtain ⟨b, hb, hbj⟩ := hmem
              have : b = ⟨jx.val, by have := jx.isLt; have := q.isLt; omega⟩ := Fin.ext hbj
              rw [this] at hb
              exact (mem_omissionSet.1 hb).2.2 hxy.le
            exact eR.2 (show (⟨.inl uy⟩ : PrefixPoset Uᵒᵈ cU hcU_const q.val) < ⟨.inr jx⟩ from
              ⟨jx.val, le_rfl, hno⟩)
          · exfalso; exact hT.not_le (σ _).2 (σ _).2 hxy.ne hxy.le
      let L0 : LinExt α :=
        ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp⟩),
          hf_mono⟩
      have hL0_ord : ∀ a b : Fin t, a < b → L0.Before (σ a).1 (σ b).1 := by
        intro a b hab
        change (f (σ a).1).val < (f (σ b).1).val
        have hpos : ∀ x : Fin t,
            (∀ h1 : x.val < ℓ.val, (f (σ x).1).val = (eL.1 ⟨.inr ⟨x.val, h1⟩⟩).val) ∧
            (∀ h1 : ¬ x.val < ℓ.val, ∀ h2 : x.val < t - q.val,
              (f (σ x).1).val = nL + (eM.1 ⟨.inr ⟨x.val - ℓ.val, by omega⟩⟩).val) ∧
            (∀ h2 : ¬ x.val < t - q.val,
              (f (σ x).1).val = Fintype.card α - 1 -
                (eR.1 ⟨.inr ⟨x.rev.val, by simp; have := x.isLt; omega⟩⟩).val) := by
          intro x
          refine ⟨fun h1 => hfL ⟨.inr ⟨x.val, h1⟩⟩, fun h1 h2 => ?_, fun h2 => ?_⟩
          · have h := hfM ⟨.inr ⟨x.val - ℓ.val, by omega⟩⟩
            have heq : (⟨ℓ.val + (x.val - ℓ.val), by have := x.isLt; omega⟩ : Fin t) = x :=
              Fin.ext (by dsimp only; omega)
            have hmap : mapM ⟨.inr ⟨x.val - ℓ.val, by omega⟩⟩ = (σ x).1 := by
              change (σ ⟨ℓ.val + (x.val - ℓ.val), _⟩).1 = (σ x).1; rw [heq]
            rwa [hmap] at h
          · have h := hfR ⟨.inr ⟨x.rev.val, by simp; have := x.isLt; omega⟩⟩
            have heq : (⟨x.rev.val, by simp; have := x.isLt; omega⟩ : Fin t).rev = x := by
              apply Fin.ext; simp; have := x.isLt; omega
            have hmap : mapR ⟨.inr ⟨x.rev.val, by simp; have := x.isLt; omega⟩⟩ = (σ x).1 := by
              change (σ (⟨x.rev.val, _⟩ : Fin t).rev).1 = (σ x).1; rw [heq]
            rwa [hmap] at h
        by_cases ha1 : a.val < ℓ.val
        · rw [(hpos a).1 ha1]
          by_cases hb1 : b.val < ℓ.val
          · rw [(hpos b).1 hb1]
            exact eL.2 (show (⟨.inr ⟨a.val, ha1⟩⟩ : PrefixPoset D cL hcL_const ℓ.val) <
              ⟨.inr ⟨b.val, hb1⟩⟩ from hab)
          · by_cases hb2 : b.val < t - q.val
            · rw [(hpos b).2.1 hb1 hb2]
              have hltL : (eL.1 ⟨.inr ⟨a.val, ha1⟩⟩).val < nL := (eL.1 _).isLt
              omega
            · rw [(hpos b).2.2 hb2]
              have hltL : (eL.1 ⟨.inr ⟨a.val, ha1⟩⟩).val < nL := (eL.1 _).isLt
              have hltR : (eR.1 ⟨.inr ⟨b.rev.val, by simp; have := b.isLt; omega⟩⟩).val < nR :=
                (eR.1 _).isLt
              omega
        · by_cases ha2 : a.val < t - q.val
          · rw [(hpos a).2.1 ha1 ha2]
            have hb1 : ¬ b.val < ℓ.val := by change a.val < b.val at hab; omega
            by_cases hb2 : b.val < t - q.val
            · rw [(hpos b).2.1 hb1 hb2]
              have hlt : (eM.1 ⟨.inr ⟨a.val - ℓ.val, by omega⟩⟩).val <
                  (eM.1 ⟨.inr ⟨b.val - ℓ.val, by omega⟩⟩).val :=
                eM.2 (show (⟨.inr ⟨a.val - ℓ.val, _⟩⟩ : SumDisjoint N (Fin (t - ℓ.val - q.val))) <
                  ⟨.inr ⟨b.val - ℓ.val, _⟩⟩ from by change a.val - ℓ.val < b.val - ℓ.val; omega)
              omega
            · rw [(hpos b).2.2 hb2]
              have hltM : (eM.1 ⟨.inr ⟨a.val - ℓ.val, by omega⟩⟩).val < nM := (eM.1 _).isLt
              have hltR : (eR.1 ⟨.inr ⟨b.rev.val, by simp; have := b.isLt; omega⟩⟩).val < nR :=
                (eR.1 _).isLt
              omega
          · rw [(hpos a).2.2 ha2]
            have hb2 : ¬ b.val < t - q.val := by change a.val < b.val at hab; omega
            rw [(hpos b).2.2 hb2]
            have h1 : (eR.1 ⟨.inr ⟨a.rev.val, by simp; have := a.isLt; omega⟩⟩).val < nR :=
              (eR.1 _).isLt
            have h2 : (eR.1 ⟨.inr ⟨b.rev.val, by simp; have := b.isLt; omega⟩⟩).val < nR :=
              (eR.1 _).isLt
            have hlt : (eR.1 ⟨.inr ⟨b.rev.val, by simp; have := b.isLt; omega⟩⟩).val <
                (eR.1 ⟨.inr ⟨a.rev.val, by simp; have := a.isLt; omega⟩⟩).val :=
              eR.2 (show (⟨.inr ⟨b.rev.val, _⟩⟩ : PrefixPoset Uᵒᵈ cU hcU_const q.val) <
                ⟨.inr ⟨a.rev.val, _⟩⟩ from Fin.rev_lt_rev.2 hab)
            omega
      let L_ord : OrdSet := ⟨L0, hL0_ord⟩
      have hℓ_eq : leftExc L_ord = ℓ := by
        apply Fin.ext
        have hflt : (Finset.univ.filter fun a : Fin t => ∃ d : D, L0.Before (σ a).1 d.1) =
            Finset.Iio (⟨ℓ.val, by have := ℓ.isLt; omega⟩ : Fin t) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
          constructor
          · rintro ⟨d, hd⟩
            by_contra hge; push Not at hge
            have hd_lt : (f d.1).val < nL := by
              have h := hfL ⟨.inl d⟩; dsimp only [mapL] at h
              change (invFVal eL eM eR d.1).val < nL
              rw [h]; exact (eL.1 ⟨.inl d⟩).isLt
            have ha_ge : nL ≤ (f (σ a).1).val := by
              change nL ≤ (invFVal eL eM eR (σ a).1).val
              by_cases ha2 : a.val < t - q.val
              · have h := hfM ⟨.inr ⟨a.val - ℓ.val, by omega⟩⟩
                have heq : (⟨ℓ.val + (a.val - ℓ.val), by have := a.isLt; omega⟩ : Fin t) = a :=
                  Fin.ext (by dsimp only; omega)
                have hmap : mapM ⟨.inr ⟨a.val - ℓ.val, by omega⟩⟩ = (σ a).1 := by
                  change (σ ⟨ℓ.val + (a.val - ℓ.val), _⟩).1 = (σ a).1; rw [heq]
                rw [hmap] at h; omega
              · have h := hfR ⟨.inr ⟨a.rev.val, by simp; have := a.isLt; omega⟩⟩
                have heq : (⟨a.rev.val, by simp; have := a.isLt; omega⟩ : Fin t).rev = a := by
                  apply Fin.ext; simp; have := a.isLt; omega
                have hmap : mapR ⟨.inr ⟨a.rev.val, by simp; have := a.isLt; omega⟩⟩ = (σ a).1 := by
                  change (σ (⟨a.rev.val, _⟩ : Fin t).rev).1 = (σ a).1; rw [heq]
                rw [hmap] at h
                have hltR : (eR.1 ⟨.inr ⟨a.rev.val, by simp; have := a.isLt; omega⟩⟩).val < nR :=
                  (eR.1 _).isLt
                omega
            change (f (σ a).1).val < (f d.1).val at hd; omega
          · intro hlt
            obtain ⟨d, hd⟩ := heL (by omega)
            refine ⟨d, ?_⟩
            change (f (σ a).1).val < (f d.1).val
            have hL1 := hfL ⟨.inr ⟨a.val, hlt⟩⟩
            have hL2 := hfL ⟨.inl d⟩
            dsimp only [mapL] at hL1 hL2
            rw [hL1, hL2]
            by_cases ha_last : a.val = ℓ.val - 1
            · rw [show (⟨a.val, hlt⟩ : Fin ℓ.val) = ⟨ℓ.val - 1, by omega⟩ from Fin.ext ha_last]
              exact hd
            · exact lt_trans (eL.2 (show (⟨.inr ⟨a.val, hlt⟩⟩ : PrefixPoset D cL hcL_const ℓ.val) <
                ⟨.inr ⟨ℓ.val - 1, by omega⟩⟩ from by change a.val < ℓ.val - 1; omega)) hd
        change (Finset.univ.filter fun a : Fin t => ∃ d : D, L0.Before (σ a).1 d.1).card = ℓ.val
        rw [hflt, Fin.card_Iio]
      have hq_eq : rightExc L_ord = q := by
        apply Fin.ext
        have hflt : (Finset.univ.filter fun a : Fin t => ∃ u : U, L0.Before u.1 (σ a.rev).1) =
            Finset.Iio (⟨q.val, by have := q.isLt; omega⟩ : Fin t) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
          constructor
          · rintro ⟨u, hu⟩
            by_contra hge; push Not at hge
            have hu_ge : nL + nM ≤ (f u.1).val := by
              have h := hfR ⟨.inl (OrderDual.toDual u)⟩
              have hmap : mapR ⟨.inl (OrderDual.toDual u)⟩ = u.1 := rfl
              rw [hmap] at h
              change nL + nM ≤ (invFVal eL eM eR u.1).val
              rw [h]
              have hltR : (eR.1 ⟨.inl (OrderDual.toDual u)⟩).val < nR := (eR.1 _).isLt
              omega
            have ha_lt : (f (σ a.rev).1).val < nL + nM := by
              change (invFVal eL eM eR (σ a.rev).1).val < nL + nM
              have hrev_lt : a.rev.val < t - q.val := by simp; have := a.isLt; omega
              by_cases ha1 : a.rev.val < ℓ.val
              · have h := hfL ⟨.inr ⟨a.rev.val, ha1⟩⟩
                dsimp only [mapL] at h; rw [h]
                have hltL : (eL.1 ⟨.inr ⟨a.rev.val, ha1⟩⟩).val < nL := (eL.1 _).isLt
                omega
              · have h := hfM ⟨.inr ⟨a.rev.val - ℓ.val, by omega⟩⟩
                have heq : (⟨ℓ.val + (a.rev.val - ℓ.val), by have := a.rev.isLt; omega⟩ : Fin t) =
                    a.rev := Fin.ext (by dsimp only; omega)
                have hmap : mapM ⟨.inr ⟨a.rev.val - ℓ.val, by omega⟩⟩ = (σ a.rev).1 := by
                  change (σ ⟨ℓ.val + (a.rev.val - ℓ.val), _⟩).1 = (σ a.rev).1; rw [heq]
                rw [hmap] at h
                have hltM : (eM.1 ⟨.inr ⟨a.rev.val - ℓ.val, by omega⟩⟩).val < nM := (eM.1 _).isLt
                omega
            change (f u.1).val < (f (σ a.rev).1).val at hu; omega
          · intro hlt
            obtain ⟨u, hu⟩ := heR (by omega)
            refine ⟨OrderDual.ofDual u, ?_⟩
            change (f (OrderDual.ofDual u).1).val < (f (σ a.rev).1).val
            have hR1 := hfR ⟨.inl u⟩
            have hR2 := hfR ⟨.inr ⟨a.val, hlt⟩⟩
            dsimp only [mapR] at hR1 hR2
            rw [hR1, hR2]
            have h1 := (eR.1 ⟨.inl u⟩).isLt; have h2 := (eR.1 ⟨.inr ⟨a.val, hlt⟩⟩).isLt
            suffices hltR : (eR.1 ⟨.inr ⟨a.val, hlt⟩⟩).val < (eR.1 ⟨.inl u⟩).val by omega
            by_cases ha_last : a.val = q.val - 1
            · rw [show (⟨a.val, hlt⟩ : Fin q.val) = ⟨q.val - 1, by omega⟩ from Fin.ext ha_last]
              exact hu
            · exact lt_trans
                (eR.2 (show (⟨.inr ⟨a.val, hlt⟩⟩ : PrefixPoset Uᵒᵈ cU hcU_const q.val) <
                ⟨.inr ⟨q.val - 1, by omega⟩⟩ from by change a.val < q.val - 1; omega)) hu
        change (Finset.univ.filter fun a : Fin t => ∃ u : U, L0.Before u.1 (σ a.rev).1).card = q.val
        rw [hflt, Fin.card_Iio]
      ⟨L_ord, hℓ_eq, hq_eq⟩
    have hbij : Nat.card {L : OrdSet // leftExc L = ℓ ∧ rightExc L = q} =
        Nat.card (LBlock × MBlock × RBlock) := by
      refine Nat.card_congr
        { toFun := toB
          invFun := invB
          left_inv := fun L => by
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Equiv.ext
            intro x; apply Fin.ext
            have hrg := hblock_ranges L
            rcases hdecomp x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨c, rfl⟩
            · exact hf_L (toB L).1.1 (toB L).2.1 (toB L).2.2.1 a
            · have h := hf_M (toB L).1.1 (toB L).2.1 (toB L).2.2.1 b
              have hge := (hrg.2.1 b).1
              change (invFVal (toB L).1.1 (toB L).2.1 (toB L).2.2.1 (mapM b)).val = _
              rw [h]
              change nL + ((L.1.1.1 (mapM b)).val - nL) = (L.1.1.1 (mapM b)).val
              omega
            · have h := hf_R (toB L).1.1 (toB L).2.1 (toB L).2.2.1 c
              have hlt := (L.1.1.1 (mapR c)).isLt
              change (invFVal (toB L).1.1 (toB L).2.1 (toB L).2.2.1 (mapR c)).val = _
              rw [h]
              change Fintype.card α - 1 - (Fintype.card α - 1 - (L.1.1.1 (mapR c)).val) =
                (L.1.1.1 (mapR c)).val
              omega
          right_inv := fun ⟨⟨eL, heL⟩, eM, ⟨eR, heR⟩⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
              exact hf_L eL eM eR a
            · apply Subtype.ext; apply Equiv.ext; intro b; apply Fin.ext
              have h := hf_M eL eM eR b
              change (invFVal eL eM eR (mapM b)).val - nL = (eM.1 b).val
              rw [h]; omega
            · apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro c; apply Fin.ext
              have h := hf_R eL eM eR c
              have hlt := (eR.1 c).isLt
              change Fintype.card α - 1 - (invFVal eL eM eR (mapR c)).val = (eR.1 c).val
              rw [h]; omega }
    rw [hbij, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
        hLBlock_card, hMBlock_card, hRBlock_card]
    ring
  have hsum_nat : wordCount T σ =
      ∑ ℓ : Fin (p + 1), ∑ q : Fin (r + 1),
        Nat.card {L : OrdSet // leftExc L = ℓ ∧ rightExc L = q} := by
    let eSig : OrdSet ≃ Σ ℓ : Fin (p + 1), Σ q : Fin (r + 1),
        {L : OrdSet // leftExc L = ℓ ∧ rightExc L = q} :=
      { toFun := fun L => ⟨leftExc L, rightExc L, ⟨L, rfl, rfl⟩⟩
        invFun := fun s => s.2.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨ℓ, q, ⟨L, h1, h2⟩⟩ => by subst h1; subst h2; rfl }
    unfold wordCount
    rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun q _ => Nat.card_eq_fintype_card.symm
  rw [hsum_nat, Nat.cast_sum]
  simp_rw [Nat.cast_sum, hslice_card]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Abel summation by parts: for any sequence `c : ℕ → ℝ` and `F : ℕ → ℝ` with `F 0 = 1`,
`∑_{k=0}^p c k * (F_exact k) = c p * F p + ∑_{k=0}^{p-1} (c k - c (k + 1)) * F k`. -/
private lemma abel_summation_by_parts (c F : ℕ → ℝ) (hF0 : F 0 = 1) (p : ℕ) :
    let dF : ℕ → ℝ := fun k => match k with | 0 => 1 | r + 1 => F (r + 1) - F r
    (∑ k : Fin (p + 1), c k.val * dF k.val) =
      c p * F p + ∑ k : Fin p, (c k.val - c (k.val + 1)) * F k.val := by
  intro dF
  induction p with
  | zero => simp [dF, hF0]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, dF]
    ring

/-- **Arbitrary-Cap Hammock Swap-Ratio Monotonicity**: if `σ, σ' : Fin T.card ≃ T` satisfy
`hammockLowerFactor T σ' k ≤ ρL * hammockLowerFactor T σ k` for all `k ≤ p` and
`hammockUpperFactor T σ' k ≤ ρR * hammockUpperFactor T σ k` for all `k ≤ r`, then
`wordCount T σ' ≤ ρL * ρR * wordCount T σ`. -/
theorem hammock_swap_ratio_le {T : Finset α} {p r : ℕ} (hH : IsHammock T p r)
    (σ σ' : Fin T.card ≃ T) {ρL ρR : ℝ} (hρL : 0 ≤ ρL) (_hρR : 0 ≤ ρR)
    (hL : ∀ k ≤ p, hammockLowerFactor T σ' k ≤ ρL * hammockLowerFactor T σ k)
    (hR : ∀ k ≤ r, hammockUpperFactor T σ' k ≤ ρR * hammockUpperFactor T σ k) :
    (wordCount T σ' : ℝ) ≤ ρL * ρR * (wordCount T σ : ℝ) := by
  rw [hammock_word_count_eq hH σ', hammock_word_count_eq hH σ]
  have hpref_nn : 0 ≤ (Nat.card (LinExt {x : α // x ∈ lowerDist T}) : ℝ) *
      (Nat.card (LinExt {x : α // x ∈ neutral T}) : ℝ) *
      (Nat.card (LinExt {x : α // x ∈ upperDist T}) : ℝ) := by positivity
  suffices hsum :
      (∑ ℓ : Fin (p + 1), ∑ q : Fin (r + 1),
        (Nat.choose ((neutral T).card + T.card - ℓ.val - q.val)
          (T.card - ℓ.val - q.val) : ℝ) *
        hammockLowerExact T σ' ℓ.val * hammockUpperExact T σ' q.val) ≤
      ρL * ρR *
      (∑ ℓ : Fin (p + 1), ∑ q : Fin (r + 1),
        (Nat.choose ((neutral T).card + T.card - ℓ.val - q.val)
          (T.card - ℓ.val - q.val) : ℝ) *
        hammockLowerExact T σ ℓ.val * hammockUpperExact T σ q.val) by
    have := mul_le_mul_of_nonneg_left hsum hpref_nn
    linarith
  have hch_anti : ∀ (g s : ℕ), Nat.choose (g + s) s ≤ Nat.choose (g + (s + 1)) (s + 1) := by
    intro g s
    rw [show g + (s + 1) = (g + s) + 1 by omega, Nat.choose_succ_succ]
    omega
  have hpr : p + r < T.card := hH.2.2.1
  have hU_nn : ∀ (τ : Fin T.card ≃ T) (k : ℕ), k ≤ r → 0 ≤ hammockUpperExact T τ k := by
    intro τ k _
    cases k with
    | zero => simp [hammockUpperExact]
    | succ j =>
      dsimp only [hammockUpperExact, hammockUpperFactor]
      rw [Fin.prod_univ_castSucc]
      have hprod_nn : 0 ≤ ∏ i : Fin j, (((upperDist T).card + i.val + 1 : ℕ) : ℝ) /
          (((upperDist T).card + i.val + 1 -
            ((upperDist T).filter fun u =>
              ∀ a : Fin T.card, a.val < i.val + 1 → (τ a.rev).1 ∈ omissionSet T u).card : ℕ) : ℝ) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hge1 : 1 ≤ (((upperDist T).card + j + 1 : ℕ) : ℝ) /
          (((upperDist T).card + j + 1 -
            ((upperDist T).filter fun u =>
              ∀ a : Fin T.card, a.val < j + 1 → (τ a.rev).1 ∈ omissionSet T u).card : ℕ) : ℝ) := by
        have hm_le : ((upperDist T).filter fun u =>
            ∀ a : Fin T.card, a.val < j + 1 → (τ a.rev).1 ∈ omissionSet T u).card ≤
            (upperDist T).card := Finset.card_filter_le _ _
        have hden_pos : (0 : ℝ) < (((upperDist T).card + j + 1 -
            ((upperDist T).filter fun u =>
              ∀ a : Fin T.card, a.val < j + 1 → (τ a.rev).1 ∈ omissionSet T u).card : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < (upperDist T).card + j + 1 - _ by omega)
        rw [one_le_div hden_pos]
        exact_mod_cast (show (upperDist T).card + j + 1 - _ ≤ (upperDist T).card + j + 1 by omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith
  have hL_nn : ∀ (τ : Fin T.card ≃ T) (k : ℕ), k ≤ p → 0 ≤ hammockLowerExact T τ k := by
    intro τ k _
    cases k with
    | zero => simp [hammockLowerExact]
    | succ j =>
      dsimp only [hammockLowerExact, hammockLowerFactor]
      rw [Fin.prod_univ_castSucc]
      have hprod_nn : 0 ≤ ∏ i : Fin j, (((lowerDist T).card + i.val + 1 : ℕ) : ℝ) /
          (((lowerDist T).card + i.val + 1 -
            ((lowerDist T).filter fun d =>
              ∀ a : Fin T.card, a.val < i.val + 1 → (τ a).1 ∈ omissionSet T d).card : ℕ) : ℝ) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hge1 : 1 ≤ (((lowerDist T).card + j + 1 : ℕ) : ℝ) /
          (((lowerDist T).card + j + 1 -
            ((lowerDist T).filter fun d =>
              ∀ a : Fin T.card, a.val < j + 1 → (τ a).1 ∈ omissionSet T d).card : ℕ) : ℝ) := by
        have hm_le : ((lowerDist T).filter fun d =>
            ∀ a : Fin T.card, a.val < j + 1 → (τ a).1 ∈ omissionSet T d).card ≤
            (lowerDist T).card := Finset.card_filter_le _ _
        have hden_pos : (0 : ℝ) < (((lowerDist T).card + j + 1 -
            ((lowerDist T).filter fun d =>
              ∀ a : Fin T.card, a.val < j + 1 → (τ a).1 ∈ omissionSet T d).card : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < (lowerDist T).card + j + 1 - _ by omega)
        rw [one_le_div hden_pos]
        exact_mod_cast (show (lowerDist T).card + j + 1 - _ ≤ (lowerDist T).card + j + 1 by omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith
  have hstep1 :
      (∑ ℓ : Fin (p + 1), ∑ q : Fin (r + 1),
        (Nat.choose ((neutral T).card + T.card - ℓ.val - q.val)
          (T.card - ℓ.val - q.val) : ℝ) *
        hammockLowerExact T σ' ℓ.val * hammockUpperExact T σ' q.val) ≤
      ρL *
      (∑ ℓ : Fin (p + 1), ∑ q : Fin (r + 1),
        (Nat.choose ((neutral T).card + T.card - ℓ.val - q.val)
          (T.card - ℓ.val - q.val) : ℝ) *
        hammockLowerExact T σ ℓ.val * hammockUpperExact T σ' q.val) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    let c (k : ℕ) : ℝ :=
      (Nat.choose ((neutral T).card + T.card - k - q.val) (T.card - k - q.val) : ℝ)
    have hfactor : ∀ τ : Fin T.card ≃ T,
        (∑ ℓ : Fin (p + 1), c ℓ.val * hammockLowerExact T τ ℓ.val * hammockUpperExact T σ' q.val) =
        hammockUpperExact T σ' q.val * (∑ ℓ : Fin (p + 1), c ℓ.val * hammockLowerExact T τ ℓ.val) :=
      fun τ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hfactor σ', hfactor σ, ← mul_assoc, mul_comm ρL, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hU_nn σ' q.val (by omega))
    have hA1 := abel_summation_by_parts c (hammockLowerFactor T σ') (hammockLowerFactor_zero T σ') p
    have hA2 := abel_summation_by_parts c (hammockLowerFactor T σ) (hammockLowerFactor_zero T σ) p
    have hdF : ∀ τ : Fin T.card ≃ T, ∀ k : ℕ,
        (match k with
          | 0 => 1
          | j + 1 => hammockLowerFactor T τ (j + 1) - hammockLowerFactor T τ j) =
        hammockLowerExact T τ k := fun τ k => by cases k <;> rfl
    simp_rw [hdF] at hA1 hA2
    rw [hA1, hA2, mul_add, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
    · have hc_nn : 0 ≤ c p := by dsimp only [c]; positivity
      have := mul_le_mul_of_nonneg_left (hL p le_rfl) hc_nn; linarith
    · have hdiff_nn : 0 ≤ c k.val - c (k.val + 1) := by
        dsimp only [c]
        have hle := hch_anti (neutral T).card (T.card - (k.val + 1) - q.val)
        have h1 : (neutral T).card + (T.card - (k.val + 1) - q.val) =
            (neutral T).card + T.card - (k.val + 1) - q.val := by
          have := k.isLt; have := q.isLt; omega
        have h2 : T.card - (k.val + 1) - q.val + 1 = T.card - k.val - q.val := by
          have := k.isLt; have := q.isLt; omega
        have h3 : (neutral T).card + (T.card - (k.val + 1) - q.val + 1) =
            (neutral T).card + T.card - k.val - q.val := by have := k.isLt; have := q.isLt; omega
        rw [h1, h3, h2] at hle
        have hleR : (Nat.choose ((neutral T).card + T.card - (k.val + 1) - q.val)
            (T.card - (k.val + 1) - q.val) : ℝ) ≤
            (Nat.choose ((neutral T).card + T.card - k.val - q.val)
              (T.card - k.val - q.val) : ℝ) := by exact_mod_cast hle
        linarith
      have := mul_le_mul_of_nonneg_left (hL k.val (by omega)) hdiff_nn; linarith
  have hstep2 :
      (∑ ℓ : Fin (p + 1), ∑ q : Fin (r + 1),
        (Nat.choose ((neutral T).card + T.card - ℓ.val - q.val)
          (T.card - ℓ.val - q.val) : ℝ) *
        hammockLowerExact T σ ℓ.val * hammockUpperExact T σ' q.val) ≤
      ρR *
      (∑ ℓ : Fin (p + 1), ∑ q : Fin (r + 1),
        (Nat.choose ((neutral T).card + T.card - ℓ.val - q.val)
          (T.card - ℓ.val - q.val) : ℝ) *
        hammockLowerExact T σ ℓ.val * hammockUpperExact T σ q.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    let c (k : ℕ) : ℝ :=
      (Nat.choose ((neutral T).card + T.card - ℓ.val - k) (T.card - ℓ.val - k) : ℝ)
    have hfactor : ∀ τ : Fin T.card ≃ T,
        (∑ q : Fin (r + 1), c q.val * hammockLowerExact T σ ℓ.val * hammockUpperExact T τ q.val) =
        hammockLowerExact T σ ℓ.val * (∑ q : Fin (r + 1), c q.val * hammockUpperExact T τ q.val) :=
      fun τ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hfactor σ', hfactor σ, ← mul_assoc, mul_comm ρR, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hL_nn σ ℓ.val (by omega))
    have hB1 := abel_summation_by_parts c (hammockUpperFactor T σ') (hammockUpperFactor_zero T σ') r
    have hB2 := abel_summation_by_parts c (hammockUpperFactor T σ) (hammockUpperFactor_zero T σ) r
    have hdF : ∀ τ : Fin T.card ≃ T, ∀ k : ℕ,
        (match k with
          | 0 => 1
          | j + 1 => hammockUpperFactor T τ (j + 1) - hammockUpperFactor T τ j) =
        hammockUpperExact T τ k := fun τ k => by cases k <;> rfl
    simp_rw [hdF] at hB1 hB2
    rw [hB1, hB2, mul_add, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
    · have hc_nn : 0 ≤ c r := by dsimp only [c]; positivity
      have := mul_le_mul_of_nonneg_left (hR r le_rfl) hc_nn; linarith
    · have hdiff_nn : 0 ≤ c k.val - c (k.val + 1) := by
        dsimp only [c]
        have hle := hch_anti (neutral T).card (T.card - ℓ.val - (k.val + 1))
        have h1 : (neutral T).card + (T.card - ℓ.val - (k.val + 1)) =
            (neutral T).card + T.card - ℓ.val - (k.val + 1) := by
          have := k.isLt; have := ℓ.isLt; omega
        have h2 : T.card - ℓ.val - (k.val + 1) + 1 = T.card - ℓ.val - k.val := by
          have := k.isLt; have := ℓ.isLt; omega
        have h3 : (neutral T).card + (T.card - ℓ.val - (k.val + 1) + 1) =
            (neutral T).card + T.card - ℓ.val - k.val := by have := k.isLt; have := ℓ.isLt; omega
        rw [h1, h3, h2] at hle
        have hleR : (Nat.choose ((neutral T).card + T.card - ℓ.val - (k.val + 1))
            (T.card - ℓ.val - (k.val + 1)) : ℝ) ≤
            (Nat.choose ((neutral T).card + T.card - ℓ.val - k.val)
              (T.card - ℓ.val - k.val) : ℝ) := by exact_mod_cast hle
        linarith
      have := mul_le_mul_of_nonneg_left (hR k.val (by omega)) hdiff_nn; linarith
  have hcomb := hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hρL)
  linarith

end HammockDecomposition

section RegularHammockMargins

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Pairing linear extensions via swapping two elements `x, y ∈ T`: if swapping `x` and `y` in
every `T`-ordering changes `wordCount` by a factor at most `ρ` (in both directions), then
`1 / (1 + ρ) ≤ P[x ≺ y]` and `1 / (1 + ρ) ≤ P[y ≺ x]`. -/
theorem margin_of_swap_wordCount_ratio {T : Finset α} {x y : α}
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) {ρ : ℝ} (hρ : 0 < ρ)
    (hratio : ∀ σ : Fin T.card ≃ T,
      let sw : Equiv.Perm T := Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩
      (wordCount T (σ.trans sw) : ℝ) ≤ ρ * (wordCount T σ : ℝ)) :
    HasBalanceMargin T (1 / (1 + ρ)) := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
  let hasOrd (σ : Fin T.card ≃ T) (L : LinExt α) : Prop :=
    ∀ a b : Fin T.card, a < b → L.Before (σ a).1 (σ b).1
  have huniq : ∀ L : LinExt α, ∃! σ : Fin T.card ≃ T, hasOrd σ L := by
    intro L
    let key : T → ℕ := fun z => (L.1 z.1).val
    have hinj : Function.Injective key := fun a b h => Subtype.ext (L.1.injective (Fin.ext h))
    let rnk : T ≃ Fin (Fintype.card T) := lowerCountEquiv hinj
    let σ : Fin T.card ≃ T := (finCongr (Fintype.card_coe T).symm).trans rnk.symm
    have hord : hasOrd σ L := by
      intro a b hab
      have hlt : rnk (σ a) < rnk (σ b) := by
        simpa [σ, rnk] using (show finCongr (Fintype.card_coe T).symm a <
          finCongr (Fintype.card_coe T).symm b from hab)
      exact (lowerCountEquiv_lt_iff hinj).1 hlt
    refine ⟨σ, hord, ?_⟩
    intro σ' hord'
    have hcount : ∀ (τ : Fin T.card ≃ T), hasOrd τ L → ∀ z : T,
        (τ.symm z).val = (Finset.univ.filter fun w : T => L.Before w.1 z.1).card := by
      intro τ hτ z
      have heq : Finset.univ.filter (fun w : T => L.Before w.1 z.1) =
          (Finset.Iio (τ.symm z)).map τ.toEmbedding := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_Iio, Equiv.coe_toEmbedding]
        constructor
        · intro hbef
          refine ⟨τ.symm w, ?_, τ.apply_symm_apply w⟩
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · have hzw : z = w := by have := congrArg τ heq; simpa using this
            rw [hzw] at hbef; exact lt_irrefl _ hbef
          · have hwb := hτ _ _ hgt
            rw [τ.apply_symm_apply, τ.apply_symm_apply] at hwb
            exact lt_asymm hbef hwb
        · rintro ⟨c, hc, rfl⟩; simpa using hτ c (τ.symm z) hc
      rw [heq, Finset.card_map, Fin.card_Iio]
    exact Equiv.symm_bijective.1 (by ext z; rw [hcount σ' hord' z, hcount σ hord z])
  have hbef_sum : ∀ (u v : α) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v),
      Nat.card {L : LinExt α // L.Before u v} =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin T.card ≃ T => σ.symm ⟨u, hu⟩ < σ.symm ⟨v, hv⟩),
        wordCount T σ := by
    intro u v hu hv huv
    let eSig : {L : LinExt α // L.Before u v} ≃
        Σ σ : {σ : Fin T.card ≃ T // σ.symm ⟨u, hu⟩ < σ.symm ⟨v, hv⟩},
          {L : LinExt α // hasOrd σ.1 L} :=
      { toFun := fun ⟨L, hL⟩ =>
          let h := huniq L
          let σ := Classical.choose h
          have hσ : hasOrd σ L := (Classical.choose_spec h).1
          have hlt : σ.symm ⟨u, hu⟩ < σ.symm ⟨v, hv⟩ := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hgt
            · exact huv (congrArg Subtype.val (σ.symm.injective heq)).symm
            · have hvu := hσ _ _ hgt
              rw [σ.apply_symm_apply, σ.apply_symm_apply] at hvu
              exact L.before_asymm hL hvu
          ⟨⟨σ, hlt⟩, ⟨L, hσ⟩⟩
        invFun := fun ⟨⟨σ, hlt⟩, ⟨L, hσ⟩⟩ =>
          ⟨L, by have := hσ _ _ hlt; rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨σ, hlt⟩, ⟨L, hσ⟩⟩ => by
          have h := huniq L
          have hσeq : Classical.choose h = σ := ((Classical.choose_spec h).2 σ hσ).symm
          refine Sigma.ext (Subtype.ext hσeq) ?_
          exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hσeq])).2 rfl }
    rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have h1 : (∑ i : {σ : Fin T.card ≃ T // σ.symm ⟨u, hu⟩ < σ.symm ⟨v, hv⟩},
        Fintype.card {L : LinExt α // hasOrd i.1 L}) =
        ∑ i : {σ : Fin T.card ≃ T // σ.symm ⟨u, hu⟩ < σ.symm ⟨v, hv⟩}, wordCount T i.1 :=
      Finset.sum_congr rfl fun i _ => Nat.card_eq_fintype_card.symm
    rw [h1]
    exact (Finset.sum_subtype _ (fun σ => by simp only [Finset.mem_filter, Finset.mem_univ,
      true_and]) (wordCount T)).symm
  have hpair_le : ∀ (u v : α) (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v),
      (∀ σ : Fin T.card ≃ T,
        (wordCount T (σ.trans (Equiv.swap ⟨u, hu⟩ ⟨v, hv⟩)) : ℝ) ≤ ρ * (wordCount T σ : ℝ)) →
      (Nat.card {L : LinExt α // L.Before v u} : ℝ) ≤
        ρ * (Nat.card {L : LinExt α // L.Before u v} : ℝ) := by
    intro u v hu hv huv hrat
    let sw' : Equiv.Perm T := Equiv.swap ⟨u, hu⟩ ⟨v, hv⟩
    rw [hbef_sum v u hv hu huv.symm, hbef_sum u v hu hv huv, Nat.cast_sum, Nat.cast_sum,
        Finset.mul_sum]
    have hsum_eq :
        (∑ τ ∈ Finset.univ.filter (fun τ : Fin T.card ≃ T => τ.symm ⟨v, hv⟩ < τ.symm ⟨u, hu⟩),
          (wordCount T τ : ℝ)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin T.card ≃ T => σ.symm ⟨u, hu⟩ < σ.symm ⟨v, hv⟩),
          (wordCount T (σ.trans sw') : ℝ) := by
      refine (Finset.sum_bij (fun σ _ => σ.trans sw') (fun σ hσ => ?_)
        (fun σ₁ _ σ₂ _ h => ?_) (fun τ hτ => ?_) (fun _ _ => rfl)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simpa [sw'] using hσ
      · ext i; have := congrArg (fun e : Fin T.card ≃ T => e i) h
        exact congrArg Subtype.val (sw'.injective this)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        refine ⟨τ.trans sw', ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [sw'] using hτ
        · ext i; simp [sw']
    rw [hsum_eq]
    exact Finset.sum_le_sum fun σ _ => hrat σ
  have h1 := hpair_le x y hx hy hne hratio
  have h2 := hpair_le y x hy hx hne.symm fun σ => by
    have hsw_comm : Equiv.swap (⟨y, hy⟩ : T) ⟨x, hx⟩ = Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩ :=
      Equiv.swap_comm _ _
    rw [hsw_comm]; exact hratio σ
  have htot_pos : (0 : ℝ) < (Nat.card (LinExt α) : ℝ) := by
    exact_mod_cast card_linExt_pos (α := α)
  have hp1 : prob (fun L : LinExt α => L.Before y x) ≤
      ρ * prob (fun L : LinExt α => L.Before x y) := by
    unfold prob; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 htot_pos.le
  have hp2 : prob (fun L : LinExt α => L.Before x y) ≤
      ρ * prob (fun L : LinExt α => L.Before y x) := by
    unfold prob; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 htot_pos.le
  have hsum := prob_before_add (α := α) hne
  have h1ρ : 0 < 1 + ρ := by linarith
  refine ⟨x, hx, y, hy, hne, ?_, ?_⟩
  · rw [div_le_iff₀ h1ρ]; linarith
  · rw [div_le_iff₀ h1ρ]; linarith

omit [Fintype α] in
/-- Double-counting upper bound on regular omission incidence: if every `d ∈ S` omits at most `2`
elements of `T` and every `t ∈ T` is omitted by exactly `m` elements of `S`, then
`T.card * m ≤ 2 * S.card`. -/
private lemma regular_incidence_le {T S : Finset α} {m : ℕ}
    (hcap : ∀ s ∈ S, (omissionSet T s).card ≤ 2)
    (hreg : ∀ t ∈ T, (S.filter fun s => t ∈ omissionSet T s).card = m) :
    T.card * m ≤ 2 * S.card := by
  have h1 : T.card * m = ∑ t ∈ T, (S.filter fun s => t ∈ omissionSet T s).card := by
    rw [Finset.sum_congr rfl fun t ht => hreg t ht, Finset.sum_const, smul_eq_mul]
  have h2 : (∑ t ∈ T, (S.filter fun s => t ∈ omissionSet T s).card) =
      ∑ s ∈ S, (omissionSet T s).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsub : omissionSet T s ⊆ T := fun t ht => (mem_omissionSet.1 ht).1
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  have h3 : (∑ s ∈ S, (omissionSet T s).card) ≤ ∑ _s ∈ S, 2 :=
    Finset.sum_le_sum fun s hs => hcap s hs
  rw [Finset.sum_const, smul_eq_mul] at h3
  omega

omit [Fintype α] in
/-- Helper: in a regular cap-2 side `S`, if a pair `{a, b}` shares an endpoint with `{x, y}`
and `{a, b} ≠ {x, y}`, then `m_{a,b} + m_{x,y} ≤ m`. -/
private lemma regular_changed_pair_le {T S : Finset α} {m : ℕ}
    (hcap : ∀ s ∈ S, (omissionSet T s).card ≤ 2)
    (hreg : ∀ t ∈ T, (S.filter fun s => t ∈ omissionSet T s).card = m)
    {x y a b : α} (hx : x ∈ T) (hy : y ∈ T) (ha : a ∈ T) (hb : b ∈ T)
    (hxy : x ≠ y) (hab : a ≠ b)
    (hshare : (a = x ∧ b ≠ y) ∨ (a = y ∧ b ≠ x) ∨ (b = x ∧ a ≠ y) ∨ (b = y ∧ a ≠ x)) :
    (S.filter fun s => a ∈ omissionSet T s ∧ b ∈ omissionSet T s).card +
      (S.filter fun s => x ∈ omissionSet T s ∧ y ∈ omissionSet T s).card ≤ m := by
  have hdisj : ∀ u v w : α, u ∈ T → u ≠ v → u ≠ w → v ≠ w →
      (S.filter fun s => u ∈ omissionSet T s ∧ v ∈ omissionSet T s).card +
      (S.filter fun s => u ∈ omissionSet T s ∧ w ∈ omissionSet T s).card ≤ m := by
    intro u v w hu huv huw hvw
    let A := S.filter fun s => u ∈ omissionSet T s ∧ v ∈ omissionSet T s
    let B := S.filter fun s => u ∈ omissionSet T s ∧ w ∈ omissionSet T s
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]; intro s hsA hsB
      simp only [A, B, Finset.mem_filter] at hsA hsB
      have hsub : ({u, v, w} : Finset α) ⊆ omissionSet T s := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exact hsA.2.1; exact hsA.2.2; exact hsB.2.2
      have hc3 : ({u, v, w} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvw]
        · simp [huv, huw]
      have := (Finset.card_le_card hsub).trans (hcap s hsA.1); omega
    have hsub : A ∪ B ⊆ S.filter fun s => u ∈ omissionSet T s := by
      intro s hs; rcases Finset.mem_union.1 hs with h | h <;>
        (simp only [A, B, Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hreg u hu] at hle
    exact hle
  rcases hshare with ⟨rfl, hby⟩ | ⟨rfl, hbx⟩ | ⟨rfl, hay⟩ | ⟨rfl, hax⟩
  · exact hdisj a b y ha hab hxy hby
  · have hcomm : (S.filter fun s => x ∈ omissionSet T s ∧ a ∈ omissionSet T s) =
        S.filter fun s => a ∈ omissionSet T s ∧ x ∈ omissionSet T s := by ext s; simp [and_comm]
    rw [hcomm]; exact hdisj a b x ha hab hxy.symm hbx
  · have hcomm : (S.filter fun s => a ∈ omissionSet T s ∧ b ∈ omissionSet T s) =
        S.filter fun s => b ∈ omissionSet T s ∧ a ∈ omissionSet T s := by ext s; simp [and_comm]
    rw [hcomm]; exact hdisj b a y hb hab.symm hxy hay
  · have hcomm1 : (S.filter fun s => a ∈ omissionSet T s ∧ b ∈ omissionSet T s) =
        S.filter fun s => b ∈ omissionSet T s ∧ a ∈ omissionSet T s := by ext s; simp [and_comm]
    have hcomm2 : (S.filter fun s => x ∈ omissionSet T s ∧ b ∈ omissionSet T s) =
        S.filter fun s => b ∈ omissionSet T s ∧ x ∈ omissionSet T s := by ext s; simp [and_comm]
    rw [hcomm1, hcomm2]; exact hdisj b a x hb hab.symm hxy.symm hax

/-- Core regular-hammock margin theorem parameterized by `t₀` (`5` or `6`). -/
private theorem regular_hammock_margin_aux {T : Finset α} (hR : IsRegularHammock T)
    {t₀ : ℕ} (ht₀ : 5 ≤ t₀) (hcard : t₀ ≤ T.card)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_unif : (16 : ℝ) / 9 ≤ ρ)
    (hρ_heavy : ((4 * (t₀ : ℝ)) / (5 * (t₀ : ℝ) - 8)) * ((t₀ : ℝ) / ((t₀ : ℝ) - 2)) ≤ ρ) :
    HasBalanceMargin T (1 / (1 + ρ)) := by
  rcases hR with ⟨hH, ⟨mL, hregL⟩, ⟨mU, hregU⟩⟩
  have ⟨hT, hcaps, hpr, _⟩ := hH
  have h5 : 5 ≤ T.card := le_trans ht₀ hcard
  have hT_ne : ∃ x ∈ T, ∃ y ∈ T, x ≠ y := by
    have h2 : 1 < T.card := by omega
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.1 h2
    exact ⟨x, hx, y, hy, hne⟩
  let heavyL := ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧
    (lowerDist T).card < 4 * ((lowerDist T).filter fun d =>
      x ∈ omissionSet T d ∧ y ∈ omissionSet T d).card
  let heavyU := ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧
    (upperDist T).card < 4 * ((upperDist T).filter fun u =>
      x ∈ omissionSet T u ∧ y ∈ omissionSet T u).card
  have hside_swap : ∀ (S : Finset α) (m : ℕ)
      (hregS : ∀ t ∈ T, (S.filter fun s => t ∈ omissionSet T s).card = m)
      (x y : α) (hx : x ∈ T) (hy : y ∈ T)
      (p q : ℝ) (hp : 0 ≤ p) (hpq : p < q)
      (hbound : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
        ((a = x ∧ b ≠ y) ∨ (a = y ∧ b ≠ x) ∨ (b = x ∧ a ≠ y) ∨ (b = y ∧ a ≠ x)) →
        ((S.filter fun s => a ∈ omissionSet T s ∧ b ∈ omissionSet T s).card : ℝ) * q ≤
          p * (S.card : ℝ)),
      let sw : Equiv.Perm T := Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩
      ∀ (f : Fin T.card → T) (hf : Function.Injective f) (k : ℕ), k ≤ 2 →
        let F (g : Fin T.card → T) (r : ℕ) : ℝ :=
          ∏ j : Fin r, ((S.card + j.val + 1 : ℕ) : ℝ) /
            ((S.card + j.val + 1 -
              (S.filter fun s => ∀ a : Fin T.card, a.val < j.val + 1 →
                (g a).1 ∈ omissionSet T s).card : ℕ) : ℝ)
        F (fun a => sw (f a)) k ≤ (q / (q - p)) * F f k := by
    intro S m hregS x y hx hy p q hp hpq hbound sw f hf k hk F
    have hrho_ge1 : 1 ≤ q / (q - p) := by rw [one_le_div (by linarith)]; linarith
    have hF_nn : ∀ g r, 0 ≤ F g r := fun g r => Finset.prod_nonneg fun _ _ => by positivity
    cases k with
    | zero => dsimp only [F]; simp only [Fin.prod_univ_zero, mul_one]; exact hrho_ge1
    | succ k' =>
      cases k' with
      | zero =>
        have h1eq : F (fun a => sw (f a)) 1 = F f 1 := by
          dsimp only [F]; rw [Fin.prod_univ_one, Fin.prod_univ_one]
          simp only [Fin.val_zero, zero_add]
          have hf1 : ∀ g : Fin T.card → T,
              (S.filter fun s => ∀ a : Fin T.card, a.val < 1 →
                (g a).1 ∈ omissionSet T s).card = m := by
            intro g
            have hflt : (S.filter fun s => ∀ a : Fin T.card, a.val < 1 →
                  (g a).1 ∈ omissionSet T s) =
                S.filter fun s => (g ⟨0, by omega⟩).1 ∈ omissionSet T s := by
              ext s; simp only [Finset.mem_filter]
              refine and_congr_right fun _ =>
                ⟨fun h => h ⟨0, by omega⟩ (by norm_num), fun h a ha => ?_⟩
              rw [show a = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact h
            rw [hflt]; exact hregS _ (g ⟨0, by omega⟩).2
          rw [hf1, hf1]
        rw [h1eq]; nlinarith [hF_nn f 1]
      | succ k'' =>
        have hk0 : k'' = 0 := by omega
        subst hk0
        let a0 : T := f ⟨0, by omega⟩
        let a1 : T := f ⟨1, by omega⟩
        have hne_a : a0.1 ≠ a1.1 := fun h => by have := hf (Subtype.ext h); simp at this
        have hsw_ne : (sw a0).1 ≠ (sw a1).1 := fun h =>
          hne_a (congrArg Subtype.val (sw.injective (Subtype.ext h)))
        by_cases hfix : ({(sw a0).1, (sw a1).1} : Finset α) = {a0.1, a1.1}
        · have heq : F (fun a => sw (f a)) 2 = F f 2 := by
            dsimp only [F]; rw [Fin.prod_univ_two, Fin.prod_univ_two]
            simp only [Fin.val_zero, Fin.val_one]
            have hf1 : ∀ g : Fin T.card → T,
                (S.filter fun s => ∀ a : Fin T.card, a.val < 1 →
                  (g a).1 ∈ omissionSet T s).card = m := by
              intro g
              have hflt : (S.filter fun s => ∀ a : Fin T.card, a.val < 1 →
                    (g a).1 ∈ omissionSet T s) =
                  S.filter fun s => (g ⟨0, by omega⟩).1 ∈ omissionSet T s := by
                ext s; simp only [Finset.mem_filter]
                refine and_congr_right fun _ =>
                  ⟨fun h => h ⟨0, by omega⟩ (by norm_num), fun h a ha => ?_⟩
                rw [show a = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact h
              rw [hflt]; exact hregS _ (g ⟨0, by omega⟩).2
            have hf2 : ∀ g : Fin T.card → T,
                (S.filter fun s => ∀ a : Fin T.card, a.val < 2 → (g a).1 ∈ omissionSet T s) =
                S.filter fun s => ({(g ⟨0, by omega⟩).1, (g ⟨1, by omega⟩).1} : Finset α) ⊆
                  omissionSet T s := by
              intro g; ext s; simp only [Finset.mem_filter, Finset.insert_subset_iff,
                Finset.singleton_subset_iff]
              refine and_congr_right fun _ => ⟨fun h => ⟨h ⟨0, by omega⟩ (by norm_num),
                h ⟨1, by omega⟩ (by norm_num)⟩, fun ⟨h0, h1⟩ a ha => ?_⟩
              by_cases ha0 : a.val = 0
              · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; exact h0
              · rw [show a = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact h1
            rw [hf1, hf1, hf2 (fun a => sw (f a)), hf2 f]
            dsimp only [a0, a1] at hfix
            rw [hfix]
          rw [heq]; nlinarith [hF_nn f 2]
        · have hshare : ((sw a0).1 = x ∧ (sw a1).1 ≠ y) ∨ ((sw a0).1 = y ∧ (sw a1).1 ≠ x) ∨
              ((sw a1).1 = x ∧ (sw a0).1 ≠ y) ∨ ((sw a1).1 = y ∧ (sw a0).1 ≠ x) := by
            by_cases h0x : a0 = ⟨x, hx⟩
            · have h1y : a1 ≠ ⟨y, hy⟩ := by
                intro h1y; apply hfix; rw [h0x, h1y]; simp [sw, Finset.pair_comm]
              have hsw0 : (sw a0).1 = y := by rw [h0x]; simp [sw]
              have hsw1 : (sw a1).1 ≠ x := by
                intro h; apply h1y; apply sw.injective
                have h' : sw a1 = ⟨x, hx⟩ := Subtype.ext h
                rw [h']; simp [sw]
              exact Or.inr (Or.inl ⟨hsw0, hsw1⟩)
            · by_cases h0y : a0 = ⟨y, hy⟩
              · have h1x : a1 ≠ ⟨x, hx⟩ := by
                  intro h1x; apply hfix; rw [h0y, h1x]; simp [sw, Finset.pair_comm]
                have hsw0 : (sw a0).1 = x := by rw [h0y]; simp [sw]
                have hsw1 : (sw a1).1 ≠ y := by
                  intro h; apply h1x; apply sw.injective
                  have h' : sw a1 = ⟨y, hy⟩ := Subtype.ext h
                  rw [h']; simp [sw]
                exact Or.inl ⟨hsw0, hsw1⟩
              · have hsw0_eq : sw a0 = a0 := Equiv.swap_apply_of_ne_of_ne h0x h0y
                by_cases h1x : a1 = ⟨x, hx⟩
                · have hsw1 : (sw a1).1 = y := by rw [h1x]; simp [sw]
                  have h0ne : (sw a0).1 ≠ x := by rw [hsw0_eq]; exact fun h => h0x (Subtype.ext h)
                  exact Or.inr (Or.inr (Or.inr ⟨hsw1, h0ne⟩))
                · by_cases h1y : a1 = ⟨y, hy⟩
                  · have hsw1 : (sw a1).1 = x := by rw [h1y]; simp [sw]
                    have h0ne : (sw a0).1 ≠ y := by rw [hsw0_eq]; exact fun h => h0y (Subtype.ext h)
                    exact Or.inr (Or.inr (Or.inl ⟨hsw1, h0ne⟩))
                  · exfalso; apply hfix
                    rw [hsw0_eq, Equiv.swap_apply_of_ne_of_ne h1x h1y]
          have hpb := hbound (sw a0).1 (sw a0).2 (sw a1).1 (sw a1).2 hsw_ne hshare
          dsimp only [F]; rw [Fin.prod_univ_two, Fin.prod_univ_two]
          simp only [Fin.val_zero, Fin.val_one]
          have hf1 : ∀ g : Fin T.card → T,
              (S.filter fun s => ∀ a : Fin T.card, a.val < 1 →
                (g a).1 ∈ omissionSet T s).card = m := by
            intro g
            have hflt : (S.filter fun s => ∀ a : Fin T.card, a.val < 1 →
                  (g a).1 ∈ omissionSet T s) =
                S.filter fun s => (g ⟨0, by omega⟩).1 ∈ omissionSet T s := by
              ext s; simp only [Finset.mem_filter]
              refine and_congr_right fun _ =>
                ⟨fun h => h ⟨0, by omega⟩ (by norm_num), fun h a ha => ?_⟩
              rw [show a = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact h
            rw [hflt]; exact hregS _ (g ⟨0, by omega⟩).2
          have hf2 : ∀ g : Fin T.card → T,
              (S.filter fun s => ∀ a : Fin T.card, a.val < 2 → (g a).1 ∈ omissionSet T s) =
              S.filter fun s => (g ⟨0, by omega⟩).1 ∈ omissionSet T s ∧
                (g ⟨1, by omega⟩).1 ∈ omissionSet T s := by
            intro g; ext s; simp only [Finset.mem_filter]
            refine and_congr_right fun _ => ⟨fun h => ⟨h ⟨0, by omega⟩ (by norm_num),
              h ⟨1, by omega⟩ (by norm_num)⟩, fun ⟨h0, h1⟩ a ha => ?_⟩
            by_cases ha0 : a.val = 0
            · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; exact h0
            · rw [show a = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact h1
          rw [hf1, hf1, hf2 (fun a => sw (f a)), hf2 f]
          set c1 : ℝ := ((S.card + 0 + 1 : ℕ) : ℝ) / ((S.card + 0 + 1 - m : ℕ) : ℝ)
          have hc1_nn : 0 ≤ c1 := by positivity
          let m1 := (S.filter fun s =>
            (sw a0).1 ∈ omissionSet T s ∧ (sw a1).1 ∈ omissionSet T s).card
          let m0 := (S.filter fun s => a0.1 ∈ omissionSet T s ∧ a1.1 ∈ omissionSet T s).card
          have hm1_le : m1 ≤ S.card := Finset.card_filter_le _ _
          have hm0_le : m0 ≤ S.card := Finset.card_filter_le _ _
          have hd1_pos : (0 : ℝ) < ((S.card + 1 + 1 - m1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < S.card + 1 + 1 - m1 by omega)
          have hd0_pos : (0 : ℝ) < ((S.card + 1 + 1 - m0 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < S.card + 1 + 1 - m0 by omega)
          have hnum_pos : (0 : ℝ) < ((S.card + 1 + 1 : ℕ) : ℝ) := by positivity
          have hd0_le : ((S.card + 1 + 1 - m0 : ℕ) : ℝ) ≤ ((S.card + 1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show S.card + 1 + 1 - m0 ≤ S.card + 1 + 1 by omega)
          have hd1_eq : ((S.card + 1 + 1 - m1 : ℕ) : ℝ) = (S.card : ℝ) + 2 - (m1 : ℝ) := by
            have : S.card + 1 + 1 - m1 + m1 = S.card + 2 := by omega
            have hR : ((S.card + 1 + 1 - m1 : ℕ) : ℝ) + (m1 : ℝ) = (S.card : ℝ) + 2 := by
              exact_mod_cast this
            linarith
          have hqp_pos : 0 < q - p := by linarith
          have hden_lb : (q - p) * ((S.card : ℝ) + 2) ≤ q * ((S.card + 1 + 1 - m1 : ℕ) : ℝ) := by
            rw [hd1_eq]; nlinarith
          suffices hrat : ((S.card + 1 + 1 : ℕ) : ℝ) / ((S.card + 1 + 1 - m1 : ℕ) : ℝ) ≤
              (q / (q - p)) * (((S.card + 1 + 1 : ℕ) : ℝ) / ((S.card + 1 + 1 - m0 : ℕ) : ℝ)) by
            have := mul_le_mul_of_nonneg_left hrat hc1_nn; linarith
          rw [div_mul_div_comm, div_le_div_iff₀ hd1_pos (mul_pos hqp_pos hd0_pos)]
          have h2eq : ((S.card + 1 + 1 : ℕ) : ℝ) = (S.card : ℝ) + 2 := by push_cast; ring
          have hstep1 : ((S.card + 1 + 1 : ℕ) : ℝ) * ((q - p) * ((S.card + 1 + 1 - m0 : ℕ) : ℝ)) ≤
              ((S.card + 1 + 1 : ℕ) : ℝ) * ((q - p) * ((S.card : ℝ) + 2)) := by
            rw [← h2eq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hd0_le hqp_pos.le) hnum_pos.le
          have hstep2 : ((S.card + 1 + 1 : ℕ) : ℝ) * ((q - p) * ((S.card : ℝ) + 2)) ≤
              ((S.card + 1 + 1 : ℕ) : ℝ) * (q * ((S.card + 1 + 1 - m1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_lb hnum_pos.le
          linarith
  have hmL_bound : (T.card : ℝ) * (mL : ℝ) ≤ 2 * ((lowerDist T).card : ℝ) := by
    exact_mod_cast regular_incidence_le hcaps.1 hregL
  have hmU_bound : (T.card : ℝ) * (mU : ℝ) ≤ 2 * ((upperDist T).card : ℝ) := by
    exact_mod_cast regular_incidence_le hcaps.2 hregU
  have ht0_le_T : (t₀ : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
  have ht0_ge5 : (5 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht₀
  by_cases hL : heavyL
  · obtain ⟨x, hx, y, hy, hxy, hbig⟩ := hL
    have hbigR : ((lowerDist T).card : ℝ) < 4 * (((lowerDist T).filter fun d =>
        x ∈ omissionSet T d ∧ y ∈ omissionSet T d).card : ℝ) := by exact_mod_cast hbig
    refine margin_of_swap_wordCount_ratio hx hy hxy hρ_pos fun σ => ?_
    let sw : Equiv.Perm T := Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩
    have hL_rat : ∀ k ≤ 2, hammockLowerFactor T (σ.trans sw) k ≤
        ((4 * (t₀ : ℝ)) / (4 * (t₀ : ℝ) - (8 - (t₀ : ℝ)))) * hammockLowerFactor T σ k := by
      intro k hk
      have hp_nn : 0 ≤ (8 - (t₀ : ℝ)) := by
        by_cases ht8 : (t₀ : ℝ) ≤ 8
        · linarith
        · exfalso
          have h1 : (mL : ℝ) * (t₀ : ℝ) ≤ 2 * ((lowerDist T).card : ℝ) := by
            have := mul_le_mul_of_nonneg_right ht0_le_T (Nat.cast_nonneg mL); linarith
          have hxy_le_mL : (((lowerDist T).filter fun d =>
              x ∈ omissionSet T d ∧ y ∈ omissionSet T d).card : ℝ) ≤ (mL : ℝ) := by
            have hsub : ((lowerDist T).filter fun d => x ∈ omissionSet T d ∧ y ∈ omissionSet T d) ⊆
                ((lowerDist T).filter fun d => x ∈ omissionSet T d) :=
              fun d hd => by simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩
            have := Finset.card_le_card hsub; rw [hregL x hx] at this; exact_mod_cast this
          nlinarith
      exact hside_swap (lowerDist T) mL hregL x y hx hy
        (8 - (t₀ : ℝ)) (4 * (t₀ : ℝ)) hp_nn (by linarith) (fun a ha b hb hab hsh => by
          have hsum := regular_changed_pair_le hcaps.1 hregL hx hy ha hb hxy hab hsh
          have hsumR : (((lowerDist T).filter fun d =>
                a ∈ omissionSet T d ∧ b ∈ omissionSet T d).card : ℝ) +
              (((lowerDist T).filter fun d =>
                x ∈ omissionSet T d ∧ y ∈ omissionSet T d).card : ℝ) ≤
              (mL : ℝ) := by exact_mod_cast hsum
          have hmL_t0 : (t₀ : ℝ) * (mL : ℝ) ≤ 2 * ((lowerDist T).card : ℝ) := by
            have := mul_le_mul_of_nonneg_right ht0_le_T (Nat.cast_nonneg mL); linarith
          nlinarith) σ σ.injective k hk
    have hU_rat : ∀ k ≤ 2, hammockUpperFactor T (σ.trans sw) k ≤
        ((t₀ : ℝ) / ((t₀ : ℝ) - 2)) * hammockUpperFactor T σ k := by
      intro k hk
      exact hside_swap (upperDist T) mU hregU x y hx hy
        2 (t₀ : ℝ) (by norm_num) (by linarith) (fun a ha b hb _ _ => by
          have hle_mU : (((upperDist T).filter fun u =>
                a ∈ omissionSet T u ∧ b ∈ omissionSet T u).card : ℝ) ≤
              (mU : ℝ) := by
            have hsub : ((upperDist T).filter fun u => a ∈ omissionSet T u ∧ b ∈ omissionSet T u) ⊆
                ((upperDist T).filter fun u => a ∈ omissionSet T u) :=
              fun u hu => by simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
            have := Finset.card_le_card hsub; rw [hregU a ha] at this; exact_mod_cast this
          have hmU_t0 : (t₀ : ℝ) * (mU : ℝ) ≤ 2 * ((upperDist T).card : ℝ) := by
            have := mul_le_mul_of_nonneg_right ht0_le_T (Nat.cast_nonneg mU); linarith
          nlinarith) (fun a => σ a.rev) (fun a b h => Fin.rev_injective (σ.injective h)) k hk
    have hsw_le := hammock_swap_ratio_le hH σ (σ.trans sw)
      (by have : 0 < 5 * (t₀ : ℝ) - 8 := by linarith
          have hrew : 4 * (t₀ : ℝ) - (8 - (t₀ : ℝ)) = 5 * (t₀ : ℝ) - 8 := by ring
          rw [hrew]; positivity)
      (by have hpos : 0 < (t₀ : ℝ) - 2 := by linarith
          exact div_nonneg (by positivity) hpos.le) hL_rat hU_rat
    have hprod_le : ((4 * (t₀ : ℝ)) / (4 * (t₀ : ℝ) - (8 - (t₀ : ℝ)))) *
        ((t₀ : ℝ) / ((t₀ : ℝ) - 2)) ≤ ρ := by
      have heq : 4 * (t₀ : ℝ) - (8 - (t₀ : ℝ)) = 5 * (t₀ : ℝ) - 8 := by ring
      rw [heq]; exact hρ_heavy
    have hw_nn : (0 : ℝ) ≤ (wordCount T σ : ℝ) := Nat.cast_nonneg _
    exact hsw_le.trans (mul_le_mul_of_nonneg_right hprod_le hw_nn)
  · by_cases hU : heavyU
    · obtain ⟨x, hx, y, hy, hxy, hbig⟩ := hU
      have hbigR : ((upperDist T).card : ℝ) < 4 * (((upperDist T).filter fun u =>
          x ∈ omissionSet T u ∧ y ∈ omissionSet T u).card : ℝ) := by exact_mod_cast hbig
      refine margin_of_swap_wordCount_ratio hx hy hxy hρ_pos fun σ => ?_
      let sw : Equiv.Perm T := Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩
      have hU_rat : ∀ k ≤ 2, hammockUpperFactor T (σ.trans sw) k ≤
          ((4 * (t₀ : ℝ)) / (4 * (t₀ : ℝ) - (8 - (t₀ : ℝ)))) * hammockUpperFactor T σ k := by
        intro k hk
        have hp_nn : 0 ≤ (8 - (t₀ : ℝ)) := by
          by_cases ht8 : (t₀ : ℝ) ≤ 8
          · linarith
          · exfalso
            have h1 : (mU : ℝ) * (t₀ : ℝ) ≤ 2 * ((upperDist T).card : ℝ) := by
              have := mul_le_mul_of_nonneg_right ht0_le_T (Nat.cast_nonneg mU); linarith
            have hxy_le_mU : (((upperDist T).filter fun u =>
                x ∈ omissionSet T u ∧ y ∈ omissionSet T u).card : ℝ) ≤ (mU : ℝ) := by
              have hsub : ((upperDist T).filter fun u =>
                    x ∈ omissionSet T u ∧ y ∈ omissionSet T u) ⊆
                  ((upperDist T).filter fun u => x ∈ omissionSet T u) :=
                fun u hu => by simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
              have := Finset.card_le_card hsub; rw [hregU x hx] at this; exact_mod_cast this
            nlinarith
        exact hside_swap (upperDist T) mU hregU x y hx hy
          (8 - (t₀ : ℝ)) (4 * (t₀ : ℝ)) hp_nn (by linarith) (fun a ha b hb hab hsh => by
            have hsum := regular_changed_pair_le hcaps.2 hregU hx hy ha hb hxy hab hsh
            have hsumR : (((upperDist T).filter fun u =>
                  a ∈ omissionSet T u ∧ b ∈ omissionSet T u).card : ℝ) +
                (((upperDist T).filter fun u =>
                  x ∈ omissionSet T u ∧ y ∈ omissionSet T u).card : ℝ) ≤
                (mU : ℝ) := by exact_mod_cast hsum
            have hmU_t0 : (t₀ : ℝ) * (mU : ℝ) ≤ 2 * ((upperDist T).card : ℝ) := by
              have := mul_le_mul_of_nonneg_right ht0_le_T (Nat.cast_nonneg mU); linarith
            nlinarith) (fun a => σ a.rev) (fun a b h => Fin.rev_injective (σ.injective h)) k hk
      have hL_rat : ∀ k ≤ 2, hammockLowerFactor T (σ.trans sw) k ≤
          ((t₀ : ℝ) / ((t₀ : ℝ) - 2)) * hammockLowerFactor T σ k := by
        intro k hk
        exact hside_swap (lowerDist T) mL hregL x y hx hy
          2 (t₀ : ℝ) (by norm_num) (by linarith) (fun a ha b hb _ _ => by
            have hle_mL : (((lowerDist T).filter fun d =>
                  a ∈ omissionSet T d ∧ b ∈ omissionSet T d).card : ℝ) ≤
                (mL : ℝ) := by
              have hsub : ((lowerDist T).filter fun d =>
                    a ∈ omissionSet T d ∧ b ∈ omissionSet T d) ⊆
                  ((lowerDist T).filter fun d => a ∈ omissionSet T d) :=
                fun d hd => by simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩
              have := Finset.card_le_card hsub; rw [hregL a ha] at this; exact_mod_cast this
            have hmL_t0 : (t₀ : ℝ) * (mL : ℝ) ≤ 2 * ((lowerDist T).card : ℝ) := by
              have := mul_le_mul_of_nonneg_right ht0_le_T (Nat.cast_nonneg mL); linarith
            nlinarith) σ σ.injective k hk
      have hsw_le := hammock_swap_ratio_le hH σ (σ.trans sw)
        (by have hpos : 0 < (t₀ : ℝ) - 2 := by linarith
            exact div_nonneg (by positivity) hpos.le)
        (by have : 0 < 5 * (t₀ : ℝ) - 8 := by linarith
            have hrew : 4 * (t₀ : ℝ) - (8 - (t₀ : ℝ)) = 5 * (t₀ : ℝ) - 8 := by ring
            rw [hrew]; positivity)
        hL_rat hU_rat
      have hprod_le : ((t₀ : ℝ) / ((t₀ : ℝ) - 2)) *
          ((4 * (t₀ : ℝ)) / (4 * (t₀ : ℝ) - (8 - (t₀ : ℝ)))) ≤ ρ := by
        rw [mul_comm]
        have heq : 4 * (t₀ : ℝ) - (8 - (t₀ : ℝ)) = 5 * (t₀ : ℝ) - 8 := by ring
        rw [heq]; exact hρ_heavy
      have hw_nn : (0 : ℝ) ≤ (wordCount T σ : ℝ) := Nat.cast_nonneg _
      exact hsw_le.trans (mul_le_mul_of_nonneg_right hprod_le hw_nn)
    · obtain ⟨x, hx, y, hy, hxy⟩ := hT_ne
      refine margin_of_swap_wordCount_ratio hx hy hxy hρ_pos fun σ => ?_
      let sw : Equiv.Perm T := Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩
      have hL_rat : ∀ k ≤ 2, hammockLowerFactor T (σ.trans sw) k ≤
          ((4 : ℝ) / (4 - 1)) * hammockLowerFactor T σ k := by
        intro k hk
        exact hside_swap (lowerDist T) mL hregL x y hx hy 1 4 (by norm_num) (by norm_num)
          (fun a ha b hb hab _ => by
            have hle : 4 * ((lowerDist T).filter fun d =>
                a ∈ omissionSet T d ∧ b ∈ omissionSet T d).card ≤ (lowerDist T).card := by
              by_contra hgt; push Not at hgt; exact hL ⟨a, ha, b, hb, hab, hgt⟩
            have hleR : (4 : ℝ) * (((lowerDist T).filter fun d =>
                a ∈ omissionSet T d ∧ b ∈ omissionSet T d).card : ℝ) ≤
                ((lowerDist T).card : ℝ) := by exact_mod_cast hle
            linarith) σ σ.injective k hk
      have hU_rat : ∀ k ≤ 2, hammockUpperFactor T (σ.trans sw) k ≤
          ((4 : ℝ) / (4 - 1)) * hammockUpperFactor T σ k := by
        intro k hk
        exact hside_swap (upperDist T) mU hregU x y hx hy 1 4 (by norm_num) (by norm_num)
          (fun a ha b hb hab _ => by
            have hle : 4 * ((upperDist T).filter fun u =>
                a ∈ omissionSet T u ∧ b ∈ omissionSet T u).card ≤ (upperDist T).card := by
              by_contra hgt; push Not at hgt; exact hU ⟨a, ha, b, hb, hab, hgt⟩
            have hleR : (4 : ℝ) * (((upperDist T).filter fun u =>
                a ∈ omissionSet T u ∧ b ∈ omissionSet T u).card : ℝ) ≤
                ((upperDist T).card : ℝ) := by exact_mod_cast hle
            linarith) (fun a => σ a.rev) (fun a b h => Fin.rev_injective (σ.injective h)) k hk
      have hsw_le := hammock_swap_ratio_le hH σ (σ.trans sw)
        (by norm_num) (by norm_num) hL_rat hU_rat
      have hprod : ((4 : ℝ) / (4 - 1)) * ((4 : ℝ) / (4 - 1)) = 16 / 9 := by norm_num
      rw [hprod] at hsw_le
      have hw_nn : (0 : ℝ) ≤ (wordCount T σ : ℝ) := Nat.cast_nonneg _
      exact hsw_le.trans (mul_le_mul_of_nonneg_right hρ_unif hw_nn)

/-- **Regular Central-Neutral Hammock (`|T| ≥ 5`)**: every cap-`(2, 2)` regular hammock with
`|T| ≥ 5` has a pair with balance margin `51 / 151 > 1 / 3`. -/
theorem regular_hammock_five_balance {T : Finset α} (hR : IsRegularHammock T) (hcard : 5 ≤ T.card) :
    HasBalanceMargin T (51 / 151) := by
  have h := regular_hammock_margin_aux hR (t₀ := 5) le_rfl hcard (ρ := 100 / 51)
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 : ℝ) / (1 + 100 / 51) = 51 / 151 := by norm_num
  rwa [heq] at h

/-- **Regular Central-Neutral Hammock (`|T| ≥ 6`)**: every cap-`(2, 2)` regular hammock with
`|T| ≥ 6` has a pair with balance margin `9 / 25 > 1 / 3`. -/
theorem regular_hammock_six_balance {T : Finset α} (hR : IsRegularHammock T) (hcard : 6 ≤ T.card) :
    HasBalanceMargin T (9 / 25) := by
  have h := regular_hammock_margin_aux hR (t₀ := 6) (by norm_num) hcard (ρ := 16 / 9)
    (by norm_num) le_rfl (by norm_num)
  have heq : (1 : ℝ) / (1 + 16 / 9) = 9 / 25 := by norm_num
  rwa [heq] at h

end RegularHammockMargins

section SixProductWeightObstruction

/-- Left factor `A` of the 6-label abstract product-weight obstruction
(`balance-six-product-obstruction.py`). -/
def sixProdA (i j : Fin 6) : ℕ :=
  if i == 1 && j == 2 then 8
  else if i == 4 && j == 1 then 31
  else 1

/-- Right factor `B` (indexed by `(last, penultimate)`) of the 6-label product-weight
obstruction. -/
def sixProdB (l k : Fin 6) : ℕ :=
  if l == 0 && k == 5 then 128
  else if l == 3 && k == 5 then 59
  else 1

/-- Slot rank of `x` in an ordered endpoint 4-tuple `(a, b; k, l)` (middle elements share rank 2,
since the 2 middle orderings cancel on the middle pair). -/
private def endSlot6 (a b k l x : Fin 6) : ℕ :=
  if x == a then 0 else if x == b then 1 else if x == k then 3 else if x == l then 4 else 2

/-- Unrolled 6-term sum avoiding deep recursion in kernel `decide`. -/
private def sum6 {β : Type*} [Add β] (f : Fin 6 → β) : β :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

/-- Sum of `2 * sixProdA a b * sixProdB l k` over all 360 ordered distinct 4-tuples `(a, b, k, l)`
(matching the 720 permutations of `Fin 6` since each endpoint tuple has `2! = 2` middle words). -/
private def sixProdTotal : ℕ :=
  sum6 fun a => sum6 fun b =>
    if b == a then 0 else
    sum6 fun k =>
      if k == a || k == b then 0 else
      sum6 fun l =>
        if l == a || l == b || l == k then 0 else
        2 * sixProdA a b * sixProdB l k

/-- Signed pair bias `∑_{w ∈ S_6} weight(w) * sgn_w(i, j)` computed directly over the 360 endpoint
4-tuples (middle pairs cancel `1 - 1 = 0`; all other pairs double-contribute `± 2 * w`). -/
private def sixProdPairSigned (i j : Fin 6) : ℤ :=
  sum6 fun a => sum6 fun b =>
    if b == a then (0 : ℤ) else
    sum6 fun k =>
      if k == a || k == b then (0 : ℤ) else
      sum6 fun l =>
        if l == a || l == b || l == k then (0 : ℤ) else
        let si := endSlot6 a b k l i
        let sj := endSlot6 a b k l j
        let w : ℤ := (2 * sixProdA a b * sixProdB l k : ℕ)
        if si < sj then w else if sj < si then -w else 0

/-- **6-Label Abstract Product-Weight Obstruction**: total weight is `19738` and every distinct pair
`i < j` in `Fin 6` has absolute signed bias at least `6762`, strictly exceeding `19738 / 3`. -/
theorem six_product_weight_obstruction :
    sixProdTotal = 19738 ∧
    (∀ i j : Fin 6, i < j → 6762 ≤ (sixProdPairSigned i j).natAbs) ∧
    (∃ i j : Fin 6, i < j ∧ (sixProdPairSigned i j).natAbs = 6762) ∧
    (1 : ℚ) / 3 < 6762 / 19738 := by
  refine ⟨by decide, by decide, by decide, by norm_num⟩

/-- **Non-Realizability of the 6-Label Product-Weight Law**: no actual cap-`(2, 2)` designated
antichain `T` of size `6` in any finite poset can have ordered endpoint probabilities equal to
`2 * sixProdA a b * sixProdB d c / 19738` (each endpoint 4-tuple corresponds to `2! = 2` middle
orderings). -/
theorem six_product_weight_not_realizable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {T : Finset α} (hT : IsDesignatedAntichain T) (hcaps : HasSideCaps T 2 2)
    (hcard : T.card = 6) (σ : Fin 6 ≃ T) :
    ¬ (∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        endProb T (σ a).1 (σ b).1 (σ c).1 (σ d).1 =
          (2 : ℝ) * (sixProdA a b : ℝ) * (sixProdB d c : ℝ) / 19738) := by
  intro hlaw
  have hne : ∀ a b : Fin 6, a ≠ b → (σ a).1 ≠ (σ b).1 :=
    fun a b hab h => hab (σ.injective (Subtype.ext h))
  let C := synthC T hT hcaps (by omega) (σ 2).1 (σ 0).1 (σ 2).2 (σ 0).2 (hne 2 0 (by decide))
  let B4 := synthB T hT hcaps (by omega) (σ 2).1 (σ 0).1 (σ 2).2 (σ 0).2
    (hne 2 0 (by decide)) (σ 4).1
  let u : ℝ := 2 / 19738
  have hbud := heavy_first_budget_le_two hT hcaps (by omega)
    (σ 2).2 (σ 0).2 (hne 2 0 (by decide))
    (σ 1).2 (σ 3).2 (σ 5).2 (σ 3).2 (σ 5).2 (σ 1).2
    (hne 1 3 (by decide)) (hne 1 5 (by decide)) (hne 3 5 (by decide))
    (hne 1 3 (by decide)) (hne 3 5 (by decide)) (hne 5 1 (by decide))
    (hne 1 2 (by decide)) (hne 1 0 (by decide)) (hne 3 2 (by decide)) (hne 3 0 (by decide))
    (hne 5 2 (by decide)) (hne 5 0 (by decide))
    (hne 3 2 (by decide)) (hne 3 0 (by decide)) (hne 5 2 (by decide)) (hne 5 0 (by decide))
    (hne 1 2 (by decide)) (hne 1 0 (by decide))
  rw [hlaw 1 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hlaw 3 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hlaw 5 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hbud
  have hC_ge : u / 18 ≤ C := by
    by_contra hlt; push Not at hlt
    have h1 : (2 : ℝ) * (sixProdA 1 3 : ℝ) * (sixProdB 0 2 : ℝ) / 19738 = u := by
      simp [sixProdA, sixProdB, u]
    have h2 : (2 : ℝ) * (sixProdA 3 5 : ℝ) * (sixProdB 0 2 : ℝ) / 19738 = u := by
      simp [sixProdA, sixProdB, u]
    have h3 : (2 : ℝ) * (sixProdA 5 1 : ℝ) * (sixProdB 0 2 : ℝ) / 19738 = u := by
      simp [sixProdA, sixProdB, u]
    rw [h1, h2, h3] at hbud
    have h18 : 18 * C < u := by
      have hm := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 18)).1 hlt
      rwa [mul_comm] at hm
    exact hbud ⟨by convert h18, by convert h18, by convert h18⟩
  have hB4_le : B4 ≤ u := by
    have h1 := synthB_le_endProb hT hcaps (by omega)
      (σ 2).2 (σ 0).2 (hne 2 0 (by decide))
      (σ 4).2 (σ 3).2 (hne 4 3 (by decide)) (hne 4 2 (by decide)) (hne 4 0 (by decide))
      (hne 3 2 (by decide)) (hne 3 0 (by decide))
    rw [hlaw 4 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h1
    simpa [sixProdA, sixProdB, u] using h1
  have hC_le : C ≤ B4 := synthC_le_synthB hT hcaps (by omega)
    (σ 2).2 (σ 0).2 (hne 2 0 (by decide)) (σ 4).1
  have hrev := reverse_moment_bound hT hcaps (by omega)
    (σ 2).2 (σ 0).2 (hne 2 0 (by decide))
    (σ 4).2 (σ 1).2 (hne 4 1 (by decide)) (hne 4 2 (by decide)) (hne 4 0 (by decide))
    (hne 1 2 (by decide)) (hne 1 0 (by decide))
  rw [hlaw 4 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hlaw 1 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hrev
  have h41 : (2 : ℝ) * (sixProdA 4 1 : ℝ) * (sixProdB 0 2 : ℝ) / 19738 = 31 * u := by
    simp [sixProdA, sixProdB, u]; ring
  have h14 : (2 : ℝ) * (sixProdA 1 4 : ℝ) * (sixProdB 0 2 : ℝ) / 19738 = u := by
    simp [sixProdA, sixProdB, u]
  rw [h41, h14] at hrev
  have hC_nn : 0 ≤ C := synthC_nonneg hT hcaps (by omega) (σ 2).2 (σ 0).2 (hne 2 0 (by decide))
  have hsq : (C + B4) ^ 2 ≤ (2 * u) ^ 2 := by nlinarith
  have hu_pos : 0 < u := by dsimp only [u]; norm_num
  have hbound : (31 * u) ^ 2 * (u / 18) ≤ 4 * (2 * u) ^ 2 * u := by
    have h1 := mul_le_mul_of_nonneg_left hC_ge (sq_nonneg (31 * u))
    have h2 : 4 * (C + B4) ^ 2 * u ≤ 4 * (2 * u) ^ 2 * u := by nlinarith
    exact h1.trans (hrev.trans h2)
  dsimp only [u] at hbound
  norm_num at hbound

end SixProductWeightObstruction

end DesignatedAntichainBalance
