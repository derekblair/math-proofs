import RankedPresentation
import FixedQuotientCounting

namespace RankedTypeCount

/-- Over a fixed presented quotient, central extensions are indexed
injectively by the relator values alone. -/
theorem central_fiber_card
    {N X I : Type*} [Group N] [Finite N] (R : Set (FreeGroup X)) [Finite R]
    (G : I → Type*) [∀ i, Group (G i)]
    (different : ∀ {a b}, Nonempty (G a ≃* G b) → a = b)
    (extn : ∀ j, ∃ (q : G j →* PresentedGroup R) (i : N →* G j),
      Function.Surjective q ∧ Function.Injective i ∧
      q.ker = i.range ∧ i.range ≤ Subgroup.center (G j)) :
    Finite I ∧ Nat.card I ≤ Nat.card N ^ Nat.card R := by
  classical
  choose q i hq hi hk hz using extn
  choose g hg using fun j x => hq j (PresentedGroup.of x)
  have relker (j : I) (r : R) : FreeGroup.lift (g j) r.val ∈ (q j).ker := by
    have hh : (q j).comp (FreeGroup.lift (g j)) = PresentedGroup.mk R := by
      apply FreeGroup.ext_hom
      intro x
      change q j (FreeGroup.lift (g j) (FreeGroup.of x)) = PresentedGroup.of x
      rw [FreeGroup.lift_apply_of,hg]
    apply MonoidHom.mem_ker.mpr
    change ((q j).comp (FreeGroup.lift (g j))) r.val = 1
    rw [hh]
    exact PresentedGroup.one_of_mem r.property
  have hv (j : I) (r : R) : ∃ n : N, i j n = FreeGroup.lift (g j) r.val := by
    have h := relker j r
    rw [hk j] at h
    exact h
  choose v hv using hv
  let action : X → N ≃* N := fun _ => 1
  have ha (j : I) (x : X) (n : N) :
      g j x * i j n * (g j x)⁻¹ = i j (action x n) := by
    have hc : i j n ∈ Subgroup.center (G j) := hz j ⟨n,rfl⟩
    change g j x * i j n * (g j x)⁻¹ = i j n
    rw [Subgroup.mem_center_iff.mp hc (g j x)]
    group
  have hinj : Function.Injective v := by
    intro a b he
    apply different
    let ea := FixedQuotient.realizationIso R action (v a) (i a) (g a) (q a)
      (hi a) (hk a) (hg a) (ha a) (fun r => (hv a r).symm)
    let eb := FixedQuotient.realizationIso R action (v a) (i b) (g b) (q b)
      (hi b) (hk b) (hg b) (ha b) (fun r => by rw [he]; exact (hv b r).symm)
    exact ⟨ea.symm.trans eb⟩
  refine ⟨Finite.of_injective v hinj, ?_⟩
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective v hinj

/-- Specialization to central extensions with kernel of prime order.
Each kernel is identified with the same C_p in the proof. -/
theorem prime_central_fiber_card
    {X I : Type*} (R : Set (FreeGroup X)) [Finite R]
    (p : ℕ) [Fact p.Prime]
    (G : I → Type*) [∀ i, Group (G i)]
    (different : ∀ {a b}, Nonempty (G a ≃* G b) → a = b)
    (extn : ∀ j, ∃ q : G j →* PresentedGroup R,
      Function.Surjective q ∧ Nat.card q.ker = p ∧ q.ker ≤ Subgroup.center (G j)) :
    Finite I ∧ Nat.card I ≤ p ^ Nat.card R := by
  let N := Multiplicative (ZMod p)
  have hc : Nat.card N = p := by
    change Nat.card (ZMod p) = p
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [← hc] at ⊢
  apply central_fiber_card (N := N) R G different
  intro j
  obtain ⟨q,hq,hp,hz⟩ := extn j
  let _ : IsCyclic N := isCyclic_of_prime_card hc
  let _ : IsCyclic q.ker := isCyclic_of_prime_card hp
  let e : N ≃* q.ker := mulEquivOfCyclicCardEq (hc.trans hp.symm)
  let i := q.ker.subtype.comp e.toMonoidHom
  have he : q.ker = i.range := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    · rintro ⟨a,rfl⟩
      exact (e a).property
  exact ⟨q,i,hq,Subtype.val_injective.comp e.injective,he,he ▸ hz⟩

private theorem frattini_card_of_rank
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    (d : ℕ) (hgen : ∃ g : Fin d → G, Subgroup.closure (Set.range g) = ⊤)
    (hmin : ∀ k, (∃ g : Fin k → G, Subgroup.closure (Set.range g) = ⊤) → d ≤ k) :
    Nat.card (G ⧸ frattini G) = p^d := by
  obtain ⟨s,hs,hgs,hms⟩ := FrattiniRank.frattini_rank_card hp
  have he : s = d := le_antisymm (hms d hgen) (hmin s hgs)
  simpa only [he] using hs

private theorem elementary_at_full_rank
    {G : Type*} [Group G] [Finite G] {p d : ℕ} [pp : Fact p.Prime]
    (hc : Nat.card G = p^d) (hφc : Nat.card (G ⧸ frattini G) = p^d) :
    Nonempty (G ≃* Multiplicative (Fin d → ZMod p)) := by
  have hp : IsPGroup p G := IsPGroup.of_card hc
  have hf := (frattini G).card_mul_index
  rw [Subgroup.index_eq_card, hφc, hc] at hf
  have hcard : Nat.card (frattini G) = 1 := by
    have he : Nat.card (frattini G) * p^d = 1 * p^d := by simpa only [one_mul] using hf
    exact Nat.mul_right_cancel (pow_pos pp.out.pos _) he
  have hbot : frattini G = ⊥ := Subgroup.card_eq_one.mp hcard
  let C := G ⧸ frattini G
  let _ : CommGroup C := FrattiniRank.quotientCommGroup hp
  let M := Additive C
  let _ : Module (ZMod p) M := FrattiniRank.quotientZMod hp
  let _ : Finite C := inferInstanceAs (Finite (G ⧸ frattini G))
  let _ : Finite M := inferInstanceAs (Finite C)
  let _ : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let s := Module.finrank (ZMod p) M
  let b := Module.finBasis (ZMod p) M
  have hs : Nat.card C = p^s := by
    change Nat.card M = p^s
    calc
      Nat.card M = Nat.card (Fin s → ZMod p) := Nat.card_congr b.equivFun.toEquiv
      _ = p^s := by rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]
  have he : s = d := Nat.pow_right_injective pp.out.two_le (hs.symm.trans hφc)
  subst d
  let e : C ≃* G := (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  exact ⟨e.symm.trans (AddEquiv.toMultiplicativeRight b.equivFun.toAddEquiv)⟩

private theorem type_card_base
    {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    {p d : ℕ} [Fact p.Prime]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (hc : ∀ i, Nat.card (G i) = p^d)
    (hφ : ∀ i, Nat.card ((G i) ⧸ frattini (G i)) = p^d) :
    Finite I ∧ Nat.card I ≤ 1 := by
  have hsub : Subsingleton I := ⟨fun i j => by
    obtain ⟨e⟩ := elementary_at_full_rank (hc i) (hφ i)
    obtain ⟨e'⟩ := elementary_at_full_rank (hc j) (hφ j)
    exact different ⟨e.trans e'.symm⟩⟩
  let _ := hsub
  exact ⟨inferInstance, Finite.card_le_one_iff_subsingleton.mpr hsub⟩

private theorem exponent_step (d a : ℕ) (hle : d ≤ a) :
    d*a*(a-d)/2 + (d*(d+1)/2 + d*(a-d)) =
      d*(a+1)*(a+1-d)/2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hh : 2 ∣ d*(d+1) := by
    rw [← even_iff_two_dvd, Nat.even_mul, Nat.even_add]
    simpa using Nat.even_or_odd d
  have he : d*(d+t+1)*(t+1) =
      d*(d+t)*t + 2*(d*(d+1)/2+d*t) := by
    rw [Nat.mul_add 2, Nat.mul_div_cancel' hh]
    ring
  rw [show d+t-d=t by omega, show d+t+1-d=t+1 by omega, he,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private structure Down {G : Type*} [Group G] (p a d : ℕ) where
  C : Subgroup G
  normal : C.Normal
  central : C ≤ Subgroup.center G
  cardC : Nat.card C = p
  cardQ : Nat.card (G ⧸ C) = p^a
  genQ : ∃ g : Fin d → G ⧸ C, Subgroup.closure (Set.range g) = ⊤
  minQ : ∀ k, (∃ g : Fin k → G ⧸ C, Subgroup.closure (Set.range g) = ⊤) → d ≤ k

private theorem down_exists
    {G : Type*} [Group G] [Finite G] {p a d : ℕ} [pp : Fact p.Prime]
    (hc : Nat.card G = p^(a+1)) (hd : d ≤ a)
    (hgen : ∃ g : Fin d → G, Subgroup.closure (Set.range g) = ⊤)
    (hmin : ∀ k, (∃ g : Fin k → G, Subgroup.closure (Set.range g) = ⊤) → d ≤ k) :
    Nonempty (Down (G := G) p a d) := by
  have hp : IsPGroup p G := IsPGroup.of_card hc
  have hφ : frattini G ≠ ⊥ := by
    intro h
    let e : (G ⧸ frattini G) ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot
    have he := frattini_card_of_rank hp d hgen hmin
    have heq : p^d = p^(a+1) := (he.symm.trans (Nat.card_congr e.toEquiv)).trans hc
    have hh := Nat.pow_right_injective pp.out.two_le heq
    omega
  obtain ⟨C,hn,_,hcz,hcp,hca,hRank⟩ := CentralFrattini.central_frattini_step hp hφ
  let _ : C.Normal := hn
  have hQ : Nat.card (G ⧸ C) = p^a := by
    apply Nat.mul_left_cancel pp.out.pos
    rw [hca,hc,pow_succ,mul_comm]
  exact ⟨⟨C,hn,hcz,hcp,hQ,(hRank d).mp hgen,fun k h => hmin k ((hRank k).mpr h)⟩⟩

/-- Count actual pairwise nonisomorphic finite groups of order p^a and
minimum generator rank d. No finiteness premise on the index set. -/
theorem pgroup_types_card {p : ℕ} [pp : Fact p.Prime] (a d : ℕ)
    {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (hc : ∀ i, Nat.card (G i) = p^a)
    (hgen : ∀ i, ∃ g : Fin d → G i, Subgroup.closure (Set.range g) = ⊤)
    (hmin : ∀ i k, (∃ g : Fin k → G i, Subgroup.closure (Set.range g) = ⊤) → d ≤ k) :
    Finite I ∧ Nat.card I ≤ p^(d*a*(a-d)/2) := by
  classical
  by_cases hi : IsEmpty I
  · let _ := hi
    exact ⟨inferInstance, by simp⟩
  have hda : d ≤ a := by
    let i : I := Classical.choice (not_isEmpty_iff.mp hi)
    exact (RankedPresentation.bounded_presentation p d a (hc i) (hgen i) (hmin i)).1
  induction a generalizing I G with
  | zero =>
    have hd : d = 0 := Nat.eq_zero_of_le_zero hda
    subst d
    simpa using type_card_base G different hc
      (fun i => frattini_card_of_rank (IsPGroup.of_card (hc i)) 0 (hgen i) (hmin i))
  | succ a ih =>
    by_cases he : d = a+1
    · subst d
      simpa using type_card_base G different hc
        (fun i => frattini_card_of_rank (IsPGroup.of_card (hc i)) (a+1) (hgen i) (hmin i))
    have hd : d ≤ a := by omega
    let t (i : I) : Down (G := G i) p a d :=
      Classical.choice (down_exists (hc i) hd (hgen i) (hmin i))
    let _ : ∀ i, (t i).C.Normal := fun i => (t i).normal
    let Q (i : I) := (G i) ⧸ (t i).C
    let e : Setoid I :=
      { r := fun i j => Nonempty (Q i ≃* Q j)
        iseqv := ⟨fun i => ⟨MulEquiv.refl _⟩,
          fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩ }
    let J := Quotient e
    let u : I → J := Quotient.mk e
    have dj : ∀ {j k : J}, Nonempty (Q j.out ≃* Q k.out) → j = k := by
      intro j k h
      have heq : u j.out = u k.out := Quotient.sound h
      simpa only [u, Quotient.out_eq'] using heq
    have nj : ¬ IsEmpty J := by
      intro h
      let _ := h
      exact hi ⟨fun i => isEmptyElim (u i)⟩
    obtain ⟨jfin,jcard⟩ := ih (fun j : J => Q j.out) dj
      (fun j => (t j.out).cardQ) (fun j => (t j.out).genQ) (fun j => (t j.out).minQ)
      nj hd
    let _ : Fintype J := Fintype.ofFinite J
    let fiber (j : J) := {i : I // u i = j}
    have fb (j : J) : Finite (fiber j) ∧
        Nat.card (fiber j) ≤ p^(d*(d+1)/2+d*(a-d)) := by
      obtain ⟨_,R,hRf,hRc,⟨er⟩⟩ := RankedPresentation.bounded_presentation p d a
        (t j.out).cardQ (t j.out).genQ (t j.out).minQ
      let _ : Finite R := hRf.to_subtype
      have hf (i : fiber j) : ∃ q : G i.val →* PresentedGroup R,
          Function.Surjective q ∧ Nat.card q.ker = p ∧ q.ker ≤ Subgroup.center (G i.val) := by
        have hq : u i.val = u j.out := i.property.trans (Quotient.out_eq' j).symm
        obtain ⟨v⟩ : Nonempty (Q i.val ≃* Q j.out) := Quotient.exact hq
        let iso := v.trans er.symm
        let q := iso.toMonoidHom.comp (QuotientGroup.mk' (t i.val).C)
        have hk : q.ker = (t i.val).C := by
          rw [MonoidHom.ker_comp_of_injective _ _ iso.injective, QuotientGroup.ker_mk']
        exact ⟨q,iso.surjective.comp (QuotientGroup.mk'_surjective _),
          hk.symm ▸ (t i.val).cardC,hk.symm ▸ (t i.val).central⟩
      obtain ⟨fin,hh⟩ := prime_central_fiber_card R p (fun i : fiber j => G i.val)
        (fun h => Subtype.ext (different h)) hf
      rw [Nat.card_coe_set_eq] at hh
      exact ⟨fin,hh.trans (Nat.pow_le_pow_right pp.out.pos hRc)⟩
    let _ : ∀ j, Finite (fiber j) := fun j => (fb j).1
    refine ⟨Finite.of_equiv _ (Equiv.sigmaFiberEquiv u),?_⟩
    calc
      Nat.card I = ∑ j, Nat.card (fiber j) := by
        rw [← Nat.card_sigma]
        exact Nat.card_congr (Equiv.sigmaFiberEquiv u).symm
      _ ≤ ∑ _ : J, p^(d*(d+1)/2+d*(a-d)) :=
        Finset.sum_le_sum fun j _ => (fb j).2
      _ = Nat.card J * p^(d*(d+1)/2+d*(a-d)) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
        rfl
      _ ≤ p^(d*a*(a-d)/2) * p^(d*(d+1)/2+d*(a-d)) := Nat.mul_le_mul_right _ jcard
      _ = p^(d*(a+1)*(a+1-d)/2) := by rw [← pow_add,exponent_step d a hd]

end RankedTypeCount
