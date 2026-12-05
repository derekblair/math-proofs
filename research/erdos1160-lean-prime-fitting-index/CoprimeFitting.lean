import OddHallSection
import SolublePresentation
import SolubleFitting
import NilpotentOddComparison

namespace CoprimeFitting
open scoped BigOperators

theorem split_type {G N Q : Type*} [Group G] [Group N] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q) (e : N ≃* q.ker)
    (hc : (Nat.card N).Coprime (Nat.card Q)) :
    ∃ a : Q →* MulAut N, Nonempty (SemidirectProduct N Q a ≃* G) := by
  have hce : Nat.card N = Nat.card q.ker := Nat.card_congr e.toEquiv
  obtain ⟨s,hs⟩ := OddHallSection.section_of_coprime q hq (hce ▸ hc)
  let act := (MulAut.congr e.symm).toMonoidHom.comp ((MulAut.conjNormal (H := q.ker)).comp s)
  let im := q.ker.subtype.comp e.toMonoidHom
  let F := SemidirectProduct.lift (φ := act) im s (by
    intro a
    ext n
    change ((e (e.symm ((MulAut.conjNormal (H := q.ker) (s a)) (e n)))) : G) =
      s a * (e n : G) * (s a)⁻¹
    rw [e.apply_symm_apply]
    rfl)
  have ev (u : SemidirectProduct N Q act) : F u = im u.left * s u.right := rfl
  have imq (u : N) : q (im u) = 1 := (e u).property
  have fi : Function.Injective F := by
    intro u v he
    have h1 : u.right = v.right := by
      have h := congrArg q he
      simpa only [ev,map_mul,imq,hs,one_mul] using h
    have h2 : im u.left = im v.left := by
      rw [ev,ev,h1] at he
      exact mul_right_cancel he
    have h3 : u.left = v.left := e.injective (Subtype.ext h2)
    exact SemidirectProduct.ext h3 h1
  have fs : Function.Surjective F := by
    intro z
    have hz : z*(s (q z))⁻¹ ∈ q.ker := by
      apply MonoidHom.mem_ker.mpr
      simp [hs]
    refine ⟨⟨e.symm ⟨_,hz⟩,q z⟩,?_⟩
    rw [ev]
    change ((e (e.symm ⟨_,hz⟩) : q.ker) : G) * s (q z) = z
    rw [e.apply_symm_apply]
    change z*(s (q z))⁻¹*s (q z) = z
    group
  exact ⟨act,⟨MulEquiv.ofBijective F ⟨fi,fs⟩⟩⟩

theorem card_actions_le {N Q X : Type*} [Group N] [Finite N] [Group Q] [Finite X]
    (g : X → Q) (hgen : Subgroup.closure (Set.range g) = ⊤) :
    Finite (Q →* MulAut N) ∧ Nat.card (Q →* MulAut N) ≤ Nat.card (N ≃* N)^Nat.card X := by
  let r (f : Q →* MulAut N) (x : X) := f (g x)
  have ri : Function.Injective r := by
    intro f h he
    apply MonoidHom.ext
    intro z
    have ht : Subgroup.closure (Set.range g) ≤ MonoidHom.eqLocus f h := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x,rfl⟩
      exact congrFun he x
    rw [hgen] at ht
    exact ht (Subgroup.mem_top z)
  exact ⟨Finite.of_injective _ ri,(Nat.card_le_card_of_injective _ ri).trans_eq Nat.card_fun⟩

theorem split_fiber_bound
    {I N Q X : Type*} [Group N] [Finite N] [Group Q] [Finite X]
    (G : I → Type*) [∀ i, Group (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (g : X → Q) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hc : (Nat.card N).Coprime (Nat.card Q))
    (exactness : ∀ i, ∃ q : G i →* Q, Function.Surjective q ∧ Nonempty (N ≃* q.ker)) :
    Finite I ∧ Nat.card I ≤ Nat.card (N ≃* N)^Nat.card X := by
  classical
  have H (i : I) : ∃ a : Q →* MulAut N, Nonempty (SemidirectProduct N Q a ≃* G i) := by
    obtain ⟨q,hq,⟨e⟩⟩ := exactness i
    exact split_type q hq e hc
  choose a ha using H
  have ai : Function.Injective a := by
    intro i j h
    obtain ⟨ei⟩ := ha i
    have hj : Nonempty (SemidirectProduct N Q (a i) ≃* G j) := h ▸ ha j
    obtain ⟨ej⟩ := hj
    exact different ⟨ei.symm.trans ej⟩
  obtain ⟨hf,hb⟩ := card_actions_le (N := N) g hgen
  exact ⟨Finite.of_injective _ ai,(Nat.card_le_card_of_injective _ ai).trans hb⟩


theorem soluble_lifts {Q : Type*} [Group Q] [Finite Q] [Group.IsSolvable Q] :
    ∃ (X : Type) (g : X → Q), Finite X ∧ Nat.card X = (Nat.card Q).primeFactorsList.length ∧
      Subgroup.closure (Set.range g) = ⊤ := by
  obtain ⟨X,R,hf,hc,_,_,⟨e⟩⟩ := SolublePresentation.bounded_soluble _ (G := Q) rfl
  refine ⟨X,fun x => e (PresentedGroup.of x),hf,hc,?_⟩
  apply top_unique
  intro q _
  obtain ⟨v,rfl⟩ := e.surjective q
  change v ∈ (Subgroup.closure (Set.range (fun x : X => e (PresentedGroup.of x)))).comap e.toMonoidHom
  apply PresentedGroup.generated_by
  intro x
  exact Subgroup.subset_closure ⟨x,rfl⟩

theorem card_aut_soluble {N : Type*} [Group N] [Finite N] [Group.IsSolvable N] :
    Nat.card (N ≃* N) ≤ Nat.card N ^ (Nat.card N).primeFactorsList.length := by
  obtain ⟨X,g,hf,hc,hgen⟩ := soluble_lifts (Q := N)
  let eval (f : N ≃* N) (x : X) := f (g x)
  have hi : Function.Injective eval := by
    intro a b he
    apply MulEquiv.ext
    intro z
    have ht : Subgroup.closure (Set.range g) ≤ MonoidHom.eqLocus a.toMonoidHom b.toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x,rfl⟩
      exact congrFun he x
    rw [hgen] at ht
    exact ht (Subgroup.mem_top z)
  have h := Nat.card_le_card_of_injective eval hi
  rwa [Nat.card_fun,hc] at h

theorem split_fiber_soluble_quotient
    {I N Q : Type*} [Group N] [Finite N] [Group Q] [Finite Q] [Group.IsSolvable Q]
    (G : I → Type*) [∀ i, Group (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (hc : (Nat.card N).Coprime (Nat.card Q))
    (exactness : ∀ i, ∃ q : G i →* Q, Function.Surjective q ∧ Nonempty (N ≃* q.ker)) :
    Finite I ∧ Nat.card I ≤ Nat.card (N ≃* N)^(Nat.card Q).primeFactorsList.length := by
  obtain ⟨X,g,hf,hxc,hgen⟩ := soluble_lifts (Q := Q)
  have h := split_fiber_bound G different g hgen hc exactness
  rwa [hxc] at h

theorem fitting_fiber_count
    {I N Q : Type*} [Group N] [Finite N] [Group Q] [Finite Q] [Group.IsSolvable Q]
    (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (kernels : ∀ i, Nonempty (N ≃* SolubleFitting.fitting (G := G i)))
    (quotients : ∀ i, Nonempty ((G i ⧸ SolubleFitting.fitting (G := G i)) ≃* Q))
    (hc : (Nat.card N).Coprime (Nat.card Q)) :
    Finite I ∧ Nat.card I ≤ Nat.card (N ≃* N)^(Nat.card Q).primeFactorsList.length := by
  apply split_fiber_soluble_quotient G different hc
  intro i
  obtain ⟨en⟩ := kernels i
  obtain ⟨eq⟩ := quotients i
  let F := SolubleFitting.fitting (G := G i)
  let q := eq.toMonoidHom.comp (QuotientGroup.mk' F)
  have hq : q.ker = F := by
    rw [MonoidHom.ker_comp_of_injective _ _ eq.injective,QuotientGroup.ker_mk']
  exact ⟨q,eq.surjective.comp (QuotientGroup.mk'_surjective F),⟨en.trans (MulEquiv.subgroupCongr hq.symm)⟩⟩



def relatorCharge (k q : ℕ) : ℕ :=
  if k.Coprime q then 0 else q.primeFactorsList.length * (q.primeFactorsList.length+1)/2

theorem fitting_fiber_general
    {I N Q : Type*} [Group N] [Finite N] [Group Q] [Finite Q] [Group.IsSolvable Q]
    (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (kernels : ∀ i, Nonempty (N ≃* SolubleFitting.fitting (G := G i)))
    (quotients : ∀ i, Nonempty ((G i ⧸ SolubleFitting.fitting (G := G i)) ≃* Q)) :
    Finite I ∧ Nat.card I ≤ Nat.card (N ≃* N)^(Nat.card Q).primeFactorsList.length *
      Nat.card N^relatorCharge (Nat.card N) (Nat.card Q) := by
  by_cases hc : (Nat.card N).Coprime (Nat.card Q)
  · simpa only [relatorCharge, ite_eq_left hc, pow_zero, mul_one] using
      fitting_fiber_count G different kernels quotients hc
  · rw [relatorCharge,ite_eq_right hc]
    apply SolublePresentation.fixed_soluble_quotient_count G different
    intro i
    obtain ⟨en⟩ := kernels i
    obtain ⟨eq⟩ := quotients i
    let F := SolubleFitting.fitting (G := G i)
    let q := eq.toMonoidHom.comp (QuotientGroup.mk' F)
    have hq : q.ker = F := by
      rw [MonoidHom.ker_comp_of_injective _ _ eq.injective,QuotientGroup.ker_mk']
    exact ⟨q,eq.surjective.comp (QuotientGroup.mk'_surjective F),⟨en.trans (MulEquiv.subgroupCongr hq.symm)⟩⟩

theorem finite_same_card (n : ℕ) {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (hc : ∀ i, Nat.card (G i) = n) (h0 : n ≠ 0) : Finite I := by
  classical
  let _ : ∀ i, Finite (G i) := fun i => Nat.finite_of_card_ne_zero ((hc i).trans_ne h0)
  let e (i : I) : G i ≃ Fin n := (Finite.equivFin (G i)).trans
    (finCongr (hc i))
  let mul (i : I) (x y : Fin n) := e i ((e i).symm x * (e i).symm y)
  apply Finite.of_injective mul
  intro i j he
  apply different
  refine ⟨{ (e i).trans (e j).symm with map_mul' := ?_ }⟩
  intro x y
  apply (e j).injective
  change e j ((e j).symm (e i (x*y))) =
    e j ((e j).symm (e i x) * (e j).symm (e i y))
  have hh := congrFun (congrFun he (e i x)) (e i y)
  simpa only [mul, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using hh

theorem fitting_partition_bound {I : Type*}
    (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (k q : ℕ) (hk0 : k ≠ 0) (hq0 : q ≠ 0)
    (hk : ∀ i, Nat.card (SolubleFitting.fitting (G := G i)) = k)
    (hq : ∀ i, Nat.card (G i ⧸ SolubleFitting.fitting (G := G i)) = q) :
    let K (i : I) := SolubleFitting.fitting (G := G i)
    let Q (i : I) := G i ⧸ K i
    let KN := Quotient (NilpotentOddComparison.typeSetoid (fun i => (K i : Type _)))
    let QN := Quotient (NilpotentOddComparison.typeSetoid Q)
    Finite KN ∧ Finite QN ∧ Finite I ∧
    Nat.card I ≤ Nat.card KN * Nat.card QN *
      k ^ (k.primeFactorsList.length * q.primeFactorsList.length + relatorCharge k q) := by
  classical
  let K (i : I) := SolubleFitting.fitting (G := G i)
  let Q (i : I) := G i ⧸ K i
  let kt := NilpotentOddComparison.typeSetoid (fun i => (K i : Type _))
  let qt := NilpotentOddComparison.typeSetoid Q
  let KN := Quotient kt
  let QN := Quotient qt
  let kq : I → KN := Quotient.mk _
  let qq : I → QN := Quotient.mk _
  have hKn : ∀ {i j : KN}, Nonempty (K i.out ≃* K j.out) → i=j := by
    intro i j he
    have h : kq i.out = kq j.out := Quotient.sound he
    simpa only [kq,Quotient.out_eq'] using h
  have hQn : ∀ {i j : QN}, Nonempty (Q i.out ≃* Q j.out) → i=j := by
    intro i j he
    have h : qq i.out = qq j.out := Quotient.sound he
    simpa only [qq,Quotient.out_eq'] using h
  let fk : Finite KN := finite_same_card k (fun i : KN => K i.out) hKn (fun i => hk i.out) hk0
  let fq : Finite QN := finite_same_card q (fun i : QN => Q i.out) hQn (fun i => hq i.out) hq0
  let _ : Fintype (KN × QN) := Fintype.ofFinite _
  let map : I → KN × QN := fun i => (kq i,qq i)
  let F (p : KN × QN) := {i : I // map i = p}
  let U := k ^ (k.primeFactorsList.length * q.primeFactorsList.length + relatorCharge k q)
  have H (p : KN × QN) : Finite (F p) ∧ Nat.card (F p) ≤ U := by
    have a (i : F p) : Nonempty (K p.1.out ≃* K i.val) := by
      exact @Quotient.exact _ kt _ _ ((Quotient.out_eq' p.1).trans (congrArg Prod.fst i.property).symm)
    have b (i : F p) : Nonempty (Q i.val ≃* Q p.2.out) := by
      exact @Quotient.exact _ qt _ _ ((congrArg Prod.snd i.property).trans (Quotient.out_eq' p.2).symm)
    obtain ⟨hf,hB⟩ := fitting_fiber_general (fun i : F p => G i.val)
      (fun h => Subtype.ext (different h)) a b
    have aut := card_aut_soluble (N := K p.1.out)
    rw [hk] at aut
    rw [hk,hq] at hB
    refine ⟨hf,hB.trans ?_⟩
    dsimp [U]
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left aut _)
  let _ : ∀ p, Finite (F p) := fun p => (H p).1
  refine ⟨fk,fq,Finite.of_equiv _ (Equiv.sigmaFiberEquiv map),?_⟩
  calc
    Nat.card I = ∑ p, Nat.card (F p) := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv map).symm
    _ ≤ ∑ _ : KN × QN, U := Finset.sum_le_sum fun p _ => (H p).2
    _ = Nat.card (KN × QN) * U := by
      simp [Nat.card_eq_fintype_card]
    _ = _ := by rw [Nat.card_prod]


theorem fitting_partition_sylow_bound {I : Type*}
    (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (k q : ℕ) (hk0 : k ≠ 0) (hq0 : q ≠ 0)
    (hk : ∀ i, Nat.card (SolubleFitting.fitting (G := G i)) = k)
    (hq : ∀ i, Nat.card (G i ⧸ SolubleFitting.fitting (G := G i)) = q) :
    let QN := Quotient (NilpotentOddComparison.typeSetoid (fun i =>
      G i ⧸ SolubleFitting.fitting (G := G i)))
    Finite QN ∧ Finite I ∧
    Nat.card I ≤ (∏ p : NilpotentOddComparison.Primes k,
      (k.factorization p+1)*p.val^((k.factorization p)^3/8)) *
      Nat.card QN * k ^ (k.primeFactorsList.length * q.primeFactorsList.length + relatorCharge k q) := by
  let K (i : I) := SolubleFitting.fitting (G := G i)
  let kt := NilpotentOddComparison.typeSetoid (fun i => (K i : Type _))
  let KN := Quotient kt
  let kq : I → KN := Quotient.mk _
  have hKn : ∀ {i j : KN}, Nonempty (K i.out ≃* K j.out) → i=j := by
    intro i j he
    have h : kq i.out = kq j.out := Quotient.sound he
    simpa only [kq,Quotient.out_eq'] using h
  let _ : ∀ j : KN, Group.IsNilpotent (K j.out) := fun j =>
    SolubleFitting.fitting_nilpotent (G := G j.out)
  obtain ⟨_,hKN⟩ := NilpotentOddComparison.sylowTypeBound k (fun i : KN => K i.out)
    hKn (fun i => hk i.out)
  obtain ⟨_,hQf,hIf,hI⟩ := fitting_partition_bound G different k q hk0 hq0 hk hq
  exact ⟨hQf,hIf,hI.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKN))⟩

end CoprimeFitting
