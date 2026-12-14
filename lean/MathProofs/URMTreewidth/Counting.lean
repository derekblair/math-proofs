import MathProofs.URMTreewidth.State
import MathProofs.URMTreewidth.Certificate
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact Signed Counting: Delannoy Gluing and Signed Bridge-Peeling

Formalizes the algebraic and graph-theoretic foundations for exact counting of uniquely restricted
matchings (companion theorem of PR #145):
1. `neg_one_pow_sub`, `delannoyMass`, `signedPeelMass`: exact algebraic identities for optional-tie
   signed Delannoy interleavings and signed subset peeling.
2. `signed_sum_jointOrder2`: exact signed sum `∑ jo : JointOrder2 a b, (-1)^jo.L = (-1)^(a + b)`.
3. `signed_sum_jointOrder2_pinned`: exact signed gluing sum over all joint weak orders of two
   chains `Fin a` and `Fin b` pinned to agree on `c` shared anchor levels, yielding `(-1)^(a+b-c)`.
4. `WeakOrder X`: canonical finite weak orders on a finite type `X`, with `signedGlue_weakOrder`
   extending `signed_sum_jointOrder2_pinned` to arbitrary finite sheets agreeing on a shared subset.
5. `signedPeel_urm_indicator`: for every finite simple graph `G` and every matching `M` of `G`,
   summing `(-1)^(|M| - k)` over all valid `k`-batch bridge-peeling weak orders of `M` yields
   `1` if `IsUniquelyRestricted G M` and `0` otherwise.
6. `sum_peelSum_eq_card_urm` and `sum_peelSum_size_eq_card_urm`: exact total and fixed-size URM
   counting identities over all finite simple graphs.
-/

namespace URMTreewidth

open Finset

section AlgebraicIdentities

/-- Over `ℤ`, when `b ≤ a`, `(-1)^(a - b) = (-1)^(a + b)` since `(a + b) - (a - b) = 2b`. -/
lemma neg_one_pow_sub {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ (a + b) := by
  have hEq : a + b = (a - b) + 2 * b := by omega
  rw [hEq, pow_add, pow_mul]
  norm_num

/-- Abstract signed optional-tie Delannoy recurrence: if `D a 0 = (-1)^a`, `D 0 b = (-1)^b`, and
`D (a + 1) (b + 1) = -D a (b + 1) - D (a + 1) b - D a b`, then `D a b = (-1)^(a + b)`. -/
theorem delannoyMass (D : ℕ → ℕ → ℤ)
    (hL : ∀ a, D a 0 = (-1 : ℤ) ^ a)
    (hR : ∀ b, D 0 b = (-1 : ℤ) ^ b)
    (hS : ∀ a b, D (a + 1) (b + 1) = -D a (b + 1) - D (a + 1) b - D a b) :
    ∀ a b, D a b = (-1 : ℤ) ^ (a + b) := by
  have claim (n : ℕ) : ∀ a b, a + b = n → D a b = (-1 : ℤ) ^ (a + b) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hn
      rcases a with _ | a <;> rcases b with _ | b
      · simpa using hL 0
      · simpa using hR (b + 1)
      · simpa using hL (a + 1)
      · rw [hS, ih _ (by omega) _ _ rfl, ih _ (by omega) _ _ rfl, ih _ (by omega) _ _ rfl]
        rw [show a + (b + 1) = a + b + 1 by omega, show a + 1 + b = a + b + 1 by omega,
          show a + 1 + (b + 1) = (a + b + 1) + 1 by omega]
        simp only [pow_succ]
        ring
  exact fun a b => claim (a + b) a b rfl

/-- Alternating cardinality sum over the powerset of any nonempty finite set vanishes:
`∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = 0`. -/
private lemma sum_powerset_neg_one_pow_card_eq_zero {E : Type*} [DecidableEq E]
    {S : Finset E} (hne : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = 0 := by
  obtain ⟨a, ha⟩ := hne
  let S' := S.erase a
  have hS : S = insert a S' := (insert_erase ha).symm
  have ha' : a ∉ S' := notMem_erase a S
  rw [hS, powerset_insert]
  have hdisj : Disjoint S'.powerset (S'.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨U, _, rfl⟩ := mem_image.1 hT2
    exact ha' (mem_powerset.1 hT1 (mem_insert_self a U))
  rw [Finset.sum_union hdisj, Finset.sum_image]
  · have hsum : ∑ T ∈ S'.powerset, (-1 : ℤ) ^ (insert a T).card =
        -(∑ T ∈ S'.powerset, (-1 : ℤ) ^ T.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun h => ha' (mem_powerset.1 hT h)
      rw [card_insert_of_notMem haT, pow_succ]; ring
    rw [hsum]; omega
  · intro U₁ hU₁ U₂ hU₂ heq
    have ha1 : a ∉ U₁ := fun h => ha' (mem_powerset.1 hU₁ h)
    have ha2 : a ∉ U₂ := fun h => ha' (mem_powerset.1 hU₂ h)
    have := congrArg (fun X => X.erase a) heq
    simpa [erase_insert ha1, erase_insert ha2] using this

/-- Abstract signed bridge-peeling cancellation: if every nonempty `S` has a nonempty deletable
subset `R S ⊆ S` and `F S` satisfies the alternating batch-peeling recurrence with `F ∅ = 1`,
then `F S = 1` for every finite set `S`. -/
theorem signedPeelMass {E : Type*} [DecidableEq E]
    (R : Finset E → Finset E) (F : Finset E → ℤ)
    (hsub : ∀ S, R S ⊆ S) (hne : ∀ S, S.Nonempty → (R S).Nonempty)
    (h0 : F ∅ = 1)
    (hS : ∀ S, S.Nonempty →
      F S = -(∑ T ∈ (R S).powerset.erase ∅, (-1 : ℤ) ^ T.card * F (S \ T))) :
    ∀ S, F S = 1 := by
  have claim (n : ℕ) : ∀ S : Finset E, S.card = n → F S = 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hn
      by_cases hs : S.Nonempty
      · rw [hS S hs]
        have replace : (∑ T ∈ (R S).powerset.erase ∅, (-1 : ℤ) ^ T.card * F (S \ T)) =
            ∑ T ∈ (R S).powerset.erase ∅, (-1 : ℤ) ^ T.card := by
          apply Finset.sum_congr rfl
          intro T hT
          have hT' := Finset.mem_erase.mp hT
          have sub := (Finset.mem_powerset.mp hT'.2).trans (hsub S)
          have hpos : 0 < T.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT'.1)
          have hlt : (S \ T).card < n := by
            rw [← hn, Finset.card_sdiff_of_subset sub]
            have hle := Finset.card_le_card sub
            omega
          rw [ih _ hlt _ rfl, mul_one]
        rw [replace]
        have balance := sum_powerset_neg_one_pow_card_eq_zero (hne S hs)
        have un := Finset.sum_erase_add
          (s := (R S).powerset) (a := (∅ : Finset E))
          (fun T : Finset E => (-1 : ℤ) ^ T.card) (Finset.empty_mem_powerset _)
        simp only [Finset.card_empty, pow_zero] at un
        omega
      · simpa [Finset.not_nonempty_iff_eq_empty.mp hs] using h0
  exact fun S => claim S.card S rfl

end AlgebraicIdentities

section JointOrderSums

/-- Any strictly monotone endomorphism of `Fin k` is the identity. -/
private lemma strictMono_fin_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) (i : Fin k) :
    f i = i := by
  have hge : ∀ x : Fin k, x.val ≤ (f x).val := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt := hf (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      have := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
  have hle : ∀ d : ℕ, ∀ x : Fin k, k - 1 - x.val = d → (f x).val ≤ x.val := by
    intro d
    induction d with
    | zero => intro x hx; have := (f x).isLt; omega
    | succ d ih =>
      intro x hx
      have hx1 : x.val + 1 < k := by omega
      have hlt : (f x).val < (f ⟨x.val + 1, hx1⟩).val :=
        hf (show x < ⟨x.val + 1, hx1⟩ from Nat.lt_succ_self x.val)
      have hnext : (f ⟨x.val + 1, hx1⟩).val ≤ x.val + 1 := ih ⟨x.val + 1, hx1⟩ (by simp; omega)
      omega
  exact Fin.ext (le_antisymm (hle (k - 1 - i.val) i rfl) (hge i))

/-- Extensionality for `JointOrder2 a b`. -/
private lemma jointOrder2_ext {a b : ℕ} {j₁ j₂ : JointOrder2 a b}
    (hL : j₁.L = j₂.L)
    (h₁ : ∀ i : Fin a, (j₁.ι₁ i).val = (j₂.ι₁ i).val)
    (h₂ : ∀ j : Fin b, (j₁.ι₂ j).val = (j₂.ι₂ j).val) : j₁ = j₂ := by
  cases j₁ with
  | mk L₁ ι₁₁ ι₁₂ m₁₁ m₁₂ s₁ =>
    cases j₂ with
    | mk L₂ ι₂₁ ι₂₂ m₂₁ m₂₂ s₂ =>
      simp only at hL h₁ h₂
      subst hL
      have e₁ : ι₁₁ = ι₂₁ := funext fun i => Fin.ext (h₁ i)
      have e₂ : ι₁₂ = ι₂₂ := funext fun j => Fin.ext (h₂ j)
      subst e₁; subst e₂; rfl

/-- Helper: if `f : Fin (n + 1) → Fin L` is strictly monotone, then
`f (Fin.castSucc i) < f (Fin.last n)`. -/
private lemma strictMono_castSucc_lt_last {n L : ℕ} {f : Fin (n + 1) → Fin L}
    (hf : StrictMono f) (i : Fin n) :
    f i.castSucc < f (Fin.last n) :=
  hf (Fin.castSucc_lt_last i)

/-- Every `JointOrder2 a 0` is unique, with `L = a`. -/
private def jointOrder2ZeroRight (a : ℕ) : JointOrder2 a 0 where
  L := ⟨a, by omega⟩
  ι₁ := id
  ι₂ := Fin.elim0
  mono₁ := fun _ _ h => h
  mono₂ := fun i => Fin.elim0 i
  surj := fun j => Or.inl ⟨j, rfl⟩

private lemma jointOrder2_eq_zeroRight {a : ℕ} (jo : JointOrder2 a 0) :
    jo = jointOrder2ZeroRight a := by
  have hsurj₁ : Function.Surjective jo.ι₁ := fun j => by
    rcases jo.surj j with ⟨i, hi⟩ | ⟨i, _⟩
    · exact ⟨i, hi⟩
    · exact Fin.elim0 i
  have hL : jo.L.val = a := by
    have h1 := Fintype.card_le_of_injective jo.ι₁ jo.mono₁.injective
    have h2 := Fintype.card_le_of_surjective jo.ι₁ hsurj₁
    simp only [Fintype.card_fin] at h1 h2
    omega
  refine jointOrder2_ext (Fin.ext hL) (fun i => ?_) (fun i => Fin.elim0 i)
  let f : Fin a → Fin a := fun x => ⟨(jo.ι₁ x).val, by omega⟩
  have hf : StrictMono f := fun _ _ hxy => jo.mono₁ hxy
  exact congrArg Fin.val (strictMono_fin_eq_id hf i)

/-- Every `JointOrder2 0 b` is unique, with `L = b`. -/
private def jointOrder2ZeroLeft (b : ℕ) : JointOrder2 0 b where
  L := ⟨b, by omega⟩
  ι₁ := Fin.elim0
  ι₂ := id
  mono₁ := fun i => Fin.elim0 i
  mono₂ := fun _ _ h => h
  surj := fun j => Or.inr ⟨j, rfl⟩

private lemma jointOrder2_eq_zeroLeft {b : ℕ} (jo : JointOrder2 0 b) :
    jo = jointOrder2ZeroLeft b := by
  have hsurj₂ : Function.Surjective jo.ι₂ := fun j => by
    rcases jo.surj j with ⟨i, _⟩ | ⟨i, hi⟩
    · exact Fin.elim0 i
    · exact ⟨i, hi⟩
  have hL : jo.L.val = b := by
    have h1 := Fintype.card_le_of_injective jo.ι₂ jo.mono₂.injective
    have h2 := Fintype.card_le_of_surjective jo.ι₂ hsurj₂
    simp only [Fintype.card_fin] at h1 h2
    omega
  refine jointOrder2_ext (Fin.ext hL) (fun i => Fin.elim0 i) (fun j => ?_)
  let f : Fin b → Fin b := fun x => ⟨(jo.ι₂ x).val, by omega⟩
  have hf : StrictMono f := fun _ _ hxy => jo.mono₂ hxy
  exact congrArg Fin.val (strictMono_fin_eq_id hf j)

/-- Append a new top level coming solely from the left chain to `JointOrder2 a (b + 1)`. -/
private def pushLeft {a b : ℕ} (jo : JointOrder2 a (b + 1)) : JointOrder2 (a + 1) (b + 1) where
  L := ⟨jo.L.val + 1, by have := jo.L.isLt; omega⟩
  ι₁ := Fin.snoc (fun i => (jo.ι₁ i).castSucc) (Fin.last jo.L.val)
  ι₂ := fun j => (jo.ι₂ j).castSucc
  mono₁ := by
    intro x y
    refine Fin.lastCases (fun hxy => False.elim (not_lt_of_ge (Fin.le_last y) hxy))
      (fun x' => Fin.lastCases
        (fun _ => by simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Fin.castSucc_lt_last _)
        (fun y' hxy => by
          simp only [Fin.snoc_castSucc]
          exact jo.mono₁ (Fin.castSucc_lt_castSucc_iff.1 hxy)) y) x
  mono₂ := fun _ _ h => jo.mono₂ h
  surj := fun j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · exact Or.inl ⟨Fin.last a, by simp⟩
    · rcases jo.surj j' with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨i.castSucc, by simp [hi]⟩
      · exact Or.inr ⟨i, by simp [hi]⟩

/-- Append a new top level coming solely from the right chain to `JointOrder2 (a + 1) b`. -/
private def pushRight {a b : ℕ} (jo : JointOrder2 (a + 1) b) : JointOrder2 (a + 1) (b + 1) where
  L := ⟨jo.L.val + 1, by have := jo.L.isLt; omega⟩
  ι₁ := fun i => (jo.ι₁ i).castSucc
  ι₂ := Fin.snoc (fun j => (jo.ι₂ j).castSucc) (Fin.last jo.L.val)
  mono₁ := fun _ _ h => jo.mono₁ h
  mono₂ := by
    intro x y
    refine Fin.lastCases (fun hxy => False.elim (not_lt_of_ge (Fin.le_last y) hxy))
      (fun x' => Fin.lastCases
        (fun _ => by simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Fin.castSucc_lt_last _)
        (fun y' hxy => by
          simp only [Fin.snoc_castSucc]
          exact jo.mono₂ (Fin.castSucc_lt_castSucc_iff.1 hxy)) y) x
  surj := fun j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · exact Or.inr ⟨Fin.last b, by simp⟩
    · rcases jo.surj j' with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨i, by simp [hi]⟩
      · exact Or.inr ⟨i.castSucc, by simp [hi]⟩

/-- Append a tied top level coming from both chains to `JointOrder2 a b`. -/
private def pushBoth {a b : ℕ} (jo : JointOrder2 a b) : JointOrder2 (a + 1) (b + 1) where
  L := ⟨jo.L.val + 1, by have := jo.L.isLt; omega⟩
  ι₁ := Fin.snoc (fun i => (jo.ι₁ i).castSucc) (Fin.last jo.L.val)
  ι₂ := Fin.snoc (fun j => (jo.ι₂ j).castSucc) (Fin.last jo.L.val)
  mono₁ := by
    intro x y
    refine Fin.lastCases (fun hxy => False.elim (not_lt_of_ge (Fin.le_last y) hxy))
      (fun x' => Fin.lastCases
        (fun _ => by simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Fin.castSucc_lt_last _)
        (fun y' hxy => by
          simp only [Fin.snoc_castSucc]
          exact jo.mono₁ (Fin.castSucc_lt_castSucc_iff.1 hxy)) y) x
  mono₂ := by
    intro x y
    refine Fin.lastCases (fun hxy => False.elim (not_lt_of_ge (Fin.le_last y) hxy))
      (fun x' => Fin.lastCases
        (fun _ => by simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Fin.castSucc_lt_last _)
        (fun y' hxy => by
          simp only [Fin.snoc_castSucc]
          exact jo.mono₂ (Fin.castSucc_lt_castSucc_iff.1 hxy)) y) x
  surj := fun j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · exact Or.inl ⟨Fin.last a, by simp⟩
    · rcases jo.surj j' with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨i.castSucc, by simp [hi]⟩
      · exact Or.inr ⟨i.castSucc, by simp [hi]⟩

/-- Explicit Delannoy step bijection splitting `JointOrder2 (a + 1) (b + 1)` by whether the top
level is hit only by the left chain, only by the right chain, or by both. -/
private def jointOrder2SuccEquiv (a b : ℕ) :
    (JointOrder2 a (b + 1) ⊕ JointOrder2 (a + 1) b) ⊕ JointOrder2 a b ≃
      JointOrder2 (a + 1) (b + 1) where
  toFun
    | Sum.inl (Sum.inl jo) => pushLeft jo
    | Sum.inl (Sum.inr jo) => pushRight jo
    | Sum.inr jo => pushBoth jo
  invFun jo :=
    have hLpos : 0 < jo.L.val := Nat.lt_of_le_of_lt (Nat.zero_le _) (jo.ι₁ 0).isLt
    let top : Fin jo.L.val := ⟨jo.L.val - 1, by omega⟩
    have htop_hit : jo.ι₁ (Fin.last a) = top ∨ jo.ι₂ (Fin.last b) = top := by
      rcases jo.surj top with ⟨i, hi⟩ | ⟨j, hj⟩
      · left
        apply le_antisymm
        · exact Nat.le_sub_one_of_lt (jo.ι₁ (Fin.last a)).isLt
        · rw [← hi]; exact jo.mono₁.monotone (Fin.le_last i)
      · right
        apply le_antisymm
        · exact Nat.le_sub_one_of_lt (jo.ι₂ (Fin.last b)).isLt
        · rw [← hj]; exact jo.mono₂.monotone (Fin.le_last j)
    if h1 : jo.ι₁ (Fin.last a) = top then
      if h2 : jo.ι₂ (Fin.last b) = top then
        have hL_le : jo.L.val - 1 ≤ a + b := by
          have hex : ∀ k : Fin (jo.L.val - 1),
              ¬ (∃ i : Fin a, (jo.ι₁ i.castSucc).val = k.val) →
              ∃ j : Fin b, (jo.ι₂ j.castSucc).val = k.val := fun k hk1 => by
            rcases jo.surj ⟨k.val, by have := k.isLt; omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
            · refine Fin.lastCases (fun hi' => ?_)
                (fun i' hi' => False.elim (hk1 ⟨i', congrArg Fin.val hi'⟩)) i hi
              have h := congrArg Fin.val (h1.symm.trans hi')
              have hk := k.isLt; simp [top] at h; omega
            · refine Fin.lastCases (fun hj' => ?_)
                (fun j' hj' => ⟨j', congrArg Fin.val hj'⟩) j hj
              have h := congrArg Fin.val (h2.symm.trans hj')
              have hk := k.isLt; simp [top] at h; omega
          let g : Fin (jo.L.val - 1) → Fin a ⊕ Fin b := fun k =>
            if hk1 : ∃ i : Fin a, (jo.ι₁ i.castSucc).val = k.val then
              Sum.inl (Classical.choose hk1)
            else
              Sum.inr (Classical.choose (hex k hk1))
          have hg_inj : Function.Injective g := by
            intro k₁ k₂ heq
            dsimp only [g] at heq
            by_cases hk1 : ∃ i : Fin a, (jo.ι₁ i.castSucc).val = k₁.val
            · by_cases hk2 : ∃ i : Fin a, (jo.ι₁ i.castSucc).val = k₂.val
              · simp only [hk1, hk2, ↓reduceDIte] at heq
                have hs1 := Classical.choose_spec hk1
                have hs2 := Classical.choose_spec hk2
                rw [Sum.inl.inj heq] at hs1
                exact Fin.ext (hs1.symm.trans hs2)
              · simp only [hk1, hk2, ↓reduceDIte] at heq; cases heq
            · by_cases hk2 : ∃ i : Fin a, (jo.ι₁ i.castSucc).val = k₂.val
              · simp only [hk1, hk2, ↓reduceDIte] at heq; cases heq
              · simp only [hk1, hk2, ↓reduceDIte] at heq
                have hs1 := Classical.choose_spec (hex k₁ hk1)
                have hs2 := Classical.choose_spec (hex k₂ hk2)
                rw [Sum.inr.inj heq] at hs1
                exact Fin.ext (hs1.symm.trans hs2)
          have := Fintype.card_le_of_injective g hg_inj
          simpa only [Fintype.card_fin, Fintype.card_sum] using this
        Sum.inr
          { L := ⟨jo.L.val - 1, by omega⟩
            ι₁ := fun i => ⟨(jo.ι₁ i.castSucc).val, by
              have hlt := strictMono_castSucc_lt_last jo.mono₁ i
              rw [h1] at hlt; exact hlt⟩
            ι₂ := fun j => ⟨(jo.ι₂ j.castSucc).val, by
              have hlt := strictMono_castSucc_lt_last jo.mono₂ j
              rw [h2] at hlt; exact hlt⟩
            mono₁ := fun _ _ h => jo.mono₁ (Fin.castSucc_lt_castSucc_iff.2 h)
            mono₂ := fun _ _ h => jo.mono₂ (Fin.castSucc_lt_castSucc_iff.2 h)
            surj := fun k => by
              rcases jo.surj ⟨k.val, by have := k.isLt; omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
              · refine Fin.lastCases (fun hi' => ?_)
                  (fun i' hi' => Or.inl ⟨i', Fin.ext (by simpa using congrArg Fin.val hi')⟩) i hi
                have := congrArg Fin.val (h1.symm.trans hi')
                have hk := k.isLt; simp [top] at this; omega
              · refine Fin.lastCases (fun hj' => ?_)
                  (fun j' hj' => Or.inr ⟨j', Fin.ext (by simpa using congrArg Fin.val hj')⟩) j hj
                have := congrArg Fin.val (h2.symm.trans hj')
                have hk := k.isLt; simp [top] at this; omega }
      else
        Sum.inl (Sum.inl
          { L := ⟨jo.L.val - 1, by have := jo.L.isLt; omega⟩
            ι₁ := fun i => ⟨(jo.ι₁ i.castSucc).val, by
              have hlt := strictMono_castSucc_lt_last jo.mono₁ i
              rw [h1] at hlt; exact hlt⟩
            ι₂ := fun j => ⟨(jo.ι₂ j).val, by
              have hle : (jo.ι₂ j).val ≤ (jo.ι₂ (Fin.last b)).val :=
                jo.mono₂.monotone (Fin.le_last j)
              have hltL := (jo.ι₂ (Fin.last b)).isLt
              have hne : (jo.ι₂ (Fin.last b)).val ≠ jo.L.val - 1 := fun h => h2 (Fin.ext h)
              dsimp only; omega⟩
            mono₁ := fun _ _ h => jo.mono₁ (Fin.castSucc_lt_castSucc_iff.2 h)
            mono₂ := fun _ _ h => jo.mono₂ h
            surj := fun k => by
              rcases jo.surj ⟨k.val, by have := k.isLt; omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
              · refine Fin.lastCases (fun hi' => ?_)
                  (fun i' hi' => Or.inl ⟨i', Fin.ext (by simpa using congrArg Fin.val hi')⟩) i hi
                have := congrArg Fin.val (h1.symm.trans hi')
                have hk := k.isLt; simp [top] at this; omega
              · exact Or.inr ⟨j, Fin.ext (by simpa using congrArg Fin.val hj)⟩ })
    else
      have h2 : jo.ι₂ (Fin.last b) = top := htop_hit.resolve_left h1
      Sum.inl (Sum.inr
        { L := ⟨jo.L.val - 1, by have := jo.L.isLt; omega⟩
          ι₁ := fun i => ⟨(jo.ι₁ i).val, by
            have hle : (jo.ι₁ i).val ≤ (jo.ι₁ (Fin.last a)).val :=
              jo.mono₁.monotone (Fin.le_last i)
            have hltL := (jo.ι₁ (Fin.last a)).isLt
            have hne : (jo.ι₁ (Fin.last a)).val ≠ jo.L.val - 1 := fun h => h1 (Fin.ext h)
            dsimp only; omega⟩
          ι₂ := fun j => ⟨(jo.ι₂ j.castSucc).val, by
            have hlt := strictMono_castSucc_lt_last jo.mono₂ j
            rw [h2] at hlt; exact hlt⟩
          mono₁ := fun _ _ h => jo.mono₁ h
          mono₂ := fun _ _ h => jo.mono₂ (Fin.castSucc_lt_castSucc_iff.2 h)
          surj := fun k => by
            rcases jo.surj ⟨k.val, by have := k.isLt; omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
            · exact Or.inl ⟨i, Fin.ext (by simpa using congrArg Fin.val hi)⟩
            · refine Fin.lastCases (fun hj' => ?_)
                (fun j' hj' => Or.inr ⟨j', Fin.ext (by simpa using congrArg Fin.val hj')⟩) j hj
              have := congrArg Fin.val (h2.symm.trans hj')
              have hk := k.isLt; simp [top] at this; omega })
  left_inv x := by
    rcases x with (jo | jo) | jo
    · dsimp only
      have h1 : (pushLeft jo).ι₁ (Fin.last a) = ⟨(pushLeft jo).L.val - 1, by
          dsimp [pushLeft]; omega⟩ := Fin.ext (by simp [pushLeft])
      have h2 : (pushLeft jo).ι₂ (Fin.last b) ≠ ⟨(pushLeft jo).L.val - 1, by
          dsimp [pushLeft]; omega⟩ := by
        intro eq
        have h := congrArg Fin.val eq
        have hlt := (jo.ι₂ (Fin.last b)).isLt
        simp [pushLeft] at h; omega
      simp only [h1, h2, ↓reduceDIte]
      congr 2
      exact jointOrder2_ext (Fin.ext (by simp [pushLeft]))
        (fun i => by simp [pushLeft]) (fun j => by simp [pushLeft])
    · dsimp only
      have h1 : (pushRight jo).ι₁ (Fin.last a) ≠ ⟨(pushRight jo).L.val - 1, by
          dsimp [pushRight]; omega⟩ := by
        intro eq
        have h := congrArg Fin.val eq
        have hlt := (jo.ι₁ (Fin.last a)).isLt
        simp [pushRight] at h; omega
      simp only [h1, ↓reduceDIte]
      congr 2
      exact jointOrder2_ext (Fin.ext (by simp [pushRight]))
        (fun i => by simp [pushRight]) (fun j => by simp [pushRight])
    · dsimp only
      have h1 : (pushBoth jo).ι₁ (Fin.last a) = ⟨(pushBoth jo).L.val - 1, by
          dsimp [pushBoth]; omega⟩ := Fin.ext (by simp [pushBoth])
      have h2 : (pushBoth jo).ι₂ (Fin.last b) = ⟨(pushBoth jo).L.val - 1, by
          dsimp [pushBoth]; omega⟩ := Fin.ext (by simp [pushBoth])
      simp only [h1, h2, ↓reduceDIte]
      congr 1
      exact jointOrder2_ext (Fin.ext (by simp [pushBoth]))
        (fun i => by simp [pushBoth]) (fun j => by simp [pushBoth])
  right_inv jo := by
    have hLpos : 0 < jo.L.val := Nat.lt_of_le_of_lt (Nat.zero_le _) (jo.ι₁ 0).isLt
    dsimp only
    split_ifs with h1 h2
    · refine jointOrder2_ext (Fin.ext (by dsimp [pushBoth]; omega)) (fun i => ?_) (fun j => ?_)
      · refine Fin.lastCases ?_ (fun i' => by simp [pushBoth]) i
        simp [pushBoth]; exact (congrArg Fin.val h1).symm
      · refine Fin.lastCases ?_ (fun j' => by simp [pushBoth]) j
        simp [pushBoth]; exact (congrArg Fin.val h2).symm
    · refine jointOrder2_ext (Fin.ext (by dsimp [pushLeft]; omega)) (fun i => ?_) (fun j => rfl)
      refine Fin.lastCases ?_ (fun i' => by simp [pushLeft]) i
      simp [pushLeft]; exact (congrArg Fin.val h1).symm
    · have h2' : jo.ι₂ (Fin.last b) = ⟨jo.L.val - 1, by omega⟩ := by
        rcases jo.surj ⟨jo.L.val - 1, by omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
        · exfalso; apply h1
          apply Fin.ext
          apply le_antisymm (Nat.le_sub_one_of_lt (jo.ι₁ (Fin.last a)).isLt)
          have h := jo.mono₁.monotone (Fin.le_last i)
          rw [hi] at h; exact h
        · apply Fin.ext
          apply le_antisymm (Nat.le_sub_one_of_lt (jo.ι₂ (Fin.last b)).isLt)
          have h := jo.mono₂.monotone (Fin.le_last j)
          rw [hj] at h; exact h
      refine jointOrder2_ext (Fin.ext (by dsimp [pushRight]; omega)) (fun i => rfl) (fun j => ?_)
      refine Fin.lastCases ?_ (fun j' => by simp [pushRight]) j
      simp [pushRight]; exact (congrArg Fin.val h2').symm

/-- **Exact Signed Delannoy Interleaving Sum**: summing `(-1)^jo.L` over all joint weak orders
`jo : JointOrder2 a b` equals `(-1)^(a + b)`. -/
theorem signed_sum_jointOrder2 (a b : ℕ) :
    ∑ jo : JointOrder2 a b, (-1 : ℤ) ^ (jo.L : ℕ) = (-1 : ℤ) ^ (a + b) := by
  let D : ℕ → ℕ → ℤ := fun x y => ∑ jo : JointOrder2 x y, (-1 : ℤ) ^ (jo.L : ℕ)
  change D a b = (-1 : ℤ) ^ (a + b)
  refine delannoyMass D ?_ ?_ ?_ a b
  · intro x
    dsimp only [D]
    rw [Finset.sum_eq_single (jointOrder2ZeroRight x)]
    · rfl
    · intro jo _ hne; exact False.elim (hne (jointOrder2_eq_zeroRight jo))
    · intro h; exact False.elim (h (mem_univ _))
  · intro y
    dsimp only [D]
    rw [Finset.sum_eq_single (jointOrder2ZeroLeft y)]
    · rfl
    · intro jo _ hne; exact False.elim (hne (jointOrder2_eq_zeroLeft jo))
    · intro h; exact False.elim (h (mem_univ _))
  · intro x y
    dsimp only [D]
    let eqv := jointOrder2SuccEquiv x y
    have hsplit : ∑ jo : JointOrder2 (x + 1) (y + 1), (-1 : ℤ) ^ (jo.L : ℕ) =
        ∑ z : (JointOrder2 x (y + 1) ⊕ JointOrder2 (x + 1) y) ⊕ JointOrder2 x y,
          (-1 : ℤ) ^ ((eqv z).L : ℕ) := by
      symm
      refine Finset.sum_bij (fun z _ => eqv z) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => eqv.injective h)
        (fun jo _ => ⟨eqv.symm jo, mem_univ _, eqv.apply_symm_apply jo⟩)
        (fun _ _ => rfl)
    rw [hsplit, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∀ jo : JointOrder2 x (y + 1),
        (-1 : ℤ) ^ ((eqv (Sum.inl (Sum.inl jo))).L : ℕ) =
          -((-1 : ℤ) ^ (jo.L : ℕ)) := fun jo => by
      show (-1 : ℤ) ^ (jo.L.val + 1) = -((-1 : ℤ) ^ jo.L.val)
      rw [pow_succ]; ring
    have h2 : ∀ jo : JointOrder2 (x + 1) y,
        (-1 : ℤ) ^ ((eqv (Sum.inl (Sum.inr jo))).L : ℕ) =
          -((-1 : ℤ) ^ (jo.L : ℕ)) := fun jo => by
      show (-1 : ℤ) ^ (jo.L.val + 1) = -((-1 : ℤ) ^ jo.L.val)
      rw [pow_succ]; ring
    have h3 : ∀ jo : JointOrder2 x y,
        (-1 : ℤ) ^ ((eqv (Sum.inr jo)).L : ℕ) =
          -((-1 : ℤ) ^ (jo.L : ℕ)) := fun jo => by
      show (-1 : ℤ) ^ (jo.L.val + 1) = -((-1 : ℤ) ^ jo.L.val)
      rw [pow_succ]; ring
    simp only [h1, h2, h3, Finset.sum_neg_distrib]
    ring

/-- Predicate that a joint weak order `jo : JointOrder2 a b` pins anchor pairs `(α i, β i)` to the
exact same joint level for every `i : Fin c`. -/
def IsPinned {a b c : ℕ} (α : Fin c → Fin a) (β : Fin c → Fin b)
    (jo : JointOrder2 a b) : Prop :=
  ∀ i : Fin c, jo.ι₁ (α i) = jo.ι₂ (β i)

instance instDecidableIsPinned {a b c : ℕ} (α : Fin c → Fin a) (β : Fin c → Fin b)
    (jo : JointOrder2 a b) : Decidable (IsPinned α β jo) := by
  unfold IsPinned; infer_instance

/-- Concatenate a lower `JointOrder2 p q`, a single pinned anchor level, and an upper
`JointOrder2 (a - 1 - p) (b - 1 - q)` into a `JointOrder2 a b`. -/
private def spliceJointOrder2 {a b p q : ℕ} (hp : p < a) (hq : q < b)
    (jo₁ : JointOrder2 p q) (jo₂ : JointOrder2 (a - 1 - p) (b - 1 - q)) :
    JointOrder2 a b where
  L := ⟨jo₁.L.val + 1 + jo₂.L.val, by have := jo₁.L.isLt; have := jo₂.L.isLt; omega⟩
  ι₁ := fun i =>
    if hlt : i.val < p then
      ⟨(jo₁.ι₁ ⟨i.val, hlt⟩).val, by have := (jo₁.ι₁ ⟨i.val, hlt⟩).isLt; dsimp only; omega⟩
    else if heq : i.val = p then
      ⟨jo₁.L.val, by dsimp only; omega⟩
    else
      ⟨jo₁.L.val + 1 + (jo₂.ι₁ ⟨i.val - 1 - p, by omega⟩).val, by
        have := (jo₂.ι₁ ⟨i.val - 1 - p, by omega⟩).isLt; dsimp only; omega⟩
  ι₂ := fun j =>
    if hlt : j.val < q then
      ⟨(jo₁.ι₂ ⟨j.val, hlt⟩).val, by have := (jo₁.ι₂ ⟨j.val, hlt⟩).isLt; dsimp only; omega⟩
    else if heq : j.val = q then
      ⟨jo₁.L.val, by dsimp only; omega⟩
    else
      ⟨jo₁.L.val + 1 + (jo₂.ι₂ ⟨j.val - 1 - q, by omega⟩).val, by
        have := (jo₂.ι₂ ⟨j.val - 1 - q, by omega⟩).isLt; dsimp only; omega⟩
  mono₁ := by
    intro x y hxy
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact jo₁.mono₁ (show (⟨x.val, h1⟩ : Fin p) < ⟨y.val, h2⟩ from hxy)
    · exact (jo₁.ι₁ ⟨x.val, h1⟩).isLt
    · change (jo₁.ι₁ ⟨x.val, h1⟩).val < jo₁.L.val + 1 + (jo₂.ι₁ _).val
      have := (jo₁.ι₁ ⟨x.val, h1⟩).isLt; omega
    · omega
    · omega
    · change jo₁.L.val < jo₁.L.val + 1 + (jo₂.ι₁ _).val; omega
    · omega
    · omega
    · have hlt : (⟨x.val - 1 - p, by omega⟩ : Fin (a - 1 - p)) < ⟨y.val - 1 - p, by omega⟩ := by
        show x.val - 1 - p < y.val - 1 - p; omega
      have := jo₂.mono₁ hlt
      show jo₁.L.val + 1 + (jo₂.ι₁ _).val < jo₁.L.val + 1 + (jo₂.ι₁ _).val
      omega
  mono₂ := by
    intro x y hxy
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact jo₁.mono₂ (show (⟨x.val, h1⟩ : Fin q) < ⟨y.val, h2⟩ from hxy)
    · exact (jo₁.ι₂ ⟨x.val, h1⟩).isLt
    · change (jo₁.ι₂ ⟨x.val, h1⟩).val < jo₁.L.val + 1 + (jo₂.ι₂ _).val
      have := (jo₁.ι₂ ⟨x.val, h1⟩).isLt; omega
    · omega
    · omega
    · change jo₁.L.val < jo₁.L.val + 1 + (jo₂.ι₂ _).val; omega
    · omega
    · omega
    · have hlt : (⟨x.val - 1 - q, by omega⟩ : Fin (b - 1 - q)) < ⟨y.val - 1 - q, by omega⟩ := by
        show x.val - 1 - q < y.val - 1 - q; omega
      have := jo₂.mono₂ hlt
      show jo₁.L.val + 1 + (jo₂.ι₂ _).val < jo₁.L.val + 1 + (jo₂.ι₂ _).val
      omega
  surj := fun k => by
    by_cases hlt : k.val < jo₁.L.val
    · rcases jo₁.surj ⟨k.val, hlt⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
      · refine Or.inl ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩
        simp only [i.isLt, ↓reduceDIte]
        exact congrArg Fin.val hi
      · refine Or.inr ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
        simp only [j.isLt, ↓reduceDIte]
        exact congrArg Fin.val hj
    · by_cases heq : k.val = jo₁.L.val
      · refine Or.inl ⟨⟨p, hp⟩, Fin.ext ?_⟩
        simp [heq]
      · have hk_lt : k.val < jo₁.L.val + 1 + jo₂.L.val := k.isLt
        rcases jo₂.surj ⟨k.val - 1 - jo₁.L.val, by omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
        · refine Or.inl ⟨⟨p + 1 + i.val, by have := i.isLt; omega⟩, Fin.ext ?_⟩
          have h1 : ¬ p + 1 + i.val < p := by omega
          have h2 : p + 1 + i.val ≠ p := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hsub : p + 1 + i.val - 1 - p = i.val := by omega
          have hi' := congrArg Fin.val hi
          dsimp only at hi' ⊢
          have heq_fin : (⟨p + 1 + i.val - 1 - p, by omega⟩ : Fin (a - 1 - p)) = i :=
            Fin.ext hsub
          rw [heq_fin, hi']
          omega
        · refine Or.inr ⟨⟨q + 1 + j.val, by have := j.isLt; omega⟩, Fin.ext ?_⟩
          have h1 : ¬ q + 1 + j.val < q := by omega
          have h2 : q + 1 + j.val ≠ q := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hsub : q + 1 + j.val - 1 - q = j.val := by omega
          have hj' := congrArg Fin.val hj
          dsimp only at hj' ⊢
          have heq_fin : (⟨q + 1 + j.val - 1 - q, by omega⟩ : Fin (b - 1 - q)) = j :=
            Fin.ext hsub
          rw [heq_fin, hj']
          omega

/-- Inverse map splitting a pinned `jo : JointOrder2 a b` at its maximum shared anchor
`(p, q) = (α (Fin.last c), β (Fin.last c))`. -/
private noncomputable def pinnedSplitInv {a b c : ℕ}
    (α : Fin (c + 1) → Fin a) (β : Fin (c + 1) → Fin b)
    (hα : StrictMono α) (hβ : StrictMono β)
    (x : { jo : JointOrder2 a b // IsPinned α β jo }) :
    { jo₁ : JointOrder2 (α (Fin.last c)).val (β (Fin.last c)).val //
        IsPinned (fun i : Fin c => (⟨(α i.castSucc).val, hα (Fin.castSucc_lt_last i)⟩ :
          Fin (α (Fin.last c)).val))
          (fun i : Fin c => (⟨(β i.castSucc).val, hβ (Fin.castSucc_lt_last i)⟩ :
          Fin (β (Fin.last c)).val)) jo₁ } ×
      JointOrder2 (a - 1 - (α (Fin.last c)).val) (b - 1 - (β (Fin.last c)).val) :=
  let jo := x.1
  let hpin := x.2
  let p := (α (Fin.last c)).val
  let q := (β (Fin.last c)).val
  let r := (jo.ι₁ (α (Fin.last c))).val
  have hr_eq : (jo.ι₂ (β (Fin.last c))).val = r :=
    congrArg Fin.val (hpin (Fin.last c)).symm
  have hr_lt : r < jo.L.val := (jo.ι₁ (α (Fin.last c))).isLt
  have hr_le_pq : r ≤ p + q := by
    have hex_lo : ∀ k : Fin r,
        ¬ (∃ i : Fin p, (jo.ι₁ ⟨i.val, by omega⟩).val = k.val) →
        ∃ j : Fin q, (jo.ι₂ ⟨j.val, by omega⟩).val = k.val := fun k h => by
      rcases jo.surj ⟨k.val, by have := k.isLt; omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
      · have hip : i.val < p := by
          by_contra hge
          have hle : (jo.ι₁ (α (Fin.last c))).val ≤ (jo.ι₁ i).val :=
            jo.mono₁.monotone (show α (Fin.last c) ≤ i from Nat.le_of_not_lt hge)
          have hki : (jo.ι₁ i).val = k.val := congrArg Fin.val hi
          have hk := k.isLt; omega
        exact False.elim (h ⟨⟨i.val, hip⟩, congrArg Fin.val hi⟩)
      · have hjq : j.val < q := by
          by_contra hge
          have hle : (jo.ι₂ (β (Fin.last c))).val ≤ (jo.ι₂ j).val :=
            jo.mono₂.monotone (show β (Fin.last c) ≤ j from Nat.le_of_not_lt hge)
          have hkj : (jo.ι₂ j).val = k.val := congrArg Fin.val hj
          have hk := k.isLt; omega
        exact ⟨⟨j.val, hjq⟩, congrArg Fin.val hj⟩
    let f_lo : Fin r → Fin p ⊕ Fin q := fun k =>
      if h : ∃ i : Fin p, (jo.ι₁ ⟨i.val, by omega⟩).val = k.val then
        Sum.inl (Classical.choose h)
      else
        Sum.inr (Classical.choose (hex_lo k h))
    have hf_inj : Function.Injective f_lo := by
      intro k₁ k₂ heq
      dsimp only [f_lo] at heq
      by_cases h1 : ∃ i : Fin p, (jo.ι₁ ⟨i.val, by omega⟩).val = k₁.val
      · by_cases h2 : ∃ i : Fin p, (jo.ι₁ ⟨i.val, by omega⟩).val = k₂.val
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hs1 := Classical.choose_spec h1
          have hs2 := Classical.choose_spec h2
          rw [Sum.inl.inj heq] at hs1
          exact Fin.ext (hs1.symm.trans hs2)
        · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
      · by_cases h2 : ∃ i : Fin p, (jo.ι₁ ⟨i.val, by omega⟩).val = k₂.val
        · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hs1 := Classical.choose_spec (hex_lo k₁ h1)
          have hs2 := Classical.choose_spec (hex_lo k₂ h2)
          rw [Sum.inr.inj heq] at hs1
          exact Fin.ext (hs1.symm.trans hs2)
    have := Fintype.card_le_of_injective f_lo hf_inj
    simpa only [Fintype.card_fin, Fintype.card_sum] using this
  have hhi_le : jo.L.val - 1 - r ≤ (a - 1 - p) + (b - 1 - q) := by
    have hex_hi : ∀ k : Fin (jo.L.val - 1 - r),
        ¬ (∃ i : Fin (a - 1 - p),
          (jo.ι₁ ⟨p + 1 + i.val, by have := i.isLt; omega⟩).val = r + 1 + k.val) →
        ∃ j : Fin (b - 1 - q),
          (jo.ι₂ ⟨q + 1 + j.val, by have := j.isLt; omega⟩).val = r + 1 + k.val := fun k h => by
      rcases jo.surj ⟨r + 1 + k.val, by have := k.isLt; omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
      · have hip : p < i.val := by
          by_contra hle
          have h1 : (jo.ι₁ i).val ≤ (jo.ι₁ (α (Fin.last c))).val :=
            jo.mono₁.monotone (show i ≤ α (Fin.last c) from Nat.le_of_not_lt hle)
          have hki : (jo.ι₁ i).val = r + 1 + k.val := congrArg Fin.val hi
          omega
        have hlt_a := i.isLt
        exact False.elim (h ⟨⟨i.val - 1 - p, by omega⟩, by
          have hEq : (⟨p + 1 + (i.val - 1 - p), by omega⟩ : Fin a) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hEq]; exact congrArg Fin.val hi⟩)
      · have hjq : q < j.val := by
          by_contra hle
          have h1 : (jo.ι₂ j).val ≤ (jo.ι₂ (β (Fin.last c))).val :=
            jo.mono₂.monotone (show j ≤ β (Fin.last c) from Nat.le_of_not_lt hle)
          have hkj : (jo.ι₂ j).val = r + 1 + k.val := congrArg Fin.val hj
          omega
        have hlt_b := j.isLt
        exact ⟨⟨j.val - 1 - q, by omega⟩, by
          have hEq : (⟨q + 1 + (j.val - 1 - q), by omega⟩ : Fin b) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hEq]; exact congrArg Fin.val hj⟩
    let f_hi : Fin (jo.L.val - 1 - r) → Fin (a - 1 - p) ⊕ Fin (b - 1 - q) := fun k =>
      if h : ∃ i : Fin (a - 1 - p),
          (jo.ι₁ ⟨p + 1 + i.val, by have := i.isLt; omega⟩).val = r + 1 + k.val then
        Sum.inl (Classical.choose h)
      else
        Sum.inr (Classical.choose (hex_hi k h))
    have hf_inj : Function.Injective f_hi := by
      intro k₁ k₂ heq
      dsimp only [f_hi] at heq
      by_cases h1 : ∃ i : Fin (a - 1 - p),
          (jo.ι₁ ⟨p + 1 + i.val, by have := i.isLt; omega⟩).val = r + 1 + k₁.val
      · by_cases h2 : ∃ i : Fin (a - 1 - p),
            (jo.ι₁ ⟨p + 1 + i.val, by have := i.isLt; omega⟩).val = r + 1 + k₂.val
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hs1 := Classical.choose_spec h1
          have hs2 := Classical.choose_spec h2
          rw [Sum.inl.inj heq] at hs1
          exact Fin.ext (by omega)
        · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
      · by_cases h2 : ∃ i : Fin (a - 1 - p),
            (jo.ι₁ ⟨p + 1 + i.val, by have := i.isLt; omega⟩).val = r + 1 + k₂.val
        · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hs1 := Classical.choose_spec (hex_hi k₁ h1)
          have hs2 := Classical.choose_spec (hex_hi k₂ h2)
          rw [Sum.inr.inj heq] at hs1
          exact Fin.ext (by omega)
    have := Fintype.card_le_of_injective f_hi hf_inj
    simpa only [Fintype.card_fin, Fintype.card_sum] using this
  let jo₁ : JointOrder2 p q :=
    { L := ⟨r, by omega⟩
      ι₁ := fun i => ⟨(jo.ι₁ ⟨i.val, by omega⟩).val,
        jo.mono₁ (show (⟨i.val, by omega⟩ : Fin a) < α (Fin.last c) from i.isLt)⟩
      ι₂ := fun j => ⟨(jo.ι₂ ⟨j.val, by omega⟩).val, by
        have hlt : (jo.ι₂ ⟨j.val, by omega⟩).val < (jo.ι₂ (β (Fin.last c))).val :=
          jo.mono₂ (show (⟨j.val, by omega⟩ : Fin b) < β (Fin.last c) from j.isLt)
        dsimp only; omega⟩
      mono₁ := fun _ _ h => jo.mono₁ h
      mono₂ := fun _ _ h => jo.mono₂ h
      surj := fun k => by
        have hk_lt : k.val < r := k.isLt
        rcases jo.surj ⟨k.val, by omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
        · have hip : i.val < p := by
            by_contra hge
            have hle : (jo.ι₁ (α (Fin.last c))).val ≤ (jo.ι₁ i).val :=
              jo.mono₁.monotone (show α (Fin.last c) ≤ i from Nat.le_of_not_lt hge)
            have hki : (jo.ι₁ i).val = k.val := congrArg Fin.val hi
            omega
          exact Or.inl ⟨⟨i.val, hip⟩, Fin.ext (by simpa using congrArg Fin.val hi)⟩
        · have hjq : j.val < q := by
            by_contra hge
            have hle : (jo.ι₂ (β (Fin.last c))).val ≤ (jo.ι₂ j).val :=
              jo.mono₂.monotone (show β (Fin.last c) ≤ j from Nat.le_of_not_lt hge)
            have hkj : (jo.ι₂ j).val = k.val := congrArg Fin.val hj
            omega
          exact Or.inr ⟨⟨j.val, hjq⟩, Fin.ext (by simpa using congrArg Fin.val hj)⟩ }
  let jo₂ : JointOrder2 (a - 1 - p) (b - 1 - q) :=
    { L := ⟨jo.L.val - 1 - r, by omega⟩
      ι₁ := fun i => ⟨(jo.ι₁ ⟨p + 1 + i.val, by have := i.isLt; omega⟩).val - 1 - r, by
        have hgt : r < (jo.ι₁ ⟨p + 1 + i.val, by have := i.isLt; omega⟩).val :=
          jo.mono₁ (show α (Fin.last c) < ⟨p + 1 + i.val, by have := i.isLt; omega⟩ by
            show p < p + 1 + i.val; omega)
        have hlt := (jo.ι₁ ⟨p + 1 + i.val, by have := i.isLt; omega⟩).isLt
        dsimp only; omega⟩
      ι₂ := fun j => ⟨(jo.ι₂ ⟨q + 1 + j.val, by have := j.isLt; omega⟩).val - 1 - r, by
        have hgt : (jo.ι₂ (β (Fin.last c))).val <
            (jo.ι₂ ⟨q + 1 + j.val, by have := j.isLt; omega⟩).val :=
          jo.mono₂ (show β (Fin.last c) < ⟨q + 1 + j.val, by have := j.isLt; omega⟩ by
            show q < q + 1 + j.val; omega)
        have hlt := (jo.ι₂ ⟨q + 1 + j.val, by have := j.isLt; omega⟩).isLt
        dsimp only; omega⟩
      mono₁ := fun x y hxy => by
        have hgt : r < (jo.ι₁ ⟨p + 1 + x.val, by have := x.isLt; omega⟩).val :=
          jo.mono₁ (show α (Fin.last c) < ⟨p + 1 + x.val, by have := x.isLt; omega⟩ by
            show p < p + 1 + x.val; omega)
        have hlt : (jo.ι₁ ⟨p + 1 + x.val, by have := x.isLt; omega⟩).val <
            (jo.ι₁ ⟨p + 1 + y.val, by have := y.isLt; omega⟩).val :=
          jo.mono₁ (show (⟨p + 1 + x.val, by have := x.isLt; omega⟩ : Fin a) <
            ⟨p + 1 + y.val, by have := y.isLt; omega⟩ by
              show p + 1 + x.val < p + 1 + y.val; exact Nat.add_lt_add_left hxy _)
        change (jo.ι₁ ⟨p + 1 + x.val, _⟩).val - 1 - r <
          (jo.ι₁ ⟨p + 1 + y.val, _⟩).val - 1 - r
        omega
      mono₂ := fun x y hxy => by
        have hgt : r < (jo.ι₂ ⟨q + 1 + x.val, by have := x.isLt; omega⟩).val := by
          have : (jo.ι₂ (β (Fin.last c))).val <
              (jo.ι₂ ⟨q + 1 + x.val, by have := x.isLt; omega⟩).val :=
            jo.mono₂ (show β (Fin.last c) < ⟨q + 1 + x.val, by have := x.isLt; omega⟩ by
              show q < q + 1 + x.val; omega)
          omega
        have hlt : (jo.ι₂ ⟨q + 1 + x.val, by have := x.isLt; omega⟩).val <
            (jo.ι₂ ⟨q + 1 + y.val, by have := y.isLt; omega⟩).val :=
          jo.mono₂ (show (⟨q + 1 + x.val, by have := x.isLt; omega⟩ : Fin b) <
            ⟨q + 1 + y.val, by have := y.isLt; omega⟩ by
              show q + 1 + x.val < q + 1 + y.val; exact Nat.add_lt_add_left hxy _)
        change (jo.ι₂ ⟨q + 1 + x.val, _⟩).val - 1 - r <
          (jo.ι₂ ⟨q + 1 + y.val, _⟩).val - 1 - r
        omega
      surj := fun k => by
        have hk_lt : k.val < jo.L.val - 1 - r := k.isLt
        rcases jo.surj ⟨r + 1 + k.val, by omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
        · have hip : p < i.val := by
            by_contra hle
            have h1 : (jo.ι₁ i).val ≤ (jo.ι₁ (α (Fin.last c))).val :=
              jo.mono₁.monotone (show i ≤ α (Fin.last c) from Nat.le_of_not_lt hle)
            have hki : (jo.ι₁ i).val = r + 1 + k.val := congrArg Fin.val hi
            omega
          have hlt_a := i.isLt
          refine Or.inl ⟨⟨i.val - 1 - p, by omega⟩, Fin.ext ?_⟩
          have hEq : (⟨p + 1 + (i.val - 1 - p), by omega⟩ : Fin a) = i :=
            Fin.ext (by dsimp only; omega)
          have hi' := congrArg Fin.val hi
          dsimp only at hi' ⊢; rw [hEq, hi']; omega
        · have hjq : q < j.val := by
            by_contra hle
            have h1 : (jo.ι₂ j).val ≤ (jo.ι₂ (β (Fin.last c))).val :=
              jo.mono₂.monotone (show j ≤ β (Fin.last c) from Nat.le_of_not_lt hle)
            have hkj : (jo.ι₂ j).val = r + 1 + k.val := congrArg Fin.val hj
            omega
          have hlt_b := j.isLt
          refine Or.inr ⟨⟨j.val - 1 - q, by omega⟩, Fin.ext ?_⟩
          have hEq : (⟨q + 1 + (j.val - 1 - q), by omega⟩ : Fin b) = j :=
            Fin.ext (by dsimp only; omega)
          have hj' := congrArg Fin.val hj
          dsimp only at hj' ⊢; rw [hEq, hj']; omega }
  (⟨jo₁, fun i => by
      dsimp only [jo₁]
      exact Fin.ext (by simpa using congrArg Fin.val (hpin i.castSucc))⟩, jo₂)

private lemma pinnedSplitInv_L₁ {a b c : ℕ}
    (α : Fin (c + 1) → Fin a) (β : Fin (c + 1) → Fin b)
    (hα : StrictMono α) (hβ : StrictMono β)
    (x : { jo : JointOrder2 a b // IsPinned α β jo }) :
    ((pinnedSplitInv α β hα hβ x).1.1.L : ℕ) = (x.1.ι₁ (α (Fin.last c))).val := rfl

private lemma pinnedSplitInv_L₂ {a b c : ℕ}
    (α : Fin (c + 1) → Fin a) (β : Fin (c + 1) → Fin b)
    (hα : StrictMono α) (hβ : StrictMono β)
    (x : { jo : JointOrder2 a b // IsPinned α β jo }) :
    ((pinnedSplitInv α β hα hβ x).2.L : ℕ) =
      x.1.L.val - 1 - (x.1.ι₁ (α (Fin.last c))).val := rfl

private lemma pinnedSplitInv_ι₁_lo {a b c : ℕ}
    (α : Fin (c + 1) → Fin a) (β : Fin (c + 1) → Fin b)
    (hα : StrictMono α) (hβ : StrictMono β)
    (x : { jo : JointOrder2 a b // IsPinned α β jo })
    (i : Fin (α (Fin.last c)).val) :
    ((pinnedSplitInv α β hα hβ x).1.1.ι₁ i).val =
      (x.1.ι₁ ⟨i.val, lt_trans i.isLt (α (Fin.last c)).isLt⟩).val := rfl

private lemma pinnedSplitInv_ι₂_lo {a b c : ℕ}
    (α : Fin (c + 1) → Fin a) (β : Fin (c + 1) → Fin b)
    (hα : StrictMono α) (hβ : StrictMono β)
    (x : { jo : JointOrder2 a b // IsPinned α β jo })
    (j : Fin (β (Fin.last c)).val) :
    ((pinnedSplitInv α β hα hβ x).1.1.ι₂ j).val =
      (x.1.ι₂ ⟨j.val, lt_trans j.isLt (β (Fin.last c)).isLt⟩).val := rfl

private lemma pinnedSplitInv_ι₁_hi {a b c : ℕ}
    (α : Fin (c + 1) → Fin a) (β : Fin (c + 1) → Fin b)
    (hα : StrictMono α) (hβ : StrictMono β)
    (x : { jo : JointOrder2 a b // IsPinned α β jo })
    (i : Fin (a - 1 - (α (Fin.last c)).val)) :
    ((pinnedSplitInv α β hα hβ x).2.ι₁ i).val =
      (x.1.ι₁ ⟨(α (Fin.last c)).val + 1 + i.val, by have := i.isLt; omega⟩).val - 1 -
        (x.1.ι₁ (α (Fin.last c))).val := rfl

private lemma pinnedSplitInv_ι₂_hi {a b c : ℕ}
    (α : Fin (c + 1) → Fin a) (β : Fin (c + 1) → Fin b)
    (hα : StrictMono α) (hβ : StrictMono β)
    (x : { jo : JointOrder2 a b // IsPinned α β jo })
    (j : Fin (b - 1 - (β (Fin.last c)).val)) :
    ((pinnedSplitInv α β hα hβ x).2.ι₂ j).val =
      (x.1.ι₂ ⟨(β (Fin.last c)).val + 1 + j.val, by have := j.isLt; omega⟩).val - 1 -
        (x.1.ι₁ (α (Fin.last c))).val := rfl

/-- Explicit bijection splitting pinned joint weak orders at their maximum shared anchor
level `(p, q) = (α (Fin.last c), β (Fin.last c))`. -/
private noncomputable def pinnedSplitEquiv {a b c : ℕ}
    (α : Fin (c + 1) → Fin a) (β : Fin (c + 1) → Fin b)
    (hα : StrictMono α) (hβ : StrictMono β) :
    { jo₁ : JointOrder2 (α (Fin.last c)).val (β (Fin.last c)).val //
        IsPinned (fun i : Fin c => (⟨(α i.castSucc).val, hα (Fin.castSucc_lt_last i)⟩ :
          Fin (α (Fin.last c)).val))
          (fun i : Fin c => (⟨(β i.castSucc).val, hβ (Fin.castSucc_lt_last i)⟩ :
          Fin (β (Fin.last c)).val)) jo₁ } ×
      JointOrder2 (a - 1 - (α (Fin.last c)).val) (b - 1 - (β (Fin.last c)).val) ≃
      { jo : JointOrder2 a b // IsPinned α β jo } :=
  let p := (α (Fin.last c)).val
  let q := (β (Fin.last c)).val
  have hp : p < a := (α (Fin.last c)).isLt
  have hq : q < b := (β (Fin.last c)).isLt
  { toFun := fun ⟨⟨jo₁, hpin₁⟩, jo₂⟩ =>
      ⟨spliceJointOrder2 hp hq jo₁ jo₂, fun i => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · apply Fin.ext
          dsimp only [spliceJointOrder2, p, q]
          simp
        · apply Fin.ext
          dsimp only [spliceJointOrder2]
          have h1 : (α i'.castSucc).val < p := hα (Fin.castSucc_lt_last i')
          have h2 : (β i'.castSucc).val < q := hβ (Fin.castSucc_lt_last i')
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg Fin.val (hpin₁ i')⟩
    invFun := pinnedSplitInv α β hα hβ
    left_inv := fun ⟨⟨jo₁, hpin₁⟩, jo₂⟩ => by
      apply Prod.ext
      · apply Subtype.ext
        refine jointOrder2_ext (Fin.ext (by
          rw [pinnedSplitInv_L₁]; simp [spliceJointOrder2, p])) ?_ ?_
        · intro i; change ((spliceJointOrder2 hp hq jo₁ jo₂).ι₁ ⟨i.val, _⟩).val = (jo₁.ι₁ i).val
          simp [spliceJointOrder2, p, i.isLt]
        · intro j; change ((spliceJointOrder2 hp hq jo₁ jo₂).ι₂ ⟨j.val, _⟩).val = (jo₁.ι₂ j).val
          simp [spliceJointOrder2, q, j.isLt]
      · refine jointOrder2_ext (Fin.ext (by
          rw [pinnedSplitInv_L₂]; simp [spliceJointOrder2, p])) ?_ ?_
        · intro i
          change ((spliceJointOrder2 hp hq jo₁ jo₂).ι₁ ⟨p + 1 + i.val, _⟩).val - 1 -
              ((spliceJointOrder2 hp hq jo₁ jo₂).ι₁ (α (Fin.last c))).val = (jo₂.ι₁ i).val
          dsimp only [spliceJointOrder2, p]
          have h1 : ¬ (α (Fin.last c)).val + 1 + i.val < (α (Fin.last c)).val := by omega
          have h2 : (α (Fin.last c)).val + 1 + i.val ≠ (α (Fin.last c)).val := by omega
          simp only [h1, h2, ↓reduceDIte, lt_self_iff_false]
          have hEq : (⟨(α (Fin.last c)).val + 1 + i.val - 1 - (α (Fin.last c)).val,
            by have := i.isLt; omega⟩ : Fin (a - 1 - p)) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hEq]; omega
        · intro j
          change ((spliceJointOrder2 hp hq jo₁ jo₂).ι₂ ⟨q + 1 + j.val, _⟩).val - 1 -
              ((spliceJointOrder2 hp hq jo₁ jo₂).ι₁ (α (Fin.last c))).val = (jo₂.ι₂ j).val
          dsimp only [spliceJointOrder2, p, q]
          have h1 : ¬ (β (Fin.last c)).val + 1 + j.val < (β (Fin.last c)).val := by omega
          have h2 : (β (Fin.last c)).val + 1 + j.val ≠ (β (Fin.last c)).val := by omega
          simp only [h1, h2, ↓reduceDIte, lt_self_iff_false]
          have hEq : (⟨(β (Fin.last c)).val + 1 + j.val - 1 - (β (Fin.last c)).val,
            by have := j.isLt; omega⟩ : Fin (b - 1 - q)) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hEq]; omega
    right_inv := fun ⟨jo, hpin⟩ => by
      apply Subtype.ext
      have hr_lt := (jo.ι₁ (α (Fin.last c))).isLt
      have hL_eq : (spliceJointOrder2 hp hq (pinnedSplitInv α β hα hβ ⟨jo, hpin⟩).1.1
          (pinnedSplitInv α β hα hβ ⟨jo, hpin⟩).2).L = jo.L := by
        apply Fin.ext
        change (pinnedSplitInv α β hα hβ ⟨jo, hpin⟩).1.1.L.val + 1 +
            (pinnedSplitInv α β hα hβ ⟨jo, hpin⟩).2.L.val = jo.L.val
        rw [pinnedSplitInv_L₁, pinnedSplitInv_L₂]
        dsimp only; omega
      refine jointOrder2_ext hL_eq ?_ ?_
      · intro i
        change ((spliceJointOrder2 hp hq (pinnedSplitInv α β hα hβ ⟨jo, hpin⟩).1.1
          (pinnedSplitInv α β hα hβ ⟨jo, hpin⟩).2).ι₁ i).val = (jo.ι₁ i).val
        dsimp only [spliceJointOrder2]
        split_ifs with h1 h2
        · dsimp only; exact pinnedSplitInv_ι₁_lo α β hα hβ ⟨jo, hpin⟩ ⟨i.val, h1⟩
        · dsimp only; rw [pinnedSplitInv_L₁]; have hi : i = α (Fin.last c) := Fin.ext h2; rw [hi]
        · dsimp only; rw [pinnedSplitInv_L₁, pinnedSplitInv_ι₁_hi]
          have hgt : (jo.ι₁ (α (Fin.last c))).val < (jo.ι₁ i).val :=
            jo.mono₁ (show α (Fin.last c) < i by show p < i.val; omega)
          have hEq : (⟨p + 1 + (i.val - 1 - p), by have := i.isLt; omega⟩ : Fin a) = i :=
            Fin.ext (by dsimp only; omega)
          dsimp only; rw [hEq]; omega
      · intro j
        change ((spliceJointOrder2 hp hq (pinnedSplitInv α β hα hβ ⟨jo, hpin⟩).1.1
          (pinnedSplitInv α β hα hβ ⟨jo, hpin⟩).2).ι₂ j).val = (jo.ι₂ j).val
        dsimp only [spliceJointOrder2]
        split_ifs with h1 h2
        · dsimp only; exact pinnedSplitInv_ι₂_lo α β hα hβ ⟨jo, hpin⟩ ⟨j.val, h1⟩
        · dsimp only; rw [pinnedSplitInv_L₁]; have hj : j = β (Fin.last c) := Fin.ext h2
          rw [hj]; exact congrArg Fin.val (hpin (Fin.last c))
        · dsimp only; rw [pinnedSplitInv_L₁, pinnedSplitInv_ι₂_hi]
          have hgt : (jo.ι₁ (α (Fin.last c))).val < (jo.ι₂ j).val := by
            have := jo.mono₂ (show β (Fin.last c) < j by show q < j.val; omega)
            have hEq := congrArg Fin.val (hpin (Fin.last c))
            omega
          have hEq : (⟨q + 1 + (j.val - 1 - q), by have := j.isLt; omega⟩ : Fin b) = j :=
            Fin.ext (by dsimp only; omega)
          dsimp only; rw [hEq]; omega }

/-- **Exact Pinned Signed Delannoy Sum**: summing `(-1)^jo.L` over all joint weak orders
`jo : JointOrder2 a b` pinned to agree on `c` strictly increasing shared anchor levels equals
`(-1)^(a + b - c)`. -/
theorem signed_sum_jointOrder2_pinned :
    ∀ (c : ℕ) {a b : ℕ} (α : Fin c → Fin a) (β : Fin c → Fin b),
      StrictMono α → StrictMono β →
      ∑ jo : JointOrder2 a b,
        (if IsPinned α β jo then (-1 : ℤ) ^ (jo.L : ℕ) else 0) =
        (-1 : ℤ) ^ (a + b - c) := by
  intro c
  induction c with
  | zero =>
    intro a b α β _ _
    have htriv : ∀ jo : JointOrder2 a b, IsPinned α β jo := fun _ i => Fin.elim0 i
    simp only [htriv, ↓reduceIte, Nat.sub_zero]
    exact signed_sum_jointOrder2 a b
  | succ c ih =>
    intro a b α β hα hβ
    let p := (α (Fin.last c)).val
    let q := (β (Fin.last c)).val
    have hp : p < a := (α (Fin.last c)).isLt
    have hq : q < b := (β (Fin.last c)).isLt
    let α' : Fin c → Fin p := fun i => ⟨(α i.castSucc).val, hα (Fin.castSucc_lt_last i)⟩
    let β' : Fin c → Fin q := fun i => ⟨(β i.castSucc).val, hβ (Fin.castSucc_lt_last i)⟩
    have hα' : StrictMono α' := fun _ _ h => hα (Fin.castSucc_lt_castSucc_iff.2 h)
    have hβ' : StrictMono β' := fun _ _ h => hβ (Fin.castSucc_lt_castSucc_iff.2 h)
    have hpc : c ≤ p := by
      have := Fintype.card_le_of_injective α' hα'.injective
      simpa only [Fintype.card_fin] using this
    have hqc : c ≤ q := by
      have := Fintype.card_le_of_injective β' hβ'.injective
      simpa only [Fintype.card_fin] using this
    let e := pinnedSplitEquiv α β hα hβ
    have hsum_eq :
        ∑ jo ∈ Finset.univ.filter (IsPinned α β), (-1 : ℤ) ^ (jo.L : ℕ) =
        ∑ x ∈ (Finset.univ.filter (IsPinned α' β')) ×ˢ
            (Finset.univ : Finset (JointOrder2 (a - 1 - p) (b - 1 - q))),
          (-1 : ℤ) ^ (x.1.L.val + 1 + x.2.L.val) := by
      symm
      refine Finset.sum_bij (fun x _ => spliceJointOrder2 hp hq x.1 x.2) ?_ ?_ ?_ ?_
      · intro x hx
        have hpin₁ : IsPinned α' β' x.1 := (mem_filter.1 (mem_product.1 hx).1).2
        exact mem_filter.2 ⟨mem_univ _, (e (⟨x.1, hpin₁⟩, x.2)).2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have hp₁ : IsPinned α' β' x₁.1 := (mem_filter.1 (mem_product.1 hx₁).1).2
        have hp₂ : IsPinned α' β' x₂.1 := (mem_filter.1 (mem_product.1 hx₂).1).2
        have h := e.injective (Subtype.ext heq : e (⟨x₁.1, hp₁⟩, x₁.2) = e (⟨x₂.1, hp₂⟩, x₂.2))
        have h1 : x₁.1 = x₂.1 := congrArg (fun z => z.1.1) h
        have h2 : x₁.2 = x₂.2 := congrArg (fun z => z.2) h
        exact Prod.ext h1 h2
      · intro jo hjo
        have hpin : IsPinned α β jo := (mem_filter.1 hjo).2
        let pre := e.symm ⟨jo, hpin⟩
        refine ⟨(pre.1.1, pre.2),
          mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, pre.1.2⟩, mem_univ _⟩, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨jo, hpin⟩)
      · intro x _; rfl
    rw [← Finset.sum_filter, hsum_eq, Finset.sum_product]
    have hfactor :
        ∑ x ∈ Finset.univ.filter (IsPinned α' β'),
          ∑ y : JointOrder2 (a - 1 - p) (b - 1 - q), (-1 : ℤ) ^ (x.L.val + 1 + y.L.val) =
        (-1 : ℤ) *
          (∑ x ∈ Finset.univ.filter (IsPinned α' β'), (-1 : ℤ) ^ (x.L : ℕ)) *
          (∑ y : JointOrder2 (a - 1 - p) (b - 1 - q), (-1 : ℤ) ^ (y.L : ℕ)) := by
      rw [Finset.mul_sum (a := (-1 : ℤ)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [pow_add, pow_add, pow_one]
      ring
    rw [hfactor]
    have h1 : ∑ x ∈ Finset.univ.filter (IsPinned α' β'), (-1 : ℤ) ^ (x.L : ℕ) =
        (-1 : ℤ) ^ (p + q - c) := by
      rw [Finset.sum_filter]
      exact ih α' β' hα' hβ'
    rw [h1, signed_sum_jointOrder2 (a - 1 - p) (b - 1 - q)]
    have hexp : 1 + (p + q - c) + ((a - 1 - p) + (b - 1 - q)) = a + b - (c + 1) := by omega
    calc (-1 : ℤ) * (-1 : ℤ) ^ (p + q - c) * (-1 : ℤ) ^ ((a - 1 - p) + (b - 1 - q))
        = (-1 : ℤ) ^ (1 + (p + q - c) + ((a - 1 - p) + (b - 1 - q))) := by
          simp only [pow_add, pow_one]
      _ = (-1 : ℤ) ^ (a + b - (c + 1)) := by rw [hexp]

end JointOrderSums

section WeakOrders

/-- A canonical finite weak order (ordered partition into nonempty levels `0, …, numLevels - 1`)
on a finite type `X`. -/
structure WeakOrder (X : Type*) [Fintype X] where
  numLevels : Fin (Fintype.card X + 1)
  level : X → Fin numLevels.val
  surj : Function.Surjective level

namespace WeakOrder

variable {X : Type*} [Fintype X]

lemma ext {ω₁ ω₂ : WeakOrder X} (hL : ω₁.numLevels = ω₂.numLevels)
    (hlev : ∀ x : X, (ω₁.level x).val = (ω₂.level x).val) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂
  simp only at hL hlev
  subst hL
  congr
  funext x
  exact Fin.ext (hlev x)

instance instDecidableEq : DecidableEq (WeakOrder X) := fun ω₁ ω₂ =>
  if hL : ω₁.numLevels = ω₂.numLevels then
    if hlev : ∀ x : X, (ω₁.level x).val = (ω₂.level x).val then
      isTrue (WeakOrder.ext hL hlev)
    else
      isFalse fun h => hlev fun x => by rw [h]
  else
    isFalse fun h => hL (congrArg WeakOrder.numLevels h)

private def equivSigma (X : Type*) [Fintype X] :
    WeakOrder X ≃
      Σ k : Fin (Fintype.card X + 1), { f : X → Fin k.val // Function.Surjective f } where
  toFun ω := ⟨ω.numLevels, ⟨ω.level, ω.surj⟩⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintype : Fintype (WeakOrder X) := by
  classical
  exact Fintype.ofEquiv _ (equivSigma X).symm

/-- The unique weak order on an empty type `X`. -/
def ofIsEmpty [IsEmpty X] : WeakOrder X where
  numLevels := ⟨0, by omega⟩
  level := isEmptyElim
  surj := fun j => Fin.elim0 j

lemma eq_ofIsEmpty [IsEmpty X] (ω : WeakOrder X) : ω = ofIsEmpty := by
  have hL : ω.numLevels.val = 0 := by
    by_contra hne
    obtain ⟨x, _⟩ := ω.surj ⟨0, by omega⟩
    exact isEmptyElim x
  exact WeakOrder.ext (Fin.ext hL) fun x => isEmptyElim x

/-- Canonical weak order induced by any rational function `r : X → ℚ` by compressing its image. -/
noncomputable def ofRatFun [DecidableEq X] (r : X → ℚ) : WeakOrder X :=
  let img : Finset ℚ := Finset.univ.image r
  have hcard : img.card ≤ Fintype.card X :=
    card_image_le.trans (by simp)
  { numLevels := ⟨img.card, by omega⟩
    level := fun x => (img.orderIsoOfFin rfl).symm ⟨r x, mem_image_of_mem r (mem_univ x)⟩
    surj := fun j => by
      obtain ⟨x, _, hx⟩ := mem_image.1 (img.orderIsoOfFin rfl j).2
      refine ⟨x, ?_⟩
      apply (img.orderIsoOfFin rfl).injective
      rw [OrderIso.apply_symm_apply]
      exact Subtype.ext hx }

lemma ofRatFun_le_iff [DecidableEq X] (r : X → ℚ) (x y : X) :
    (ofRatFun r).level x ≤ (ofRatFun r).level y ↔ r x ≤ r y := by
  let img : Finset ℚ := Finset.univ.image r
  exact (img.orderIsoOfFin rfl).symm.le_iff_le

end WeakOrder

/-- Two weak orders `ωA` on `A` and `ωB` on `B` agree on their intersection `A ∩ B`. -/
def WeakOrder.Agree {α : Type*} [DecidableEq α] {A B : Finset α}
    (ωA : WeakOrder A) (ωB : WeakOrder B) : Prop :=
  ∀ x y : ↥(A ∩ B),
    ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩ ≤ ωA.level ⟨y.1, (mem_inter.1 y.2).1⟩ ↔
    ωB.level ⟨x.1, (mem_inter.1 x.2).2⟩ ≤ ωB.level ⟨y.1, (mem_inter.1 y.2).2⟩

/-- Number of shared anchor levels spanned by `A ∩ B` in `ωA`. -/
def sharedAnchorCount {α : Type*} [DecidableEq α] {A B : Finset α}
    (ωA : WeakOrder A) : ℕ :=
  (Finset.univ.image fun x : ↥(A ∩ B) => ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩).card

/-- Predicate that a global weak order `ω` on `A ∪ B` restricts to `ωA` on `A` and `ωB` on `B`. -/
def IsGluing {α : Type*} [DecidableEq α] {A B : Finset α}
    (ωA : WeakOrder A) (ωB : WeakOrder B) (ω : WeakOrder ↥(A ∪ B)) : Prop :=
  (∀ x y : A,
    ω.level ⟨x.1, mem_union_left B x.2⟩ ≤ ω.level ⟨y.1, mem_union_left B y.2⟩ ↔
    ωA.level x ≤ ωA.level y) ∧
  (∀ x y : B,
    ω.level ⟨x.1, mem_union_right A x.2⟩ ≤ ω.level ⟨y.1, mem_union_right A y.2⟩ ↔
    ωB.level x ≤ ωB.level y)

instance instDecidableIsGluing {α : Type*} [DecidableEq α] {A B : Finset α}
    (ωA : WeakOrder A) (ωB : WeakOrder B) (ω : WeakOrder ↥(A ∪ B)) :
    Decidable (IsGluing ωA ωB ω) := by
  unfold IsGluing; infer_instance

/-- **General Finite Weak-Order Signed Gluing Theorem**: given two finite sheets `A` and `B` with
weak orders `ωA` and `ωB` agreeing on `A ∩ B` across `c = sharedAnchorCount ωA` anchor levels,
summing `(-1)^ω.numLevels` over all consistent global weak orders on `A ∪ B` equals
`(-1)^(ωA.numLevels + ωB.numLevels - c)`. -/
theorem signedGlue_weakOrder {α : Type*} [DecidableEq α] {A B : Finset α}
    (ωA : WeakOrder A) (ωB : WeakOrder B) (hagree : WeakOrder.Agree ωA ωB) :
    ∑ ω : WeakOrder ↥(A ∪ B),
      (if IsGluing ωA ωB ω then (-1 : ℤ) ^ (ω.numLevels : ℕ) else 0) =
      (-1 : ℤ) ^ ((ωA.numLevels : ℕ) + (ωB.numLevels : ℕ) - sharedAnchorCount (B := B) ωA) := by
  classical
  let imgA : Finset (Fin ωA.numLevels.val) :=
    Finset.univ.image fun x : ↥(A ∩ B) => ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩
  let imgB : Finset (Fin ωB.numLevels.val) :=
    Finset.univ.image fun x : ↥(A ∩ B) => ωB.level ⟨x.1, (mem_inter.1 x.2).2⟩
  -- Agreement yields an order-preserving bijection between `imgA` and `imgB`.
  have hcardAB : imgA.card = imgB.card := by
    let f : ↥imgA → ↥imgB := fun ⟨k, hk⟩ =>
      let x := Classical.choose (mem_image.1 hk)
      ⟨ωB.level ⟨x.1, (mem_inter.1 x.2).2⟩, mem_image_of_mem _ (mem_univ x)⟩
    have hf_mono : StrictMono f := by
      rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hlt
      let x₁ := Classical.choose (mem_image.1 hk₁)
      let x₂ := Classical.choose (mem_image.1 hk₂)
      have hx₁ : ωA.level ⟨x₁.1, (mem_inter.1 x₁.2).1⟩ = k₁ :=
        (Classical.choose_spec (mem_image.1 hk₁)).2
      have hx₂ : ωA.level ⟨x₂.1, (mem_inter.1 x₂.2).1⟩ = k₂ :=
        (Classical.choose_spec (mem_image.1 hk₂)).2
      change ωB.level ⟨x₁.1, (mem_inter.1 x₁.2).2⟩ < ωB.level ⟨x₂.1, (mem_inter.1 x₂.2).2⟩
      rw [lt_iff_le_not_ge, ← hagree x₁ x₂, ← hagree x₂ x₁, hx₁, hx₂]
      exact lt_iff_le_not_ge.1 hlt
    let g : ↥imgB → ↥imgA := fun ⟨k, hk⟩ =>
      let x := Classical.choose (mem_image.1 hk)
      ⟨ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩, mem_image_of_mem _ (mem_univ x)⟩
    have hg_mono : StrictMono g := by
      rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hlt
      let x₁ := Classical.choose (mem_image.1 hk₁)
      let x₂ := Classical.choose (mem_image.1 hk₂)
      have hx₁ : ωB.level ⟨x₁.1, (mem_inter.1 x₁.2).2⟩ = k₁ :=
        (Classical.choose_spec (mem_image.1 hk₁)).2
      have hx₂ : ωB.level ⟨x₂.1, (mem_inter.1 x₂.2).2⟩ = k₂ :=
        (Classical.choose_spec (mem_image.1 hk₂)).2
      change ωA.level ⟨x₁.1, (mem_inter.1 x₁.2).1⟩ < ωA.level ⟨x₂.1, (mem_inter.1 x₂.2).1⟩
      rw [lt_iff_le_not_ge, hagree x₁ x₂, hagree x₂ x₁, hx₁, hx₂]
      exact lt_iff_le_not_ge.1 hlt
    have h1 := Fintype.card_le_of_injective f hf_mono.injective
    have h2 := Fintype.card_le_of_injective g hg_mono.injective
    simp only [Fintype.card_coe] at h1 h2
    exact le_antisymm h1 h2
  let c := imgA.card
  let α : Fin c → Fin ωA.numLevels.val := fun i => (imgA.orderIsoOfFin rfl i).1
  let β : Fin c → Fin ωB.numLevels.val := fun i => (imgB.orderIsoOfFin hcardAB.symm i).1
  have hα : StrictMono α := fun _ _ h => (imgA.orderIsoOfFin rfl).strictMono h
  have hβ : StrictMono β := fun _ _ h => (imgB.orderIsoOfFin hcardAB.symm).strictMono h
  -- For every `x : A ∩ B`, its index in `imgA` equals its index in `imgB`!
  have hmatch : ∀ x : ↥(A ∩ B),
      (imgA.orderIsoOfFin rfl).symm ⟨ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩,
        mem_image_of_mem _ (mem_univ x)⟩ =
      (imgB.orderIsoOfFin hcardAB.symm).symm ⟨ωB.level ⟨x.1, (mem_inter.1 x.2).2⟩,
        mem_image_of_mem _ (mem_univ x)⟩ := by
    let φ : Fin c → Fin c := fun i =>
      let p := imgA.orderIsoOfFin rfl i
      let y := Classical.choose (mem_image.1 p.2)
      (imgB.orderIsoOfFin hcardAB.symm).symm ⟨ωB.level ⟨y.1, (mem_inter.1 y.2).2⟩,
        mem_image_of_mem _ (mem_univ y)⟩
    have hφ_mono : StrictMono φ := by
      intro i₁ i₂ hlt
      dsimp only [φ]
      rw [OrderIso.lt_iff_lt]
      let p₁ := imgA.orderIsoOfFin rfl i₁
      let p₂ := imgA.orderIsoOfFin rfl i₂
      let y₁ := Classical.choose (mem_image.1 p₁.2)
      let y₂ := Classical.choose (mem_image.1 p₂.2)
      have hy₁ : ωA.level ⟨y₁.1, (mem_inter.1 y₁.2).1⟩ = p₁.1 :=
        (Classical.choose_spec (mem_image.1 p₁.2)).2
      have hy₂ : ωA.level ⟨y₂.1, (mem_inter.1 y₂.2).1⟩ = p₂.1 :=
        (Classical.choose_spec (mem_image.1 p₂.2)).2
      change ωB.level ⟨y₁.1, (mem_inter.1 y₁.2).2⟩ < ωB.level ⟨y₂.1, (mem_inter.1 y₂.2).2⟩
      rw [lt_iff_le_not_ge, ← hagree y₁ y₂, ← hagree y₂ y₁, hy₁, hy₂]
      exact lt_iff_le_not_ge.1 ((imgA.orderIsoOfFin rfl).strictMono hlt)
    have hφ_id : ∀ i : Fin c, φ i = i := fun i => strictMono_fin_eq_id hφ_mono i
    intro x
    let i := (imgA.orderIsoOfFin rfl).symm ⟨ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩,
      mem_image_of_mem _ (mem_univ x)⟩
    have hφi := hφ_id i
    dsimp only [φ] at hφi
    let p := imgA.orderIsoOfFin rfl i
    let y := Classical.choose (mem_image.1 p.2)
    have hyA : ωA.level ⟨y.1, (mem_inter.1 y.2).1⟩ = ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩ := by
      have h1 := (Classical.choose_spec (mem_image.1 p.2)).2
      have h2 : p.1 = ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩ := by
        dsimp only [p, i]; rw [OrderIso.apply_symm_apply]
      exact h1.trans h2
    have hyB : ωB.level ⟨y.1, (mem_inter.1 y.2).2⟩ = ωB.level ⟨x.1, (mem_inter.1 x.2).2⟩ :=
      le_antisymm ((hagree y x).1 (le_of_eq hyA)) ((hagree x y).1 (le_of_eq hyA.symm))
    change i = _
    rw [← hφi]
    apply congrArg (imgB.orderIsoOfFin hcardAB.symm).symm
    exact Subtype.ext hyB
  -- Explicit bijection between `{ jo // IsPinned α β jo }` and `{ ω // IsGluing ωA ωB ω }`.
  let e : { jo : JointOrder2 ωA.numLevels.val ωB.numLevels.val // IsPinned α β jo } ≃
      { ω : WeakOrder ↥(A ∪ B) // IsGluing ωA ωB ω } :=
    { toFun := fun ⟨jo, hpin⟩ =>
        let f : ↥(A ∪ B) → Fin jo.L.val := fun z =>
          if hzA : z.1 ∈ A then jo.ι₁ (ωA.level ⟨z.1, hzA⟩)
          else jo.ι₂ (ωB.level ⟨z.1, (mem_union.1 z.2).resolve_left hzA⟩)
        have hfA : ∀ x : A, f ⟨x.1, mem_union_left B x.2⟩ = jo.ι₁ (ωA.level x) := fun x => by
          simp [f, x.2]
        have hfB : ∀ y : B, f ⟨y.1, mem_union_right A y.2⟩ = jo.ι₂ (ωB.level y) := fun y => by
          dsimp only [f]
          split_ifs with hyA
          · let x : ↥(A ∩ B) := ⟨y.1, mem_inter.2 ⟨hyA, y.2⟩⟩
            let i := (imgA.orderIsoOfFin rfl).symm ⟨ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩,
              mem_image_of_mem _ (mem_univ x)⟩
            have hαi : α i = ωA.level ⟨y.1, hyA⟩ := by
              dsimp only [α, i]; rw [OrderIso.apply_symm_apply]
            have hβi : β i = ωB.level y := by
              dsimp only [β, i]; rw [hmatch x, OrderIso.apply_symm_apply]
            rw [← hαi, ← hβi]; exact hpin i
          · rfl
        have hsurj : Function.Surjective f := fun k => by
          rcases jo.surj k with ⟨i, hi⟩ | ⟨j, hj⟩
          · obtain ⟨x, hx⟩ := ωA.surj i
            exact ⟨⟨x.1, mem_union_left B x.2⟩, by rw [hfA, hx, hi]⟩
          · obtain ⟨y, hy⟩ := ωB.surj j
            exact ⟨⟨y.1, mem_union_right A y.2⟩, by rw [hfB, hy, hj]⟩
        have hLle : jo.L.val ≤ Fintype.card ↥(A ∪ B) := by
          have := Fintype.card_le_of_surjective f hsurj
          simpa only [Fintype.card_fin] using this
        ⟨{ numLevels := ⟨jo.L.val, by omega⟩, level := f, surj := hsurj },
          ⟨fun x y => by dsimp only; rw [hfA, hfA]; exact jo.mono₁.le_iff_le,
           fun x y => by dsimp only; rw [hfB, hfB]; exact jo.mono₂.le_iff_le⟩⟩
      invFun := fun ⟨ω, hgl⟩ =>
        have hL_le : ω.numLevels.val ≤ ωA.numLevels.val + ωB.numLevels.val := by
          let g : Fin ω.numLevels.val → Fin ωA.numLevels.val ⊕ Fin ωB.numLevels.val := fun k =>
            let z := Classical.choose (ω.surj k)
            if hzA : z.1 ∈ A then Sum.inl (ωA.level ⟨z.1, hzA⟩)
            else Sum.inr (ωB.level ⟨z.1, (mem_union.1 z.2).resolve_left hzA⟩)
          have hg_inj : Function.Injective g := by
            intro k₁ k₂ heq
            let z₁ := Classical.choose (ω.surj k₁)
            let z₂ := Classical.choose (ω.surj k₂)
            have hz₁ : ω.level z₁ = k₁ := Classical.choose_spec (ω.surj k₁)
            have hz₂ : ω.level z₂ = k₂ := Classical.choose_spec (ω.surj k₂)
            change (if hzA : z₁.1 ∈ A then Sum.inl (ωA.level ⟨z₁.1, hzA⟩)
                else Sum.inr (ωB.level ⟨z₁.1, (mem_union.1 z₁.2).resolve_left hzA⟩)) =
              (if hzA : z₂.1 ∈ A then Sum.inl (ωA.level ⟨z₂.1, hzA⟩)
                else Sum.inr (ωB.level ⟨z₂.1, (mem_union.1 z₂.2).resolve_left hzA⟩)) at heq
            by_cases h1 : z₁.1 ∈ A
            · by_cases h2 : z₂.1 ∈ A
              · simp only [h1, h2, ↓reduceDIte] at heq
                have heqA := Sum.inl.inj heq
                have hle1 := (hgl.1 ⟨z₁.1, h1⟩ ⟨z₂.1, h2⟩).2 (le_of_eq heqA)
                have hle2 := (hgl.1 ⟨z₂.1, h2⟩ ⟨z₁.1, h1⟩).2 (le_of_eq heqA.symm)
                rw [← hz₁, ← hz₂]; exact le_antisymm hle1 hle2
              · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
            · by_cases h2 : z₂.1 ∈ A
              · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
              · simp only [h1, h2, ↓reduceDIte] at heq
                have heqB := Sum.inr.inj heq
                have h1B := (mem_union.1 z₁.2).resolve_left h1
                have h2B := (mem_union.1 z₂.2).resolve_left h2
                have hle1 := (hgl.2 ⟨z₁.1, h1B⟩ ⟨z₂.1, h2B⟩).2 (le_of_eq heqB)
                have hle2 := (hgl.2 ⟨z₂.1, h2B⟩ ⟨z₁.1, h1B⟩).2 (le_of_eq heqB.symm)
                rw [← hz₁, ← hz₂]; exact le_antisymm hle1 hle2
          have := Fintype.card_le_of_injective g hg_inj
          simpa only [Fintype.card_fin, Fintype.card_sum] using this
        let ι₁ : Fin ωA.numLevels.val → Fin ω.numLevels.val := fun i =>
          let x := Classical.choose (ωA.surj i)
          ω.level ⟨x.1, mem_union_left B x.2⟩
        let ι₂ : Fin ωB.numLevels.val → Fin ω.numLevels.val := fun j =>
          let y := Classical.choose (ωB.surj j)
          ω.level ⟨y.1, mem_union_right A y.2⟩
        have hι₁_eq : ∀ x : A, ι₁ (ωA.level x) = ω.level ⟨x.1, mem_union_left B x.2⟩ := fun x => by
          let x' := Classical.choose (ωA.surj (ωA.level x))
          have hx' : ωA.level x' = ωA.level x := Classical.choose_spec (ωA.surj (ωA.level x))
          exact le_antisymm ((hgl.1 x' x).2 (le_of_eq hx')) ((hgl.1 x x').2 (le_of_eq hx'.symm))
        have hι₂_eq : ∀ y : B, ι₂ (ωB.level y) = ω.level ⟨y.1, mem_union_right A y.2⟩ := fun y => by
          let y' := Classical.choose (ωB.surj (ωB.level y))
          have hy' : ωB.level y' = ωB.level y := Classical.choose_spec (ωB.surj (ωB.level y))
          exact le_antisymm ((hgl.2 y' y).2 (le_of_eq hy')) ((hgl.2 y y').2 (le_of_eq hy'.symm))
        ⟨{ L := ⟨ω.numLevels.val, by omega⟩
           ι₁ := ι₁
           ι₂ := ι₂
           mono₁ := fun i₁ i₂ hlt => by
             obtain ⟨x₁, hx₁⟩ := ωA.surj i₁
             obtain ⟨x₂, hx₂⟩ := ωA.surj i₂
             rw [← hx₁, ← hx₂, hι₁_eq, hι₁_eq]
             rw [lt_iff_le_not_ge, hgl.1, hgl.1, hx₁, hx₂]
             exact lt_iff_le_not_ge.1 hlt
           mono₂ := fun j₁ j₂ hlt => by
             obtain ⟨y₁, hy₁⟩ := ωB.surj j₁
             obtain ⟨y₂, hy₂⟩ := ωB.surj j₂
             rw [← hy₁, ← hy₂, hι₂_eq, hι₂_eq]
             rw [lt_iff_le_not_ge, hgl.2, hgl.2, hy₁, hy₂]
             exact lt_iff_le_not_ge.1 hlt
           surj := fun k => by
             obtain ⟨z, hz⟩ := ω.surj k
             rcases mem_union.1 z.2 with hzA | hzB
             · exact Or.inl ⟨ωA.level ⟨z.1, hzA⟩, by rw [hι₁_eq]; exact hz⟩
             · exact Or.inr ⟨ωB.level ⟨z.1, hzB⟩, by rw [hι₂_eq]; exact hz⟩ },
         fun i => by
           obtain ⟨x, _, hx⟩ := mem_image.1 (imgA.orderIsoOfFin rfl i).2
           have hαi : α i = ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩ := hx.symm
           have hβi : β i = ωB.level ⟨x.1, (mem_inter.1 x.2).2⟩ := by
             have hi : i = (imgA.orderIsoOfFin rfl).symm ⟨ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩,
               mem_image_of_mem _ (mem_univ x)⟩ := by
               apply (imgA.orderIsoOfFin rfl).injective
               rw [OrderIso.apply_symm_apply]; exact Subtype.ext hαi
             dsimp only [β]
             rw [hi, hmatch x, OrderIso.apply_symm_apply]
           dsimp only
           rw [hαi, hβi, hι₁_eq, hι₂_eq]⟩
      left_inv := fun ⟨jo, hpin⟩ => by
        apply Subtype.ext
        refine jointOrder2_ext (Fin.ext rfl) ?_ ?_
        · intro i
          let x := Classical.choose (ωA.surj i)
          have hx : ωA.level x = i := Classical.choose_spec (ωA.surj i)
          dsimp only
          split_ifs with hxA
          · change (jo.ι₁ (ωA.level x)).val = (jo.ι₁ i).val
            rw [hx]
          · exact False.elim (hxA x.2)
        · intro j
          let y := Classical.choose (ωB.surj j)
          have hy : ωB.level y = j := Classical.choose_spec (ωB.surj j)
          dsimp only
          split_ifs with hyA
          · let x : ↥(A ∩ B) := ⟨y.1, mem_inter.2 ⟨hyA, y.2⟩⟩
            let i := (imgA.orderIsoOfFin rfl).symm ⟨ωA.level ⟨x.1, (mem_inter.1 x.2).1⟩,
              mem_image_of_mem _ (mem_univ x)⟩
            have hαi : α i = ωA.level ⟨y.1, hyA⟩ := by
              dsimp only [α, i]; rw [OrderIso.apply_symm_apply]
            have hβi : β i = j := by
              dsimp only [β, i]; rw [hmatch x, OrderIso.apply_symm_apply]; exact hy
            rw [← hαi, ← hβi]; exact congrArg Fin.val (hpin i)
          · rw [hy]
      right_inv := fun ⟨ω, hgl⟩ => by
        apply Subtype.ext
        refine WeakOrder.ext (Fin.ext rfl) fun z => ?_
        dsimp only
        split_ifs with hzA
        · let x' := Classical.choose (ωA.surj (ωA.level ⟨z.1, hzA⟩))
          have hx' : ωA.level x' = ωA.level ⟨z.1, hzA⟩ :=
            Classical.choose_spec (ωA.surj (ωA.level ⟨z.1, hzA⟩))
          have heq : ω.level ⟨x'.1, mem_union_left B x'.2⟩ = ω.level z :=
            le_antisymm ((hgl.1 x' ⟨z.1, hzA⟩).2 (le_of_eq hx'))
              ((hgl.1 ⟨z.1, hzA⟩ x').2 (le_of_eq hx'.symm))
          exact congrArg Fin.val heq
        · have hzB := (mem_union.1 z.2).resolve_left hzA
          let y' := Classical.choose (ωB.surj (ωB.level ⟨z.1, hzB⟩))
          have hy' : ωB.level y' = ωB.level ⟨z.1, hzB⟩ :=
            Classical.choose_spec (ωB.surj (ωB.level ⟨z.1, hzB⟩))
          have heq : ω.level ⟨y'.1, mem_union_right A y'.2⟩ = ω.level z :=
            le_antisymm ((hgl.2 y' ⟨z.1, hzB⟩).2 (le_of_eq hy'))
              ((hgl.2 ⟨z.1, hzB⟩ y').2 (le_of_eq hy'.symm))
          exact congrArg Fin.val heq }
  rw [← Finset.sum_filter]
  have hbij : ∑ ω ∈ Finset.univ.filter (IsGluing ωA ωB), (-1 : ℤ) ^ (ω.numLevels : ℕ) =
      ∑ jo ∈ Finset.univ.filter (IsPinned α β), (-1 : ℤ) ^ (jo.L : ℕ) := by
    symm
    refine Finset.sum_bij (fun jo hjo => (e ⟨jo, (mem_filter.1 hjo).2⟩).1) ?_ ?_ ?_ ?_
    · intro jo hjo
      exact mem_filter.2 ⟨mem_univ _, (e ⟨jo, (mem_filter.1 hjo).2⟩).2⟩
    · intro jo₁ h₁ jo₂ h₂ heq
      have h := e.injective (Subtype.ext heq :
        e ⟨jo₁, (mem_filter.1 h₁).2⟩ = e ⟨jo₂, (mem_filter.1 h₂).2⟩)
      exact congrArg Subtype.val h
    · intro ω hω
      let pre := e.symm ⟨ω, (mem_filter.1 hω).2⟩
      refine ⟨pre.1, mem_filter.2 ⟨mem_univ _, pre.2⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨ω, (mem_filter.1 hω).2⟩)
    · intro jo hjo; rfl
  rw [hbij, Finset.sum_filter]
  exact signed_sum_jointOrder2_pinned c α β hα hβ

end WeakOrders

section SignedBridgePeeling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lift a weak order `ω` on a matching `M` to a rational vertex rank function `peelRank M ω`:
every saturated vertex `v ∈ e ∈ M` receives `(ω.level e : ℚ)`, unsaturated vertices receive `0`. -/
noncomputable def peelRank (M : Finset (Sym2 V)) (ω : WeakOrder M) (v : V) : ℚ :=
  if h : ∃ e : M, v ∈ e.1 then (ω.level (Classical.choose h) : ℚ) else 0

omit [Fintype V] in
lemma peelRank_eq_of_mem {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M)
    (ω : WeakOrder M) {e : M} {v : V} (hve : v ∈ e.1) :
    peelRank M ω v = (ω.level e : ℚ) := by
  have hex : ∃ e' : M, v ∈ e'.1 := ⟨e, hve⟩
  simp only [peelRank, hex, ↓reduceDIte]
  have heq : Classical.choose hex = e := by
    apply Subtype.ext
    by_contra hne
    exact hM.2 _ (Classical.choose hex).2 _ e.2 hne v (Classical.choose_spec hex) hve
  rw [heq]

/-- A canonical weak order `ω` on a matching `M` is a valid bridge-peeling order in `G` iff its
lifted rank function `peelRank M ω` is a global bottleneck rank certificate for `(G, M)`. -/
def IsValidPeelingOrder (G : SimpleGraph V) (M : Finset (Sym2 V)) (ω : WeakOrder M) : Prop :=
  IsRankCert G M (peelRank M ω)

/-- Signed sum over all valid bridge-peeling orders of `M` in `G`, weighted by
`(-1)^(|M| - ω.numLevels)`. -/
noncomputable def peelSum (G : SimpleGraph V) (M : Finset (Sym2 V)) : ℤ := by
  classical
  exact ∑ ω : WeakOrder M,
    if IsValidPeelingOrder G M ω then (-1 : ℤ) ^ (M.card - (ω.numLevels : ℕ)) else 0

/-- Subset of edges of `M` that are bridges of the induced saturated subgraph `G[satVerts M]`. -/
noncomputable def matchedBridges (G : SimpleGraph V) (M : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact M.filter fun e => ∀ u v, e = s(u, v) →
    ¬ ReachAt G (G.edgeSet \ {e}) (satVerts M) (fun _ => (0 : ℚ)) 0 u v

private lemma isUniquelyRestricted_subset {G : SimpleGraph V} {M S : Finset (Sym2 V)}
    (hurm : IsUniquelyRestricted G M) (hSM : S ⊆ M) :
    IsUniquelyRestricted G S := by
  refine ⟨⟨fun e he => hurm.1.1 e (hSM he), fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ =>
    hurm.1.2 e₁ (hSM he₁) e₂ (hSM he₂) hne x hx₁ hx₂⟩, ?_⟩
  intro N hN
  -- Extend `N` on `satVerts S` by `M \ S` to a perfect matching on `satVerts M`.
  have hdisj_verts : Disjoint (satVerts S) (satVerts (M \ S)) := by
    rw [Finset.disjoint_left]
    intro v hvS hvMS
    obtain ⟨e₁, he₁, hve₁⟩ := mem_satVerts.1 hvS
    obtain ⟨e₂, he₂, hve₂⟩ := mem_satVerts.1 hvMS
    have hne : e₁ ≠ e₂ := fun h => (mem_sdiff.1 he₂).2 (h ▸ he₁)
    exact hurm.1.2 e₁ (hSM he₁) e₂ (mem_sdiff.1 he₂).1 hne v hve₁ hve₂
  have hdisj_edges : Disjoint N (M \ S) := by
    rw [Finset.disjoint_left]
    intro e heN heMS
    induction e using Sym2.ind with
    | _ u v =>
      have huN : u ∈ satVerts S := hN.2 ▸ mem_satVerts.2 ⟨s(u, v), heN, by simp⟩
      have huMS : u ∈ satVerts (M \ S) := mem_satVerts.2 ⟨s(u, v), heMS, by simp⟩
      exact Finset.disjoint_left.1 hdisj_verts huN huMS
  have hNM : IsPerfectMatchingOn G (satVerts M) (N ∪ (M \ S)) := by
    refine ⟨⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩, ?_⟩
    · rcases mem_union.1 he with h1 | h2
      · exact hN.1.1 e h1
      · exact hurm.1.1 e (mem_sdiff.1 h2).1
    · rcases mem_union.1 he₁ with h1 | h1 <;> rcases mem_union.1 he₂ with h2 | h2
      · exact hN.1.2 e₁ h1 e₂ h2 hne x hx₁ hx₂
      · exact Finset.disjoint_left.1 hdisj_verts
          (hN.2 ▸ mem_satVerts.2 ⟨e₁, h1, hx₁⟩) (mem_satVerts.2 ⟨e₂, h2, hx₂⟩)
      · exact Finset.disjoint_left.1 hdisj_verts
          (hN.2 ▸ mem_satVerts.2 ⟨e₂, h2, hx₂⟩) (mem_satVerts.2 ⟨e₁, h1, hx₁⟩)
      · exact hurm.1.2 e₁ (mem_sdiff.1 h1).1 e₂ (mem_sdiff.1 h2).1 hne x hx₁ hx₂
    · ext v
      simp only [mem_satVerts, mem_union]
      constructor
      · rintro ⟨e, heN | heMS, hve⟩
        · have hvS : v ∈ satVerts S := hN.2 ▸ mem_satVerts.2 ⟨e, heN, hve⟩
          obtain ⟨e', he'S, hve'⟩ := mem_satVerts.1 hvS
          exact ⟨e', hSM he'S, hve'⟩
        · exact ⟨e, (mem_sdiff.1 heMS).1, hve⟩
      · rintro ⟨e, heM, hve⟩
        by_cases heS : e ∈ S
        · have hvN : v ∈ satVerts N := hN.2.symm ▸ mem_satVerts.2 ⟨e, heS, hve⟩
          obtain ⟨e', he'N, hve'⟩ := mem_satVerts.1 hvN
          exact ⟨e', Or.inl he'N, hve'⟩
        · exact ⟨e, Or.inr (mem_sdiff.2 ⟨heM, heS⟩), hve⟩
  have heq : N ∪ (M \ S) = M := hurm.2 (N ∪ (M \ S)) hNM
  ext e
  constructor
  · intro heN
    have heM : e ∈ M := heq ▸ mem_union_left (M \ S) heN
    by_contra heS
    exact Finset.disjoint_left.1 hdisj_edges heN (mem_sdiff.2 ⟨heM, heS⟩)
  · intro heS
    have heU : e ∈ N ∪ (M \ S) := heq.symm ▸ hSM heS
    rcases mem_union.1 heU with heN | heMS
    · exact heN
    · exact False.elim ((mem_sdiff.1 heMS).2 heS)

private lemma matchedBridges_nonempty_of_urm {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hurm : IsUniquelyRestricted G S) (hne : S.Nonempty) :
    (matchedBridges G S).Nonempty := by
  classical
  -- Use `exists_rankCert_of_isUniquelyRestricted` and take a minimum-rank edge of `S`!
  obtain ⟨r, _, hcert⟩ := exists_rankCert_of_isUniquelyRestricted hurm
  have hS_ne : (satVerts S).Nonempty := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, mem_satVerts.2 ⟨s(u, v), he, by simp⟩⟩
  obtain ⟨v₀, hv₀, hv₀_min⟩ := exists_min_image (satVerts S) r hS_ne
  obtain ⟨u₀, he₀, _⟩ := hurm.1.exists_partner hv₀
  refine ⟨s(v₀, u₀), mem_filter.2 ⟨he₀, fun a b hab hr => ?_⟩⟩
  have ha_eq : r a = r v₀ := by
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hcert.2.1 v₀ u₀ he₀).symm
  have hr0 : ∀ {x y : V}, ReachAt G (G.edgeSet \ {s(a, b)}) (satVerts S) (fun _ => (0 : ℚ)) 0 x y →
      ReachAt G (G.edgeSet \ {s(a, b)}) (satVerts S) r (r v₀) x y := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail p q _ hpq ih =>
      exact ih.tail ⟨hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2.1,
        hv₀_min p hpq.1, hv₀_min q hpq.2.1⟩
  have hr' : ReachAt G (G.edgeSet \ {s(a, b)}) (satVerts S) r (r a) a b := by
    rw [ha_eq]; exact hr0 (hab ▸ hr)
  exact hcert.2.2 a b (hab ▸ he₀) hr'

/-- **Exact Signed Bridge-Peeling Indicator Theorem**: for every finite simple graph `G` and every
edge set `M`, summing `(-1)^(|M| - ω.numLevels)` over all valid bridge-peeling weak orders `ω` of
`M` equals `1` if `IsUniquelyRestricted G M` and `0` otherwise. -/
theorem signedPeel_urm_indicator (G : SimpleGraph V) (M : Finset (Sym2 V))
    [Decidable (IsUniquelyRestricted G M)] :
    peelSum G M = if IsUniquelyRestricted G M then 1 else 0 := by
  classical
  by_cases hurm : IsUniquelyRestricted G M
  · simp only [hurm, ↓reduceIte]
    -- Apply `signedPeelMass` on `↥M`, mapping `U : Finset ↥M` to `U.image Subtype.val ⊆ M`.
    let emb : ↥M ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
    let toSub : Finset ↥M → Finset (Sym2 V) := fun U => U.map emb
    have htoSub_sub : ∀ U : Finset ↥M, toSub U ⊆ M := fun U e he => by
      obtain ⟨x, _, rfl⟩ := mem_map.1 he; exact x.2
    let R : Finset ↥M → Finset ↥M := fun U =>
      U.filter fun x => x.1 ∈ matchedBridges G (toSub U)
    let F : Finset ↥M → ℤ := fun U => peelSum G (toSub U)
    have hFM : F Finset.univ = peelSum G M := by
      have huniv : toSub Finset.univ = M := by
        ext e; simp [toSub, emb]
      rw [show F Finset.univ = peelSum G (toSub Finset.univ) from rfl, huniv]
    rw [← hFM]
    refine signedPeelMass R F ?_ ?_ ?_ ?_ Finset.univ
    · intro U; exact filter_subset _ U
    · intro U hUne
      have hSne : (toSub U).Nonempty := hUne.map
      obtain ⟨e, he⟩ := matchedBridges_nonempty_of_urm
        (isUniquelyRestricted_subset hurm (htoSub_sub U)) hSne
      have heS : e ∈ toSub U := (filter_subset _ _) he
      obtain ⟨x, hxU, rfl⟩ := mem_map.1 heS
      exact ⟨x, mem_filter.2 ⟨hxU, he⟩⟩
    · dsimp only [F]
      have hemp : toSub (∅ : Finset ↥M) = ∅ := by simp [toSub]
      rw [hemp]
      dsimp only [peelSum]
      have huniq : ∀ ω : WeakOrder (∅ : Finset (Sym2 V)), ω = WeakOrder.ofIsEmpty :=
        fun ω => WeakOrder.eq_ofIsEmpty ω
      rw [Finset.sum_eq_single WeakOrder.ofIsEmpty]
      · have hval : IsValidPeelingOrder G ∅ WeakOrder.ofIsEmpty :=
          ⟨⟨fun _ h => False.elim (notMem_empty _ h), fun _ h => False.elim (notMem_empty _ h)⟩,
           fun _ _ h => False.elim (notMem_empty _ h),
           fun _ _ h => False.elim (notMem_empty _ h)⟩
        simp only [hval, ↓reduceIte, card_empty]
        rfl
      · intro ω _ hne; exact False.elim (hne (huniq ω))
      · intro h; exact False.elim (h (mem_univ _))
    · intro U hUne
      let S := toSub U
      have hSM : S ⊆ M := htoSub_sub U
      have hSne : S.Nonempty := hUne.map
      have hS_match : IsMatching G S := (isUniquelyRestricted_subset hurm hSM).1
      -- First prove the recurrence directly on `S` over `(matchedBridges G S).powerset.erase ∅`.
      have hrecS : peelSum G S =
          -(∑ T ∈ (matchedBridges G S).powerset.erase ∅,
            (-1 : ℤ) ^ T.card * peelSum G (S \ T)) := by
        let validS := Finset.univ.filter (IsValidPeelingOrder G S)
        have hpeelS : peelSum G S = ∑ ω ∈ validS, (-1 : ℤ) ^ (S.card - (ω.numLevels : ℕ)) := by
          dsimp only [peelSum, validS]; rw [Finset.sum_filter]
        rw [hpeelS]
        let botBatch : WeakOrder S → Finset (Sym2 V) := fun ω =>
          S.filter fun e => ∃ he : e ∈ S, (ω.level ⟨e, he⟩).val = 0
        have hbot_mem : ∀ ω ∈ validS, botBatch ω ∈ (matchedBridges G S).powerset.erase ∅ := by
          intro ω hω
          have hval : IsValidPeelingOrder G S ω := (mem_filter.1 hω).2
          have hLpos : 0 < ω.numLevels.val := by
            obtain ⟨e, he⟩ := hSne
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) (ω.level ⟨e, he⟩).isLt
          refine mem_erase.2 ⟨?_, mem_powerset.2 ?_⟩
          · obtain ⟨e, he⟩ := ω.surj ⟨0, hLpos⟩
            exact nonempty_iff_ne_empty.1 ⟨e.1, mem_filter.2 ⟨e.2, e.2, congrArg Fin.val he⟩⟩
          · intro e heB
            obtain ⟨heS, _, hlev0⟩ := mem_filter.1 heB
            refine mem_filter.2 ⟨heS, fun u v huv hr => ?_⟩
            have hru : peelRank S ω u = 0 := by
              have h1 := peelRank_eq_of_mem hS_match ω (e := ⟨e, heS⟩) (v := u) (by simp [huv])
              simp [h1, hlev0]
            have hge0 : ∀ x ∈ satVerts S, (0 : ℚ) ≤ peelRank S ω x := by
              intro x hx
              obtain ⟨e', he'S, hxe'⟩ := mem_satVerts.1 hx
              rw [peelRank_eq_of_mem hS_match ω (e := ⟨e', he'S⟩) hxe']
              exact Nat.cast_nonneg _
            have hr0 : ∀ {x y : V},
                ReachAt G (G.edgeSet \ {e}) (satVerts S) (fun _ => (0 : ℚ)) 0 x y →
                ReachAt G (G.edgeSet \ {e}) (satVerts S) (peelRank S ω) 0 x y := by
              intro x y hxy
              induction hxy with
              | refl => exact .refl
              | @tail p q _ hpq ih =>
                exact ih.tail ⟨hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2.1,
                  hge0 p hpq.1, hge0 q hpq.2.1⟩
            have hr' : ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts S) (peelRank S ω)
                (peelRank S ω u) u v := by
              rw [hru, ← huv]; exact hr0 hr
            exact hval.2.2 u v (huv ▸ heS) hr'
        rw [← Finset.sum_fiberwise_of_maps_to hbot_mem, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hT' := mem_erase.1 hT
        have hT_sub_B : T ⊆ matchedBridges G S := mem_powerset.1 hT'.2
        have hT_sub_S : T ⊆ S := hT_sub_B.trans (filter_subset _ S)
        have hST_sub_M : S \ T ⊆ M := sdiff_subset.trans hSM
        have hT_ne : T.Nonempty := nonempty_iff_ne_empty.2 hT'.1
        have hST_match : IsMatching G (S \ T) := (isUniquelyRestricted_subset hurm hST_sub_M).1
        let fib := validS.filter fun ω => botBatch ω = T
        let validST := Finset.univ.filter (IsValidPeelingOrder G (S \ T))
        have hpeelST : peelSum G (S \ T) =
            ∑ ω' ∈ validST, (-1 : ℤ) ^ ((S \ T).card - (ω'.numLevels : ℕ)) := by
          dsimp only [peelSum, validST]; rw [Finset.sum_filter]
        rw [hpeelST, Finset.mul_sum, ← Finset.sum_neg_distrib]
        let lift : WeakOrder ↥(S \ T) → WeakOrder S := fun ω' =>
          have hcard : ω'.numLevels.val + 1 ≤ S.card := by
            have h1 := ω'.numLevels.isLt
            have h2 := card_sdiff_of_subset hT_sub_S
            have h3 := card_pos.2 hT_ne
            have h4 := card_le_card hT_sub_S
            simp only [Fintype.card_coe] at h1
            omega
          { numLevels := ⟨ω'.numLevels.val + 1, by simp only [Fintype.card_coe]; omega⟩
            level := fun e =>
              if heT : e.1 ∈ T then ⟨0, by dsimp only; omega⟩
              else ⟨(ω'.level ⟨e.1, mem_sdiff.2 ⟨e.2, heT⟩⟩).val + 1, by
                have := (ω'.level ⟨e.1, mem_sdiff.2 ⟨e.2, heT⟩⟩).isLt; dsimp only; omega⟩
            surj := fun k => by
              cases hk : k.val with
              | zero =>
                obtain ⟨e, heT⟩ := hT_ne
                refine ⟨⟨e, hT_sub_S heT⟩, Fin.ext ?_⟩
                simp [heT, hk]
              | succ m =>
                have hm : m < ω'.numLevels.val := by
                  have hklt := k.isLt; dsimp only at hklt; omega
                obtain ⟨e, he⟩ := ω'.surj ⟨m, hm⟩
                have heS := (mem_sdiff.1 e.2).1
                have heT := (mem_sdiff.1 e.2).2
                refine ⟨⟨e.1, heS⟩, Fin.ext ?_⟩
                simp only [heT, ↓reduceDIte]
                have he_eq : (⟨e.1, mem_sdiff.2 ⟨heS, heT⟩⟩ : ↥(S \ T)) = e := Subtype.ext rfl
                have he' := congrArg Fin.val he
                dsimp only at he' ⊢
                rw [he_eq, he', hk] }
        have hlift_mem : ∀ ω' ∈ validST, lift ω' ∈ fib := by
          intro ω' hω'
          have hval' : IsValidPeelingOrder G (S \ T) ω' := (mem_filter.1 hω').2
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · refine ⟨hS_match, fun u v huv => ?_, fun u v huv hr => ?_⟩
            · rw [peelRank_eq_of_mem hS_match (lift ω') (e := ⟨s(u, v), huv⟩) (by simp),
                  peelRank_eq_of_mem hS_match (lift ω') (e := ⟨s(u, v), huv⟩) (by simp)]
            · by_cases huvT : s(u, v) ∈ T
              · have hB := (mem_filter.1 (hT_sub_B huvT)).2 u v rfl
                have haux : ∀ {x y : V},
                    ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts S) (peelRank S (lift ω'))
                      (peelRank S (lift ω') u) x y →
                    ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts S) (fun _ => (0 : ℚ)) 0 x y := by
                  intro x y hxy
                  induction hxy with
                  | refl => exact .refl
                  | @tail p q _ hpq ih =>
                    exact ih.tail ⟨hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2.1, le_rfl, le_rfl⟩
                exact hB (haux hr)
              · have huvST : s(u, v) ∈ S \ T := mem_sdiff.2 ⟨huv, huvT⟩
                have hrank_st : ∀ x : V, x ∈ satVerts S →
                    (1 : ℚ) ≤ peelRank S (lift ω') x →
                    x ∈ satVerts (S \ T) ∧
                    peelRank S (lift ω') x = peelRank (S \ T) ω' x + 1 := by
                  intro x hxS hge1
                  obtain ⟨e, heS, hxe⟩ := mem_satVerts.1 hxS
                  rw [peelRank_eq_of_mem hS_match (lift ω') (e := ⟨e, heS⟩) hxe] at hge1 ⊢
                  dsimp only [lift] at hge1 ⊢
                  split_ifs at hge1 ⊢ with heT
                  · norm_num at hge1
                  · have heST : e ∈ S \ T := mem_sdiff.2 ⟨heS, heT⟩
                    refine ⟨mem_satVerts.2 ⟨e, heST, hxe⟩, ?_⟩
                    rw [peelRank_eq_of_mem hST_match ω' (e := ⟨e, heST⟩) hxe]
                    push_cast; rfl
                have hru : peelRank S (lift ω') u = peelRank (S \ T) ω' u + 1 := by
                  rw [peelRank_eq_of_mem hS_match (lift ω') (e := ⟨s(u, v), huv⟩) (by simp),
                      peelRank_eq_of_mem hST_match ω' (e := ⟨s(u, v), huvST⟩) (by simp)]
                  simp [lift, huvT]
                have hru_ge1 : (1 : ℚ) ≤ peelRank S (lift ω') u := by
                  rw [hru]
                  have : (0 : ℚ) ≤ peelRank (S \ T) ω' u := by
                    rw [peelRank_eq_of_mem hST_match ω' (e := ⟨s(u, v), huvST⟩) (by simp)]
                    exact Nat.cast_nonneg _
                  linarith
                have haux : ∀ {x y : V},
                    ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts S) (peelRank S (lift ω'))
                      (peelRank S (lift ω') u) x y →
                    ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts (S \ T))
                      (peelRank (S \ T) ω') (peelRank (S \ T) ω' u) x y := by
                  intro x y hxy
                  induction hxy with
                  | refl => exact .refl
                  | @tail p q _ hpq ih =>
                    have ⟨hpST, hpEq⟩ := hrank_st p hpq.1 (hru_ge1.trans hpq.2.2.2.2.1)
                    have ⟨hqST, hqEq⟩ := hrank_st q hpq.2.1 (hru_ge1.trans hpq.2.2.2.2.2)
                    refine ih.tail ⟨hpST, hqST, hpq.2.2.1, hpq.2.2.2.1, ?_, ?_⟩
                    · have := hpq.2.2.2.2.1; rw [hru, hpEq] at this; linarith
                    · have := hpq.2.2.2.2.2; rw [hru, hqEq] at this; linarith
                exact hval'.2.2 u v huvST (haux hr)
          · ext e
            simp only [botBatch, mem_filter]
            constructor
            · rintro ⟨heS, _, h0⟩
              by_cases heT : e ∈ T
              · exact heT
              · simp only [lift, heT, ↓reduceDIte] at h0
                exact False.elim (Nat.succ_ne_zero _ h0)
            · intro heT
              exact ⟨hT_sub_S heT, hT_sub_S heT, by simp [lift, heT]⟩
        have hlift_inj : ∀ ω₁ ∈ validST, ∀ ω₂ ∈ validST, lift ω₁ = lift ω₂ → ω₁ = ω₂ := by
          intro ω₁ _ ω₂ _ heq
          have hL : ω₁.numLevels = ω₂.numLevels := by
            have := congrArg (fun ω => ω.numLevels.val) heq
            dsimp only [lift] at this
            exact Fin.ext (by omega)
          refine WeakOrder.ext hL fun e => ?_
          have h1 := congrArg (fun ω => (ω.level ⟨e.1, (mem_sdiff.1 e.2).1⟩).val) heq
          dsimp only [lift] at h1
          have heT := (mem_sdiff.1 e.2).2
          simp only [heT, ↓reduceDIte] at h1
          have he_sub : (⟨e.1, mem_sdiff.2 ⟨(mem_sdiff.1 e.2).1, heT⟩⟩ : ↥(S \ T)) = e :=
            Subtype.ext rfl
          rw [he_sub] at h1
          omega
        have hlift_surj : ∀ ω ∈ fib, ∃ ω' ∈ validST, lift ω' = ω := by
          intro ω hω
          have hval : IsValidPeelingOrder G S ω := (mem_filter.1 (mem_filter.1 hω).1).2
          have hbot : botBatch ω = T := (mem_filter.1 hω).2
          have hzero_iff : ∀ e : S, (ω.level e).val = 0 ↔ e.1 ∈ T := fun e => by
            rw [← hbot]; simp [botBatch, e.2]
          have hLpos : 0 < ω.numLevels.val := by
            obtain ⟨e, heT⟩ := hT_ne
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) (ω.level ⟨e, hT_sub_S heT⟩).isLt
          have hcard' : ω.numLevels.val - 1 ≤ (S \ T).card := by
            let f_pos : Fin (ω.numLevels.val - 1) → ↥(S \ T) := fun k =>
              let e := Classical.choose (ω.surj ⟨k.val + 1, by have := k.isLt; omega⟩)
              ⟨e.1, mem_sdiff.2 ⟨e.2, fun heT => by
                have h0 := (hzero_iff e).2 heT
                have hk := congrArg Fin.val
                  (Classical.choose_spec (ω.surj ⟨k.val + 1, by have := k.isLt; omega⟩))
                dsimp only [e] at h0 hk
                omega⟩⟩
            have hf_inj : Function.Injective f_pos := by
              intro k₁ k₂ heq
              have h1 := congrArg Subtype.val heq
              have he1 := Classical.choose_spec (ω.surj ⟨k₁.val + 1, by have := k₁.isLt; omega⟩)
              have he2 := Classical.choose_spec (ω.surj ⟨k₂.val + 1, by have := k₂.isLt; omega⟩)
              have hsub : Classical.choose (ω.surj ⟨k₁.val + 1, by have := k₁.isLt; omega⟩) =
                  Classical.choose (ω.surj ⟨k₂.val + 1, by have := k₂.isLt; omega⟩) :=
                Subtype.ext h1
              rw [hsub] at he1
              have hval_eq := congrArg Fin.val (he1.symm.trans he2)
              dsimp only at hval_eq
              exact Fin.ext (by omega)
            have := Fintype.card_le_of_injective f_pos hf_inj
            simpa only [Fintype.card_fin, Fintype.card_coe] using this
          let ω' : WeakOrder ↥(S \ T) :=
            { numLevels := ⟨ω.numLevels.val - 1, by simp only [Fintype.card_coe]; omega⟩
              level := fun e => ⟨(ω.level ⟨e.1, (mem_sdiff.1 e.2).1⟩).val - 1, by
                have hgt : 0 < (ω.level ⟨e.1, (mem_sdiff.1 e.2).1⟩).val := by
                  have hne0 : (ω.level ⟨e.1, (mem_sdiff.1 e.2).1⟩).val ≠ 0 := fun h =>
                    (mem_sdiff.1 e.2).2 ((hzero_iff ⟨e.1, (mem_sdiff.1 e.2).1⟩).1 h)
                  omega
                have hlt := (ω.level ⟨e.1, (mem_sdiff.1 e.2).1⟩).isLt
                dsimp only; omega⟩
              surj := fun k => by
                have hk_lt : k.val < ω.numLevels.val - 1 := k.isLt
                obtain ⟨e, he⟩ := ω.surj ⟨k.val + 1, by omega⟩
                have heT : e.1 ∉ T := fun h => by
                  have h0 := (hzero_iff e).2 h
                  have := congrArg Fin.val he; dsimp only at this; omega
                refine ⟨⟨e.1, mem_sdiff.2 ⟨e.2, heT⟩⟩, Fin.ext ?_⟩
                have he_eq : (⟨e.1, (mem_sdiff.1 (mem_sdiff.2 ⟨e.2, heT⟩)).1⟩ : ↥S) = e :=
                  Subtype.ext rfl
                have hval_e := congrArg Fin.val he
                dsimp only at hval_e ⊢
                rw [he_eq, hval_e]; omega }
          have hlift_eq : lift ω' = ω := by
            refine WeakOrder.ext (Fin.ext (by dsimp only [lift, ω']; omega)) fun e => ?_
            dsimp only [lift, ω']
            split_ifs with heT
            · exact ((hzero_iff e).2 heT).symm
            · have hne0 : (ω.level e).val ≠ 0 := fun h => heT ((hzero_iff e).1 h)
              have he_eq : (⟨e.1, (mem_sdiff.1 (mem_sdiff.2 ⟨e.2, heT⟩)).1⟩ : ↥S) = e :=
                Subtype.ext rfl
              dsimp only
              rw [he_eq]
              omega
          refine ⟨ω', mem_filter.2 ⟨mem_univ _, ?_⟩, hlift_eq⟩
          refine ⟨hST_match, fun u v huv => ?_, fun u v huv hr => ?_⟩
          · rw [peelRank_eq_of_mem hST_match ω' (e := ⟨s(u, v), huv⟩) (by simp),
                peelRank_eq_of_mem hST_match ω' (e := ⟨s(u, v), huv⟩) (by simp)]
          · have hrank_eq : ∀ x ∈ satVerts (S \ T),
                x ∈ satVerts S ∧ peelRank S ω x = peelRank (S \ T) ω' x + 1 := by
              intro x hxST
              obtain ⟨e, heST, hxe⟩ := mem_satVerts.1 hxST
              have heS := (mem_sdiff.1 heST).1
              have heT := (mem_sdiff.1 heST).2
              refine ⟨mem_satVerts.2 ⟨e, heS, hxe⟩, ?_⟩
              rw [← hlift_eq, peelRank_eq_of_mem hS_match (lift ω') (e := ⟨e, heS⟩) hxe,
                  peelRank_eq_of_mem hST_match ω' (e := ⟨e, heST⟩) hxe]
              simp [lift, heT]
            have hru := (hrank_eq u (mem_satVerts.2 ⟨s(u, v), huv, by simp⟩)).2
            have haux : ∀ {x y : V},
                ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts (S \ T)) (peelRank (S \ T) ω')
                  (peelRank (S \ T) ω' u) x y →
                ReachAt G (G.edgeSet \ {s(u, v)}) (satVerts S) (peelRank S ω)
                  (peelRank S ω u) x y := by
              intro x y hxy
              induction hxy with
              | refl => exact .refl
              | @tail p q _ hpq ih =>
                have ⟨hpS, hpEq⟩ := hrank_eq p hpq.1
                have ⟨hqS, hqEq⟩ := hrank_eq q hpq.2.1
                refine ih.tail ⟨hpS, hqS, hpq.2.2.1, hpq.2.2.2.1, ?_, ?_⟩
                · rw [hru, hpEq]; linarith [hpq.2.2.2.2.1]
                · rw [hru, hqEq]; linarith [hpq.2.2.2.2.2]
            exact hval.2.2 u v (mem_sdiff.1 huv).1 (haux hr)
        symm
        refine Finset.sum_bij (fun ω' _ => lift ω') hlift_mem hlift_inj
          (fun ω hω => let ⟨ω', hω', heq⟩ := hlift_surj ω hω; ⟨ω', hω', heq⟩) fun ω' _ => ?_
        have h1 := ω'.numLevels.isLt
        have h2 := card_sdiff_of_subset hT_sub_S
        have h3 := card_pos.2 hT_ne
        have h4 := card_le_card hT_sub_S
        simp only [Fintype.card_coe] at h1
        have hsub1 : (S \ T).card - ω'.numLevels.val + T.card =
            (S.card - (lift ω').numLevels.val) + 1 := by
          dsimp only [lift]; omega
        calc -((-1 : ℤ) ^ T.card * (-1 : ℤ) ^ ((S \ T).card - (ω'.numLevels : ℕ)))
            = -((-1 : ℤ) ^ ((S \ T).card - ω'.numLevels.val + T.card)) := by
              rw [pow_add]; ring
          _ = -((-1 : ℤ) ^ ((S.card - (lift ω').numLevels.val) + 1)) := by rw [hsub1]
          _ = (-1 : ℤ) ^ (S.card - ((lift ω').numLevels : ℕ)) := by rw [pow_succ]; ring
      -- Transport `hrecS` back along the bijection `toSub` between `(R U).powerset.erase ∅` and
      -- `(matchedBridges G S).powerset.erase ∅`.
      change peelSum G S = -(∑ T ∈ (R U).powerset.erase ∅, (-1 : ℤ) ^ T.card * F (U \ T))
      rw [hrecS]
      congr 1
      symm
      refine Finset.sum_bij (fun T _ => toSub T) ?_ ?_ ?_ ?_
      · intro T hT
        have hT' := mem_erase.1 hT
        have hTR := mem_powerset.1 hT'.2
        refine mem_erase.2 ⟨?_, mem_powerset.2 ?_⟩
        · exact nonempty_iff_ne_empty.1 (nonempty_iff_ne_empty.2 hT'.1).map
        · intro e he
          obtain ⟨x, hxT, rfl⟩ := mem_map.1 he
          exact (mem_filter.1 (hTR hxT)).2
      · intro T₁ _ T₂ _ heq
        ext x
        have hx : x.1 ∈ toSub T₁ ↔ x.1 ∈ toSub T₂ := by rw [heq]
        simpa only [toSub, emb, mem_map, Function.Embedding.coeFn_mk, Subtype.val_inj,
          exists_eq_right] using hx
      · intro T hT
        have hT' := mem_erase.1 hT
        have hTB := mem_powerset.1 hT'.2
        have hTS : T ⊆ S := hTB.trans (filter_subset _ S)
        let T' : Finset ↥M := U.filter fun x => x.1 ∈ T
        have hmap : toSub T' = T := by
          ext e
          simp only [toSub, T', emb, mem_map, mem_filter, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, ⟨_, hxT⟩, rfl⟩; exact hxT
          · intro heT
            obtain ⟨x, hxU, rfl⟩ := mem_map.1 (hTS heT)
            exact ⟨x, ⟨hxU, heT⟩, rfl⟩
        refine ⟨T', mem_erase.2 ⟨?_, mem_powerset.2 ?_⟩, hmap⟩
        · intro hemp
          apply hT'.1
          rw [← hmap, hemp]; simp [toSub]
        · intro x hxT'
          have ⟨hxU, hxT⟩ := mem_filter.1 hxT'
          exact mem_filter.2 ⟨hxU, hTB hxT⟩
      · intro T _
        have hcard : (toSub T).card = T.card := card_map emb
        have hsdiff : toSub (U \ T) = S \ toSub T := by
          ext e
          simp only [toSub, S, emb, mem_map, mem_sdiff, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, ⟨hxU, hxT⟩, rfl⟩
            refine ⟨⟨x, hxU, rfl⟩, ?_⟩
            rintro ⟨y, hyT, hyx⟩
            exact hxT (Subtype.ext hyx ▸ hyT)
          · rintro ⟨⟨x, hxU, rfl⟩, hnot⟩
            exact ⟨x, ⟨hxU, fun hxT => hnot ⟨x, hxT, rfl⟩⟩, rfl⟩
        dsimp only [F]
        rw [hcard, hsdiff]
  · simp only [hurm, ↓reduceIte]
    dsimp only [peelSum]
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hnot : ¬ IsValidPeelingOrder G M ω := fun hval =>
      hurm (isUniquelyRestricted_of_rankCert hval)
    simp only [hnot, ↓reduceIte]

/-- Family of all matchings of a finite simple graph `G`. -/
noncomputable def allMatchings (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter (IsMatching G)

/-- **Exact Total URM Count via Signed Bridge Peeling**: summing `peelSum G M` over all matchings
`M` of `G` equals the exact number of uniquely restricted matchings of `G`. -/
theorem sum_peelSum_eq_card_urm (G : SimpleGraph V) :
    ∑ M ∈ allMatchings G, peelSum G M = ((urmFamily G).card : ℤ) := by
  classical
  have hcongr : ∑ M ∈ allMatchings G, peelSum G M =
      ∑ M ∈ allMatchings G, if IsUniquelyRestricted G M then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun M _ => signedPeel_urm_indicator G M
  rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext M
  simp only [allMatchings, urmFamily, mem_filter, mem_univ, mem_powerset, true_and]
  constructor
  · rintro ⟨hM, hurm⟩
    exact ⟨fun e he => (SimpleGraph.mem_edgeFinset).2 (hM.1 e he), hurm⟩
  · rintro ⟨_, hurm⟩
    exact ⟨hurm.1, hurm⟩

/-- **Exact Fixed-Cardinality URM Count via Signed Bridge Peeling**: summing `peelSum G M` over
all `k`-edge matchings `M` of `G` equals the exact number of uniquely restricted matchings of
cardinality `k`. -/
theorem sum_peelSum_size_eq_card_urm (G : SimpleGraph V) (k : ℕ) :
    ∑ M ∈ (allMatchings G).filter (fun M => M.card = k), peelSum G M =
      (((urmFamily G).filter (fun M => M.card = k)).card : ℤ) := by
  classical
  have hcongr : ∑ M ∈ (allMatchings G).filter (fun M => M.card = k), peelSum G M =
      ∑ M ∈ (allMatchings G).filter (fun M => M.card = k),
        if IsUniquelyRestricted G M then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun M _ => signedPeel_urm_indicator G M
  rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext M
  simp only [allMatchings, urmFamily, mem_filter, mem_univ, mem_powerset, true_and]
  constructor
  · rintro ⟨⟨hM, hcard⟩, hurm⟩
    exact ⟨⟨fun e he => (SimpleGraph.mem_edgeFinset).2 (hM.1 e he), hurm⟩, hcard⟩
  · rintro ⟨⟨_, hurm⟩, hcard⟩
    exact ⟨⟨hurm.1, hcard⟩, hurm⟩

end SignedBridgePeeling

end URMTreewidth
