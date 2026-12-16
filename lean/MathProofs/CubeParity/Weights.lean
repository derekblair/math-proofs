import MathProofs.CubeParity.Refines

/-!
# Refining integer weights

The primitive case of Wang's Boolean lifting theorem (arXiv:2611.14906v1,
Theorem 2.2) reduces arithmetically to repeatedly splitting an even weight
or a pair of unequal odd weights. The potential used here also allows us
to delete a zero created by decreasing a unit weight.

For dyadic weights, the synthesis argument of Wang's Lemma 4.1 can be
simplified. Two copies of q alone suffice for any target at most q / 2.
-/

namespace CubeParity
open Multiset

variable {s t : Multiset ℕ} {a b c : ℕ}

theorem Refines.add_right (h : Refines s t) (r : Multiset ℕ) :
    Refines (s + r) (t + r) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | four b s hb => simpa only [cons_add] using Refines.four b (s + r) hb
  | pair u v s hv hu => simpa only [cons_add] using Refines.pair u v (s + r) hv hu
  | drop s => simpa only [cons_add] using Refines.drop (s + r)

theorem Refines.cons (h : Refines s t) (a : ℕ) : Refines (a ::ₘ s) (a ::ₘ t) := by
  simpa only [add_comm _ {a}, singleton_add] using h.add_right {a}

/-- Every common divisor after refinement already divided all the original weights. -/
theorem Refines.dvd_left (h : Refines s t) {m : ℕ} (hd : ∀ x ∈ t, m ∣ x) :
    ∀ x ∈ s, m ∣ x := by
  induction h with
  | refl => exact hd
  | trans _ _ h₁ h₂ => exact h₁ (h₂ hd)
  | four =>
    simp only [forall_mem_cons] at hd ⊢
    exact ⟨dvd_mul_of_dvd_right hd.1 _, hd.2.2.2.2⟩
  | pair =>
    simp only [forall_mem_cons] at hd ⊢
    exact ⟨dvd_add hd.1 hd.2.2.1, Nat.dvd_sub hd.1 hd.2.2.1, hd.2.2.2.2⟩
  | drop => exact forall_mem_cons.mpr ⟨dvd_zero _, hd⟩

private def cost (s : Multiset ℕ) : ℕ :=
  (s.map fun w => if w = 0 then 1 else w ^ 2 - 1).sum

private theorem cost_pos_cons (a : ℕ) (s : Multiset ℕ) (ha : 0 < a) :
    cost (a ::ₘ s) + 1 = a ^ 2 + cost s := by
  have h : 0 < a ^ 2 := by positivity
  simp only [cost, map_cons, sum_cons, ha.ne', ite_false]
  omega

private theorem step_even (ha : a ∈ s) (he : Even a) :
    ∃ t, Refines s t ∧ cost t < cost s := by
  obtain ⟨r, rfl⟩ := exists_cons_of_mem ha
  obtain ⟨b, rfl⟩ := he
  rw [← two_mul]
  by_cases hb : b = 0
  · subst b
    rw [mul_zero]
    exact ⟨r, .drop _, by simp [cost]⟩
  have h := Nat.pos_of_ne_zero hb
  refine ⟨_, .four b r h, ?_⟩
  have h₀ := cost_pos_cons (2*b) r (by omega)
  have h₁ := cost_pos_cons b r h
  have h₂ := cost_pos_cons b (b ::ₘ r) h
  have h₃ := cost_pos_cons b (b ::ₘ b ::ₘ r) h
  have h₄ := cost_pos_cons b (b ::ₘ b ::ₘ b ::ₘ r) h
  linarith

private theorem step_pair (ha : a ∈ s) (hb : b ∈ s) (hlt : b < a)
    (oa : Odd a) (ob : Odd b) :
    ∃ t, Refines s t ∧ cost t < cost s := by
  obtain ⟨r, rfl⟩ := exists_cons_of_mem ha
  obtain ⟨r', rfl⟩ := exists_cons_of_mem ((mem_cons.mp hb).resolve_left hlt.ne)
  rw [Nat.odd_iff] at oa ob
  let u := (a+b)/2
  let v := (a-b)/2
  have hv : 0 < v := by dsimp [v]; omega
  have hu : v < u := by dsimp [v, u]; omega
  have ea : u + v = a := by dsimp [u, v]; omega
  have eb : u - v = b := by dsimp [u, v]; omega
  have hr := Refines.pair u v r' hv hu
  rw [ea, eb] at hr
  refine ⟨_, hr, ?_⟩
  have hsq := hr.sq_eq
  simp only [weightSq_cons] at hsq
  have h₀ := cost_pos_cons a (b ::ₘ r') (by omega)
  have h₁ := cost_pos_cons b r' (by omega)
  have h₂ := cost_pos_cons v r' hv
  have h₃ := cost_pos_cons v (v ::ₘ r') hv
  have h₄ := cost_pos_cons u (v ::ₘ v ::ₘ r') (by omega)
  have h₅ := cost_pos_cons u (u ::ₘ v ::ₘ v ::ₘ r') (by omega)
  omega

/-- With no nontrivial common odd divisor, all weights can be reduced to units. -/
theorem refine_units (s : Multiset ℕ)
    (hp : ∀ m : ℕ, Odd m → (∀ x ∈ s, m ∣ x) → m = 1) :
    Refines s (replicate (weightSq s) 1) := by
  by_cases h : ∃ t, Refines s t ∧ cost t < cost s
  · obtain ⟨t, hst, ht⟩ := h
    rw [hst.sq_eq]
    exact hst.trans (refine_units t (fun m hm hd => hp m hm (hst.dvd_left hd)))
  have ho : ∀ x ∈ s, Odd x := by
    intro x hx
    by_contra hn
    exact h (step_even hx (Nat.not_odd_iff_even.mp hn))
  have he : s = replicate s.card 1 := by
    refine eq_replicate_card.mpr (fun x hx => hp x (ho x hx) ?_)
    intro y hy
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exact (h (step_pair hy hx hxy (ho y hy) (ho x hx))).elim
    · exact dvd_of_eq hxy
    · exact (h (step_pair hx hy hxy (ho x hx) (ho y hy))).elim
  rw [he]
  simp [weightSq, map_replicate, sum_replicate, Refines.refl]
termination_by cost s

theorem refine_pow_two (k : ℕ) : Refines {2 ^ k} (replicate (weightSq {2 ^ k}) 1) := by
  apply refine_units
  intro m hm h
  have hcop : Nat.Coprime m (2 ^ k) := hm.coprime_two_right.pow_right k
  have hself := hcop.of_dvd_right (h _ (mem_singleton_self _))
  simpa [Nat.Coprime] using hself

/-- Producing a distinguished weight while allowing arbitrary other weights. -/
private def CanMake (s : Multiset ℕ) (a : ℕ) : Prop := ∃ t, Refines s (a ::ₘ t)

private theorem CanMake.before (h : CanMake t a) (hst : Refines s t) : CanMake s a := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hst.trans hr⟩

private theorem CanMake.more (h : CanMake s a) (c : ℕ) : CanMake (c ::ₘ s) a := by
  obtain ⟨r, hr⟩ := h
  exact ⟨c ::ₘ r, by rw [cons_swap a c]; exact hr.cons c⟩

private theorem take_half (h : CanMake s (2 * a)) (ha : 1 ≤ a) : CanMake s a := by
  obtain ⟨r, hr⟩ := h
  exact ⟨_, hr.trans (.four _ _ ha)⟩

private theorem take_half_sum (h : CanMake s b) (hb : 0 < b) (hlt : b < c)
    (he : 2 * a = c + b) : CanMake (c ::ₘ s) a := by
  obtain ⟨r, hr⟩ := h
  have hs := Refines.pair a (c - a) r (by omega) (by omega)
  rw [show a + (c - a) = c by omega, show a - (c - a) = b by omega] at hs
  exact ⟨_, (hr.cons c).trans hs⟩

private theorem take_half_diff (h : CanMake s b) (hb : 0 < b) (ha : 1 ≤ a)
    (he : 2 * a + b = c) : CanMake (c ::ₘ s) a := by
  obtain ⟨r, hr⟩ := h
  have hs := Refines.pair (a+b) a r ha (by omega)
  rw [show a + b + a = c by omega, show a + b - a = b by omega] at hs
  refine ⟨(a+b) ::ₘ (a+b) ::ₘ a ::ₘ r, ?_⟩
  rw [cons_swap a (a+b), cons_swap a (a+b)]
  exact (hr.cons c).trans hs

/-- Two equal dyadic weights suffice. Split one into four copies of u, then
recurse on two of them. The remaining u's and 2u give the available offsets. -/
private theorem dyadic_pair (j : ℕ) (ha : 1 ≤ a) (hb : 2 * a ≤ 2 ^ j) :
    CanMake ((2 ^ j) ::ₘ (2 ^ j) ::ₘ 0) a := by
  induction j generalizing a with
  | zero => simp only [pow_zero] at hb; omega
  | succ j ih =>
    rw [pow_succ'] at hb ⊢
    let u := 2 ^ j
    have hu : 0 < u := by unfold u; positivity
    change 2 * a ≤ 2 * u at hb
    refine CanMake.before ?_ ((Refines.four u 0 hu).cons (2 * u))
    -- Select the nearest of 0, u, 2u to 2a.
    by_cases h₁ : 4 * a ≤ u
    · exact (((take_half (ih (a := 2*a) (by omega) (show 2*(2*a) ≤ u by omega)) ha).more u).more u).more (2*u)
    by_cases h₂ : 2 * a < u
    · have h := ih (a := u-2*a) (by omega) (show 2*(u-2*a) ≤ u by omega)
      exact ((take_half_diff h (by omega) ha (c := u) (by omega)).more u).more (2*u)
    by_cases h₃ : 2 * a = u
    · exact (take_half (by rw [h₃]; exact ⟨_, .refl _⟩) ha).more (2*u)
    by_cases h₄ : 4 * a ≤ 3 * u
    · have h := ih (a := 2*a-u) (by omega) (show 2*(2*a-u) ≤ u by omega)
      exact ((take_half_sum h (by omega) (c := u) (by omega) (by omega)).more u).more (2*u)
    by_cases h₅ : a = u
    · subst a
      exact (show CanMake (u ::ₘ u ::ₘ u ::ₘ u ::ₘ 0) u from ⟨_, .refl _⟩).more (2*u)
    have h := ih (a := 2*u-2*a) (by omega) (show 2*(2*u-2*a) ≤ u by omega)
    exact take_half_diff ((h.more u).more u) (by omega) ha (by omega)

/-- A third weight extends the range from q/2 to 3q/4 by one more half-sum. -/
private theorem dyadic_triple (j : ℕ) (ha : 1 ≤ a) (hb : 4 * a ≤ 3 * 2 ^ j) :
    CanMake ((2 ^ j) ::ₘ (2 ^ j) ::ₘ (2 ^ j) ::ₘ 0) a := by
  by_cases h : 2 * a ≤ 2 ^ j
  · exact (dyadic_pair j ha h).more _
  have hs := dyadic_pair j (a := 2 * a - 2 ^ j) (by omega) (by omega)
  exact take_half_sum hs (by omega) (by omega) (by omega)

/-- Synthesize a chosen weight and retain a separate unit for primitivity,
also when the chosen weight is itself a unit. -/
theorem synthesize {k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hb : a ≤ 3 * 2 ^ (k - 3)) :
    ∃ s, Refines {2 ^ k} (a ::ₘ 1 ::ₘ s) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 3 := ⟨k-3, by omega⟩
  rw [Nat.add_sub_cancel] at hb
  let j := i + 2
  have hb' : 4 * a ≤ 3 * 2 ^ j := by
    unfold j
    rw [pow_add]
    omega
  obtain ⟨t, ht⟩ := dyadic_triple j ha hb'
  have hu : 0 < 2 ^ j := by positivity
  have h₀ := (Refines.four (2 ^ j) 0 hu).trans (ht.cons _)
  rw [cons_swap (2 ^ j) a] at h₀
  have h₁ := (refine_pow_two j).add_right t
  rw [singleton_add] at h₁
  have hn : 0 < weightSq {2 ^ j} := by
    rw [← cons_zero, weightSq_cons]
    positivity
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hn, replicate_succ, cons_add] at h₁
  have h₂ := h₀.trans (h₁.cons a)
  rw [show i + 3 = j + 1 by rfl, pow_succ']
  exact ⟨_, h₂⟩

end CubeParity
