import MathProofs.CubeParity.Block
import MathProofs.CubeParity.Pullback
import MathProofs.CubeParity.Weights

/-!
# Lifting a pointwise field condition

Realizations ignore the ordering of the axes. To split a single even weight
we first adjoin a zero-weight axis, then use the pair rule with equal
output weights. No preservation-of-distribution theorem is needed.
-/

namespace CubeParity

variable {X Y : Type} {s t : Multiset ℕ} {P : ℤ → Prop}

theorem take_weight {a : ℕ} {L : Terms X} (h : weights L = a ::ₘ s) :
    ∃ (p : Axis X) (l : Terms X), weights l = s ∧ L.Perm ((a,p) :: l) := by
  classical
  have hm : a ∈ L.map Prod.fst := Multiset.mem_coe.mp (show a ∈ weights L by simp [h])
  obtain ⟨⟨b,p⟩, hb, rfl⟩ := List.mem_map.mp hm
  have hp := List.perm_cons_erase hb
  have he : weights L = weights ((b,p) :: L.erase (b,p)) :=
    Multiset.coe_eq_coe.mpr (hp.map Prod.fst)
  rw [he, weights_cons] at h
  exact ⟨p, _, (Multiset.cons_inj_right _).mp h, hp⟩

theorem perm_compatible {L K : Terms X} (hp : L.Perm K) (hc : Compatible L) :
    Compatible K :=
  (hp.pairwise_iff (R := fun (a b : ℕ × Axis X) => Anti a.2 b.2) fun h => Anti.symm h).mp hc

theorem perm_field {L K : Terms X} (hp : L.Perm K) (x : X) :
    field L x = field K x :=
  (hp.map _).sum_eq

private def along (L : Terms X) (f : Y → Y) (hf : Function.Involutive f) : Terms (X × Y) :=
  L.map fun a => (a.1, a.2.extend f hf)

private theorem along_compatible {L : Terms X} (h : Compatible L)
    (f : Y → Y) (hf : Function.Involutive f) : Compatible (along L f hf) :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun e => Axis.anti_extend e f hf) h)

private theorem along_weights (L : Terms X) (f : Y → Y) (hf : Function.Involutive f) :
    weights (along L f hf) = weights L := by simp [along, weights, Function.comp_def]

private theorem along_field (L : Terms X) (f : Y → Y) (hf : Function.Involutive f) (z : X × Y) :
    field (along L f hf) z = field L z.1 := by simp [along, field, Function.comp_def, Axis.extend]

/-- Adjoin the parity axis, of weight zero. All old steps toggle the
parity bit, and its value gives the sign of the new stationary step. -/
theorem Realizes.adjoin (h : Realizes s P) : Realizes (0 ::ₘ s) P := by
  obtain ⟨X, hx, L, rfl, hc, hf⟩ := h
  have hi : Function.Involutive Bool.not := Bool.not_not
  refine ⟨X × Bool, inferInstance, (0, Axis.extra X) :: along L Bool.not hi, ?_, ?_, ?_⟩
  · rw [weights_cons, along_weights]
  · refine compatible_cons.mpr ⟨?_, along_compatible hc _ _⟩
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact (Axis.anti_extra b.2).symm
  · intro z
    simpa only [field_cons, along_field, Nat.cast_zero, zero_mul, zero_add] using hf z.1

theorem Realizes.drop (h : Realizes (0 ::ₘ s) P) : Realizes s P := by
  obtain ⟨X, hx, L, hw, hc, hf⟩ := h
  obtain ⟨p,l,hl,hp⟩ := take_weight hw
  refine ⟨X, hx, l, hl, (compatible_cons.mp (perm_compatible hp hc)).2, ?_⟩
  intro x
  have ha := hf x
  rw [perm_field hp, field_cons] at ha
  simpa using ha

theorem Realizes.pair {u v : ℕ} (h : Realizes ((u+v) ::ₘ (u-v) ::ₘ s) P)
    (hvu : v ≤ u) : Realizes (u ::ₘ u ::ₘ v ::ₘ v ::ₘ s) P := by
  obtain ⟨X, hx, L, hw, hc, hf⟩ := h
  obtain ⟨p,l,hl,hp⟩ := take_weight hw
  obtain ⟨q,t,ht,hq⟩ := take_weight hl
  have he := hp.trans (hq.cons _)
  have hct := perm_compatible he hc
  simp only [compatible_cons, List.forall_mem_cons] at hct
  obtain ⟨⟨hpq, hpt⟩, hqt, htail⟩ := hct
  have hi : Function.Involutive (id : Bool × Bool → Bool × Bool) := fun _ => rfl
  let R := along t id hi
  have hl' (i : Bool) : ∀ a ∈ R, Anti (p.left q i) a.2 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact Axis.left_extend (hpt b hb) (hqt b hb) i
  have hr' (i : Bool) : ∀ a ∈ R, Anti (p.right q i) a.2 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact Axis.right_extend (hpt b hb) (hqt b hb) i
  refine ⟨Axis.State X, inferInstance, (u, p.left q false) :: (u, p.left q true) ::
    (v, p.right q false) :: (v, p.right q true) :: R, ?_, ?_, ?_⟩
  · simp only [weights_cons, R, along_weights, ht]
  · simp only [compatible_cons, List.forall_mem_cons]
    exact ⟨⟨Axis.anti_left hpq, Axis.anti_cross _ _ _ _, Axis.anti_cross _ _ _ _, hl' _⟩,
      ⟨Axis.anti_cross _ _ _ _, Axis.anti_cross _ _ _ _, hl' _⟩, ⟨Axis.anti_right hpq, hr' _⟩,
      hr' _, along_compatible htail _ _⟩
  · intro z
    have ha := hf z.1
    rw [perm_field he] at ha
    apply Eq.mp _ ha
    congr 1
    simp only [field_cons, R, along_field, Nat.cast_add, Nat.cast_sub hvu]
    linear_combination -(u : ℤ) * (Axis.left_sum p q z) - (v : ℤ) * (Axis.right_sum p q z)

theorem Realizes.four {b : ℕ} (h : Realizes ((2*b) ::ₘ s) P) :
    Realizes (b ::ₘ b ::ₘ b ::ₘ b ::ₘ s) P := by
  have hp : Realizes ((b+b) ::ₘ (b-b) ::ₘ s) P := by
    rw [Nat.sub_self, ← two_mul, Multiset.cons_swap]
    exact h.adjoin
  exact hp.pair le_rfl

theorem Realizes.refine (h : Realizes s P) (r : Refines s t) : Realizes t P := by
  induction r with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | four => exact h.four
  | pair _ _ _ _ hu => exact h.pair hu.le
  | drop => exact h.drop

/-- Sufficient direction of integral Boolean lifting, formulated directly
for the pointwise field condition used in the extremal problem. -/
theorem Realizes.lift (h : Realizes s P)
    (hprim : ∀ m : ℕ, Odd m → (∀ x ∈ s, m ∣ x) → m = 1) :
    ∃ A : Signing (Fin (weightSq s)), Fully A ∧ ∀ x, P (degree A x) :=
  (h.refine (refine_units s hprim)).to_cube

end CubeParity
