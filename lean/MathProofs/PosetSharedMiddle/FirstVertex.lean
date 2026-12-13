import MathProofs.PosetSharedMiddle.Chain
import Mathlib.Order.Minimal

/-!
# The first expected-height vertex

PR #318, `README.md`, replacing `d₁ ≥ q₂` in ACPP v2, §4.3. Let `v` have the least expected
height and be incomparable with some `u`.

* `v` is minimal: if `w < v` then `w` comes before `v` in every extension, and so does
  everything that comes before `w`. So `w` has strictly smaller expected height
  (`expBefore_lt_of_lt`).
* Some minimal `z ≤ u` exists, and `z ≠ v` because `v ≰ u`.
* For distinct minimal `z, v`, PR #122's bound for imposing `z ≺ v` has the singleton group
  `{z}` and an opposing group inside `I(z)`, so `P[z ≺ v] ≥ 1/(π(z)+1) ≥ 1/(D+1)`
  (`minimal_pair`).

Hence `d₁ = ∑_w P[w ≺ v] ≥ P[z ≺ v] ≥ 1/(D+1)`.
-/

namespace PosetSharedMiddle

universe u

open PosetFiber

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- Counting form of the minimal-pair bound. -/
theorem minimal_pair_count {z v : α} (hz : ∀ w, ¬ w < z) (hv : ∀ w, ¬ w < v) (hzv : z ≠ v) :
    Nat.card (LinExt α) ≤ Nat.card {L : LinExt α // L.Before z v} * (incompDeg z + 1) := by
  classical
  have hvz : ¬ v ≤ z := fun h => hz v (lt_of_le_of_ne h (Ne.symm hzv))
  have hA : Nat.card {w : α // groupA v z w} ≤ incompDeg z := card_groupA_le hvz (hv z)
  have hB : Nat.card {w : α // groupB v z w} ≤ 1 := by
    have hsub : ∀ w : {w : α // groupB v z w}, w.1 = z := by
      rintro ⟨w, rfl | ⟨hwz, -⟩⟩
      · rfl
      · exact absurd hwz (hz w)
    calc Nat.card {w : α // groupB v z w} ≤ Nat.card Unit :=
          Nat.card_le_card_of_injective (fun _ => ()) fun w₁ w₂ _ =>
            Subtype.ext ((hsub w₁).trans (hsub w₂).symm)
      _ = 1 := Nat.card_unique
  have hchoose : (Nat.card {w : α // groupA v z w} + Nat.card {w : α // groupB v z w}).choose
      (Nat.card {w : α // groupB v z w}) ≤ incompDeg z + 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with h0 | h1
    · rw [h0, Nat.choose_zero_right]
      omega
    · rw [h1, Nat.choose_one_right]
      omega
  exact (card_le_before_mul_choose hvz).trans (Nat.mul_le_mul_left _ hchoose)

/-- **Minimal-pair bound**: for distinct minimal elements `z, v` of a poset of range at most
`D`, `P[z ≺ v] ≥ 1/(D+1)`. -/
theorem minimal_pair {D : ℕ} (hD : IsThin α D) {z v : α} (hz : ∀ w, ¬ w < z)
    (hv : ∀ w, ¬ w < v) (hzv : z ≠ v) :
    1 / ((D : ℝ) + 1) ≤ prob fun L : LinExt α => L.Before z v := by
  refine le_trans ?_ (one_div_le_prob (minimal_pair_count hz hv hzv))
  have hle : ((incompDeg z + 1 : ℕ) : ℝ) ≤ (D : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (hD z) 1
  exact one_div_le_one_div_of_le (by positivity) hle

/-- Comparison forces a strict comparison of expected heights. -/
theorem expBefore_lt_of_lt {w v : α} (h : w < v) : expBefore w < expBefore v := by
  unfold expBefore
  refine Finset.sum_lt_sum (fun u _ => prob_mono fun L hL => L.before_trans hL (L.before_of_lt h))
    ⟨w, Finset.mem_univ _, ?_⟩
  rw [prob_eq_zero_of_forall_not fun L => L.before_irrefl w,
    prob_of_forall fun L => L.before_of_lt h]
  exact one_pos

/-- A vertex of least expected height is a minimal element. -/
theorem minimal_of_expBefore_le {v : α} (hv : ∀ w : α, expBefore v ≤ expBefore w) :
    ∀ w, ¬ w < v :=
  fun w hwv => not_le.mpr (expBefore_lt_of_lt hwv) (hv w)

/-- **First-vertex bound** (PR #318, replacing `d₁ ≥ q₂` in ACPP v2, §4.3): a vertex of
least expected height that is incomparable with some element has `d₁ ≥ 1/(D+1)`. -/
theorem first_vertex {D : ℕ} (hD : IsThin α D) {v : α}
    (hv : ∀ w : α, expBefore v ≤ expBefore w) (hu : ∃ u : α, Incomp v u) :
    1 / ((D : ℝ) + 1) ≤ expBefore v := by
  obtain ⟨u, hvu⟩ := hu
  obtain ⟨z, hzu, hzmin⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : α => True) u trivial
  have hz : ∀ w, ¬ w < z := fun w hwz =>
    lt_irrefl z (lt_of_le_of_lt (minimal_true.mp hzmin hwz.le) hwz)
  have hzv : z ≠ v := by
    rintro rfl
    exact hvu.1 hzu
  calc 1 / ((D : ℝ) + 1) ≤ prob fun L : LinExt α => L.Before z v :=
        minimal_pair hD hz (minimal_of_expBefore_le hv) hzv
    _ ≤ expBefore v :=
        Finset.single_le_sum (f := fun w => prob fun L : LinExt α => L.Before w v)
          (fun _ _ => prob_nonneg _) (Finset.mem_univ z)

theorem firstVertexBound : FirstVertexBound :=
  fun _ _ _ _ hD _ hv hu => first_vertex hD hv hu

end PosetSharedMiddle
