import MathProofs.IdealRefresh.Upper
import MathProofs.IdealRefresh.Attainment
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! # Exact whole-target guessing probabilities

The parameter `c` selects globally chronological (true) or arbitrary
(false) interleaving. A fixed plan commits to every copy's tables before
any reply, even though it may choose the next site from earlier replies.
-/
namespace IdealRefresh

abbrev Decoder (r : ℕ) := (Fin r → World) → Fin r → Key

def Adaptive {r : ℕ} (c : Bool) (g : Decoder r) :=
  Play (fun _ => adaptive) c 0 (fun _ => Finset.univ) g

def Static {r : ℕ} (c : Bool) (g : Decoder r) :=
  ∃ t : Fin r → Site → Table, Play (fun i => fixed (t i)) c 0 (fun _ => Finset.univ) g

theorem adaptive_count (r : ℕ) (c : Bool) :
    IsGreatest {n | ∃ g : Decoder r, Adaptive c g ∧ wins g = n} (80^r) := by
  constructor
  · refine ⟨_, repeat_schedule adaptivePlan adaptive adaptive_legal c, ?_⟩
    rw [independent_wins (fun _ => adaptivePlan.run)]
    simp [adaptive_score]
  · rintro n ⟨g,h,rfl⟩
    simpa using wins_le (n := 80) h (fun _ _ h => adaptive_le h)

theorem static_count (r : ℕ) (c : Bool) :
    IsGreatest {n | ∃ g : Decoder r, Static c g ∧ wins g = n} (64^r) := by
  constructor
  · refine ⟨_, ⟨fun _ => fixedTables, repeat_schedule staticPlan _ static_legal c⟩, ?_⟩
    rw [independent_wins (fun _ => staticPlan.run)]
    simp [static_score]
  · rintro n ⟨g,⟨t,h⟩,rfl⟩
    simpa using wins_le (n := 64) h (fun _ _ h => fixed_le h)

/-- Every tuple of raw worlds has the same probability. -/
def success {r : ℕ} (g : Decoder r) : ℚ :=
  (wins g : ℚ) / Fintype.card (Fin r → World)

def achievable {r : ℕ} (L : Decoder r → Prop) : Set ℚ :=
  {p | ∃ g, L g ∧ success g = p}

private theorem normalize {r n : ℕ} {L : Decoder r → Prop}
    (h : IsGreatest {m | ∃ g, L g ∧ wins g = m} (n^r)) :
    IsGreatest (achievable L) ((n / 128 : ℚ)^r) := by
  have size : Fintype.card (Fin r → World) = 128^r := by
    rw [Fintype.card_fun, card_world, Fintype.card_fin]
  constructor
  · obtain ⟨g,hg,e⟩ := h.1
    refine ⟨g,hg,?_⟩
    rw [success, e, size, div_pow]
    push_cast
    rfl
  · rintro p ⟨g,hg,rfl⟩
    have he : wins g ≤ n^r := h.2 ⟨g,hg,rfl⟩
    rw [success, size, div_pow]
    push_cast
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast he

/-- Exact product laws, including zero copies, for both ordering conventions. -/
theorem headline (r : ℕ) (c : Bool) :
    IsGreatest (achievable (r := r) (Adaptive c)) ((5/8 : ℚ)^r) ∧
    IsGreatest (achievable (r := r) (Static c)) ((1/2 : ℚ)^r) := by
  have ha := normalize (n := 80) (adaptive_count r c)
  have hs := normalize (n := 64) (static_count r c)
  norm_num at ha hs
  exact ⟨ha, hs⟩

theorem one_copy (c : Bool) :
    IsGreatest (achievable (r := 1) (Adaptive c)) (5/8) ∧
    IsGreatest (achievable (r := 1) (Static c)) (1/2) := by
  simpa only [pow_one] using headline 1 c

/-- The ratio of the optimal probabilities grows as (5/4)^r. -/
theorem gap (r : ℕ) (c : Bool) :
    ∃ a b : ℚ, IsGreatest (achievable (r := r) (Adaptive c)) a ∧
      IsGreatest (achievable (r := r) (Static c)) b ∧ a / b = (5/4 : ℚ)^r := by
  obtain ⟨ha,hb⟩ := headline r c
  refine ⟨_,_,ha,hb,?_⟩
  rw [← div_pow]
  norm_num

/-- Choosing a deterministic strategy by independent finite random coins
cannot exceed the deterministic optimum. -/
theorem mixture_le {r : ℕ} {L : Decoder r → Prop} {p : ℚ}
    (h : IsGreatest (achievable L) p) {J : Type} [Fintype J] (w : J → ℚ)
    (hw : ∀ j, 0 ≤ w j) (one : ∑ j, w j = 1)
    (g : J → Decoder r) (hg : ∀ j, L (g j)) : (∑ j, w j * success (g j)) ≤ p := by
  calc
    _ ≤ ∑ j, w j * p := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h.2 ⟨g j, hg j, rfl⟩) (hw j)
    _ = _ := by rw [← Finset.sum_mul, one, one_mul]

end IdealRefresh
