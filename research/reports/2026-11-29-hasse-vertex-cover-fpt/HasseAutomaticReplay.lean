import HasseSearchCutoff

/-! Run without a supplied clock. Search powers of two for the first
successful budget. The existence proof is erased. A literal run has
no cuts and uses the unmodified program. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

structure Observation (α : Type) where
  level : ℕ
  result : α

abbrev Report := Observation Schedule

variable {α : Type}

/-- The first successful power of two. This is a budget for one
attempt and excludes the cost of testing previous powers. -/
def FirstBudget (r : Observation α) (t : ℕ) : Prop :=
  t ≤ 2^r.level ∧ ∀ e < r.level, 2^e < t

theorem FirstBudget.bound {r : Observation α} {t : ℕ} (h : FirstBudget r t) :
    2^r.level ≤ max 1 (2*t) := by
  cases eq : r.level with
  | zero => exact le_max_left _ _
  | succ e =>
    have lt := h.2 e (by omega)
    rw [pow_succ]
    omega

abbrev Reaches (f : ℕ → Option α) : Prop :=
  ∃ e : ℕ, (f (2^e)).isSome = true

variable {f : ℕ → Option α} {w : α} {t : ℕ}

theorem reaches_of_cutoff (ok : ∀ fuel, f fuel = if t ≤ fuel then some w else none) :
    Reaches f := by
  refine ⟨t, ?_⟩
  simp [ok, (Nat.lt_two_pow_self (n := t)).le]

/-- Search the exponents constructively. The final lookup extracts
the actual record, with no default answer in the timeout case. -/
def doubling (f : ℕ → Option α) (h : Reaches f) : Observation α :=
  let e := Nat.find h
  ⟨e, (f (2^e)).get (Nat.find_spec h)⟩

theorem doubling_spec (h : Reaches f) (ok : ∀ fuel, f fuel = if t ≤ fuel then some w else none) :
    (doubling f h).result = w ∧ FirstBudget (doubling f h) t := by
  have reached : t ≤ 2^(Nat.find h) := by
    by_contra miss
    have a := Nat.find_spec h
    simp [ok, miss] at a
  refine ⟨Option.get_of_eq_some (Nat.find_spec h) ((ok _).trans (ite_eq_left reached)), reached, ?_⟩
  intro e lt
  by_contra! enough
  apply Nat.find_min h (m := e) lt
  simp [ok, enough]

variable {L : Type} {P : Program Bus (Label L)} {I : Input}

/-- Each attempt starts at the actual header with only the input.
No interception, expected word or precomputed clock. -/
def literal (P : Program Bus (Label L)) (I : Input) (fuel : ℕ) : Option Schedule :=
  finishSearch P fuel (some .header) (Replay.initial Private (encodeInput I))

theorem literal_cutoff {y : List Bool}
    (tr : Trace P (some .header) (slots (encodeInput I) [] [] []) none (slots [] [] [] y) t)
    (fuel : ℕ) :
    literal P I fuel = if t ≤ fuel then some ⟨y, t, []⟩ else none := by
  rw [← Replay.initial_eq (K := Private)] at tr
  exact finishSearch_cutoff tr fuel

theorem paired_reaches (I : Input) : Reaches (literal pairedCode I) := by
  obtain ⟨_, tr, _⟩ := pairedTrace_bounds I
  exact reaches_of_cutoff (literal_cutoff tr)

theorem adaptive_reaches (I : Input) : Reaches (literal adaptiveCode I) := by
  obtain ⟨_, tr, _⟩ := adaptiveTrace I
  exact reaches_of_cutoff (literal_cutoff tr)

def pairedLiteral (I : Input) : Report :=
  doubling (literal pairedCode I) (paired_reaches I)

def adaptiveLiteral (I : Input) : Report :=
  doubling (literal adaptiveCode I) (adaptive_reaches I)

theorem search_reaches (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) : Reaches (search I) := by
  obtain ⟨_, _, _, ok, _⟩ := search_complete I pos lt
  exact reaches_of_cutoff ok

/-- Use the common schedule only on proper nonempty cores. On every
other input replay the adaptive machine literally through halt. -/
def automatic (I : Input) : Report :=
  if h : 0 < (Exec.core I).length ∧ (Exec.core I).length < I.n then
    doubling (search I) (search_reaches I h.1 h.2)
  else adaptiveLiteral I

theorem automatic_proper (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    canonical I (automatic I).result = true ∧
    FirstBudget (automatic I) (outside (automatic I).result.last (automatic I).result.cuts) := by
  obtain ⟨w, good, _, ok, _⟩ := search_complete I pos lt
  obtain ⟨eq, first⟩ := doubling_spec (search_reaches I pos lt) ok
  rw [automatic, dite_eq_left (And.intro pos lt), eq]
  exact ⟨good, first⟩

/-- Includes the empty input, where both shortcut conditions hold. -/
theorem automatic_shortcut (I : Input)
    (h : ¬ (0 < (Exec.core I).length ∧ (Exec.core I).length < I.n)) :
    automatic I = adaptiveLiteral I := by
  rw [automatic, dite_eq_right h]

end HasseCounting.Stack.SampleSweep.Segment
