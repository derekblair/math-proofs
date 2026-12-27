import HasseDecode

/-! An executable cross-check for the interpolation path. Evaluate a
sample by the convolution equation alone. This can take exponential
time, but it works even at points rejected by the minor filter. Thus
the first n+1 positive integers suffice for this check. -/
namespace HasseCounting.ConvolutionReplay
open HasseVertexCoverFPT VertexCoverMoments CoMoMCoefficientGrowth
open CoMoMGenericMinors CoMoMRecursiveEvaluator CoMoMRecursiveGeneric CoMoMActualStep

section Recurrence
variable {K J : Type} [DecidableEq J] [Fintype J]

/-- Finish the current slot, or consume one letter and stay in it.
The fuel counts slots plus letters. No determinant or inverse is used. -/
def coeff (D : K → J → ℚ) : ℕ → List K → (J → ℕ) → ℚ
  | _, [], N => if ∀ j, N j = 0 then 1 else 0
  | 0, _ :: _, _ => 0
  | f+1, i :: l, N =>
    coeff D f l N + ∑ j, D i j *
      (if 0 < N j then coeff D f (i :: l) (GapWords.decrement N j) else 0)

variable [DecidableEq K] [Fintype K]

/-- Multiplicity of a slot in a list without repetitions. -/
def copies (l : List K) (i : K) : ℕ := if i ∈ l then 1 else 0

omit [Fintype K] in
theorem copies_cons (i : K) (l : List K) (hi : i ∉ l) :
    copies (i :: l) = bump (copies l) i := by
  funext k
  by_cases e : k = i
  · subst k
    simp [copies, bump, hi]
  · simp [copies, bump, e]

theorem coeff_exact (D : K → J → ℚ) (f : ℕ) (l : List K) (N : J →₀ ℕ)
    (nd : l.Nodup) (room : l.length + populationDegree N ≤ f) :
    coeff D f l N = G D (copies l) N := by
  have empty (u : ℕ) (P : J →₀ ℕ) : coeff D u [] P = G D (copies []) P := by
    have z : (∀ j, P j = 0) ↔ P = 0 :=
      ⟨fun h => Finsupp.ext h, fun h => by subst P; simp⟩
    rw [coeff]
    simp [z, G, moments, copies, MvPowerSeries.coeff_one]
  induction f generalizing l N with
  | zero =>
    cases l with
    | nil => exact empty _ _
    | cons i l => simp at room
  | succ f ih =>
    cases l with
    | nil => exact empty _ _
    | cons i l =>
      rw [List.length_cons] at room
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp nd
      rw [coeff, ih l N hl (by omega), copies_cons i l hi, ceCoeff, ← copies_cons i l hi]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : 0 < N j
      · have ok := (GapWordCoefficients.admissible_iff N j).mpr h
        have dec := predecessorDegree N j ok
        rw [prev, ite_eq_left h, ite_eq_left ok, ← GapWordCoefficients.decrement_eq]
        exact congrArg (D i j * ·) (ih (i :: l) (N - Finsupp.single j 1) nd
          (by rw [List.length_cons]; omega))
      · have bad := mt (GapWordCoefficients.admissible_iff N j).mp h
        rw [prev, ite_eq_right h, ite_eq_right bad]

end Recurrence

section Interpolation
variable {m : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def sample (D B : Fin m → J → ℚ) (n : ℕ) (N : J → ℕ) (t : ℚ) : ℚ :=
  coeff (perturb D B t) (m+n) (List.finRange m) N

theorem sample_eq (D B : Fin m → J → ℚ) (N : J →₀ ℕ) (t : ℚ) :
    sample D B (populationDegree N) N t = G (perturb D B t) (fun _ => 1) N := by
  have all : copies (List.finRange m) = fun _ => 1 := by
    funext i
    simp [copies]
  rw [sample, coeff_exact (perturb D B t) (m + populationDegree N) (List.finRange m)
    N (List.nodup_finRange m) (by simp), all]

/-- Pointwise agreement on the entire original grid, even on samples
that the short computation will never visit. -/
theorem sample_point {r n : ℕ} (D B : Fin m → Alphabet r → ℚ) (N : Alphabet r →₀ ℕ)
    (t : ℚ) (ht : t ∈ Exec.grid D B n) :
    sample D B (populationDegree N) N t =
      Exec.point r (perturb D B t) (fun _ => 1) (signed N) := by
  rw [Exec.grid_eq] at ht
  have good := (recursiveGoodSample_properties _ _ _ _ t ht).2
  have pos : ∀ _ : Fin m, (1 : ℕ) ≠ 0 := by simp
  rw [sample_eq, Exec.point_eq r _ good (fun _ => 1) pos (signed N),
    evaluate_exact r _ good (fun _ => 1) pos (signed N),
    signedG_at_nonneg _ _ (signed N) (by simp [signed]), signed_nat]

/-- Interpolate at zero on a short grid. The degree argument also
applies when the perturbation is zero or some columns coincide. -/
def recover (D B : Fin m → J → ℚ) (n : ℕ) (N : J → ℕ) : ℚ :=
  Exec.interpolate (ExactPerturbation.grid (n+1)) (sample D B n N)

/-- The convolution values can be used on any sufficiently large
set, even if some or all of its points fail the production filter. -/
theorem recover_on (D B : Fin m → J → ℚ) (N : J →₀ ℕ) (s : Finset ℚ)
    (hs : populationDegree N < s.card) :
    Exec.interpolate s (sample D B (populationDegree N) N) = G D (fun _ => 1) N := by
  obtain ⟨P, hd, ev⟩ := existsCoefficientPolynomial D B (fun _ => 1) N
  have values : sample D B (populationDegree N) N = fun t => P.eval t :=
    funext fun t => (sample_eq D B N t).trans (ev t).symm
  change atZero s (sample D B (populationDegree N) N) = _
  rw [values, atZero_exact, ExactPerturbation.lagrange_recovers P s _ hd hs, ev]
  congr 1
  funext i j
  simp [perturb]

theorem recover_eq (D B : Fin m → J → ℚ) (N : J →₀ ℕ) :
    recover D B (populationDegree N) N = G D (fun _ => 1) N := by
  unfold recover
  apply recover_on
  rw [ExactPerturbation.grid_card]
  exact Nat.lt_succ_self _

/-- Replacing a retained grid by a subset preserves the value as
long as the subset still contains more points than the total mass.
This version uses the production evaluator at the selected points. -/
theorem recover_subset {r n : ℕ} (D B : Fin m → Alphabet r → ℚ) (N : Alphabet r →₀ ℕ)
    (s : Finset ℚ) (sub : s ⊆ Exec.grid D B n) (hs : populationDegree N < s.card) :
    Exec.interpolate s (fun t => Exec.point r (perturb D B t) (fun _ => 1) (signed N)) =
      recover D B (populationDegree N) N := by
  rw [recover_eq, ← recover_on D B N s hs]
  unfold Exec.interpolate
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [sample_point D B N t (sub ht)]

end Interpolation

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V] [DecidableLT V]

/-- The unweighted result, ready to compare with the output word
of one invocation of the production interpolation stage. -/
def orderValue (c : List V) : ℚ :=
  recover (matrix (Exec.accept c))
    (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)))
    (Fintype.card V) (Exec.tally c)

theorem orderValue_eq (c : List V) :
    orderValue c = Exec.recover (matrix (Exec.accept c))
      (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)))
      (Fintype.card V) (fun j => (Exec.tally c j : ℤ)) := by
  let N := census (Exec.kind c)
  have tall : Exec.tally c = ⇑N := funext fun j => (census_apply _ _).symm
  have p : (fun j => (N j : ℤ)) = ⇑(signed N) := by funext j; simp [signed]
  have ex : Function.Injective (Exec.exponent (types c.length)) :=
    fun _ _ h => (Exec.number _).injective (Fin.ext h)
  have good := recursiveBad_nonzero (fun i : Slot c => i.val) (fun _ _ h => Fin.ext h)
    (types c.length) (matrix (Exec.accept c)) (Exec.exponent (types c.length)) ex
  have enough := recursiveGoodSamples_enough _ _ _ (populationDegree N) good
  rw [← Exec.grid_eq] at enough
  unfold orderValue
  rw [tall, ← census_mass (Exec.kind c), p, Exec.recover]
  symm
  exact recover_subset (n := populationDegree N) (matrix (Exec.accept c))
    (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)))
    N _ (Finset.Subset.refl _) enough

/-- Recompute one whole order contribution, including labelings. -/
def term (c : List V) : ℚ :=
  orderValue c * ∏ j, ((Exec.tally c j).factorial : ℚ)

theorem term_eq (c : List V) : term c = Exec.fixed c := by
  exact congrArg (fun v => v * ∏ j, ((Exec.tally c j).factorial : ℚ)) (orderValue_eq c)

def total (I : Input) : ℚ := ∑ c ∈ Exec.candidates I, term c

theorem total_eq (I : Input) : total I = (count I : ℚ) := by
  rw [← Exec.total_eq, total, Exec.total]
  exact Finset.sum_congr rfl fun c _ => term_eq c

def bits (input : List Bool) : List Bool :=
  ((Exec.decode input).map fun I => encodeCount (total I).num.toNat).getD []

theorem bits_eq (I : Input) : bits (encodeInput I) = encodeCount (count I) := by
  simp [bits, Exec.decode_eq, total_eq]

end HasseCounting.ConvolutionReplay
