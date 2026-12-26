import MathProofs.ATSPCore.TypedGuess
import MathProofs.ATSPCore.Dispatch

/-! A recognized typed core is a factor core with one port per type: a row
emits only to its own type and every column accepts. One optimization on the
original prices then returns the optimum, and its call count adds to the
recognition count. -/
noncomputable section
namespace ATSPCore.Typed
open Finset
open scoped Classical

variable {V I : Type} (w : V → V → ℤ)

/-- One port per type. Row `u` emits to port `i` when `t u i`, every column
accepts, and the factor prices are the row potential plus the type table. -/
def portNet (t : V → I → Prop) (f : V → ℤ) (K : I → V → ℤ) : Network V I where
  direct _ _ := False
  price _ _ := 0
  emit := t
  accept _ _ := True
  F u _ := f u
  K := K

variable {w}

theorem portNet_factors {t : V → I → Prop} {f : V → ℤ} {K : I → V → ℤ} {U : Finset V}
    (own : ∀ u ∈ U, ∃ i, t u i)
    (h : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ i, t u i → w u v = f u + K i v) :
    Factors (portNet t f K) U w := by
  intro u hu v hv ne
  obtain ⟨i,hi⟩ := own u hu
  exact ⟨⟨i,hi,trivial,(h u hu v hv ne i hi).symm⟩,fun j hj _ => (h u hu v hv ne j hj).le⟩

variable (w)

/-- The ports of a fixed type map, with potentials from a one-sided
decomposition of `U`. -/
def fixedNet (r : V → I) (U : Finset V) : Network V I :=
  if h : OneSided r w U then portNet (fun u i => r u = i) h.choose h.choose_spec.choose
  else portNet (fun _ _ => False) 0 0

/-- Ports `0, …, a-1` for the types of a typed core, with its potentials. -/
def coreNet (a : ℕ) (U : Finset V) : Network V (Fin a) :=
  if h : Core w a U then
    portNet (fun u i => h.choose u = i.val) h.choose_spec.2.choose
      (fun i v => h.choose_spec.2.choose_spec.choose i.val v)
  else portNet (fun _ _ => False) 0 0

variable {w}

theorem fixedNet_factors {r : V → I} {U : Finset V} (h : OneSided r w U) :
    Factors (fixedNet w r U) U w := by
  unfold fixedNet
  rw [dite_eq_left h]
  apply portNet_factors (fun u _ => ⟨r u,rfl⟩)
  rintro u hu v hv ne i rfl
  exact h.choose_spec.choose_spec u hu v hv ne

theorem coreNet_factors {a : ℕ} {U : Finset V} (h : Core w a U) :
    Factors (coreNet w a U) U w := by
  unfold coreNet
  rw [dite_eq_left h]
  apply portNet_factors (fun u hu => ⟨⟨_,h.choose_spec.1 u hu⟩,rfl⟩)
  intro u hu v hv ne i hi
  rw [← hi]
  exact h.choose_spec.2.choose_spec.choose_spec u hu v hv ne

variable [Fintype V] (w)

/-- Fixed-map recognition followed by one optimization on the original prices. -/
def recoverFixed [Fintype I] (r : V → I) (m : ℕ) : Option ℤ :=
  (recognize r w m).bind fun U => dispatch (fixedNet w r U) w U 0 (fun _ _ => False) w

/-- Recognition with at most `a` unknown types followed by one optimization. -/
def recoverCore (a m : ℕ) : Option ℤ :=
  (recognizeCore w a m).bind fun U => dispatch (coreNet w a U) w U 0 (fun _ _ => False) w

theorem recoverFixed_spec [Fintype I] (r : V → I) (m : ℕ) :
    if ∃ U : Finset V, Fintype.card V ≤ U.card + m ∧ OneSided r w U then
      Answer w (recoverFixed w r m)
    else recoverFixed w r m = none := by
  unfold recoverFixed
  split
  next h =>
    cases e : recognize r w m with
    | none =>
      obtain ⟨U,hc,ho⟩ := h
      exact absurd ⟨U,subset_univ _,by simpa using hc,ho⟩ ((failure r w).mp e)
    | some U => exact factor_dispatch _ w (fixedNet_factors (success r w e).2)
  next h =>
    cases e : recognize r w m with
    | none => rfl
    | some U => exact absurd ⟨U,success r w e⟩ h

/-- With no supplied core, types or tables: the optimum when some typed core
with at most `a` row types lies within the deletion budget, `none` otherwise. -/
theorem recoverCore_spec (a m : ℕ) :
    if ∃ U : Finset V, Fintype.card V ≤ U.card + m ∧ Core w a U then
      Answer w (recoverCore w a m)
    else recoverCore w a m = none := by
  unfold recoverCore
  split
  next h =>
    cases e : recognizeCore w a m with
    | none => exact absurd h (core_failure.mp e)
    | some U => exact factor_dispatch _ w (coreNet_factors (core_success e).2)
  next h =>
    cases e : recognizeCore w a m with
    | none => rfl
    | some U => exact absurd ⟨U,core_success e⟩ h

/-- The costs add. The searches make at most the calls of `recognition_calls`.
On success the single optimization uses `a` ports, and for a core at least
twice its complement its matching and word calls obey the plain bound. -/
theorem core_composition [Nonempty V] {a m : ℕ} {U : Finset V}
    (he : recognizeCore w a m = some U) (hp : 2 * (univ \ U).card ≤ U.card) :
    let n := Fintype.card V
    let q := (univ \ U).card
    Factors (coreNet w a U) U w ∧ q ≤ m ∧
    ((recognitionCalls w a m : ℚ) + Stream.total (Fin a) U 0 ≤
      ((n+1)^(2*a+2) * ((m+1) * (a+1)^m) + (n+1)^(2*a) * (a+1)^(2*a) : ℕ) +
        U.card.choose q * (36:ℚ)^q * Stream.overhead n q a 0) := by
  intro n q
  obtain ⟨hc,core⟩ := core_success he
  have hq : q ≤ m := by
    have := card_sdiff_add_card_eq_card (subset_univ U)
    simp only [card_univ] at this
    omega
  refine ⟨coreNet_factors core,hq,add_le_add (by exact_mod_cast recognition_calls w a m) ?_⟩
  have := Stream.plain_calls (Fin a) U hp
  simpa using this

/-- At most eight types and at most a tenth of the labels outside: the
exponential factor of recognition is at most `(5/4)^n`, and once `Room`
holds the single optimization makes at most `1.96^n` calls. -/
theorem eight_type_rates [Nonempty V] {a m : ℕ} {U : Finset V} (ha : a ≤ 8)
    (hm : 10 * m ≤ Fintype.card V) (room : Stream.Room (Fintype.card V) a)
    (he : recognizeCore w a m = some U) :
    let n := Fintype.card V
    ((a+1:ℕ)^m : ℚ) ≤ (5/4)^n ∧ (Stream.total (Fin a) U 0 : ℚ) ≤ (1960/1000)^n := by
  intro n
  refine ⟨eight_types ha hm,?_⟩
  obtain ⟨hc,_⟩ := core_success he
  have room' : Stream.Room (Fintype.card V) (Fintype.card (Fin a)) := by simpa using room
  apply (Stream.reported_calls (Fin a) U room').1
  have := card_sdiff_add_card_eq_card (subset_univ U)
  simp only [card_univ] at this
  omega

end ATSPCore.Typed
