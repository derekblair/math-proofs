import MathProofs.ATSPCore.TypedGuess

/-! Small targets as candidates. A candidate names `k` positions and one
type per position. Its set is the image of its positions, and its same-type
relation pairs two positions of one type. Cleanness for a same-type relation
depends only on the relation inside the set. So a clear candidate with
distinct positions is a typed core of size `k`, and every set of `k` labels
with a type map is such a candidate. The exact-size enumeration of
`smallSearch` thereby becomes a search over candidates. -/
noncomputable section
namespace ATSPCore.Typed
open Finset
open scoped Classical

variable {V T : Type} (w : V → V → ℤ)

/-- A violated rectangle within one class of a same-type relation `S`: two
`S`-related rows, two further columns, four distinct labels and unequal
crossed sums. -/
def RectS (S : V → V → Prop) (u u' v v' : V) : Prop :=
  S u u' ∧ u ≠ u' ∧ u ≠ v ∧ u ≠ v' ∧ u' ≠ v ∧ u' ≠ v' ∧ v ≠ v' ∧
    w u v + w u' v' ≠ w u v' + w u' v

/-- A violated triangle within one class of `S`: three `S`-related labels whose
two directed triangles have different prices. -/
def TriS (S : V → V → Prop) (x y z : V) : Prop :=
  S x y ∧ S x z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    w x y + w y z + w z x ≠ w x z + w z y + w y x

/-- No violated rectangle or triangle has all its labels in `U`. -/
def ClearS (S : V → V → Prop) (U : Finset V) : Prop :=
  (∀ u ∈ U, ∀ u' ∈ U, ∀ v ∈ U, ∀ v' ∈ U, ¬ RectS w S u u' v v') ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ¬ TriS w S x y z

variable {w}

/-- Cleanness for the equality of a type map is cleanness for the map. -/
lemma clearS_map (r : V → T) (U : Finset V) :
    ClearS w (fun u u' => r u = r u') U ↔ Clear r w U := Iff.rfl

/-- Cleanness depends only on the relation inside the set. -/
lemma clearS_congr {S S' : V → V → Prop} {U : Finset V}
    (h : ∀ u ∈ U, ∀ u' ∈ U, S u u' ↔ S' u u') : ClearS w S U ↔ ClearS w S' U := by
  constructor
  · rintro ⟨hr, ht⟩
    exact ⟨fun u hu u' hu' v hv v' hv' ⟨hs, rest⟩ =>
      hr u hu u' hu' v hv v' hv' ⟨(h u hu u' hu').mpr hs, rest⟩,
      fun x hx y hy z hz ⟨hxy, hxz, rest⟩ =>
        ht x hx y hy z hz ⟨(h x hx y hy).mpr hxy, (h x hx z hz).mpr hxz, rest⟩⟩
  · rintro ⟨hr, ht⟩
    exact ⟨fun u hu u' hu' v hv v' hv' ⟨hs, rest⟩ =>
      hr u hu u' hu' v hv v' hv' ⟨(h u hu u' hu').mp hs, rest⟩,
      fun x hx y hy z hz ⟨hxy, hxz, rest⟩ =>
        ht x hx y hy z hz ⟨(h x hx y hy).mp hxy, (h x hx z hz).mp hxz, rest⟩⟩

/-! ### Candidates -/

section Candidate
variable {k a : ℕ}

/-- The type map read off a candidate: the type of a position, and `a` elsewhere. -/
def candMap (pos : Fin k → V) (ty : Fin k → Fin a) (a : ℕ) : V → ℕ :=
  Function.extend pos (fun i => (ty i).val) a

lemma candMap_pos {pos : Fin k → V} {ty : Fin k → Fin a} (hinj : Function.Injective pos)
    (i : Fin k) : candMap pos ty a (pos i) = (ty i).val :=
  hinj.extend_apply _ _ _

section
variable [DecidableEq V]

/-- The set of a candidate: the image of its positions. -/
def candSet (pos : Fin k → V) : Finset V := univ.image pos

/-- Two labels are of one type in a candidate when they are two positions of
one type. -/
def SameType (pos : Fin k → V) (ty : Fin k → Fin a) : V → V → Prop :=
  fun u u' => ∃ i j, pos i = u ∧ pos j = u' ∧ ty i = ty j

lemma mem_candSet {pos : Fin k → V} {u : V} : u ∈ candSet pos ↔ ∃ i, pos i = u := by
  simp [candSet]

/-- The same-type relation of a family of type wires: two labels with a common type. -/
def sameOf (tw : V → Fin a → Prop) : V → V → Prop := fun u u' => ∃ t, tw u t ∧ tw u' t

omit [DecidableEq V] in
/-- Through the type wires of a candidate, two labels are of one type exactly when they
are two positions of one type. -/
lemma sameOf_cand (pos : Fin k → V) (ty : Fin k → Fin a) (u u' : V) :
    sameOf (fun v t => ∃ i, pos i = v ∧ ty i = t) u u' ↔ SameType pos ty u u' := by
  constructor
  · rintro ⟨t, ⟨i, rfl, rfl⟩, ⟨j, rfl, e⟩⟩
    exact ⟨i, j, rfl, rfl, e.symm⟩
  · rintro ⟨i, j, rfl, rfl, e⟩
    exact ⟨ty i, ⟨i, rfl, rfl⟩, ⟨j, rfl, e.symm⟩⟩

omit [DecidableEq V] in
/-- Cleanness for the same-type relation through a candidate's type wires is cleanness
for its same-type relation. -/
lemma clearS_sameOf (pos : Fin k → V) (ty : Fin k → Fin a) (U : Finset V) :
    ClearS w (sameOf fun v t => ∃ i, pos i = v ∧ ty i = t) U ↔ ClearS w (SameType pos ty) U :=
  clearS_congr fun _ _ _ _ => sameOf_cand pos ty _ _

lemma card_candSet {pos : Fin k → V} (hinj : Function.Injective pos) :
    (candSet pos).card = k := by
  rw [candSet, Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- A clear candidate with distinct positions is a typed core: its map assigns
each position its type. -/
theorem core_of_cand {pos : Fin k → V} {ty : Fin k → Fin a} (hinj : Function.Injective pos)
    (h : ClearS w (SameType pos ty) (candSet pos)) : Core w a (candSet pos) := by
  refine ⟨candMap pos ty a, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, rfl⟩ := mem_candSet.mp hu
    rw [candMap_pos hinj i]
    exact (ty i).isLt
  · rw [oneSided_iff, ← clearS_map (candMap pos ty a) (candSet pos)]
    refine (clearS_congr (w := w) ?_).mpr h
    intro u hu u' hu'
    obtain ⟨i, rfl⟩ := mem_candSet.mp hu
    obtain ⟨j, rfl⟩ := mem_candSet.mp hu'
    have hi : ∀ i'' : Fin k, candMap pos ty a (pos i'') = (ty i'').val := fun i'' =>
      candMap_pos (pos := pos) hinj i''
    constructor
    · intro e
      refine ⟨i, j, rfl, rfl, ?_⟩
      exact Fin.ext (by rw [← hi i, ← hi j]; exact e)
    · rintro ⟨i', j', e1, e2, e3⟩
      calc candMap pos ty a (pos i) = (ty i').val := by rw [← e1]; exact hi i'
        _ = (ty j').val := by rw [e3]
        _ = candMap pos ty a (pos j) := by rw [← e2]; exact (hi j').symm

/-- Every finset is the set of an injective family indexed by its cardinality. -/
lemma exists_candSet (U : Finset V) :
    ∃ pos : Fin U.card → V, Function.Injective pos ∧ candSet pos = U := by
  refine ⟨fun i => (U.equivFin.symm i : V), fun i j h => U.equivFin.symm.injective (Subtype.ext h), ?_⟩
  ext u
  rw [mem_candSet]
  constructor
  · rintro ⟨i, rfl⟩
    exact (U.equivFin.symm i).2
  · intro hu
    exact ⟨U.equivFin ⟨u, hu⟩, by simp⟩

omit [DecidableEq V] in
/-- The extension of a type map at a member, whichever membership proof is used. -/
lemma extend_eq {U : Finset V} {ρ : U → Fin a} {u : V} (h : u ∈ U)
    (h' : u ∈ U) : extend a U ρ u = (ρ ⟨u, h'⟩).val := by
  simp only [extend, dite_eq_left h]

/-- Every set of `k` labels with a type map on it is a clear candidate with
distinct positions. -/
lemma cand_of_clear {U : Finset V} {ρ : U → Fin a} (hk : U.card = k)
    (hc : Clear (extend a U ρ) w U) :
    ∃ pos : Fin k → V, ∃ ty : Fin k → Fin a, Function.Injective pos ∧ candSet pos = U ∧
      ClearS w (SameType pos ty) (candSet pos) := by
  obtain ⟨pos₀, hinj, hU⟩ := exists_candSet (V := V) U
  set e := finCongr hk.symm with he
  have inU (u : V) (hu : u ∈ U) : u ∈ candSet pos₀ := by
    rw [hU]
    exact hu
  have hset : candSet (fun i => pos₀ (e i)) = U := by
    ext u
    rw [mem_candSet]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := h
      have hi : pos₀ (e i) ∈ candSet pos₀ := (mem_candSet (pos := pos₀)).mpr ⟨e i, rfl⟩
      rwa [hU] at hi
    · intro hu
      obtain ⟨i₀, e0⟩ := (mem_candSet (pos := pos₀)).mp (inU u hu)
      exact ⟨e.symm i₀, by simp [e0]⟩
  have mem (i : Fin k) : pos₀ (e i) ∈ U := by
    have hi : pos₀ (e i) ∈ candSet (fun i => pos₀ (e i)) :=
      (mem_candSet (pos := fun i => pos₀ (e i))).mpr ⟨i, rfl⟩
    rwa [hset] at hi
  refine ⟨fun i => pos₀ (e i), fun i => ρ ⟨_, mem i⟩, hinj.comp e.injective, hset, ?_⟩
  have hc' : Clear (extend a U ρ) w (candSet (fun i => pos₀ (e i))) := by
    rw [hset]
    exact hc
  refine (clearS_congr (w := w) ?_).mp ((clearS_map (extend a U ρ) _).mpr hc')
  have ex (u : V) (hu : u ∈ U) : ∃ i : Fin k, pos₀ (e i) = u := by
    obtain ⟨i₀, e0⟩ := (mem_candSet (pos := pos₀)).mp (inU u hu)
    exact ⟨e.symm i₀, by simp [e0]⟩
  intro u hu u' hu'
  rw [hset] at hu hu'
  obtain ⟨i, rfl⟩ := ex u hu
  obtain ⟨j, rfl⟩ := ex u' hu'
  constructor
  · intro h
    refine ⟨i, j, rfl, rfl, Fin.ext ?_⟩
    rw [← extend_eq (mem i) (mem i), ← extend_eq (mem j) (mem j)]
    exact h
  · rintro ⟨i', j', e1, e2, e3⟩
    dsimp only at e1 e2 e3
    have ei : i' = i := e.injective (hinj e1)
    have ej : j' = j := e.injective (hinj e2)
    subst i'
    subst j'
    rw [extend_eq (mem i) (mem i), extend_eq (mem j) (mem j), e3]

/-- A candidate view of the exact-size enumeration: a typed core of `k` labels
exists exactly when some candidate with distinct positions is clear. -/
theorem cand_iff :
    (∃ pos : Fin k → V, ∃ ty : Fin k → Fin a, Function.Injective pos ∧
      ClearS w (SameType pos ty) (candSet pos)) ↔
    ∃ U : Finset V, U.card = k ∧ Core w a U := by
  constructor
  · rintro ⟨pos, ty, hinj, h⟩
    exact ⟨candSet pos, card_candSet hinj, core_of_cand hinj h⟩
  · rintro ⟨U, hk, core⟩
    obtain ⟨ρ, hc⟩ := small_iff.mpr core
    obtain ⟨pos, ty, hinj, -, hc⟩ := cand_of_clear hk hc
    exact ⟨pos, ty, hinj, hc⟩

variable [Fintype V]

omit [DecidableEq V] in
/-- The exact-size enumeration fails exactly when no set of `k` labels is a typed
core. -/
theorem smallSearch_none_iff {k : ℕ} :
    smallSearch w a k = none ↔ ¬ ∃ U : Finset V, U.card = k ∧ Core w a U := by
  constructor
  · exact small_rejected
  · intro h
    cases e : smallSearch w a k with
    | none => rfl
    | some U => exact absurd ⟨U, small_found e⟩ h

/-- The exact-size enumeration fails exactly when every candidate is rejected. -/
theorem smallSearch_none_iff_cand {k : ℕ} :
    smallSearch w a k = none ↔
      ∀ pos : Fin k → V, ∀ ty : Fin k → Fin a,
        ¬ (Function.Injective pos ∧ ClearS w (SameType pos ty) (candSet pos)) := by
  rw [smallSearch_none_iff]
  constructor
  · intro h pos ty hcand
    exact h ⟨candSet pos, card_candSet hcand.1, core_of_cand hcand.1 hcand.2⟩
  · intro h ⟨U, hk, core⟩
    obtain ⟨pos, ty, hinj, hc⟩ := cand_iff.mpr ⟨U, hk, core⟩
    exact h pos ty ⟨hinj, hc⟩

end

end Candidate

end ATSPCore.Typed
