import MathProofs.ATSPCore.Typed
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-! Recognition of a one-sided typed core with at most `a` row types when
neither the core nor the types nor the tables are supplied. A guess names an
anchor column `c`, a second label `d` and, for each type, two representatives,
equal for a singleton type. Rows are normalized by their price to `c`, the
anchor row through `d`. A row that agrees with no prototype gives a branch on
the row and one disagreeing column per type. Cores of at most `2a` labels are
found by enumerating exact-size sets and type maps. -/
noncomputable section
namespace ATSPCore.Typed
open Finset
open scoped Classical

variable {V : Type} (w : V → V → ℤ)

/-- `U` is a one-sided typed core with at most `a` row types. -/
def Core (a : ℕ) (U : Finset V) : Prop :=
  ∃ r : V → ℕ, (∀ u ∈ U, r u < a) ∧ OneSided r w U

variable {w} in
lemma Core.mono {a : ℕ} {U U' : Finset V} (sub : U' ⊆ U) (h : Core w a U) : Core w a U' := by
  obtain ⟨r,hr,ho⟩ := h
  exact ⟨r,fun u hu => hr u (sub hu),oneSided_mono sub ho⟩

/-- An anchor column, a second label and representatives for each type. -/
abbrev Guess (V : Type) (a : ℕ) := V × V × (Fin a → Option (V × V))

variable {a : ℕ}

/-- The prototype read from a pair of representatives, normalized at column
`c`: from the first representative, or from the second one at the first
one's own column. -/
def protoOf (c : V) : Option (V × V) → V → ℤ
  | none, _ => 0
  | some p, v => if v = p.1 then w p.2 v - w p.2 c else w p.1 v - w p.1 c

lemma protoOf_some (c : V) (p : V × V) (v : V) :
    protoOf w c (some p) v = if v = p.1 then w p.2 v - w p.2 c else w p.1 v - w p.1 c := rfl

/-- The normalized prototype of type `i` at column `v`. -/
def proto (g : Guess V a) (i : Fin a) (v : V) : ℤ := protoOf w g.1 (g.2.2 i) v

/-- The shift of row `u` at type `i`: its price to the anchor column, or for
the anchor row its price to the second label minus the prototype there. -/
def shift (g : Guess V a) (u : V) (i : Fin a) : ℤ :=
  if u = g.1 then w u g.2.1 - proto w g i g.2.1 else w u g.1

/-- Row `u` agrees with type `i` at column `v`. -/
def Agrees (g : Guess V a) (u : V) (i : Fin a) (v : V) : Prop :=
  w u v = shift w g u i + proto w g i v

/-- Every row of `U` agrees with some guessed type at every other column of `U`. -/
def Consistent (g : Guess V a) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∃ i, g.2.2 i ≠ none ∧ ∀ v ∈ U, v ≠ u → Agrees w g u i v

/-- Row `u` disagrees with every guessed type at some column of `S`. -/
def Stuck (g : Guess V a) (S : Finset V) (u : V) : Prop :=
  ∀ i, g.2.2 i ≠ none → ∃ v ∈ S, v ≠ u ∧ ¬ Agrees w g u i v

/-- A column of `S` at which row `u` disagrees with type `i`, if any. -/
def miss (g : Guess V a) (S : Finset V) (u : V) (i : Fin a) : V :=
  if h : ∃ v ∈ S, v ≠ u ∧ ¬ Agrees w g u i v then h.choose else u

/-- A stuck row together with one disagreeing column for each guessed type. -/
def conflict (g : Guess V a) (S : Finset V) : Finset V :=
  if h : ∃ u ∈ S, Stuck w g S u then
    insert h.choose ((univ.filter fun i => g.2.2 i ≠ none).image (miss w g S h.choose))
  else ∅

variable {w}

lemma conflict_card (g : Guess V a) (S : Finset V) : (conflict w g S).card ≤ a + 1 := by
  unfold conflict
  split
  · apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply card_image_le.trans
    exact (card_filter_le _ _).trans (by simp)
  · simp

lemma miss_spec {g : Guess V a} {S : Finset V} {u : V} {i : Fin a}
    (h : ∃ v ∈ S, v ≠ u ∧ ¬ Agrees w g u i v) :
    miss w g S u i ∈ S ∧ miss w g S u i ≠ u ∧ ¬ Agrees w g u i (miss w g S u i) := by
  unfold miss
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Conflicts are obstructions for consistency with a fixed guess. -/
theorem conflict_spec (g : Guess V a) : Obstructions (Consistent w g) (conflict w g) where
  detect S := by
    unfold conflict
    by_cases h : ∃ u ∈ S, Stuck w g S u
    · rw [dite_eq_left h]
      refine iff_of_false (insert_ne_empty _ _) fun hc => ?_
      obtain ⟨hu,st⟩ := h.choose_spec
      obtain ⟨i,hi,ag⟩ := hc _ hu
      obtain ⟨v,hv,vu,na⟩ := st i hi
      exact na (ag v hv vu)
    · rw [dite_eq_right h]
      refine iff_of_true rfl fun u hu => ?_
      by_contra hc
      refine h ⟨u,hu,fun i hi => ?_⟩
      by_contra hn
      refine hc ⟨i,hi,fun v hv vu => ?_⟩
      by_contra na
      exact hn ⟨v,hv,vu,na⟩
  inside S := by
    unfold conflict
    by_cases h : ∃ u ∈ S, Stuck w g S u
    · rw [dite_eq_left h]
      obtain ⟨hu,st⟩ := h.choose_spec
      refine insert_subset hu fun x hx => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (miss_spec (st i (mem_filter.mp hi).2)).1
    · rw [dite_eq_right h]
      exact empty_subset _
  hit S hb U sub good := by
    unfold conflict at hb ⊢
    by_cases h : ∃ u ∈ S, Stuck w g S u
    · rw [dite_eq_left h]
      obtain ⟨hu,st⟩ := h.choose_spec
      by_cases mem : h.choose ∈ U
      · obtain ⟨i,hi,ag⟩ := good _ mem
        obtain ⟨_,ne,na⟩ := miss_spec (st i hi)
        refine ⟨miss w g S h.choose i,mem_insert_of_mem (mem_image_of_mem _
          (mem_filter.mpr ⟨mem_univ _,hi⟩)),fun hm => na (ag _ hm ne)⟩
      · exact ⟨_,mem_insert_self _ _,mem⟩
    · rw [dite_eq_right h] at hb
      exact absurd rfl hb

/-- The empty set is consistent with every guess. -/
lemma consistent_empty (g : Guess V a) : Consistent w g ∅ := fun u hu => absurd hu (notMem_empty u)

/-- Subsets of a consistent set are consistent. -/
lemma consistent_mono {U U' : Finset V} (sub : U' ⊆ U) (h : Consistent w g U) : Consistent w g U' :=
  fun u hu => by
    obtain ⟨i, hi, ag⟩ := h u (sub hu)
    exact ⟨i, hi, fun v hv vu => ag v (sub hv) vu⟩

/-- Soundness: agreement with any guess yields a typed core. -/
theorem core_of_consistent {g : Guess V a} {U : Finset V} (h : Consistent w g U) :
    Core w a U := by
  refine ⟨fun u => if hu : u ∈ U then ((h u hu).choose).val else 0,fun u hu => ?_,
    fun u => if hu : u ∈ U then shift w g u (h u hu).choose else 0,
    fun j v => if hj : j < a then proto w g ⟨j,hj⟩ v else 0,?_⟩
  · simp only [dite_eq_left hu]
    exact ((h u hu).choose).isLt
  intro u hu v hv ne
  have := (h u hu).choose_spec.2 v hv (Ne.symm ne)
  simp only [dite_eq_left hu,dite_eq_left ((h u hu).choose).isLt,Fin.eta]
  exact this

/-- The pair of representatives of a class: two distinct members, or one
member twice. -/
def reps (C : Finset V) : Option (V × V) :=
  if h : ∃ p : V × V, p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 then some h.choose
  else if h' : C.Nonempty then some (h'.choose,h'.choose) else none

lemma reps_spec {C : Finset V} {x : V} (hx : x ∈ C) :
    ∃ p, reps C = some p ∧ p.1 ∈ C ∧ p.2 ∈ C ∧ (p.1 = p.2 → ∀ y ∈ C, y = p.1) := by
  unfold reps
  by_cases h : ∃ p : V × V, p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2
  · rw [dite_eq_left h]
    obtain ⟨h1,h2,ne⟩ := h.choose_spec
    exact ⟨_,rfl,h1,h2,fun e => absurd e ne⟩
  · rw [dite_eq_right h,dite_eq_left ⟨x,hx⟩]
    have hc := (⟨x,hx⟩ : C.Nonempty).choose_spec
    refine ⟨_,rfl,hc,hc,fun _ y hy => ?_⟩
    by_contra ne
    exact h ⟨(y,_),hy,hc,ne⟩

/-- Every pair of representatives as a set of at most two labels. -/
def pairSet : Option (V × V) → Finset V
  | none => ∅
  | some p => {p.1,p.2}

lemma pairSet_card (o : Option (V × V)) : (pairSet o).card ≤ 2 := by
  cases o with
  | none => simp [pairSet]
  | some p => exact (card_insert_le _ _).trans (by simp)

/-- Completeness: every typed core with more than `2a` labels is consistent
with the guess read off it. -/
theorem consistent_of_core {U : Finset V} (h : Core w a U) (big : 2 * a < U.card) :
    ∃ g : Guess V a, Consistent w g U := by
  obtain ⟨r,hr,f,K,hf⟩ := h
  let C (i : Fin a) : Finset V := U.filter (fun u => r u = i.val)
  let R (i : Fin a) : Option (V × V) := reps (C i)
  let P : Finset V := univ.biUnion fun i => pairSet (R i)
  have Pc : P.card ≤ 2 * a := by
    apply card_biUnion_le.trans
    apply (sum_le_sum fun i _ => pairSet_card (R i)).trans
    simp [mul_comm]
  have notsub : ¬ U ⊆ P := fun sub => absurd ((card_le_card sub).trans Pc) (by omega)
  obtain ⟨c,hc,cP⟩ : ∃ c ∈ U, c ∉ P := by
    by_contra hn
    exact notsub fun x hx => by
      by_contra hxP
      exact hn ⟨x,hx,hxP⟩
  have two : 1 < U.card := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact absurd (hr c hc) (Nat.not_lt_zero _)
    · omega
  obtain ⟨d,hd,dc⟩ := exists_mem_ne two c
  refine ⟨(c,d,R),?_⟩
  -- The prototype of the class of any member `x` is the true table normalized at `c`.
  have proto_eq (x : V) (hx : x ∈ U) (v : V) (hv : v ∈ U) (vx : v ≠ x) :
      proto w (c,d,R) ⟨r x,hr x hx⟩ v = K (r x) v - K (r x) c := by
    have xC : x ∈ C ⟨r x,hr x hx⟩ := mem_filter.mpr ⟨hx,rfl⟩
    obtain ⟨p,hp,p1,p2,single⟩ := reps_spec xC
    obtain ⟨p1U,e1⟩ := mem_filter.mp p1
    obtain ⟨p2U,e2⟩ := mem_filter.mp p2
    have inP (y : V) (hy : y = p.1 ∨ y = p.2) : y ∈ P := by
      refine mem_biUnion.mpr ⟨⟨r x,hr x hx⟩,mem_univ _,?_⟩
      show y ∈ pairSet (reps (C ⟨r x,hr x hx⟩))
      rw [hp]
      rcases hy with rfl | rfl <;> simp [pairSet]
    have c1 : p.1 ≠ c := fun e => cP (e ▸ inP _ (.inl rfl))
    have c2 : p.2 ≠ c := fun e => cP (e ▸ inP _ (.inr rfl))
    show protoOf w c (R ⟨r x,hr x hx⟩) v = _
    rw [show R ⟨r x,hr x hx⟩ = some p from hp,protoOf_some]
    by_cases vp : v = p.1
    · have p2v : p.2 ≠ v := fun e =>
        vx (vp.trans (single (vp.symm.trans e.symm) x xC).symm)
      rw [ite_eq_left vp,hf p.2 p2U v hv p2v,hf p.2 p2U c hc c2]
      simp only [e2]
      ring
    · rw [ite_eq_right vp,hf p.1 p1U v hv (Ne.symm vp),hf p.1 p1U c hc c1]
      simp only [e1]
      ring
  intro u hu
  refine ⟨⟨r u,hr u hu⟩,fun he => ?_,fun v hv vu => ?_⟩
  · obtain ⟨p,hp,_⟩ := reps_spec (show u ∈ C ⟨r u,hr u hu⟩ from mem_filter.mpr ⟨hu,rfl⟩)
    exact absurd (hp.symm.trans he) (by simp)
  show w u v = shift w (c,d,R) u ⟨r u,hr u hu⟩ + proto w (c,d,R) ⟨r u,hr u hu⟩ v
  rw [proto_eq u hu v hv vu,hf u hu v hv (Ne.symm vu)]
  unfold shift
  by_cases uc : u = c
  · subst uc
    rw [ite_eq_left rfl,proto_eq u hu d hd dc,hf u hu d hd (Ne.symm dc)]
    ring
  · rw [ite_eq_right uc,hf u hu c hc uc]
    ring

variable [Fintype V] (w)

/-- Try every guess in turn with the conflict search. -/
def guessSearch (a m : ℕ) : Option (Finset V) :=
  (univ : Finset (Guess V a)).toList.findSome? fun g => search (conflict w g) m univ

variable {w}

theorem guess_found {m : ℕ} {U : Finset V} (he : guessSearch w a m = some U) :
    Fintype.card V ≤ U.card + m ∧ Core w a U := by
  obtain ⟨g,_,hg⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨_,hc,ok⟩ := found (conflict_spec g) hg
  exact ⟨by simpa using hc,core_of_consistent ok⟩

theorem guess_rejected {m : ℕ} (he : guessSearch w a m = none) :
    ¬ ∃ U : Finset V, Fintype.card V ≤ U.card + m ∧ 2 * a < U.card ∧ Core w a U := by
  rintro ⟨U,hc,big,core⟩
  obtain ⟨g,ok⟩ := consistent_of_core core big
  have := List.findSome?_eq_none_iff.mp he g (mem_toList.mpr (mem_univ g))
  exact (rejected (conflict_spec g)).mp this ⟨U,subset_univ _,by simpa using hc,ok⟩

/-- Extend a type map on `U` by the value `a` outside `U`. -/
def extend (a : ℕ) (U : Finset V) (ρ : U → Fin a) (v : V) : ℕ :=
  if h : v ∈ U then (ρ ⟨v,h⟩).val else a

omit [Fintype V] in
lemma small_iff {U : Finset V} :
    (∃ ρ : U → Fin a, Clear (extend a U ρ) w U) ↔ Core w a U := by
  constructor
  · rintro ⟨ρ,hc⟩
    refine ⟨extend a U ρ,fun u hu => ?_,oneSided_of_clear hc⟩
    simp only [extend,dite_eq_left hu]
    exact (ρ _).isLt
  · rintro ⟨r,hr,ho⟩
    refine ⟨fun v => ⟨r v,hr v v.2⟩,clear_of_oneSided ((oneSided_congr fun u hu => ?_).mp ho)⟩
    simp [extend,hu]

variable (w)

/-- Try every set of exactly `k` labels with every map into `a` types. -/
def smallSearch (a k : ℕ) : Option (Finset V) :=
  (powersetCard k (univ : Finset V)).toList.findSome? fun (U : Finset V) =>
    if ∃ ρ : U → Fin a, Clear (extend a U ρ) w U then some U else none

variable {w}

theorem small_found {k : ℕ} {U : Finset V} (he : smallSearch w a k = some U) :
    U.card = k ∧ Core w a U := by
  obtain ⟨U',hU',e⟩ := List.exists_of_findSome?_eq_some he
  split at e
  next hc =>
    obtain rfl := Option.some.inj e
    exact ⟨(mem_powersetCard.mp (mem_toList.mp hU')).2,small_iff.mp hc⟩
  · contradiction

theorem small_rejected {k : ℕ} (he : smallSearch w a k = none) :
    ¬ ∃ U : Finset V, U.card = k ∧ Core w a U := by
  rintro ⟨U,hk,core⟩
  have := List.findSome?_eq_none_iff.mp he U
    (mem_toList.mpr (mem_powersetCard.mpr ⟨subset_univ _,hk⟩))
  rw [ite_eq_left (small_iff.mpr core)] at this
  contradiction

variable (w)

/-- Exact-size enumeration up to `2a` retained labels, guesses beyond. -/
def recognizeCore (a m : ℕ) : Option (Finset V) :=
  if Fintype.card V ≤ 2 * a + m then smallSearch w a (Fintype.card V - m)
  else guessSearch w a m

variable {w}

theorem core_success {m : ℕ} {U : Finset V} (he : recognizeCore w a m = some U) :
    Fintype.card V ≤ U.card + m ∧ Core w a U := by
  unfold recognizeCore at he
  split at he
  · obtain ⟨hk,core⟩ := small_found he
    exact ⟨by omega,core⟩
  · exact guess_found he

/-- The recognizer fails exactly when no typed core with at most `a` row
types lies within the deletion budget. -/
theorem core_failure {m : ℕ} :
    recognizeCore w a m = none ↔
      ¬ ∃ U : Finset V, Fintype.card V ≤ U.card + m ∧ Core w a U := by
  constructor
  · rintro he ⟨U,hc,core⟩
    unfold recognizeCore at he
    split at he
    · obtain ⟨U',sub,hk⟩ := exists_subset_card_eq (show Fintype.card V - m ≤ U.card by omega)
      exact small_rejected he ⟨U',hk,core.mono sub⟩
    next hs => exact guess_rejected he ⟨U,hc,by omega,core⟩
  · intro hn
    cases e : recognizeCore w a m with
    | none => rfl
    | some U => exact absurd ⟨U,core_success e⟩ hn

variable (w)

/-- Recursive calls of all conflict searches, or the candidate type maps of
the exact-size enumeration. -/
def recognitionCalls (a m : ℕ) : ℕ :=
  if Fintype.card V ≤ 2 * a + m then
    (Fintype.card V).choose (Fintype.card V - m) * a^(Fintype.card V - m)
  else ∑ g : Guess V a, nodes (conflict w g) m univ

lemma card_guess (a : ℕ) :
    Fintype.card (Guess V a) = Fintype.card V * (Fintype.card V * (Fintype.card V * Fintype.card V + 1)^a) := by
  simp only [Guess,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]

lemma guess_count (a : ℕ) :
    Fintype.card (Guess V a) ≤ (Fintype.card V + 1)^(2*a+2) := by
  rw [card_guess]
  set n := Fintype.card V
  have h1 : n * n + 1 ≤ (n+1)^2 := by nlinarith
  have h2 : n ≤ n + 1 := Nat.le_succ n
  calc n * (n * (n*n+1)^a) ≤ (n+1) * ((n+1) * ((n+1)^2)^a) := by gcongr
    _ = (n+1)^(2*a+2) := by rw [show 2*a+2 = 2*(a+1) by ring,pow_mul,pow_succ]; ring

/-- At most `(n+1)^(2a+2) (m+1) (a+1)^m` search calls over all guesses, and
`C(n,k) a^k` candidates with `k = n-m ≤ 2a` in the exact-size case. -/
theorem recognition_calls (a m : ℕ) :
    let n := Fintype.card V
    recognitionCalls w a m ≤
      (n+1)^(2*a+2) * ((m+1) * (a+1)^m) + (n+1)^(2*a) * (a+1)^(2*a) := by
  intro n
  unfold recognitionCalls
  split
  next hs =>
    apply le_add_left
    have k : n - m ≤ 2*a := by omega
    apply Nat.mul_le_mul
    · exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) k))
    · exact (Nat.pow_le_pow_left (Nat.le_succ a) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos a) k)
  · apply le_add_right
    calc (∑ g : Guess V a, nodes (conflict w g) m univ)
        ≤ ∑ _g : Guess V a, (m+1)*(a+1)^m :=
          sum_le_sum fun g _ => node_bound _ (Nat.le_add_left 1 a) (conflict_card g) m _
      _ = Fintype.card (Guess V a) * ((m+1)*(a+1)^m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (guess_count a)

/-- For at most eight types and a tenth of the labels outside the core, the
exponential factor `(a+1)^m` is at most `(5/4)^n`. -/
theorem eight_types {m n : ℕ} (ha : a ≤ 8) (hm : 10 * m ≤ n) :
    ((a+1:ℕ)^m : ℚ) ≤ (5/4)^n := by
  calc ((a+1:ℕ)^m : ℚ) ≤ 9^m := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : a+1 ≤ 9)) m
    _ ≤ ((5/4:ℚ)^10)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    _ = (5/4)^(10*m) := by rw [← pow_mul]
    _ ≤ (5/4)^n := pow_le_pow_right₀ (by norm_num) hm

end ATSPCore.Typed
