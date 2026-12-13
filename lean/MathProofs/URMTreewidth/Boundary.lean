import MathProofs.URMTreewidth.Certificate
import Mathlib.Order.WithBot

/-!
# Boundary Bottleneck Join and Max-Min Closure

Formalizes:
1. The abstract boundary threshold-join equivalence (`thresholdJoin`), showing that
   reachability in the union of two relations whose switches pass through a boundary `B`
   equals reachability in the boundary summary graph.
2. Exact rational bottleneck values `bottleneckVal G E S r u v : WithBot ℚ` with
   `ReachAt G E S r τ u v ↔ u = v ∨ ↑τ ≤ bottleneckVal G E S r u v`.
3. Computable Floyd-Warshall max-min closure `mmCloseList` and boundary join `mmJoinList`,
   their exact `ReflTransGen` specification, invariance under monotone remapping,
   value preservation (no new finite values), and the concrete graph boundary-join theorem
   `bottleneckVal_union_eq_mmJoinList`.
-/

namespace URMTreewidth

open Finset Relation

section AbstractBoundary

variable {α : Type*}

/-- Disjunction of two binary relations on `α`. -/
def Two (R S : α → α → Prop) (a b : α) : Prop := R a b ∨ S a b

/-- Boundary summary relation connecting boundary vertices via either `R`-paths or `S`-paths. -/
def Summary (B : α → Prop) (R S : α → α → Prop) (a b : α) : Prop :=
  B a ∧ B b ∧ (ReflTransGen R a b ∨ ReflTransGen S a b)

/-- Invariant tracking the last boundary vertex `z` visited along a path to `x`. -/
def Entry (R S : α → α → Prop) (x z : α) : Prop :=
  z = x ∨
    (∃ a, ReflTransGen R z a ∧ R a x) ∨
    (∃ a, ReflTransGen S z a ∧ S a x)

theorem extendEntry {B : α → Prop} {R S : α → α → Prop}
    (switchRS : ∀ {a b c}, R a b → S b c → B b)
    (switchSR : ∀ {a b c}, S a b → R b c → B b)
    {x a b : α} (h : ∃ z, B z ∧ ReflTransGen (Summary B R S) x z ∧ Entry R S a z)
    (step : Two R S a b) :
    ∃ z, B z ∧ ReflTransGen (Summary B R S) x z ∧ Entry R S b z := by
  rcases h with ⟨z, hz, hxz, hz'⟩
  rcases hz' with hza | hr | hs
  · subst z
    rcases step with hr | hs
    · exact ⟨a, hz, hxz, Or.inr (Or.inl ⟨a, .refl, hr⟩)⟩
    · exact ⟨a, hz, hxz, Or.inr (Or.inr ⟨a, .refl, hs⟩)⟩
  · obtain ⟨w, hzw, hwa⟩ := hr
    rcases step with hab | hab
    · exact ⟨z, hz, hxz, Or.inr (Or.inl ⟨a, hzw.tail hwa, hab⟩)⟩
    · have ha : B a := switchRS hwa hab
      exact ⟨a, ha, hxz.tail ⟨hz, ha, .inl (hzw.tail hwa)⟩,
        .inr (.inr ⟨a, .refl, hab⟩)⟩
  · obtain ⟨w, hzw, hwa⟩ := hs
    rcases step with hab | hab
    · have ha : B a := switchSR hwa hab
      exact ⟨a, ha, hxz.tail ⟨hz, ha, .inr (hzw.tail hwa)⟩,
        .inr (.inl ⟨a, .refl, hab⟩)⟩
    · exact ⟨z, hz, hxz, .inr (.inr ⟨a, hzw.tail hwa, hab⟩)⟩

/-- **Boundary Threshold-Join Theorem**: if every switch between `R` and `S` occurs at a
vertex satisfying `B`, then reachability between boundary vertices in `R ∪ S` equals
reachability in the boundary summary graph. -/
theorem thresholdJoin {B : α → Prop} {R S : α → α → Prop}
    (switchRS : ∀ {a b c}, R a b → S b c → B b)
    (switchSR : ∀ {a b c}, S a b → R b c → B b)
    {x y : α} (hx : B x) (hy : B y) :
    ReflTransGen (Two R S) x y ↔ ReflTransGen (Summary B R S) x y := by
  constructor
  · intro h
    have hinv (v : α) (e : ReflTransGen (Two R S) x v) :
        ∃ z, B z ∧ ReflTransGen (Summary B R S) x z ∧ Entry R S v z := by
      induction e with
      | refl => exact ⟨x, hx, .refl, .inl rfl⟩
      | tail _ h ih => exact extendEntry @switchRS @switchSR ih h
    obtain ⟨z, hz, hxz, hze⟩ := hinv y h
    rcases hze with hzy | ⟨w, hw, hwy⟩ | ⟨w, hw, hwy⟩
    · rwa [hzy] at hxz
    · exact hxz.tail ⟨hz, hy, .inl (hw.tail hwy)⟩
    · exact hxz.tail ⟨hz, hy, .inr (hw.tail hwy)⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hab ih =>
      obtain ⟨ha, _, hp⟩ := hab
      rcases hp with hp | hp
      · exact (ih ha).trans (ReflTransGen.mono (fun _ _ t => Or.inl t) _ _ hp)
      · exact (ih ha).trans (ReflTransGen.mono (fun _ _ t => Or.inr t) _ _ hp)

end AbstractBoundary

section MMClose

variable {ι L : Type*}

/-- One Floyd-Warshall max-min relaxation step through intermediate vertex `k`. -/
def mmRelax [DecidableEq ι] [LinearOrder L] (k : ι)
    (T : ι → ι → WithBot L) (u v : ι) : WithBot L :=
  if u = v then ⊥ else max (T u v) (min (T u k) (T k v))

/-- Computable max-min transitive closure over intermediate vertices listed in `l`,
normalized to `⊥` on the diagonal. -/
def mmCloseList [DecidableEq ι] [LinearOrder L] :
    List ι → (ι → ι → WithBot L) → (ι → ι → WithBot L)
  | [], T => fun u v => if u = v then ⊥ else T u v
  | k :: ks, T => mmCloseList ks (mmRelax k T)

/-- Computable max-min join of two bottleneck tables over boundary list `l`. -/
def mmJoinList [DecidableEq ι] [LinearOrder L] (l : List ι)
    (T₁ T₂ : ι → ι → WithBot L) : ι → ι → WithBot L :=
  mmCloseList l (fun u v => max (T₁ u v) (T₂ u v))

/-- Floyd-Warshall relational semantics over intermediate vertex list `l`. -/
private def ReachVia (R : ι → ι → Prop) : List ι → ι → ι → Prop
  | [], u, v => u = v ∨ R u v
  | k :: ks, u, v => ReachVia (fun x y => R x y ∨ (R x k ∧ R k y)) ks u v

/-- Explicit list-indexed chain of `R`-steps (possibly with reflexive hops). -/
private def ChainPath (R : ι → ι → Prop) : ι → List ι → ι → Prop
  | u, [], v => u = v ∨ R u v
  | u, w :: ws, v => (u = w ∨ R u w) ∧ ChainPath R w ws v

private lemma reachVia_iff_mmCloseList [DecidableEq ι] [LinearOrder L]
    (l : List ι) (T : ι → ι → WithBot L) (τ : L) (u v : ι) :
    u = v ∨ (τ : WithBot L) ≤ mmCloseList l T u v ↔
      ReachVia (fun x y => (τ : WithBot L) ≤ T x y) l u v := by
  induction l generalizing T with
  | nil =>
    simp only [mmCloseList, ReachVia]
    by_cases huv : u = v <;> simp [huv]
  | cons k ks ih =>
    simp only [mmCloseList, ReachVia]
    rw [ih (mmRelax k T)]
    have hstep : (fun x y => (τ : WithBot L) ≤ mmRelax k T x y) =
        (fun x y => x ≠ y ∧ ((τ : WithBot L) ≤ T x y ∨
          ((τ : WithBot L) ≤ T x k ∧ (τ : WithBot L) ≤ T k y))) := by
      funext x y
      unfold mmRelax
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, le_max_iff]
    -- Diagonal entries do not affect `ReachVia`.
    have hdiag : ∀ (R₁ R₂ : ι → ι → Prop), (∀ x y, x ≠ y → (R₁ x y ↔ R₂ x y)) →
        ∀ l' a b, ReachVia R₁ l' a b ↔ ReachVia R₂ l' a b := by
      intro R₁ R₂ hR l'
      induction l' generalizing R₁ R₂ with
      | nil =>
        intro a b
        by_cases hab : a = b
        · simp [ReachVia, hab]
        · simp [ReachVia, hab, hR a b hab]
      | cons m ms ih' =>
        intro a b
        apply ih'
        intro x y hxy
        by_cases hxm : x = m <;> by_cases hmy : m = y
        · exact False.elim (hxy (hxm.trans hmy))
        · subst hxm; simp [hR x y hxy]; tauto
        · subst hmy; simp [hR x m hxy]; tauto
        · simp [hR x y hxy, hR x m hxm, hR m y hmy]
    rw [hstep]
    exact hdiag _ _ (fun x y hxy => by simp [hxy]) ks u v

private lemma reachVia_imp_reflTransGen (R : ι → ι → Prop) (l : List ι) (u v : ι)
    (h : ReachVia R l u v) : ReflTransGen R u v := by
  induction l generalizing R u v with
  | nil =>
    rcases h with rfl | h
    · exact .refl
    · exact .single h
  | cons k ks ih =>
    have h' := ih _ _ _ h
    refine ReflTransGen.trans_induction_on h'
      (fun _ => .refl)
      (fun hstep => ?_)
      (fun _ _ h1 h2 => h1.trans h2)
    rcases hstep with h1 | ⟨h1, h2⟩
    · exact .single h1
    · exact (ReflTransGen.single h1).tail h2

private lemma elimVertex {R : ι → ι → Prop} {k : ι} {ks : List ι} {u v : ι}
    (mid : List ι) (hmid : ∀ x ∈ mid, x = k ∨ x ∈ ks) (hchain : ChainPath R u mid v) :
    ∃ mid', (∀ x ∈ mid', x ∈ ks) ∧
      ChainPath (fun x y => R x y ∨ (R x k ∧ R k y)) u mid' v := by
  let R' := fun x y => R x y ∨ (R x k ∧ R k y)
  have hR'k : ∀ y, R' k y → R k y := fun y hy => by
    rcases hy with h | ⟨_, h⟩ <;> exact h
  induction mid generalizing u with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    rcases hchain with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
  | cons w ws ih =>
    rcases hchain with ⟨huw, hws⟩
    obtain ⟨mid₂, hmid₂, hc₂⟩ := ih (fun x hx => hmid x (List.mem_cons_of_mem w hx)) hws
    rcases hmid w List.mem_cons_self with rfl | hwks
    · rcases huw with rfl | huk
      · exact ⟨mid₂, hmid₂, hc₂⟩
      · cases mid₂ with
        | nil =>
          refine ⟨[], by simp, ?_⟩
          rcases hc₂ with rfl | hkv
          · exact Or.inr (Or.inl huk)
          · exact Or.inr (Or.inr ⟨huk, hR'k v hkv⟩)
        | cons w₂ ws₂ =>
          rcases hc₂ with ⟨hkw₂, hrest⟩
          refine ⟨w₂ :: ws₂, hmid₂, ?_, hrest⟩
          rcases hkw₂ with rfl | hkw₂
          · exact Or.inr (Or.inl huk)
          · exact Or.inr (Or.inr ⟨huk, hR'k w₂ hkw₂⟩)
    · refine ⟨w :: mid₂, fun x hx => ?_, ?_, hc₂⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact hwks
        · exact hmid₂ x hx'
      · rcases huw with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)

private lemma chainPath_imp_reachVia (R : ι → ι → Prop) (l : List ι) (u v : ι)
    (mid : List ι) (hmid : ∀ x ∈ mid, x ∈ l) (hchain : ChainPath R u mid v) :
    ReachVia R l u v := by
  induction l generalizing R u v mid with
  | nil =>
    cases mid with
    | nil => exact hchain
    | cons w _ => exact False.elim (List.not_mem_nil (hmid w List.mem_cons_self))
  | cons k ks ih =>
    obtain ⟨mid', hmid', hc'⟩ :=
      elimVertex mid (fun x hx => List.mem_cons.1 (hmid x hx)) hchain
    exact ih _ _ _ mid' hmid' hc'

private lemma reflTransGen_imp_chainPath {R : ι → ι → Prop} {u v : ι}
    (h : ReflTransGen R u v) : ∃ mid : List ι, ChainPath R u mid v := by
  induction h with
  | refl => exact ⟨[], Or.inl rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨mid, hmid⟩ := ih
    -- Append `b` to the chain.
    have append_step : ∀ {a x : ι} (m : List ι), ChainPath R a m x → R x c →
        ∃ m' : List ι, ChainPath R a m' c := by
      intro a x m
      induction m generalizing a with
      | nil =>
        intro hm hxc
        rcases hm with rfl | hax
        · exact ⟨[], Or.inr hxc⟩
        · exact ⟨[x], Or.inr hax, Or.inr hxc⟩
      | cons w ws ih' =>
        intro hm hxc
        obtain ⟨m', hm'⟩ := ih' hm.2 hxc
        exact ⟨w :: m', hm.1, hm'⟩
    exact append_step mid hmid hbc

/-- Exact reachability specification of `mmCloseList` when `l` covers all vertices of `ι`. -/
theorem mmCloseList_spec [DecidableEq ι] [LinearOrder L]
    (l : List ι) (hl : ∀ x : ι, x ∈ l) (T : ι → ι → WithBot L) (τ : L) (u v : ι) :
    u = v ∨ (τ : WithBot L) ≤ mmCloseList l T u v ↔
      ReflTransGen (fun x y => (τ : WithBot L) ≤ T x y) u v := by
  rw [reachVia_iff_mmCloseList]
  constructor
  · exact reachVia_imp_reflTransGen _ l u v
  · intro h
    obtain ⟨mid, hmid⟩ := reflTransGen_imp_chainPath h
    exact chainPath_imp_reachVia _ l u v mid (fun x _ => hl x) hmid

/-- Exact reachability specification of `mmCloseList` restricted to a subset `B` covered by `l`. -/
theorem mmCloseList_spec_subset [DecidableEq ι] [LinearOrder L]
    (l : List ι) (T : ι → ι → WithBot L) (τ : L) (u v : ι)
    (hT : ∀ x y, (τ : WithBot L) ≤ T x y → x ∈ l ∧ y ∈ l) :
    u = v ∨ (τ : WithBot L) ≤ mmCloseList l T u v ↔
      ReflTransGen (fun x y => (τ : WithBot L) ≤ T x y) u v := by
  rw [reachVia_iff_mmCloseList]
  constructor
  · exact reachVia_imp_reflTransGen _ l u v
  · intro h
    -- Every internal vertex of a nontrivial path lies in `l`.
    have hchain : ∃ mid : List ι, (∀ x ∈ mid, x ∈ l) ∧
        ChainPath (fun x y => (τ : WithBot L) ≤ T x y) u mid v := by
      induction h with
      | refl => exact ⟨[], by simp, Or.inl rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨mid, hmidl, hmid⟩ := ih
        have hbl : b ∈ l := (hT b c hbc).1
        have app : ∀ {a x : ι} (m : List ι), (∀ z ∈ m, z ∈ l) →
            ChainPath (fun p q => (τ : WithBot L) ≤ T p q) a m x →
            x ∈ l → (τ : WithBot L) ≤ T x c →
            ∃ m' : List ι, (∀ z ∈ m', z ∈ l) ∧
              ChainPath (fun p q => (τ : WithBot L) ≤ T p q) a m' c := by
          intro a x m
          induction m generalizing a with
          | nil =>
            intro _ hm hxl hxc
            rcases hm with rfl | hax
            · exact ⟨[], by simp, Or.inr hxc⟩
            · exact ⟨[x], by simpa using hxl, Or.inr hax, Or.inr hxc⟩
          | cons w ws ih' =>
            intro hml hm hxl hxc
            obtain ⟨m', hm'l, hm'⟩ :=
              ih' (fun z hz => hml z (List.mem_cons_of_mem w hz)) hm.2 hxl hxc
            refine ⟨w :: m', fun z hz => ?_, hm.1, hm'⟩
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact hml z List.mem_cons_self
            · exact hm'l z hz'
        exact app mid hmidl hmid hbl hbc
    obtain ⟨mid, hmidl, hmid⟩ := hchain
    exact chainPath_imp_reachVia _ l u v mid hmidl hmid

theorem mmCloseList_diag [DecidableEq ι] [LinearOrder L]
    (l : List ι) (T : ι → ι → WithBot L) (u : ι) :
    mmCloseList l T u u = ⊥ := by
  induction l generalizing T with
  | nil => simp [mmCloseList]
  | cons k ks ih => exact ih (mmRelax k T)

theorem mmCloseList_symm [DecidableEq ι] [LinearOrder L]
    (l : List ι) (T : ι → ι → WithBot L) (hT : ∀ u v, T u v = T v u) (u v : ι) :
    mmCloseList l T u v = mmCloseList l T v u := by
  induction l generalizing T with
  | nil =>
    simp only [mmCloseList]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv, hT u v]
  | cons k ks ih =>
    apply ih
    intro a b
    unfold mmRelax
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab, hT a b, hT a k, hT k b, min_comm]

theorem mmCloseList_trans [DecidableEq ι] [LinearOrder L]
    (l : List ι) (hl : ∀ x : ι, x ∈ l) (T : ι → ι → WithBot L)
    (u v w : ι) (huw : u ≠ w) :
    min (mmCloseList l T u v) (mmCloseList l T v w) ≤ mmCloseList l T u w := by
  cases h : min (mmCloseList l T u v) (mmCloseList l T v w) with
  | bot => exact bot_le
  | coe τ =>
    have h1 : (τ : WithBot L) ≤ mmCloseList l T u v := le_of_eq_of_le h.symm (min_le_left _ _)
    have h2 : (τ : WithBot L) ≤ mmCloseList l T v w := le_of_eq_of_le h.symm (min_le_right _ _)
    have hr1 := (mmCloseList_spec l hl T τ u v).1 (Or.inr h1)
    have hr2 := (mmCloseList_spec l hl T τ v w).1 (Or.inr h2)
    rcases (mmCloseList_spec l hl T τ u w).2 (hr1.trans hr2) with heq | hle
    · exact False.elim (huw heq)
    · exact hle

theorem withBot_map_mono {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    {f : L₁ → L₂} (hf : Monotone f) : Monotone (WithBot.map f) := by
  intro a b hab
  cases a with
  | bot => exact bot_le
  | coe x =>
    cases b with
    | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe x) hab)
    | coe y => exact WithBot.coe_le_coe.2 (hf (WithBot.coe_le_coe.1 hab))

/-- Monotone remapping commutes with `mmRelax`. -/
theorem mmRelax_map_mono [DecidableEq ι] {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (f : L₁ → L₂) (hf : Monotone f) (k : ι) (T : ι → ι → WithBot L₁) (u v : ι) :
    mmRelax k (fun x y => WithBot.map f (T x y)) u v =
      WithBot.map f (mmRelax k T u v) := by
  unfold mmRelax
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    have hmf : Monotone (WithBot.map f) := withBot_map_mono hf
    rw [hmf.map_max, hmf.map_min]

/-- Monotone remapping commutes with `mmCloseList`. -/
theorem mmCloseList_map_mono [DecidableEq ι] {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (f : L₁ → L₂) (hf : Monotone f) (l : List ι) (T : ι → ι → WithBot L₁) (u v : ι) :
    mmCloseList l (fun x y => WithBot.map f (T x y)) u v =
      WithBot.map f (mmCloseList l T u v) := by
  induction l generalizing T with
  | nil =>
    simp only [mmCloseList]
    by_cases huv : u = v <;> simp [huv]
  | cons k ks ih =>
    simp only [mmCloseList]
    have hfun : mmRelax k (fun x y => WithBot.map f (T x y)) =
        (fun x y => WithBot.map f (mmRelax k T x y)) := by
      funext x y; exact mmRelax_map_mono f hf k T x y
    rw [hfun, ih (mmRelax k T)]

/-- Monotone remapping commutes with `mmJoinList`. -/
theorem mmJoinList_map_mono [DecidableEq ι] {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (f : L₁ → L₂) (hf : Monotone f) (l : List ι)
    (T₁ T₂ : ι → ι → WithBot L₁) (u v : ι) :
    mmJoinList l (fun x y => WithBot.map f (T₁ x y)) (fun x y => WithBot.map f (T₂ x y)) u v =
      WithBot.map f (mmJoinList l T₁ T₂ u v) := by
  unfold mmJoinList
  have hfun : (fun x y => max (WithBot.map f (T₁ x y)) (WithBot.map f (T₂ x y))) =
      (fun x y => WithBot.map f (max (T₁ x y) (T₂ x y))) := by
    funext x y
    exact ((withBot_map_mono hf).map_max).symm
  rw [hfun]
  exact mmCloseList_map_mono f hf l _ u v

/-- `mmCloseList` never introduces any finite value outside those already appearing in `T`. -/
theorem mmCloseList_val_mem [DecidableEq ι] [LinearOrder L]
    (l : List ι) (T : ι → ι → WithBot L) (A : Set L)
    (hT : ∀ x y (w : L), T x y = ↑w → w ∈ A) (u v : ι) (w : L)
    (hw : mmCloseList l T u v = ↑w) : w ∈ A := by
  induction l generalizing T with
  | nil =>
    simp only [mmCloseList] at hw
    split_ifs at hw
    · cases hw
    · exact hT u v w hw
  | cons k ks ih =>
    refine ih (mmRelax k T) (fun x y z hz => ?_) hw
    unfold mmRelax at hz
    split_ifs at hz
    · cases hz
    · rcases max_choice (T x y) (min (T x k) (T k y)) with hmax | hmax
      · rw [hmax] at hz; exact hT x y z hz
      · rw [hmax] at hz
        rcases min_choice (T x k) (T k y) with hmin | hmin
        · rw [hmin] at hz; exact hT x k z hz
        · rw [hmin] at hz; exact hT k y z hz

end MMClose

section BottleneckVal

variable {V : Type*} [DecidableEq V]

/-- Exact off-diagonal rational bottleneck connectivity between `u` and `v` in `(G, E, S, r)`,
normalized to `⊥` on the diagonal `u = v`. -/
noncomputable def bottleneckVal (G : SimpleGraph V) (E : Set (Sym2 V))
    (S : Finset V) (r : V → ℚ) (u v : V) : WithBot ℚ := by
  classical
  exact if u = v then ⊥
    else if h : ((S.image r).filter (fun q => ReachAt G E S r q u v)).Nonempty then
      ↑(((S.image r).filter (fun q => ReachAt G E S r q u v)).max' h)
    else ⊥

private lemma exists_mem_image_reachAt {G : SimpleGraph V} {E : Set (Sym2 V)}
    {S : Finset V} {r : V → ℚ} {τ : ℚ} {u v : V}
    (huv : u ≠ v) (h : ReachAt G E S r τ u v) :
    ∃ q ∈ S.image r, τ ≤ q ∧ ReachAt G E S r q u v := by
  induction h with
  | refl => exact False.elim (huv rfl)
  | @tail b c hab hbc ih =>
    by_cases hub : u = b
    · subst hub
      refine ⟨min (r u) (r c), ?_, le_min hbc.2.2.2.2.1 hbc.2.2.2.2.2,
        .single ⟨hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1, min_le_left _ _, min_le_right _ _⟩⟩
      rcases min_choice (r u) (r c) with hmin | hmin
      · rw [hmin]; exact mem_image_of_mem r hbc.1
      · rw [hmin]; exact mem_image_of_mem r hbc.2.1
    · obtain ⟨q₁, hq₁, hτ₁, hr₁⟩ := ih hub
      let q := min q₁ (min (r b) (r c))
      have hqS : q ∈ S.image r := by
        rcases min_choice q₁ (min (r b) (r c)) with h1 | h1
        · rw [show q = q₁ from h1]; exact hq₁
        · rw [show q = min (r b) (r c) from h1]
          rcases min_choice (r b) (r c) with h2 | h2
          · rw [h2]; exact mem_image_of_mem r hbc.1
          · rw [h2]; exact mem_image_of_mem r hbc.2.1
      have hτq : τ ≤ q := le_min hτ₁ (le_min hbc.2.2.2.2.1 hbc.2.2.2.2.2)
      have hreach : ReachAt G E S r q u c :=
        (hr₁.mono Set.Subset.rfl Subset.rfl (min_le_left _ _)).tail
          ⟨hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1,
            (min_le_right _ _).trans (min_le_left _ _),
            (min_le_right _ _).trans (min_le_right _ _)⟩
      exact ⟨q, hqS, hτq, hreach⟩

/-- Fundamental equivalence between `ReachAt` and `bottleneckVal`. -/
theorem reachAt_iff_bottleneckVal {G : SimpleGraph V} {E : Set (Sym2 V)}
    {S : Finset V} {r : V → ℚ} {τ : ℚ} {u v : V} :
    ReachAt G E S r τ u v ↔ u = v ∨ (τ : WithBot ℚ) ≤ bottleneckVal G E S r u v := by
  classical
  unfold bottleneckVal
  by_cases huv : u = v
  · subst huv; simp [ReachAt, ReflTransGen.refl]
  · simp only [huv, ↓reduceIte, false_or]
    constructor
    · intro h
      obtain ⟨q, hq, hτq, hrq⟩ := exists_mem_image_reachAt huv h
      have hmem : q ∈ (S.image r).filter (fun q => ReachAt G E S r q u v) :=
        mem_filter.2 ⟨hq, hrq⟩
      have hne : ((S.image r).filter (fun q => ReachAt G E S r q u v)).Nonempty := ⟨q, hmem⟩
      rw [dite_eq_left hne]
      exact WithBot.coe_le_coe.2 (hτq.trans (le_max' _ q hmem))
    · intro hle
      split_ifs at hle with hne
      · have hq := WithBot.coe_le_coe.1 hle
        have hmem := max'_mem _ hne
        exact (mem_filter.1 hmem).2.mono Set.Subset.rfl Subset.rfl hq
      · exact False.elim (not_le_of_gt (WithBot.bot_lt_coe τ) hle)

theorem bottleneckVal_diag (G : SimpleGraph V) (E : Set (Sym2 V))
    (S : Finset V) (r : V → ℚ) (u : V) :
    bottleneckVal G E S r u u = ⊥ := by
  classical
  simp [bottleneckVal]

theorem bottleneckVal_symm (G : SimpleGraph V) (E : Set (Sym2 V))
    (S : Finset V) (r : V → ℚ) (u v : V) :
    bottleneckVal G E S r u v = bottleneckVal G E S r v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · refine le_antisymm ?_ ?_
    · cases h : bottleneckVal G E S r u v with
      | bot => exact bot_le
      | coe q =>
        have hr : ReachAt G E S r q u v :=
          reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq h.symm))
        rcases reachAt_iff_bottleneckVal.1 hr.symm with heq | hle
        · exact False.elim (huv heq.symm)
        · exact hle
    · cases h : bottleneckVal G E S r v u with
      | bot => exact bot_le
      | coe q =>
        have hr : ReachAt G E S r q v u :=
          reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq h.symm))
        rcases reachAt_iff_bottleneckVal.1 hr.symm with heq | hle
        · exact False.elim (huv heq)
        · exact hle

theorem bottleneckVal_trans (G : SimpleGraph V) (E : Set (Sym2 V))
    (S : Finset V) (r : V → ℚ) {u v w : V} (huw : u ≠ w) :
    min (bottleneckVal G E S r u v) (bottleneckVal G E S r v w) ≤
      bottleneckVal G E S r u w := by
  cases h : min (bottleneckVal G E S r u v) (bottleneckVal G E S r v w) with
  | bot => exact bot_le
  | coe q =>
    have h1 : (q : WithBot ℚ) ≤ bottleneckVal G E S r u v :=
      le_of_eq_of_le h.symm (min_le_left _ _)
    have h2 : (q : WithBot ℚ) ≤ bottleneckVal G E S r v w :=
      le_of_eq_of_le h.symm (min_le_right _ _)
    have hr := (reachAt_iff_bottleneckVal.2 (Or.inr h1)).trans
      (reachAt_iff_bottleneckVal.2 (Or.inr h2))
    rcases reachAt_iff_bottleneckVal.1 hr with heq | hle
    · exact False.elim (huw heq)
    · exact hle

theorem bottleneckVal_val_mem {G : SimpleGraph V} {E : Set (Sym2 V)}
    {S : Finset V} {r : V → ℚ} {u v : V} {q : ℚ}
    (hq : bottleneckVal G E S r u v = ↑q) : q ∈ S.image r := by
  classical
  unfold bottleneckVal at hq
  split_ifs at hq with huv hne
  · cases hq
  · have := WithBot.coe_injective hq
    rw [← this]
    exact (mem_filter.1 (max'_mem _ hne)).1
  · cases hq

/-- Every finite off-diagonal bottleneck value is bounded above by the endpoint ranks and
witnesses membership of both endpoints in `S`. -/
theorem bottleneckVal_le_endpoints {G : SimpleGraph V} {E : Set (Sym2 V)}
    {S : Finset V} {r : V → ℚ} {u v : V} {q : ℚ}
    (hq : bottleneckVal G E S r u v = ↑q) :
    u ∈ S ∧ v ∈ S ∧ q ≤ r u ∧ q ≤ r v := by
  have huv : u ≠ v := by
    intro h; subst h; rw [bottleneckVal_diag] at hq; cases hq
  have hreach : ReachAt G E S r q u v :=
    reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hq.symm))
  -- Extract first and last steps from a nontrivial `ReflTransGen`.
  have hstep : ∀ {a b : V}, a ≠ b → ReachAt G E S r q a b →
      a ∈ S ∧ b ∈ S ∧ q ≤ r a ∧ q ≤ r b := by
    intro a b hab hr
    induction hr with
    | refl => exact False.elim (hab rfl)
    | @tail x y hax hxy ih =>
      by_cases h : a = x
      · subst h; exact ⟨hxy.1, hxy.2.1, hxy.2.2.2.2.1, hxy.2.2.2.2.2⟩
      · have ih' := ih h
        exact ⟨ih'.1, hxy.2.1, ih'.2.2.1, hxy.2.2.2.2.2⟩
  exact hstep huv hreach

/-- **Concrete Graph Boundary-Join Theorem**: if every vertex incident to both an edge of `E₁`
and an edge of `E₂` lies in `B`, then the exact bottleneck connectivity on `B` in `E₁ ∪ E₂`
equals the computable max-min join `mmJoinList B.toList` of the two side tables. -/
theorem bottleneckVal_union_eq_mmJoinList {G : SimpleGraph V} {E₁ E₂ : Set (Sym2 V)}
    {S B : Finset V} {r : V → ℚ}
    (hsep : ∀ {a b c : V}, s(a, b) ∈ E₁ → s(b, c) ∈ E₂ → b ∈ B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    bottleneckVal G (E₁ ∪ E₂) S r u v =
      mmJoinList B.toList
        (fun x y => if x ∈ B ∧ y ∈ B then bottleneckVal G E₁ S r x y else ⊥)
        (fun x y => if x ∈ B ∧ y ∈ B then bottleneckVal G E₂ S r x y else ⊥) u v := by
  let T₁ : V → V → WithBot ℚ := fun x y =>
    if x ∈ B ∧ y ∈ B then bottleneckVal G E₁ S r x y else ⊥
  let T₂ : V → V → WithBot ℚ := fun x y =>
    if x ∈ B ∧ y ∈ B then bottleneckVal G E₂ S r x y else ⊥
  let M := mmJoinList B.toList T₁ T₂ u v
  change bottleneckVal G (E₁ ∪ E₂) S r u v = M
  by_cases huv : u = v
  · subst huv
    rw [bottleneckVal_diag]
    exact (mmCloseList_diag _ _ u).symm
  have hiff : ∀ τ : ℚ, (τ : WithBot ℚ) ≤ bottleneckVal G (E₁ ∪ E₂) S r u v ↔
      (τ : WithBot ℚ) ≤ M := by
    intro τ
    have h1 : (τ : WithBot ℚ) ≤ bottleneckVal G (E₁ ∪ E₂) S r u v ↔
        ReachAt G (E₁ ∪ E₂) S r τ u v := by
      rw [reachAt_iff_bottleneckVal]; simp [huv]
    have htwo : ReachAt G (E₁ ∪ E₂) S r τ u v ↔
        ReflTransGen (Two (ReachStep G E₁ S r τ) (ReachStep G E₂ S r τ)) u v := by
      have hrel : ReachStep G (E₁ ∪ E₂) S r τ =
          Two (ReachStep G E₁ S r τ) (ReachStep G E₂ S r τ) := by
        funext a b
        apply propext
        simp only [ReachStep, Two, Set.mem_union]
        tauto
      rw [ReachAt, hrel]
    have hswitch1 : ∀ {a b c : V},
        ReachStep G E₁ S r τ a b → ReachStep G E₂ S r τ b c → b ∈ B :=
      fun hab hbc => hsep hab.2.2.1 hbc.2.2.1
    have hswitch2 : ∀ {a b c : V},
        ReachStep G E₂ S r τ a b → ReachStep G E₁ S r τ b c → b ∈ B :=
      fun hab hbc => hsep (by rw [Sym2.eq_swap]; exact hbc.2.2.1)
        (by rw [Sym2.eq_swap]; exact hab.2.2.1)
    have hjoin := thresholdJoin (B := (· ∈ B)) @hswitch1 @hswitch2 hu hv
    have hsum : ∀ w,
        ReflTransGen (Summary (· ∈ B) (ReachStep G E₁ S r τ) (ReachStep G E₂ S r τ)) u w ↔
          ReflTransGen (fun x y => (τ : WithBot ℚ) ≤ max (T₁ x y) (T₂ x y)) u w := by
      intro w
      constructor
      · intro h
        induction h with
        | refl => exact .refl
        | @tail x y _ hxy ih =>
          rcases hxy with ⟨hxB, hyB, hr1 | hr2⟩
          · rcases reachAt_iff_bottleneckVal.1 hr1 with rfl | hle
            · exact ih
            · refine ih.tail (le_max_of_le_left ?_)
              simp only [T₁, hxB, hyB, and_self, ↓reduceIte]
              exact hle
          · rcases reachAt_iff_bottleneckVal.1 hr2 with rfl | hle
            · exact ih
            · refine ih.tail (le_max_of_le_right ?_)
              simp only [T₂, hxB, hyB, and_self, ↓reduceIte]
              exact hle
      · intro h
        induction h with
        | refl => exact .refl
        | @tail x y _ hxy ih =>
          rcases le_max_iff.1 hxy with hle | hle
          · by_cases hB : x ∈ B ∧ y ∈ B
            · simp only [T₁, hB] at hle
              exact ih.tail ⟨hB.1, hB.2, Or.inl (reachAt_iff_bottleneckVal.2 (Or.inr hle))⟩
            · simp only [T₁, hB] at hle
              exact False.elim (not_le_of_gt (WithBot.bot_lt_coe τ) hle)
          · by_cases hB : x ∈ B ∧ y ∈ B
            · simp only [T₂, hB] at hle
              exact ih.tail ⟨hB.1, hB.2, Or.inr (reachAt_iff_bottleneckVal.2 (Or.inr hle))⟩
            · simp only [T₂, hB] at hle
              exact False.elim (not_le_of_gt (WithBot.bot_lt_coe τ) hle)
    have hTmem : ∀ x y, (τ : WithBot ℚ) ≤ max (T₁ x y) (T₂ x y) →
        x ∈ B.toList ∧ y ∈ B.toList := by
      intro x y hle
      have hB : x ∈ B ∧ y ∈ B := by
        by_contra hnot
        simp only [T₁, T₂, hnot, ↓reduceIte, max_self] at hle
        exact not_le_of_gt (WithBot.bot_lt_coe τ) hle
      exact ⟨mem_toList.2 hB.1, mem_toList.2 hB.2⟩
    have hmm := mmCloseList_spec_subset B.toList (fun x y => max (T₁ x y) (T₂ x y)) τ u v hTmem
    rw [h1, htwo, hjoin, hsum v, ← hmm]
    simp [M, mmJoinList, huv]
  -- Two `WithBot ℚ` values with the same lower bounds `↑τ ≤ ·` are equal.
  cases hL : bottleneckVal G (E₁ ∪ E₂) S r u v with
  | bot =>
    cases hR : M with
    | bot => rfl
    | coe q =>
      have := (hiff q).2 (le_of_eq hR.symm)
      rw [hL] at this
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe q) this)
  | coe q =>
    cases hR : M with
    | bot =>
      have := (hiff q).1 (le_of_eq hL.symm)
      rw [hR] at this
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe q) this)
    | coe q' =>
      have h1 : q ≤ q' := WithBot.coe_le_coe.1 (by rw [← hR]; exact (hiff q).1 (le_of_eq hL.symm))
      have h2 : q' ≤ q := WithBot.coe_le_coe.1 (by rw [← hL]; exact (hiff q').2 (le_of_eq hR.symm))
      exact congrArg WithBot.some (le_antisymm h1 h2)

/-- Strict monotone rescaling of `r` commutes with `bottleneckVal`. -/
theorem bottleneckVal_comp_strictMonoOn {G : SimpleGraph V} {E : Set (Sym2 V)}
    {S : Finset V} {r : V → ℚ} {f : ℚ → ℚ}
    (hf : StrictMonoOn f (↑(S.image r) : Set ℚ)) (u v : V) :
    bottleneckVal G E S (f ∘ r) u v = WithBot.map f (bottleneckVal G E S r u v) := by
  by_cases huv : u = v
  · subst huv; simp [bottleneckVal_diag]
  have hreach_iff : ∀ a ∈ S.image r,
      ReachAt G E S (f ∘ r) (f a) u v ↔ ReachAt G E S r a u v := by
    intro a ha
    have hstep : ∀ x y, ReachStep G E S (f ∘ r) (f a) x y ↔ ReachStep G E S r a x y := by
      intro x y
      constructor
      · intro hs
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
          (hf.le_iff_le ha (mem_image_of_mem r hs.1)).1 hs.2.2.2.2.1,
          (hf.le_iff_le ha (mem_image_of_mem r hs.2.1)).1 hs.2.2.2.2.2⟩
      · intro hs
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
          (hf.le_iff_le ha (mem_image_of_mem r hs.1)).2 hs.2.2.2.2.1,
          (hf.le_iff_le ha (mem_image_of_mem r hs.2.1)).2 hs.2.2.2.2.2⟩
    constructor
    · exact ReflTransGen.mono (fun x y hs => (hstep x y).1 hs) _ _
    · exact ReflTransGen.mono (fun x y hs => (hstep x y).2 hs) _ _
  cases hR : bottleneckVal G E S r u v with
  | bot =>
    cases hL : bottleneckVal G E S (f ∘ r) u v with
    | bot => rfl
    | coe q =>
      have hqmem : q ∈ S.image (f ∘ r) := bottleneckVal_val_mem hL
      obtain ⟨w, hwS, hwq⟩ := mem_image.1 hqmem
      have hreach : ReachAt G E S (f ∘ r) (f (r w)) u v := by
        rw [show f (r w) = q from hwq]
        exact reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hL.symm))
      have hreach0 := (hreach_iff (r w) (mem_image_of_mem r hwS)).1 hreach
      rcases reachAt_iff_bottleneckVal.1 hreach0 with heq | hle
      · exact False.elim (huv heq)
      · rw [hR] at hle
        exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (r w)) hle)
  | coe q =>
    have hqS : q ∈ S.image r := bottleneckVal_val_mem hR
    have hreach0 : ReachAt G E S r q u v :=
      reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hR.symm))
    have hreach1 : ReachAt G E S (f ∘ r) (f q) u v :=
      (hreach_iff q hqS).2 hreach0
    have hge : (f q : WithBot ℚ) ≤ bottleneckVal G E S (f ∘ r) u v := by
      rcases reachAt_iff_bottleneckVal.1 hreach1 with heq | hle
      · exact False.elim (huv heq)
      · exact hle
    cases hL : bottleneckVal G E S (f ∘ r) u v with
    | bot =>
      rw [hL] at hge
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (f q)) hge)
    | coe q' =>
      have hq'mem : q' ∈ S.image (f ∘ r) := bottleneckVal_val_mem hL
      obtain ⟨w, hwS, hwq'⟩ := mem_image.1 hq'mem
      have hrw_reach : ReachAt G E S r (r w) u v := by
        refine (hreach_iff (r w) (mem_image_of_mem r hwS)).1 ?_
        rw [show f (r w) = q' from hwq']
        exact reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hL.symm))
      have hrw_le : r w ≤ q := by
        rcases reachAt_iff_bottleneckVal.1 hrw_reach with heq | hle
        · exact False.elim (huv heq)
        · rw [hR] at hle; exact WithBot.coe_le_coe.1 hle
      have hq'_le : q' ≤ f q := by
        rw [← hwq']
        exact hf.monotoneOn (mem_image_of_mem r hwS) hqS hrw_le
      have hfq_le : f q ≤ q' := WithBot.coe_le_coe.1 (hL ▸ hge)
      simp only [WithBot.map_coe]
      exact congrArg WithBot.some (le_antisymm hq'_le hfq_le)

end BottleneckVal

end URMTreewidth
