import MathProofs.ATSPCore.Splice

/-! A small set of concrete port links suffices for connectivity.
Labels, covers and unpinned links may all change between assignments. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type}

/-- The last marked arc, including the outgoing arc of the current label. -/
inductive Origin (m : V → Option I) (σ : Perm V) : V → I → Prop
  | here {v i} (h : m v = some i) : Origin m σ v i
  | next {v i} (h : Origin m σ v i) (e : m (σ v) = none) : Origin m σ (σ v) i

def Link (m : V → Option I) (σ : Perm V) (i j : I) :=
  ∃ v, Origin m σ v i ∧ m (σ v) = some j

def Covered (m : V → Option I) (σ : Perm V) := ∀ v, ∃ i, Origin m σ v i

def Active (m : V → Option I) (A : Finset I) := ∀ i, i ∈ A ↔ ∃ v, m v = some i

variable {m : V → Option I} {σ : Perm V} {v : V} {i j : I} {A : Finset I}

lemma Origin.unique (h : Origin m σ v i) (hv : m v = some j) : i = j := by
  cases h with
  | here he => exact Option.some.inj (he.symm.trans hv)
  | next _ he => simp [he] at hv

lemma Origin.source (h : Origin m σ v i) {S : Finset V} (hs : Stable σ S) :
    ∃ u, m u = some i ∧ (u ∈ S ↔ v ∈ S) := by
  induction h with
  | here h => exact ⟨_,h,Iff.rfl⟩
  | @next v i _ _ ih =>
    obtain ⟨u,hu,e⟩ := ih
    exact ⟨u,hu,e.trans (hs v).symm⟩

variable [Fintype V]

lemma Tour.covered (ht : Tour σ) (a : m v = some i) : Covered m σ := by
  intro u
  obtain ⟨n,rfl⟩ := tour_iff_reaches.mp ht v u
  induction n with
  | zero => exact ⟨_,.here a⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨j,hj⟩ := ih
    cases e : m (σ ((σ^[n]) v)) with
    | none => exact ⟨j,.next hj e⟩
    | some k => exact ⟨k,.here e⟩

lemma crosses (ht : Tour σ) (ha : Active m A) (S : Finset I) (hne : S.Nonempty)
    (hsub : S ⊂ A) : ∃ i ∈ S, ∃ j ∈ A, j ∉ S ∧ Link m σ i j := by
  by_contra! bad
  obtain ⟨i,hi⟩ := hne
  obtain ⟨u,hu⟩ := (ha i).mp (hsub.1 hi)
  obtain ⟨j,hj,hout⟩ := (ssubset_iff_of_subset hsub.1).mp hsub
  obtain ⟨v,hv⟩ := (ha j).mp hj
  obtain ⟨n,hn⟩ := tour_iff_reaches.mp ht u v
  have reach (k : ℕ) : ∃ l ∈ S, Origin m σ ((σ^[k]) u) l := by
    induction k with
    | zero => exact ⟨i,hi,.here hu⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨l,hl,he⟩ := ih
      cases e : m (σ ((σ^[k]) u)) with
      | none => exact ⟨l,hl,.next he e⟩
      | some r =>
        refine ⟨r,?_,.here e⟩
        by_contra hr
        exact bad l hl r ((ha _).mpr ⟨_,e⟩) hr ⟨_,he,e⟩
  obtain ⟨l,hl,he⟩ := reach n
  rw [hn] at he
  exact hout (he.unique hv ▸ hl)

/-- Links in W force every port predicate preserved along W to be constant. -/
def Spans (A : Finset I) (W : Finset (I × I)) :=
  ∀ P : I → Prop, (∀ e ∈ W, P e.1 ↔ P e.2) → ∀ i ∈ A, ∀ j ∈ A, P i ↔ P j

theorem small_witness (ht : Tour σ) (ha : Active m A) (hne : A.Nonempty) :
    ∃ W : Finset (I × I), W.card ≤ A.card-1 ∧
      (∀ e ∈ W, Link m σ e.1 e.2) ∧ Spans A W := by
  obtain ⟨r,hr⟩ := hne
  have grow (S : Finset I) (hs : S ⊆ A) (hsr : r ∈ S) :
      ∃ W : Finset (I × I), W.card ≤ A.card-S.card ∧
        (∀ e ∈ W, Link m σ e.1 e.2) ∧
        ∀ P : I → Prop, (∀ e ∈ W, P e.1 ↔ P e.2) →
          (∀ i ∈ S, P r ↔ P i) → ∀ i ∈ A, P r ↔ P i := by
    generalize hd : A.card - S.card = n
    induction n using Nat.strong_induction_on generalizing S with
    | h n ih =>
      by_cases eq : S = A
      · subst S
        exact ⟨∅,by simp,by simp,fun _ _ h => h⟩
      have sub := ssubset_of_subset_of_ne hs eq
      obtain ⟨i,hi,j,hj,hn,hij⟩ := crosses ht ha S ⟨r,hsr⟩ sub
      have hc := card_lt_card sub
      have hh := card_insert_of_notMem hn
      obtain ⟨W,hW,hE,hg⟩ := ih (A.card-(insert j S).card) (by omega)
        (insert j S) (insert_subset hj hs) (mem_insert_of_mem hsr) rfl
      refine ⟨insert (i,j) W,(card_insert_le ..).trans (by omega),?_,?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl|h
        · exact hij
        · exact hE e h
      intro P hp hP
      apply hg P (fun e h => hp _ (mem_insert_of_mem h))
      intro l hl
      rcases mem_insert.mp hl with rfl|h
      · exact (hP i hi).trans (hp (i,l) (mem_insert_self ..))
      · exact hP _ h
  obtain ⟨W,hc,he,hg⟩ := grow {r} (singleton_subset_iff.mpr hr) (mem_singleton_self r)
  refine ⟨W,by simpa using hc,he,?_⟩
  intro P hp i hi j hj
  have allP := hg P hp (by simp)
  exact (allP i hi).symm.trans (allP j hj)

theorem pinned_connected {W : Finset (I × I)} (ha : Active m A) (hc : Covered m σ)
    (hw : Spans A W) (he : ∀ e ∈ W, Link m σ e.1 e.2) : Connected m σ := by
  intro S hs shared
  let P := fun i => ∃ u ∈ S, m u = some i
  have eq (x : V) (l : I) (h : m x = some l) : P l ↔ x ∈ S := by
    constructor
    · rintro ⟨u,hu,hm⟩
      by_contra hn
      exact shared u x hu hn ⟨_,hm,h⟩
    · exact fun hx => ⟨x,hx,h⟩
  have atV (x : V) : ∃ l ∈ A, P l ↔ x ∈ S := by
    obtain ⟨l,hl⟩ := hc x
    obtain ⟨u,hu,hu'⟩ := hl.source hs
    exact ⟨l,(ha _).mpr ⟨u,hu⟩,(eq u l hu).trans hu'⟩
  have hp : ∀ e ∈ W, P e.1 ↔ P e.2 := by
    intro e h
    obtain ⟨x,hx,hx'⟩ := he e h
    obtain ⟨u,hu,hu'⟩ := hx.source hs
    exact (eq u _ hu).trans (hu'.trans ((hs x).symm.trans (eq _ _ hx').symm))
  by_cases emp : S = ∅
  · exact .inl emp
  right
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨l,hl,el⟩ := atV x
  apply eq_univ_of_forall
  intro y
  obtain ⟨k,hk,ek⟩ := atV y
  exact ek.mp ((hw P hp l hl k hk).mp (el.mpr hx))

end ATSPCore
