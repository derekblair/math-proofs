import MathProofs.PolyspacePoset.Paths

/-! Endpoints and gates without a preselected core word. One copy of
an endpoint in the list denotes one occurrence, including repetitions
in squares. An empty lower set gives zero. An empty upper set gives
the constant one and never increments a prefix exponent. -/

namespace PolyspacePoset.Volume

open Finset

inductive Endpoint (α : Type)
  | lo (L : Finset α)
  | hi (U : Finset α)

structure Gate (α : Type) where
  U : Finset α
  L : Finset α
  want : Bool

structure Form (α : Type) where
  coeff : ℤ
  factors : List (Endpoint α)
  tests : List (Gate α)

variable {α : Type} [DecidableEq α]

def nonzero : Endpoint α → Bool
  | .lo L => decide (L ≠ ∅)
  | .hi _ => true

def reached (S : Finset α) : Endpoint α → Bool
  | .lo L => decide (L ⊆ S)
  | .hi U => decide (¬ Disjoint U S)

def prefixCount (t : Form α) (S : Finset α) :=
  (t.factors.filter (reached S)).length

def degree (t : Form α) (S : Finset α) := S.card + prefixCount t S

theorem reached_mono {S T : Finset α} (h : S ⊆ T) (e : Endpoint α) :
    reached S e = true → reached T e = true := by
  cases e with
  | lo L => simp only [reached,decide_eq_true_eq]; exact fun g => g.trans h
  | hi U => simp only [reached,decide_eq_true_eq]; exact fun g d => g (d.mono_right h)

theorem starting_degree (t : Form α) (h : t.factors.all nonzero = true) :
    degree t ∅ = 0 := by
  have e : t.factors.filter (reached ∅) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    obtain ⟨m,r⟩ := List.mem_filter.mp hb
    have nz := List.all_eq_true.mp h b m
    cases b <;> simp [reached,nonzero] at nz r
    contradiction
  simp [degree,prefixCount,e]

def firstTest (S : Finset α) (z : α) (g : Gate α) : Bool :=
  if z ∈ g.U ∧ Disjoint g.U S then decide (g.L ⊆ S) == g.want else true

def defaultTest (g : Gate α) : Bool := if g.U = ∅ then g.want else true

def enabled (t : Form α) : Bool :=
  t.factors.all nonzero && t.tests.all defaultTest

def passes (t : Form α) (S : Finset α) : List α → Bool
  | [] => true
  | z :: zs => t.tests.all (firstTest S z) && passes t (insert z S) zs

theorem passes_iff (t : Form α) (S : Finset α) (w : List α) :
    passes t S w = true ↔ ∀ u z v, w = u ++ z :: v →
      ∀ g ∈ t.tests, firstTest (S ∪ u.toFinset) z g = true := by
  induction w generalizing S with
  | nil => simp [passes]
  | cons x w ih =>
    rw [passes,Bool.and_eq_true,List.all_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ u z v e
      cases u with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        simpa using a
      | cons y u =>
        obtain ⟨rfl,h⟩ := List.cons.inj e
        simpa only [List.toFinset_cons,union_insert,insert_union] using b u z v h
    · intro h
      refine ⟨by simpa using h [] x w rfl,?_⟩
      intro u z v e
      simpa only [List.toFinset_cons,union_insert,insert_union] using
        h (x::u) z v (by rw [e]; rfl)

theorem first_in {U : Finset α} {w : List α} (h : ¬ Disjoint U w.toFinset) :
    ∃ u z v, w = u ++ z :: v ∧ z ∈ U ∧ Disjoint U u.toFinset := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    by_cases hx : x ∈ U
    · exact ⟨[],x,w,rfl,hx,by simp⟩
    rw [List.toFinset_cons,disjoint_insert_right] at h
    obtain ⟨u,z,v,rfl,hz,d⟩ := ih (fun e => h ⟨hx,e⟩)
    exact ⟨x::u,z,v,rfl,hz,by rw [List.toFinset_cons,disjoint_insert_right]; exact ⟨hx,d⟩⟩

/-- Every requested sign is checked once, even if an upper and
a lower witness coincide. -/
theorem gate_equivalence (t : Form α) (w : List α) (f : α → ℚ)
    (ord : w.Pairwise (fun x y => f x < f y))
    (bounds : ∀ x ∈ w, 0 < f x ∧ f x < 1)
    (support : ∀ g ∈ t.tests, g.U ⊆ w.toFinset ∧ g.L ⊆ w.toFinset) :
    (enabled t && passes t ∅ w) = true ↔ t.factors.all nonzero = true ∧
      ∀ g ∈ t.tests, decide (lower f g.L < upper f g.U) = g.want := by
  simp only [enabled,Bool.and_eq_true,List.all_eq_true,passes_iff,empty_union]
  have miss (g) (hg : g ∈ t.tests) (u : g.U = ∅) : lower f g.L < upper f g.U :=
    missing_bound (by norm_num)
      (fun x hx => (bounds x (List.mem_toFinset.mp ((support g hg).2 hx))).2)
      (fun x hx => (bounds x (List.mem_toFinset.mp ((support g hg).1 hx))).1) (.inl u)
  have gate (g) (hg : g ∈ t.tests) (u : List α) z v (e : w = u ++ z :: v)
      (hz : z ∈ g.U) (d : Disjoint g.U u.toFinset) :
      lower f g.L < upper f g.U ↔ g.L ⊆ u.toFinset := by
    subst w
    exact strict_gate ord (bounds z (by simp)) (support g hg).1 (support g hg).2 hz d
  constructor
  · rintro ⟨⟨nz,a⟩,b⟩
    refine ⟨nz,?_⟩
    intro g hg
    by_cases h : g.U = ∅
    · have e := a g hg
      simp [defaultTest,h] at e
      simp [miss g hg h,e]
    have nd : ¬ Disjoint g.U w.toFinset := by
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
      exact fun d => disjoint_left.mp d hx ((support g hg).1 hx)
    obtain ⟨u,z,v,e,hz,d⟩ := first_in nd
    simpa [firstTest,hz,d,gate g hg u z v e hz d] using b u z v e g hg
  · rintro ⟨nz,h⟩
    refine ⟨⟨nz,?_⟩,?_⟩
    · intro g hg
      unfold defaultTest
      split
      next hu => simpa [miss g hg hu] using (h g hg).symm
      · rfl
    · intro u z v e g hg
      unfold firstTest
      split
      next ht => simpa [gate g hg u z v e ht.1 ht.2] using h g hg
      · rfl

end PolyspacePoset.Volume
