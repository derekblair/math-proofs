import Mathlib

set_option linter.deprecated false
namespace URMHubThreshold
open Relation

variable {V W : Type*} [LinearOrder W]

/-- Capacity of an unchosen edge is the lesser rank of its two endpoints. -/
def LiveEdge (G : V → V → Prop) (rank : V → W) (t : W) (x y : V) :=
  G x y ∧ t ≤ min (rank x) (rank y)

theorem hubRoute {G : V → V → Prop} (hG : Symmetric G) {rank : V → W}
    {t : W} {U : Set V} {w : V} (hw : t ≤ rank w)
    (hwU : ∀ x ∈ U, G x w) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (hxr : t ≤ rank x) (hyr : t ≤ rank y) :
    ReflTransGen (LiveEdge G rank t) x y := by
  exact (ReflTransGen.single ⟨hwU x hx, le_min hxr hw⟩).tail
    ⟨hG (hwU y hy), le_min hw hyr⟩

/-- A complete cross join has a live edge exactly when both side maxima
survive. This includes a proof that each chosen maximizing representative
is a legal endpoint at the queried threshold. -/
theorem joinLive_iff_of_max {G : V → V → Prop} {rank : V → W} {t : W}
    {A B : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hmaxA : ∀ x ∈ A, rank x ≤ rank a) (hmaxB : ∀ x ∈ B, rank x ≤ rank b)
    (hjoin : ∀ x ∈ A, ∀ y ∈ B, G x y) :
    (∃ x ∈ A, ∃ y ∈ B, LiveEdge G rank t x y) ↔
      LiveEdge G rank t a b := by
  constructor
  · rintro ⟨x,hx,y,hy,_,ht⟩
    exact ⟨hjoin a ha b hb, le_min
      ((le_min_iff.mp ht).1.trans (hmaxA x hx))
      ((le_min_iff.mp ht).2.trans (hmaxB y hy))⟩
  · intro h
    exact ⟨a,ha,b,hb,h⟩

theorem joinLive_iff_finite {G : V → V → Prop} {rank : V → W} {t : W}
    {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hjoin : ∀ x ∈ A, ∀ y ∈ B, G x y) :
    (∃ x ∈ A, ∃ y ∈ B, LiveEdge G rank t x y) ↔
      t ≤ min ((A.image rank).max' (ha.image rank)) ((B.image rank).max' (hb.image rank)) := by
  classical
  obtain ⟨a,haa, har⟩ := Finset.mem_image.mp (Finset.max'_mem (A.image rank) (ha.image rank))
  obtain ⟨b,hbb, hbr⟩ := Finset.mem_image.mp (Finset.max'_mem (B.image rank) (hb.image rank))
  have am : ∀ x ∈ A, rank x ≤ rank a := by
    intro x hx
    rw [har]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  have bm : ∀ x ∈ B, rank x ≤ rank b := by
    intro x hx
    rw [hbr]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  change (∃ x ∈ (↑A : Set V), ∃ y ∈ (↑B : Set V), LiveEdge G rank t x y) ↔ _
  refine (joinLive_iff_of_max (G := G) (rank := rank) (A := (↑A : Set V)) (B := (↑B : Set V)) (t := t) haa hbb am bm hjoin).trans ?_
  simp [LiveEdge, har, hbr, hjoin a haa b hbb]

/-- Lift a compressed path whose nodes represent nonempty, internally
connected profiles. Each abstract step has a concrete witness crossing.
Vertices may occur in multiple profiles. -/
theorem routeProfiles {I : Type*} {R : V → V → Prop} {Q : I → I → Prop}
    (P : I → Set V)
    (inside : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, ReflTransGen R x y)
    (cross : ∀ {i j}, Q i j → ∃ x ∈ P i, ∃ y ∈ P j, ReflTransGen R x y)
    {i j : I} (path : ReflTransGen Q i j) :
    ∀ x ∈ P i, ∀ y ∈ P j, ReflTransGen R x y := by
  induction path with
  | refl => exact inside _
  | tail _ h ij =>
    intro x hx y hy
    obtain ⟨a,ha,b,hb,hab⟩ := cross h
    exact ((ij x hx a ha).trans hab).trans (inside _ b hb y hy)

#print axioms hubRoute
#print axioms joinLive_iff_finite
#print axioms routeProfiles

private theorem mapPath {A B : Type*} {E : A → A → Prop} {F : B → B → Prop}
      (f : A → B) (step : ∀ u v, E u v → ReflTransGen F (f u) (f v))
      {u v} (path : ReflTransGen E u v) : ReflTransGen F (f u) (f v) := by
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (step _ _ h)

/-- A local simulation criterion for threshold equivalence. R and Q can
already incorporate a lexicographic cutoff and common edge deletions.
The two edge simulations are obligations of a particular construction. -/
theorem connectivity_iff {I : Type*} {R : V → V → Prop} {Q : I → I → Prop}
    (inc : V → I) (rep : I → V) (back : Function.LeftInverse rep inc)
    (lift : ∀ x y, R x y → ReflTransGen Q (inc x) (inc y))
    (expand : ∀ i j, Q i j → ReflTransGen R (rep i) (rep j))
    (x y : V) : ReflTransGen R x y ↔ ReflTransGen Q (inc x) (inc y) := by
  refine ⟨mapPath inc lift, fun h => ?_⟩
  simpa only [back x, back y] using mapPath rep expand h

#print axioms connectivity_iff
end URMHubThreshold
