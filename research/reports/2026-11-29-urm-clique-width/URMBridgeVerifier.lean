import Mathlib

namespace URMBridgeVerifier

variable {V : Type*} [DecidableEq V]

theorem even_of_closed (m : V → V) (hi : Function.Involutive m)
    (hn : ∀ v, m v ≠ v) (s : Finset V) (hs : ∀ v ∈ s, m v ∈ s) :
    Even s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s = ∅
    · simp [he]
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hmu := hs u hu
    have hmue : m u ∈ s.erase u := Finset.mem_erase.mpr ⟨hn u, hmu⟩
    let t := (s.erase u).erase (m u)
    have ht : t ⊂ s := Finset.ssubset_of_subset_of_ssubset
      (Finset.erase_subset _ _) (Finset.erase_ssubset hu)
    have htc : ∀ v ∈ t, m v ∈ t := by
      intro v hv
      obtain ⟨hvm, hvu, hvs⟩ : v ≠ m u ∧ v ≠ u ∧ v ∈ s := by
        simpa [t, Finset.mem_erase] using hv
      have h1 : m v ≠ m u := fun h => hvu (hi.injective h)
      have h2 : m v ≠ u := by
        intro h
        apply hvm
        rw [← h, hi]
      exact Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, hs v hvs⟩⟩
    have het := ih t ht htc
    have hcard := Finset.card_erase_add_one hmue
    have hcard' := Finset.card_erase_add_one hu
    change t.card + 1 = (s.erase u).card at hcard
    obtain ⟨k, hk⟩ := het
    refine ⟨k+1, ?_⟩
    omega

def Disagrees (m n : V → V) (x : V) : Prop := m x ≠ n x

omit [DecidableEq V] in theorem closed_disagrees {m n : V → V} (hm : Function.Involutive m)
    (hn : Function.Involutive n) {x : V} (hx : Disagrees m n x) :
    Disagrees m n (m x) ∧ Disagrees m n (n x) := by
  constructor
  · intro h
    apply hx
    have h' := congrArg n h
    rw [hm x, hn (m x)] at h'
    exact h'.symm
  · intro h
    apply hx
    have h' := congrArg m h
    rw [hm (n x), hn x] at h'
    exact h'.symm

/-- The disagreement graph of two perfect matchings has no cut crossed
by a unique edge of the first matching. A cut is given by its finite
inside set, with every member in the disagreement set. -/
theorem no_lone_disagreement_cut {G : V → V → Prop} {m n : V → V}
    (hm : Function.Involutive m) (hn : Function.Involutive n)
    (hmne : ∀ v, m v ≠ v) (hnne : ∀ v, n v ≠ v)
    (hme : ∀ v, G v (m v)) (hne : ∀ v, G v (n v))
    (s : Finset V) (hs : ∀ v ∈ s, Disagrees m n v)
    {u : V} (hu : u ∈ s) (hmu : m u ∉ s)
    (lone : ∀ x ∈ s, ∀ y, y ∉ s → Disagrees m n y →
      G x y → x = u ∧ y = m u) : False := by
  have hmclose : ∀ x ∈ s.erase u, m x ∈ s.erase u := by
    intro x hx
    obtain ⟨hxu, hxs⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro he
      exact hmu (show m u ∈ s by rw [← he, hm]; exact hxs)
    · by_contra hout
      exact hxu (lone x hxs (m x) hout (closed_disagrees hm hn (hs x hxs)).1 (hme x)).1
  have hnclose : ∀ x ∈ s, n x ∈ s := by
    intro x hx
    by_contra hout
    obtain ⟨hxu, he⟩ := lone x hx (n x) hout (closed_disagrees hm hn (hs x hx)).2 (hne x)
    exact hs x hx (by rw [hxu]; simpa [hxu] using he.symm)
  obtain ⟨i, hi⟩ := even_of_closed m hm hmne (s.erase u) hmclose
  obtain ⟨j, hj⟩ := even_of_closed n hn hnne s hnclose
  have hc := Finset.card_erase_add_one hu
  omega

#print axioms no_lone_disagreement_cut

open Relation

def Without (G : V → V → Prop) (u v x y : V) :=
  G x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))

theorem disagreement_replacement_path [Fintype V] {G : V → V → Prop}
    {m n : V → V} (hm : Function.Involutive m) (hn : Function.Involutive n)
    (hmne : ∀ v, m v ≠ v) (hnne : ∀ v, n v ≠ v)
    (hme : ∀ v, G v (m v)) (hne : ∀ v, G v (n v))
    {u : V} (hu : Disagrees m n u) :
    ReflTransGen (fun x y => Disagrees m n x ∧ Disagrees m n y ∧
      Without G u (m u) x y) u (m u) := by
  classical
  let R := fun x y => Disagrees m n x ∧ Disagrees m n y ∧ Without G u (m u) x y
  change ReflTransGen R u (m u)
  by_contra h
  let s := Finset.univ.filter (fun x => Disagrees m n x ∧ ReflTransGen R u x)
  have hs : ∀ x ∈ s, Disagrees m n x := fun x hx => (Finset.mem_filter.mp hx).2.1
  have hsu : u ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, .refl⟩
  have hout : m u ∉ s := fun hx => h (Finset.mem_filter.mp hx).2.2
  apply no_lone_disagreement_cut hm hn hmne hnne hme hne s hs hsu hout
  intro x hx y hy hdy hxy
  by_contra hnot
  have hno : ¬ ((x = u ∧ y = m u) ∨ (x = m u ∧ y = u)) := by
    rintro (h₁ | h₂)
    · exact hnot h₁
    · exact hout (h₂.1 ▸ hx)
  have hyreach : ReflTransGen R u y :=
    (Finset.mem_filter.mp hx).2.2.tail ⟨hs x hx, hdy, hxy, hno⟩
  exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdy, hyreach⟩)

/-- Successful verification of each matching edge as a bridge in the graph
of surviving ranks implies uniqueness among all perfect matchings. -/
theorem unique_of_ranked_bridges [Fintype V] {G : V → V → Prop}
    {m n : V → V} (hm : Function.Involutive m) (hn : Function.Involutive n)
    (hmne : ∀ v, m v ≠ v) (hnne : ∀ v, n v ≠ v)
    (hme : ∀ v, G v (m v)) (hne : ∀ v, G v (n v)) (rank : V → ℕ)
    (bridges : ∀ u, ¬ ReflTransGen (fun x y =>
      rank u ≤ rank x ∧ rank u ≤ rank y ∧ Without G u (m u) x y) u (m u)) :
    m = n := by
  classical
  by_contra h
  have hex : ∃ u, Disagrees m n u := by
    by_contra hh
    apply h
    funext u
    by_contra hu
    exact hh ⟨u, hu⟩
  have bounds : ∃ k, ∃ u, Disagrees m n u ∧ rank u = k := by
    obtain ⟨u, hu⟩ := hex
    exact ⟨rank u, u, hu, rfl⟩
  obtain ⟨u, hu, hru⟩ := Nat.find_spec bounds
  have hlow : ∀ x, Disagrees m n x → rank u ≤ rank x := by
    intro x hx
    rw [hru]
    exact Nat.find_min' bounds ⟨x, hx, rfl⟩
  apply bridges u
  have lift : ∀ {x y}, ReflTransGen (fun x y => Disagrees m n x ∧
      Disagrees m n y ∧ Without G u (m u) x y) x y →
      ReflTransGen (fun x y => rank u ≤ rank x ∧ rank u ≤ rank y ∧
        Without G u (m u) x y) x y := by
    intro x y hp
    induction hp with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ⟨hlow _ e.1, hlow _ e.2.1, e.2.2⟩
  exact lift (disagreement_replacement_path hm hn hmne hnne hme hne hu)

#print axioms closed_disagrees
#print axioms disagreement_replacement_path
#print axioms unique_of_ranked_bridges

/-- Direct soundness of the hereditary cut sentence on the active universe. -/
theorem hereditary_sound [Fintype V] {G : V → V → Prop} {m n : V → V}
    (hm : Function.Involutive m) (hn : Function.Involutive n)
    (hmne : ∀ v, m v ≠ v) (hnne : ∀ v, n v ≠ v)
    (hme : ∀ v, G v (m v)) (hne : ∀ v, G v (n v))
    (test : ∀ X : Set V, X.Nonempty → (∀ x ∈ X, m x ∈ X) →
      ∃ Y : Set V, Y ⊆ X ∧ ∃ u ∈ Y, m u ∉ Y ∧
        ∀ x ∈ Y, ∀ y ∉ Y, y ∈ X → G x y → x = u ∧ y = m u) :
    m = n := by
  classical
  funext v
  by_contra hv
  obtain ⟨Y, sub, u, hu, hout, lone⟩ := test {x | Disagrees m n x}
    ⟨v, hv⟩ (fun _ hx => (closed_disagrees hm hn hx).1)
  apply no_lone_disagreement_cut hm hn hmne hnne hme hne Y.toFinset
    (fun _ hx => sub (Set.mem_toFinset.mp hx)) (u := u)
    (Set.mem_toFinset.mpr hu) (fun h => hout (Set.mem_toFinset.mp h))
  exact fun x hx y hy => lone x (Set.mem_toFinset.mp hx) y
    (fun h => hy (Set.mem_toFinset.mpr h))

#print axioms hereditary_sound

end URMBridgeVerifier
