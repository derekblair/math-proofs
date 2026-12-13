import Mathlib
open Function
namespace DirectedPrimePower
def Hamiltonian {V : Type*} (R : V → V → Prop) : Prop :=
  ∃ (n : ℕ) (hn : 2 ≤ n) (e : Fin n ≃ V),
    ∀ i : Fin n, R (e i) (e ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩)

theorem hamiltonian_map {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}
    (e : V ≃ W) (h : ∀ x y, R x y → S (e x) (e y)) :
    Hamiltonian R → Hamiltonian S := by
  rintro ⟨n, hn, f, hf⟩
  exact ⟨n, hn, f.trans e, fun i => h _ _ (hf i)⟩

theorem layer_arc_iff {G V I : Type*} [Group G] [MulAction G V]
    (R : V → V → Prop) (v : I → V)
    (hr : ∀ (g : G) (x y : V), R (g • x) (g • y) ↔ R x y)
    (g h : G) (i j : I) :
    R (g • v i) (h • v j) ↔ R (v i) ((g⁻¹ * h) • v j) := by
  have ht := hr g (v i) ((g⁻¹ * h) • v j)
  simpa [smul_smul] using ht

theorem lift_of_cycle {G V I : Type*} [Group G] [MulAction G V]
    (R : V → V → Prop) (next : I → I) (v : I → V)
    (e : G × I ≃ V) (he : ∀ p, e p = p.1 • v p.2)
    (hr : ∀ (g : G) (x y : V), R (g • x) (g • y) ↔ R x y)
    (hc : Hamiltonian (fun p q : G × I =>
      q.2 = next p.2 ∧ R (v p.2) ((p.1⁻¹ * q.1) • v q.2))) :
    Hamiltonian R := by
  apply hamiltonian_map e _ hc
  intro p q hp
  rw [he, he]
  exact (layer_arc_iff R v hr _ _ _ _).2 hp.2

#print axioms hamiltonian_map
#print axioms layer_arc_iff
#print axioms lift_of_cycle
theorem perm_walk {V : Type*} {R : V → V → Prop}
    (σ : Equiv.Perm V) (h : ∀ x, R x (σ x)) (x : V) (n : ℕ) :
    Relation.ReflTransGen R x ((σ ^ n) x) := by
  induction n with
  | zero => simp; exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.tail (h _)

theorem matching_returns {V : Type*} [Finite V] {R : V → V → Prop}
    (σ : Equiv.Perm V) (h : ∀ x, R x (σ x)) (x : V) :
    Relation.ReflTransGen R (σ x) x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (orderOf_pos σ))
  have hw := perm_walk σ h (σ x) k
  have hp : σ ^ (k + 1) = 1 := by
    change σ ^ k.succ = 1
    rw [← hk]
    exact pow_orderOf_eq_one σ
  have he : (σ ^ k) (σ x) = x := by
    have hh := congrArg (fun p : Equiv.Perm V => p x) hp
    simpa [pow_succ, Equiv.Perm.mul_apply] using hh
  rwa [he] at hw

theorem reverse_each_arc {V : Type*} [Finite V] {R : V → V → Prop}
    (H : ∀ x y, R x y → ∃ σ : Equiv.Perm V, σ x = y ∧ ∀ z, R z (σ z))
    (x y : V) (h : R x y) : Relation.ReflTransGen R y x := by
  obtain ⟨σ, hs, hσ⟩ := H x y h
  simpa [hs] using matching_returns σ hσ x

#print axioms perm_walk
#print axioms matching_returns
#print axioms reverse_each_arc
def matchingPerm {G I : Type*} [Group G] (ν : Equiv.Perm I)
    (s : I → G) : Equiv.Perm (G × I) where
  toFun p := (p.1 * s p.2, ν p.2)
  invFun q := (q.1 * (s (ν.symm q.2))⁻¹, ν.symm q.2)
  left_inv := by rintro ⟨g,i⟩; simp [mul_assoc]
  right_inv := by rintro ⟨g,i⟩; simp [mul_assoc]

def LayerArc {G I : Type*} [Group G] (ν : Equiv.Perm I)
    (S : I → G → Prop) (p q : G × I) : Prop :=
  q.2 = ν p.2 ∧ ∃ s, S p.2 s ∧ q.1 = p.1 * s

theorem layer_arc_matching {G I : Type*} [Group G]
    (ν : Equiv.Perm I) (S : I → G → Prop) (hn : ∀ i, ∃ s, S i s)
    (p q : G × I) (ha : LayerArc ν S p q) :
    ∃ σ : Equiv.Perm (G × I), σ p = q ∧ ∀ z, LayerArc ν S z (σ z) := by
  classical
  obtain ⟨hnext, a, haS, hqa⟩ := ha
  let f : I → G := fun i => if i = p.2 then a else Classical.choose (hn i)
  have hf : ∀ i, S i (f i) := by
    intro i
    by_cases h : i = p.2
    · subst i
      simpa [f] using haS
    · simp [f,h,Classical.choose_spec (hn i)]
  refine ⟨matchingPerm ν f, ?_, ?_⟩
  · apply Prod.ext
    · change p.1 * f p.2 = q.1
      simpa [f] using hqa.symm
    · exact hnext.symm
  · intro z
    exact ⟨rfl, f z.2, hf _, rfl⟩

theorem layer_arcs_return {G I : Type*} [Group G] [Finite G] [Finite I]
    (ν : Equiv.Perm I) (S : I → G → Prop) (hn : ∀ i, ∃ s, S i s)
    (p q : G × I) (ha : LayerArc ν S p q) :
    Relation.ReflTransGen (LayerArc ν S) q p :=
  reverse_each_arc (fun x y h => layer_arc_matching ν S hn x y h) p q ha

#print axioms matchingPerm
#print axioms layer_arc_matching
#print axioms layer_arcs_return
theorem weak_walk_to_directed {V : Type*} {R : V → V → Prop}
    (hrev : ∀ x y, R x y → Relation.ReflTransGen R y x) {x y : V}
    (h : Relation.ReflTransGen (fun a b => R a b ∨ R b a) x y) :
    Relation.ReflTransGen R x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rcases hab with hforward | hback
    · exact ih.tail hforward
    · exact ih.trans (hrev _ _ hback)

theorem weakly_connected_layers_strong {G I : Type*} [Group G] [Finite G] [Finite I]
    (ν : Equiv.Perm I) (S : I → G → Prop) (hn : ∀ i, ∃ s, S i s)
    (hw : ∀ p q : G × I, Relation.ReflTransGen
      (fun a b => LayerArc ν S a b ∨ LayerArc ν S b a) p q) :
    ∀ p q : G × I, Relation.ReflTransGen (LayerArc ν S) p q :=
  fun p q => weak_walk_to_directed (layer_arcs_return ν S hn) (hw p q)

#print axioms weak_walk_to_directed
#print axioms weakly_connected_layers_strong
end DirectedPrimePower
