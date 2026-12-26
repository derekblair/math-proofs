import URMIncUnique

namespace URMForestLift.Reduction.Incidence
open Finset
variable {U V Y E I W : Type}

theorem reverse_same {a b : U × U} (h : Same a b) : Same b a := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem chain_same {a b c : U × U} (h : Same a b) (k : Same b c) : Same a c := by
  rcases k with rfl|rfl
  · exact h
  · rcases h with e|e
    · exact .inr e
    · exact .inl e

theorem map_same {a b : U × U} (h : Same a b) (f : U → V) :
    Same (a.map f f) (b.map f f) := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem by_names (P : V → Y → Prop) (left : ∀ x, ∃ y, P x y)
    (right : ∀ y, ∃ x, P x y) (one : ∀ x y z, P x y → P x z → y = z)
    (two : ∀ x y z, P x z → P y z → x = y) : ∃ e : V ≃ Y, ∀ x, P x (e x) := by
  choose f hf using left
  have inj : Function.Injective f := by
    intro x y eq
    exact two x y (f y) (eq ▸ hf x) (hf y)
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := right y
    exact ⟨x,one x _ _ (hf x) hx⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

variable {g : Tree E V} {h : Tree I Y} {f : V → U} {k : Y → U} {w : E → W} {z : I → W}

theorem edge_names (inj : Function.Injective f) (inj' : Function.Injective k)
    (eq : whole g w f = whole h z k) :
    ∃ e : ↥g.edges ≃ ↥h.edges, ∀ i,
      Same ((g.ends i.val).map f f) ((h.ends (e i).val).map k k) ∧ w i.val = z (e i).val := by
  apply by_names (fun (i : ↥g.edges) (j : ↥h.edges) =>
    Same ((g.ends i.val).map f f) ((h.ends j.val).map k k) ∧ w i.val = z j.val)
  · intro i
    have hit : whole g w f (f (g.ends i.val).1) (f (g.ends i.val).2) (w i.val) :=
      ⟨_,i.property,rfl,.inl rfl⟩
    rw [eq] at hit
    obtain ⟨j,hj,e,p⟩ := hit
    exact ⟨⟨j,hj⟩,reverse_same p,e.symm⟩
  · intro j
    have hit : whole h z k (k (h.ends j.val).1) (k (h.ends j.val).2) (z j.val) :=
      ⟨_,j.property,rfl,.inl rfl⟩
    rw [← eq] at hit
    obtain ⟨i,hi,e,p⟩ := hit
    exact ⟨⟨i,hi⟩,p,e⟩
  · intro i j l a b
    exact Subtype.ext (unique_pair inj' j.property l.property
      (u := f (g.ends i.val).1) (v := f (g.ends i.val).2) (reverse_same a.1) (reverse_same b.1))
  · intro i j l a b
    exact Subtype.ext (unique_pair inj i.property j.property
      (u := k (h.ends l.val).1) (v := k (h.ends l.val).2) a.1 b.1)

theorem private_names [LinearOrder V] [LinearOrder Y] {D : Finset V} {A : Finset Y}
    (inj : Function.Injective f) (inj' : Function.Injective k)
    (eq : names g f = names h k) (slots : ∀ v y, f v = k y → (v ∈ D ↔ y ∈ A)) :
    ∃ e : ↥(g.vertices \ D) ≃ ↥(h.vertices \ A), ∀ i, f i.val = k (e i).val := by
  apply by_names (fun (i : ↥(g.vertices \ D)) (j : ↥(h.vertices \ A)) => f i.val = k j.val)
  · intro i
    obtain ⟨hi,off⟩ := mem_sdiff.mp i.property
    have hit : names g f (f i.val) := ⟨_,hi,rfl⟩
    rw [eq] at hit
    obtain ⟨y,hy,e⟩ := hit
    exact ⟨⟨y,mem_sdiff.mpr ⟨hy,fun a => off ((slots _ _ e.symm).mpr a)⟩⟩,e.symm⟩
  · intro j
    obtain ⟨hj,off⟩ := mem_sdiff.mp j.property
    have hit : names h k (k j.val) := ⟨_,hj,rfl⟩
    rw [← eq] at hit
    obtain ⟨v,hv,e⟩ := hit
    exact ⟨⟨v,mem_sdiff.mpr ⟨hv,fun a => off ((slots _ _ e).mp a)⟩⟩,e⟩
  · exact fun _ _ _ a b => Subtype.ext (inj' (a.symm.trans b))
  · exact fun _ _ _ a b => Subtype.ext (inj (a.trans b.symm))

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.reverse_same
#print axioms URMForestLift.Reduction.Incidence.chain_same
#print axioms URMForestLift.Reduction.Incidence.map_same
#print axioms URMForestLift.Reduction.Incidence.by_names
#print axioms URMForestLift.Reduction.Incidence.edge_names
#print axioms URMForestLift.Reduction.Incidence.private_names
