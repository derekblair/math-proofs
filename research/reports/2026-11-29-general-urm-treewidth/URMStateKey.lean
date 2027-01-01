import URMSlotLift

namespace URMForestLift.Reduction

/-- Bag labels remain fixed. Private vertices and occurrences have separate names.
The comparison table includes ties and omits inactive bag tokens. -/
@[ext] structure Summary (B A E : Type) where
  active : B → Prop
  covered : B → Prop
  incidence : E → B ⊕ A → Prop
  selected : E → Prop
  le : B ⊕ E → B ⊕ E → Prop

namespace Summary
variable {B A E C I D J R : Type}

def pack [LinearOrder R] (active covered : B → Prop) (p : E → (B ⊕ A) × (B ⊕ A))
    (selected : E → Prop) (rank : B ⊕ E → R) : Summary B A E :=
  let live := Sum.elim active (fun _ : E => True)
  ⟨active, covered, fun i x => (p i).1 = x ∨ (p i).2 = x, selected,
    fun i j => live i ∧ live j ∧ rank i ≤ rank j⟩

theorem pack_eq [LinearOrder R] {T : Type} [LinearOrder T]
    (a d : B → Prop) (p q : E → (B ⊕ A) × (B ⊕ A)) (s : E → Prop)
    (r : B ⊕ E → R) (t : B ⊕ E → T)
    (ends : ∀ i, Same (p i) (q i))
    (order : ∀ i j, Sum.elim a (fun _ => True) i → Sum.elim a (fun _ => True) j →
      (r i ≤ r j ↔ t i ≤ t j)) :
    pack a d p s r = pack a d q s t := by
  refine Summary.ext rfl rfl ?_ rfl ?_
  · funext i x
    change ((p i).1 = x ∨ (p i).2 = x) = _
    rcases ends i with h|h <;> simp [pack,h,or_comm]
  · funext i j
    simp only [pack]
    exact propext (and_congr_right fun hi => and_congr_right fun hj => order i j hi hj)

/-- Pull data back along bijections, leaving the bag untouched. -/
def pull (s : Summary B A E) (f : C ≃ A) (g : I ≃ E) : Summary B C I :=
  ⟨s.active,s.covered,fun i x => s.incidence (g i) (x.map id f),
    fun i => s.selected (g i),fun i j => s.le (i.map id g) (j.map id g)⟩

theorem pull_id (s : Summary B A E) :
    s.pull (Equiv.refl A) (Equiv.refl E) = s := by
  refine Summary.ext rfl rfl ?_ rfl ?_
  · funext i x; cases x <;> rfl
  · funext i j; cases i <;> cases j <;> rfl

theorem pull_pull (s : Summary B A E) (f : C ≃ A) (g : I ≃ E)
    (u : D ≃ C) (v : J ≃ I) :
    (s.pull f g).pull u v = s.pull (u.trans f) (v.trans g) := by
  refine Summary.ext rfl rfl ?_ rfl ?_
  · funext i x; cases x <;> rfl
  · funext i j; cases i <;> cases j <;> rfl

def orbit (s : Summary B A E) (n m : ℕ) : Set (Summary B (Fin n) (Fin m)) :=
  {t | ∃ (f : Fin n ≃ A) (g : Fin m ≃ E), s.pull f g = t}

theorem orbit_pull (s : Summary B A E) (f : C ≃ A) (g : I ≃ E) (n m : ℕ) :
    (s.pull f g).orbit n m = s.orbit n m := by
  apply Set.ext; intro t
  constructor
  · rintro ⟨u,v,rfl⟩
    exact ⟨u.trans f,v.trans g,(pull_pull ..).symm⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨u.trans f.symm,v.trans g.symm,by simp [pull_pull,Equiv.trans_assoc]⟩

variable {n m : ℕ}

/-- A logical representative, using the same choice on equal sets. -/
noncomputable def key (s : Summary B A E) (f : Fin n ≃ A) (g : Fin m ≃ E) :=
  Classical.choose (show (s.orbit n m).Nonempty from ⟨_,f,g,rfl⟩)

theorem key_mem (s : Summary B A E) (f : Fin n ≃ A) (g : Fin m ≃ E) :
    s.key f g ∈ s.orbit n m :=
  Classical.choose_spec (show (s.orbit n m).Nonempty from ⟨_,f,g,rfl⟩)

theorem key_eq (s : Summary B A E) (t : Summary B C I)
    (f : Fin n ≃ A) (g : Fin m ≃ E) (u : Fin n ≃ C) (v : Fin m ≃ I) :
    s.key f g = t.key u v ↔ ∃ (a : C ≃ A) (b : I ≃ E), s.pull a b = t := by
  constructor
  · intro h
    have ht := t.key_mem u v
    rw [← h] at ht
    obtain ⟨i,j,hij⟩ := ht
    obtain ⟨k,l,hkl⟩ := s.key_mem f g
    refine ⟨i.symm.trans k,j.symm.trans l,?_⟩
    rw [← pull_pull,hkl,← hij,pull_pull]
    simp [pull_id]
  · rintro ⟨a,b,rfl⟩
    have chooseSame (X Y : Set (Summary B (Fin n) (Fin m))) (hx : X.Nonempty)
        (hy : Y.Nonempty) (e : X = Y) : Classical.choose hx = Classical.choose hy := by
      subst Y; rfl
    exact chooseSame _ _ _ _ (orbit_pull s a b n m).symm

end Summary
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Summary.pack_eq
#print axioms URMForestLift.Reduction.Summary.pull_id
#print axioms URMForestLift.Reduction.Summary.pull_pull
#print axioms URMForestLift.Reduction.Summary.orbit_pull
#print axioms URMForestLift.Reduction.Summary.key_mem
#print axioms URMForestLift.Reduction.Summary.key_eq
