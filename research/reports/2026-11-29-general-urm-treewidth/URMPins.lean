import URMAlignment
import URMFiniteKey

namespace URMForestLift.Reduction.Summary
variable {B A E : Type} [Fintype B] [Fintype E] {n m : ℕ}

def visible (a : B → Prop) : B ⊕ E → Prop := Sum.elim a (fun _ => True)

/-- Equality of keys recovers incidence up to orientation and a single
embedding on the entire hidden rational line, also for repeated pins. -/
theorem recoverPins (a d a' d' : B → Prop)
    (p q : E → (B ⊕ A) × (B ⊕ A)) (s u : E → Prop)
    (r t : B ⊕ E → ℚ) (v : Fin n ≃ A) (w : Fin m ≃ E)
    (h : (pack a d p s r).key v w = (pack a' d' q u t).key v w) :
    a = a' ∧ d = d' ∧ ∃ (f : Equiv.Perm A) (g : Equiv.Perm E) (F : ℚ ↪o ℚ),
      (∀ i, s (g i) ↔ u i) ∧
      (∀ i x, ((p (g i)).1 = x.map id f ∨ (p (g i)).2 = x.map id f) ↔
        ((q i).1 = x ∨ (q i).2 = x)) ∧
      ∀ i, visible a' i → F (r (i.map id g)) = t i := by
  classical
  obtain ⟨f,g,hfg⟩ := (key_eq _ _ _ _ _ _).mp h
  obtain ⟨ha,hd,hp,hs,hr⟩ := Summary.ext_iff.mp hfg
  change a = a' at ha
  subst a'
  have vis (i : B ⊕ E) : visible a (i.map id g) ↔ visible a i := by
    cases i <;> rfl
  have cmp (i j : {i : B ⊕ E // visible a i}) :
      r (i.val.map id g) ≤ r (j.val.map id g) ↔ t i.val ≤ t j.val := by
    have e := congrFun (congrFun hr i.val) j.val
    change (visible a (i.val.map id g) ∧ visible a (j.val.map id g) ∧
      r (i.val.map id g) ≤ r (j.val.map id g)) =
      (visible a i.val ∧ visible a j.val ∧ t i.val ≤ t j.val) at e
    simpa only [vis,i.property,j.property,true_and,eq_iff_iff] using e
  obtain ⟨F,hF⟩ := Piece.align _ _ cmp
  exact ⟨rfl,hd,f,g,F,fun i => iff_of_eq (congrFun hs i),
    fun i x => iff_of_eq (congrFun (congrFun hp i) x),fun i hi => hF ⟨i,hi⟩⟩

end URMForestLift.Reduction.Summary
#print axioms URMForestLift.Reduction.Summary.recoverPins
