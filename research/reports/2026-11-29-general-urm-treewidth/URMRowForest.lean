import URMCanonical

namespace URMForestLift.Reduction

/-- Reflect acyclicity along injective occurrence names. Identifying
vertices is harmless in this direction. -/
theorem reflectForest {E F V U : Type} {p : E → V × V} {q : F → U × U}
    {f : E → F} {g : V → U} {a : F → Prop}
    (h : Acyclic q a) (inj : Function.Injective f) (live : ∀ i, a (f i))
    (ends : ∀ i, Same ((p i).map g g) (q (f i))) :
    Acyclic p (fun _ => True) := by
  intro i _ path
  have walk : Path q (fun e => a e ∧ e ≠ f i)
      ((p i).map g g).1 ((p i).map g g).2 :=
    transport g (fun j hj => mappedEdge ends j ⟨live j,fun eq => hj.2 (inj eq)⟩) path
  apply h (f i) (live i)
  rcases ends i with e|e <;> rw [e] at walk
  · exact walk
  · exact reversePath walk

namespace Summary.Bits
variable {b n m : ℕ}

/-- Equality of the Boolean incidence sets is enough, including at a
loop. The ordering used to encode each pair need not be preserved. -/
theorem same_of_incidence {V : Type} (p q : V × V)
    (h : ∀ x, (p.1 = x ∨ p.2 = x) ↔ (q.1 = x ∨ q.2 = x)) : Same p q := by
  have a := (h p.1).mp (.inl rfl)
  have b := (h p.2).mp (.inr rfl)
  have c := (h q.1).mpr (.inl rfl)
  have d := (h q.2).mpr (.inr rfl)
  simp only [Same,Prod.ext_iff,Prod.swap]
  grind

theorem forest_agrees (s t : Row b n m)
    (f : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin m))
    (eq : agrees (decode s) (decode t) f g)
    (hs : Acyclic s.2.2.1 (fun _ => True)) : Acyclic t.2.2.1 (fun _ => True) := by
  let a : Vertex b n → Vertex b n := Sum.map id f
  have sur : Function.Surjective a := by
    rintro (x|x)
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr (f.symm x),by simp [a]⟩
  have inj : Function.Injective a := by
    rintro (x|x) (y|y) h <;> simp [a] at h ⊢ <;> assumption
  refine reflectForest (g := a) hs g.injective (fun _ => trivial) ?_
  intro i
  apply same_of_incidence
  intro y
  obtain ⟨x,rfl⟩ := sur y
  change (a (t.2.2.1 i).1 = a x ∨ a (t.2.2.1 i).2 = a x) ↔ _
  rw [inj.eq_iff,inj.eq_iff]
  exact (decide_eq_decide.mp (eq.2.2.1 i x)).symm

end Summary.Bits

theorem Output.row_forest {E V : Type} [LinearOrder E] [LinearOrder V]
    (B : Finset V) (t : Tree E V) : Acyclic (Output.endpoints B t) (fun _ => True) :=
  reflectForest (q := t.ends) (g := Output.unpack B t) (a := fun i => i ∈ t.edges)
    t.bridge (t.edges.orderEmbOfFin rfl).injective (t.edges.orderEmbOfFin_mem rfl)
    (fun i => Or.inl (Output.endpoints_spec B t i))

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.reflectForest
#print axioms URMForestLift.Reduction.Summary.Bits.same_of_incidence
#print axioms URMForestLift.Reduction.Summary.Bits.forest_agrees
#print axioms URMForestLift.Reduction.Output.row_forest
