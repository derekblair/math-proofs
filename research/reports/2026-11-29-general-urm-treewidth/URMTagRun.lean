import URMRunTransport

namespace URMForestLift.Reduction.Piece
variable {E V W : Type} [LinearOrder W] {a c : Set E}

def forgetTag (a c : Set E) : Subtype (inputs a : E ⊕ ↥c → Prop) → ↥(a ∪ c)
  | ⟨.inl i,hi⟩ => ⟨i,.inl hi⟩
  | ⟨.inr j,_⟩ => ⟨j.val,.inr j.property⟩

theorem forgetTag_bij (dis : Disjoint a c) : Function.Bijective (forgetTag a c) := by
  constructor
  · rintro ⟨i|i,hi⟩ ⟨j|j,hj⟩ h
    · have eq : i = j := congrArg Subtype.val h
      subst j
      rfl
    · have eq : i = j.val := congrArg Subtype.val h
      exact (Set.disjoint_left.mp dis hi (eq.symm ▸ j.property)).elim
    · have eq : i.val = j := congrArg Subtype.val h
      exact (Set.disjoint_left.mp dis hj (eq ▸ i.property)).elim
    · have raw := congrArg (fun x : ↥(a ∪ c) => x.val) h
      have eq : i = j := Subtype.ext raw
      subst j
      rfl
  · rintro ⟨i,hi⟩
    rcases hi with old|new
    · exact ⟨⟨.inl i,old⟩,rfl⟩
    · exact ⟨⟨.inr ⟨i,new⟩,trivial⟩,rfl⟩

variable {p q : E → V × V} {w : E → W} {s : E → Prop} {u : E ⊕ ↥c → Prop}

def unionData {A : Type} (p q : E → A) (c : Set E) : E ⊕ ↥c → A :=
  Sum.elim p (fun j => q j.val)

theorem tag_run {d : E → V × V} (dis : Disjoint a c) (run : On p w (a ∪ c : Set E) s)
    (eq : ∀ i ∈ a, p i = q i) (outside : ∀ i ∈ c, p i = d i) :
    ∃ u, On (unionData q d c) (unionData w w c) (inputs a) u ∧
      (∀ i ∈ a, u (.inl i) ↔ s i) ∧ (∀ j : ↥c, u (.inr j) ↔ s j.val) := by
  let e := Equiv.ofBijective (forgetTag a c) (forgetTag_bij dis)
  have ends (i : ↥(a ∪ c)) : p i.val = unionData q d c (e.symm i).val := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply]
    rcases j with ⟨i|j,hj⟩
    · exact eq i hj
    · exact outside j.val j.property
  have wt (i : ↥(a ∪ c)) : w i.val = unionData w w c (e.symm i).val := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply]
    rcases j with ⟨i|j,hj⟩ <;> rfl
  obtain ⟨t,good,copy⟩ := run.relabel (q := unionData q d c) (v := unionData w w c) e.symm ends wt
  have get (j : Subtype (inputs a : E ⊕ ↥c → Prop)) : t j.val ↔ s (e j).val := by
    simpa only [Equiv.symm_apply_apply] using copy (e j)
  exact ⟨t,good,fun i hi => get ⟨.inl i,hi⟩,fun j => get ⟨.inr j,trivial⟩⟩

theorem untag_run (dis : Disjoint a c)
    (run : On (unionData q p c) (unionData w w c) (inputs a) u)
    (eq : ∀ i ∈ a, p i = q i) :
    ∃ t, On p w (a ∪ c : Set E) t ∧
      (∀ i ∈ a, t i ↔ u (.inl i)) ∧ (∀ j : ↥c, t j.val ↔ u (.inr j)) := by
  let e := Equiv.ofBijective (forgetTag a c) (forgetTag_bij dis)
  have ends (j : Subtype (inputs a : E ⊕ ↥c → Prop)) :
      unionData q p c j.val = p (e j).val := by
    rcases j with ⟨i|j,hj⟩
    · exact (eq i hj).symm
    · rfl
  have wt (j : Subtype (inputs a : E ⊕ ↥c → Prop)) :
      unionData w w c j.val = w (e j).val := by
    rcases j with ⟨i|j,hj⟩ <;> rfl
  obtain ⟨t,good,copy⟩ := run.relabel (q := p) (v := w) e ends wt
  exact ⟨t,good,fun i hi => copy ⟨.inl i,hi⟩,fun j => copy ⟨.inr j,trivial⟩⟩

end URMForestLift.Reduction.Piece
#print axioms URMForestLift.Reduction.Piece.forgetTag_bij
#print axioms URMForestLift.Reduction.Piece.tag_run
#print axioms URMForestLift.Reduction.Piece.untag_run
