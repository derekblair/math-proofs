import Init.Omega

namespace TomarMaximalPacket

theorem emptyInteriorDomain
    {I T R : Type}
    (required : I → T → Prop)
    (geometric : R → T → Prop)
    (obstruction : ∀ i, ∃ t, required i t ∧ ∀ r, ¬ geometric r t) :
    ¬ ∃ i, ∀ t, required i t → ∃ r, geometric r t := by
  intro h
  obtain ⟨i, covers⟩ := h
  obtain ⟨t, req, missing⟩ := obstruction i
  obtain ⟨r, witness⟩ := covers t req
  exact missing r witness

theorem tally :
    (699:Nat)+225=924 ∧ 400+106+38=544 ∧ 72^2=5184 := by decide

#print axioms emptyInteriorDomain
#print axioms tally

end TomarMaximalPacket
