import URMCodeAdmission

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {b n k m j q d : ℕ} {E : Type} [Fintype E] (a : Fin b → Bool) (f : Fin q ≃ E)

theorem pinDigits_injective {I : Type} [Fintype I] (room : Fintype.card I < 2^d) :
    Function.Injective (pinDigits (I := I) d) := by
  intro c e eq
  funext i
  apply Fin.ext
  have same := congrArg (number d) (congrFun eq i)
  simp only [pinDigits,number_digits _ _ (code_fit room c i),
    number_digits _ _ (code_fit room e i)] at same
  exact same

/-- Any passing word vector names exactly one admitted code on the
live wires. There is no constraint on the inactive padding. -/
theorem accepted_iff (size : b+q < 2^d) (A : Finset (Code (Pins a E)))
    (z : Fin (b+q) → Bus d) (ok : Bool)
    (fixed : ok = true → (paddedDensity a z).value = true)
    (spec : ∀ c, pinBus a f z = pinDigits d c → (ok = true ↔ c ∈ A)) :
    ok = true ↔ ∃! c : ↥A, pinBus a f z = pinDigits d c.val := by
  constructor
  · intro h
    let c := fromWords a f z (paddedDensity_range a f size z (fixed h))
    have eq : pinBus a f z = pinDigits d c := by
      funext i
      exact (recover_word (pinBus a f z i)).symm
    refine ⟨⟨c,(spec c eq).mp h⟩,eq,?_⟩
    intro e he
    exact Subtype.ext (pinDigits_injective (pin_capacity a f size) (he.symm.trans eq))
  · rintro ⟨c,hc,_⟩
    exact (spec c.val hc).mpr c.property

variable (s : Row b n m) (t : Row b k j)

theorem insert_accepted (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) :
    (insertTest s z).value = true ↔ ∃! c : ↥(Introduce.cells s),
      pinBus s.1 (insertion m) z = pinDigits (slotDepth b b (m+1)) c.val := by
  refine accepted_iff s.1 (insertion m) (fits_word b b (m+1)) (Introduce.cells s) z _
    ?_ (insertTest_code s z)
  intro h
  simp only [insertTest,insertGate,KeyBits.Canon.parse_row,Bool.and_eq_true] at h
  exact h.1

theorem join_accepted (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) :
    (joinTest s t z).value = true ↔ ∃! c : ↥(RowJoin.orders s t),
      pinBus s.1 finSumFinEquiv.symm z = pinDigits (slotDepth b b (m+j)) c.val := by
  refine accepted_iff s.1 finSumFinEquiv.symm (fits_word b b (m+j)) (RowJoin.orders s t) z _
    ?_ (joinTest_code s t z)
  intro h
  simp only [joinTest,joinGate,KeyBits.Canon.parse_row,Bool.and_eq_true] at h
  exact h.2.1

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pinDigits_injective
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.accepted_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insert_accepted
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_accepted
