import URMSpoolTrials

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open Linker.Template Linker.Producer
open CodeGen hiding Bank
variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Summary.Bits.Code (Summary.Bits.Pins a E)))

/-- The admitted stack is consumed with the five live stacks as
accumulator. The list of typed codes is only a proof device. -/
def feedCodes (fit : Fintype.card (Summary.Bits.Pins a E) < 2^d)
    (u : Tally (List Bool)) (ok : AdmittedTape a f A d u.value)
    (step : ↥A → Bank → Bank) (z : Bank) :=
  (popPassing a f A step fit u.value ok z 0 0).value

theorem feedCodes_eq (fit : Fintype.card (Summary.Bits.Pins a E) < 2^d)
    (u : Tally (List Bool)) (ok : AdmittedTape a f A d u.value)
    (step : ↥A → Bank → Bank) (z : Bank) :
    feedCodes a f A fit u ok step z = (CodeGen.consume a f A fit u ok).value.foldr step z := by
  have witness := ok
  obtain ⟨cs,tail,h⟩ := witness
  simp only [feedCodes,CodeGen.consume,popPassing_eq a f A step fit cs tail u.value ok h,
    popPassing_eq a f A List.cons fit cs tail u.value ok h,cons_all]

/-- An occupied slot suppresses the entire group before any field
is sent. The previous trial allowance still includes all its trials. -/
def emitAdd (w n m : ℕ) (x : Fin b) (u : State b) : Bank → Bank :=
  fun z =>
    let s := u.2.2
    if s.1 x then z else
      let y := feedCodes s.1 (insertion u.2.1) (Introduce.cells s) (insert_room s) (insertInput s)
        (source_ok s.1 (insertion u.2.1) (Introduce.cells s) (insertTest s) (insertTest_iff s)
          (insert_room s) _ _ (insertInput_eq s (insert_room s)))
        (fun c => emitFixed w n (m := m) (⟨u.1,u.2.1,(insertTrial s x c).value⟩,0,1)) z
      emitFixed w n (m := m) (u,0,1) y

theorem emitAdd_spec (w n m : ℕ) (x : Fin b) (u : State b) :
    Handles (seedField w n m) (addGroup w n m x u) (emitAdd w n m x u) := by
  rw [← show (insertBatch w n m x u).value = addGroup w n m x u by rw [insertBatch_eq]]
  unfold emitAdd
  simp only [Handles,insertBatch,fixedGroup,feedCodes_eq]
  by_cases h : u.2.2.1 x = true
  · simp only [if_pos h]
    exact idle (seedField w n m)
  · simp only [if_neg h]
    exact chain (emitFixed_spec w n (m := m) (u,0,1))
      (fixed_fold w n (insertTrial u.2.2 x)
        (fun y => ((⟨u.1,u.2.1,y⟩,0,1) : ResultRow b m)) (insertList u.2.2).value)

def emitJoin (w n m : ℕ) (u v : State b) : Bank → Bank :=
  fun z =>
    let s := u.2.2
    let t := v.2.2
    feedCodes s.1 finSumFinEquiv.symm (RowJoin.orders s t) (join_room s v.2.1)
      (joinInput s t)
      (source_ok s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t) (joinTest_iff s t)
        (join_room s v.2.1) _ _ (joinInput_eq s t (join_room s v.2.1)))
      (fun c => maybeRow w n (KeyBits.Canon.rawFinish 0 (1 : Word m)) (joinTrial s t c).value) z

theorem emitJoin_spec (w n m : ℕ) (u v : State b) :
    Handles (seedField w n m) (joinGroup w n m u v) (emitJoin w n m u v) := by
  rw [← show (joinBatch w n m u v).value = joinGroup w n m u v by rw [joinBatch_eq]]
  unfold emitJoin
  simp only [feedCodes_eq]
  exact filter_fold w n (joinTrial u.2.2 v.2.2) (KeyBits.Canon.rawFinish 0 (1 : Word m))
    (joinList u.2.2 v.2.2).value

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.feedCodes_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.emitAdd_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.emitJoin_spec
