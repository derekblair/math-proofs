import URMRosterPacked

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open Linker Linker.Template Linker.Producer
open CodeGen hiding Bank
open Returns (Head)

variable {b : ℕ}

/-- Only the tape matters to the pop loop. Extra work in the
observer fields cannot change the sequence of pushes. -/
theorem feed_value {q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Summary.Bits.Code (Summary.Bits.Pins a E)))
    (fit : Fintype.card (Summary.Bits.Pins a E) < 2^d)
    (u v : Tally (List Bool)) (hu : AdmittedTape a f A d u.value)
    (hv : AdmittedTape a f A d v.value) (step : ↥A → Bank → Bank) (z : Bank)
    (eq : u.value = v.value) : feedCodes a f A fit u hu step z = feedCodes a f A fit v hv step z := by
  obtain ⟨xs,_,_,_⟩ := u
  obtain ⟨ys,_,_,_⟩ := v
  change xs = ys at eq
  subst ys
  rfl

def serialAdd (w n m : ℕ) (i : Fin b) (u : State b) (z : Bank) : Bank :=
  let s := u.2.2
  if s.1 i then z else
    let y := feedCodes s.1 (insertion u.2.1) (Introduce.cells s) (insert_room s)
      (Roster.insertRun s)
      (by
        rw [Roster.insertRun_eq]
        exact source_ok s.1 (insertion u.2.1) (Introduce.cells s) (insertTest s)
          (insertTest_iff s) (insert_room s) _ _ (insertInput_eq s (insert_room s)))
      (fun c => emitFixed w n (m := m) (⟨u.1,u.2.1,(insertTrial s i c).value⟩,0,1)) z
    emitFixed w n (m := m) (u,0,1) y

theorem serialAdd_eq (w n m : ℕ) (i : Fin b) (u : State b) :
    serialAdd w n m i u = emitAdd w n m i u := by
  funext z
  by_cases h : u.2.2.1 i = true
  · simp only [serialAdd,emitAdd,h,if_true]
  · simp only [serialAdd,emitAdd,if_neg h]
    apply congrArg (emitFixed w n (m := m) (u,0,1))
    apply feed_value
    rw [Roster.insertRun_eq] <;> rfl

/-- Start at the two row markers. Suffixes and stale cells can
vary between calls. Slot and rank alignment remain separate. -/
def serialJoin (w n m : ℕ) (width : Head) (hw : width.live.length = b)
    (xs ys f g : List Bool) (u v : State b) (z : Bank) : Bank :=
  let s := u.2.2
  let t := v.2.2
  let a := Roster.packedRun u v width xs ys f g
  feedCodes s.1 finSumFinEquiv.symm (RowJoin.orders s t) (join_room s v.2.1)
    a.1
    (by
      have out := (Roster.packedRun_spec u v width hw xs ys f g).1
      unfold a
      rw [out]
      exact source_ok s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t)
        (joinTest_iff s t) (join_room s v.2.1) _ _ (joinInput_eq s t (join_room s v.2.1)))
    (fun c => maybeRow w n (KeyBits.Canon.rawFinish 0 (1 : Word m)) (joinTrial s t c).value) z

theorem serialJoin_eq (w n m : ℕ) (width : Head) (hw : width.live.length = b)
    (xs ys f g : List Bool) (u v : State b) :
    serialJoin w n m width hw xs ys f g u v = emitJoin w n m u v := by
  funext z
  unfold serialJoin emitJoin
  apply feed_value
  rw [(Roster.packedRun_spec u v width hw xs ys f g).1] <;> rfl

theorem serial_layers (w n m : ℕ) (width : Head) (hw : width.live.length = b)
    (xs ys f g : List Bool) :
    (∀ (i : Fin b) (u : State b),
      Handles (seedField w n m) (addGroup w n m i u) (serialAdd w n m i u)) ∧
    (∀ (u v : State b), Handles (seedField w n m) (joinGroup w n m u v)
      (serialJoin w n m width hw xs ys f g u v)) := by
  simp only [serialAdd_eq,serialJoin_eq]
  exact ⟨emitAdd_spec w n m,emitJoin_spec w n m⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.feed_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.serialAdd_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.serialJoin_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.serial_layers
