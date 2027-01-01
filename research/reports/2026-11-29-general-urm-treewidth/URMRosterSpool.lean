import URMRosterDimensions
import URMRosterLoaded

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

variable (width digit : Head) (hw : width.live.length = b) (hd : digit.live.length = Forest.depth b)
    (xs ys f g : List Bool)

/-- Read the marked child only if the insertion slot is available.
All admitted codes go through the existing pop loop. -/
def serialAdd (width digit : Head) (hw : width.live.length = b) (hd : digit.live.length = Forest.depth b)
    (xs f : List Bool) (w n m : ℕ) (i : Fin b) (u : State b) (hu : Good u) (z : Bank) : Bank :=
  let s := u.2.2
  if s.1 i then z else
    let y := feedCodes s.1 (insertion u.2.1) (Introduce.cells s) (insert_room s)
      (Roster.loadAdd u width digit xs f)
      (by
        rw [(Roster.loadAdd_eq u width digit hw hd xs f hu).1]
        exact source_ok s.1 (insertion u.2.1) (Introduce.cells s) (insertTest s)
          (insertTest_iff s) (insert_room s) _ _ (insertInput_eq s (insert_room s)))
      (fun c => emitFixed w n (m := m) (⟨u.1,u.2.1,(insertTrial s i c).value⟩,0,1)) z
    emitFixed w n (m := m) (u,0,1) y

theorem serialAdd_eq (w n m : ℕ) (i : Fin b) (u : State b) (hu : Good u) :
    serialAdd width digit hw hd xs f w n m i u hu = emitAdd w n m i u := by
  funext z
  by_cases h : u.2.2.1 i = true
  · simp only [serialAdd,emitAdd,if_pos h]
  · simp only [serialAdd,emitAdd,if_neg h]
    apply congrArg (emitFixed w n (m := m) (u,0,1))
    apply feed_value
    rw [(Roster.loadAdd_eq u width digit hw hd xs f hu).1] <;> rfl

/-- Use the full words read after compatibility testing. The
projection to aligned rank and mask fields is still grouped. -/
def serialJoin (width digit : Head) (hw : width.live.length = b) (hd : digit.live.length = Forest.depth b)
    (xs ys f g : List Bool) (w n m : ℕ) (u v : State b) (hu : Good u) (hv : Good v) (z : Bank) : Bank :=
  let s := u.2.2
  let t := v.2.2
  feedCodes s.1 finSumFinEquiv.symm (RowJoin.orders s t) (join_room s v.2.1)
    (Roster.loadJoin u v width digit xs ys f g)
    (by
      rw [(Roster.loadJoin_eq u v width digit hw hd xs ys f g hu hv).1]
      exact source_ok s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t)
        (joinTest_iff s t) (join_room s v.2.1) _ _ (joinInput_eq s t (join_room s v.2.1)))
    (fun c => maybeRow w n (KeyBits.Canon.rawFinish 0 (1 : Word m)) (joinTrial s t c).value) z

theorem serialJoin_eq (w n m : ℕ) (u v : State b) (hu : Good u) (hv : Good v) :
    serialJoin width digit hw hd xs ys f g w n m u v hu hv = emitJoin w n m u v := by
  funext z
  unfold serialJoin emitJoin
  apply feed_value
  rw [(Roster.loadJoin_eq u v width digit hw hd xs ys f g hu hv).1] <;> rfl

theorem serial_layers (w n m : ℕ) :
    (∀ (i : Fin b) (u : State b) (hu : Good u),
      Handles (seedField w n m) (addGroup w n m i u) (serialAdd width digit hw hd xs f w n m i u hu)) ∧
    (∀ (u v : State b) (hu : Good u) (hv : Good v),
      Handles (seedField w n m) (joinGroup w n m u v)
        (serialJoin width digit hw hd xs ys f g w n m u v hu hv)) := by
  simp only [serialAdd_eq,serialJoin_eq]
  exact ⟨fun i u _ => emitAdd_spec w n m i u, fun u v _ _ => emitJoin_spec w n m u v⟩

/-- The unary parameter, with its terminating bit, suffices for
both add and join calls. No rank-width input is required. -/
theorem generated_layers (t : ℕ) (stale : List Bool) (w n m : ℕ) :
    let a : Head := ⟨KeyBits.tag t [],stale⟩
    let k := Roster.dimensions a
    k.original = a ∧ k.work = Roster.dimensionFee (t+1) ∧
      ∃ (h : k.slots.live.length = t+1) (r : k.digit.live.length = Forest.depth (t+1)),
        (∀ (i : Fin (t+1)) (u : State (t+1)) (hu : Good u),
          Handles (seedField w n m) (addGroup w n m i u)
            (serialAdd k.slots k.digit h r xs f w n m i u hu)) ∧
        (∀ (u v : State (t+1)) (hu : Good u) (hv : Good v),
          Handles (seedField w n m) (joinGroup w n m u v)
            (serialJoin k.slots k.digit h r xs ys f g w n m u v hu hv)) := by
  intro a k
  have size : a.live.length = t+1 := by simp only [a,KeyBits.tag_length,List.length_nil,add_zero]
  have eq := Roster.dimensions_eq a (t+1) size
  have slots : k.slots.live.length = t+1 := by
    rw [show k = _ from eq]
    exact List.length_replicate
  have digitSize : k.digit.live.length = Forest.depth (t+1) := by
    rw [show k = _ from eq]
    exact List.length_replicate
  exact ⟨congrArg Roster.Dims.original eq,congrArg Roster.Dims.work eq,slots,digitSize,
    serial_layers k.slots k.digit slots digitSize xs ys f g w n m⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.feed_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.serialAdd_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.serialJoin_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.serial_layers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.generated_layers
