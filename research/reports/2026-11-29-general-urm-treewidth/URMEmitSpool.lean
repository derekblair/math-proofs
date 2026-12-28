import URMEmitChild
import URMSpoolLayer

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool

open Linker Linker.Template Linker.Producer
open CodeGen hiding Bank
variable {b : ℕ}

theorem feed_same {q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Summary.Bits.Code (Summary.Bits.Pins a E)))
    (fit : Fintype.card (Summary.Bits.Pins a E) < 2^d)
    (u v : Tally (List Bool)) (hu : AdmittedTape a f A d u.value)
    (hv : AdmittedTape a f A d v.value) (step : ↥A → Bank → Bank) (z : Bank)
    (eq : u = v) : feedCodes a f A fit u hu step z = feedCodes a f A fit v hv step z := by
  subst v
  rfl

/-- Supply the generated compatibility result at the raw writer's
pair entry. The second projection observes just this component's work. -/
def stagedJoin (w n m : ℕ) (u v : State b) (z : Bank) : Bank × ℕ :=
  let s := u.2.2
  let t := v.2.2
  let a := Emit.child s t
  let y := feedCodes s.1 finSumFinEquiv.symm (RowJoin.orders s t) (join_room s v.2.1)
    a.1 (Emit.child_ready s t)
    (fun c => maybeRow w n (KeyBits.Canon.rawFinish 0 (1 : Word m)) (joinTrial s t c).value) z
  (y,a.2.work)

theorem stagedJoin_eq (w n m : ℕ) (u v : State b) (z : Bank) :
    (stagedJoin w n m u v z).1 = emitJoin w n m u v z := by
  unfold stagedJoin emitJoin
  apply feed_same
  exact Emit.child_eq u.2.2 v.2.2

theorem stagedJoin_price (w n m : ℕ) (u v : State b) (z : Bank) :
    (stagedJoin w n m u v z).2 ≤ 34 * Forest.joinPrice u v := by
  change (Emit.child u.2.2 v.2.2).2.work ≤ _
  have h := (Emit.child_bound u.2.2 v.2.2).2
  unfold Forest.joinPrice
  omega

theorem stagedJoin_spec (w n m : ℕ) (u v : State b) :
    Handles (seedField w n m) (joinGroup w n m u v) (fun z => (stagedJoin w n m u v z).1) := by
  simp only [stagedJoin_eq]
  exact emitJoin_spec w n m u v

theorem staged_ready (w n m : ℕ) (l r : Tree b) (s : Source (keys m l)) (d : Source (keys m r)) :
    Handles (series (series (seedField w n m)))
      (layer m (.join l r) ((keys m l).map fun u =>
        (keys m r).map fun v => fixedSeeds w n (m := m) (Program.join u v)))
      (cross s d (rows_good m l) (rows_good m r) (fun u v z => (stagedJoin w n m u v z).1)) := by
  rw [← join_layer]
  exact cross_spec s d (rows_good m l) (rows_good m r) _ _ (stagedJoin_spec w n m)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.feed_same
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.stagedJoin_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.stagedJoin_price
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.stagedJoin_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.staged_ready
