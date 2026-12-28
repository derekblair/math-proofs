import URMDirectTrip
import URMReloadSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker Linker.Template Linker.Producer
open CodeGen hiding Bank
variable {b : ℕ}

/-- Take the filter tally as data. Its proof index relates only
the admitted bits, allowing arbitrary extra work. -/
def pushAdd (w n m : ℕ) (i : Fin b) (u : State b) (a : Tally (List Bool))
    (ok : a.value = (insertInput u.2.2).value) (z : Bank) : Bank :=
  let s := u.2.2
  if s.1 i then z else
    let y := feedCodes s.1 (insertion u.2.1) (Introduce.cells s) (insert_room s)
      a
      (by
        rw [ok]
        exact source_ok s.1 (insertion u.2.1) (Introduce.cells s) (insertTest s)
          (insertTest_iff s) (insert_room s) _ _ (insertInput_eq s (insert_room s)))
      (fun c => emitFixed w n (m := m) (⟨u.1,u.2.1,(insertTrial s i c).value⟩,0,1)) z
    emitFixed w n (m := m) (u,0,1) y

theorem pushAdd_eq (w n m : ℕ) (i : Fin b) (u : State b) (a : Tally (List Bool))
    (ok : a.value = (insertInput u.2.2).value) :
    pushAdd w n m i u a ok = emitAdd w n m i u := by
  funext z
  by_cases h : u.2.2.1 i = true
  · simp only [pushAdd,emitAdd,if_pos h]
  · simp only [pushAdd,emitAdd,if_neg h]
    apply congrArg (emitFixed w n (m := m) (u,0,1))
    apply feed_value
    exact ok

def pushJoin (w n m : ℕ) (u v : State b) (a : Tally (List Bool))
    (ok : a.value = (joinInput u.2.2 v.2.2).value) (z : Bank) : Bank :=
  let s := u.2.2
  let t := v.2.2
  feedCodes s.1 finSumFinEquiv.symm (RowJoin.orders s t) (join_room s v.2.1)
    a
    (by
      rw [ok]
      exact source_ok s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t)
        (joinTest_iff s t) (join_room s v.2.1) _ _ (joinInput_eq s t (join_room s v.2.1)))
    (fun c => maybeRow w n (KeyBits.Canon.rawFinish 0 (1 : Word m)) (joinTrial s t c).value) z

theorem pushJoin_eq (w n m : ℕ) (u v : State b) (a : Tally (List Bool))
    (ok : a.value = (joinInput u.2.2 v.2.2).value) :
    pushJoin w n m u v a ok = emitJoin w n m u v := by
  funext z
  unfold pushJoin emitJoin
  apply feed_value
  exact ok

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.pushAdd_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.pushJoin_eq
