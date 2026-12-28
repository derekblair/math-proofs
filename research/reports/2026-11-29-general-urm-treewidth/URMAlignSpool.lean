import URMAlignFilter
import URMRosterSpool

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open Linker Linker.Template Linker.Producer
open CodeGen hiding Bank

variable {b : ℕ}

/-- The writer still uses the typed trial context. The pop loop
uses the actual filter result on the delivered word. -/
def routedAdd (w n m : ℕ) (i : Fin b) (u : State b) (hu : Good u) (z : Bank) : Bank :=
  let s := u.2.2
  if s.1 i then z else
    let y := feedCodes s.1 (insertion u.2.1) (Introduce.cells s) (insert_room s)
      (Roster.Align.insert b (Roster.wordOf u))
      (by
        rw [Roster.Align.insert_eq u hu]
        exact source_ok s.1 (insertion u.2.1) (Introduce.cells s) (insertTest s)
          (insertTest_iff s) (insert_room s) _ _ (insertInput_eq s (insert_room s)))
      (fun c => emitFixed w n (m := m) (⟨u.1,u.2.1,(insertTrial s i c).value⟩,0,1)) z
    emitFixed w n (m := m) (u,0,1) y

theorem routedAdd_eq (w n m : ℕ) (i : Fin b) (u : State b) (hu : Good u) :
    routedAdd w n m i u hu = emitAdd w n m i u := by
  funext z
  by_cases h : u.2.2.1 i = true
  · simp only [routedAdd,emitAdd,if_pos h]
  · simp only [routedAdd,emitAdd,if_neg h]
    apply congrArg (emitFixed w n (m := m) (u,0,1))
    apply feed_value
    rw [Roster.Align.insert_eq u hu] <;> rfl

def routedJoin (w n m : ℕ) (u v : State b) (hu : Good u) (hv : Good v) (z : Bank) : Bank :=
  let s := u.2.2
  let t := v.2.2
  feedCodes s.1 finSumFinEquiv.symm (RowJoin.orders s t) (join_room s v.2.1)
    (Roster.Align.join b (Roster.pairOf u v))
    (by
      rw [Roster.Align.join_eq u v hu hv]
      exact source_ok s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t)
        (joinTest_iff s t) (join_room s v.2.1) _ _ (joinInput_eq s t (join_room s v.2.1)))
    (fun c => maybeRow w n (KeyBits.Canon.rawFinish 0 (1 : Word m)) (joinTrial s t c).value) z

theorem routedJoin_eq (w n m : ℕ) (u v : State b) (hu : Good u) (hv : Good v) :
    routedJoin w n m u v hu hv = emitJoin w n m u v := by
  funext z
  unfold routedJoin emitJoin
  apply feed_value
  rw [Roster.Align.join_eq u v hu hv] <;> rfl

theorem routed_layers (w n m : ℕ) :
    (∀ (i : Fin b) (u : State b) (hu : Good u),
      Handles (seedField w n m) (addGroup w n m i u) (routedAdd w n m i u hu)) ∧
    (∀ (u v : State b) (hu : Good u) (hv : Good v),
      Handles (seedField w n m) (joinGroup w n m u v) (routedJoin w n m u v hu hv)) := by
  simp only [routedAdd_eq,routedJoin_eq]
  exact ⟨fun i u _ => emitAdd_spec w n m i u, fun u v _ _ => emitJoin_spec w n m u v⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.routedAdd_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.routedJoin_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.routed_layers
