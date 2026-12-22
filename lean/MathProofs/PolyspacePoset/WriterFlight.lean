import MathProofs.PolyspacePoset.WriterState

/-! Simulation across one producer call. The writer is charged
until its first stop, including the step releasing the spool. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {n u w : ℕ} {z : Writer} {t c : Script} {d : Strip}

theorem write_flight (e : writeMove^[u] z = completed c)
    (h : 4*(t.length+d.length+writerSlots z+2*u)+8 ≤ w) :
    Flight (runtime n) w (u+1) (.print t d z) (.run (feeding t c d)) := by
  induction u generalizing z with
  | zero =>
    change z = completed c at e
    subst z
    refine Flight.one ?_ (by intro q g; contradiction) rfl ?_
    all_goals
      simp only [runtime,stateBits,writerSlots,completed,atPhase,slots,feeding,
        List.length_nil] at h ⊢
      omega
  | succ u ih =>
    by_cases stop : z.phase = .stop
    · have same : writeMove z = z := by
        rcases z with ⟨p,s,l,a,o⟩
        change p = .stop at stop
        subst p
        rfl
      rw [Function.iterate_fixed same] at e
      subst z
      refine (Flight.one (s := runtime n) (y := .run (feeding t c d)) ?_ (by intro q g; contradiction) rfl ?_).more
        (by omega)
      all_goals
        simp only [runtime,stateBits,writerSlots,completed,atPhase,slots,feeding,
          List.length_nil] at h ⊢
        omega
    · rw [Function.iterate_succ_apply] at e
      have g := write_growth z
      have a : Flight (runtime n) w 1 (.print t d z) (.print t d (writeMove z)) := by
        refine Flight.one ?_ (by intro q l; contradiction) ?_ ?_
        · simp only [runtime,stateBits]; omega
        · simp only [runtime,stroke,stop,ite_false]
        · simp only [runtime,stateBits]; omega
      exact (a.trans (ih e (by omega))).more (by omega)

def perMove (n : ℕ) := 3*sourceBound n+3
def allBits (n : ℕ) := 4*(totalRoom n+sourceBound n+2*perMove n)+8

theorem run_fits {s : Heads} (a : slots s ≤ totalRoom n) :
    (runtime n).size (.run s) ≤ allBits n := by
  change 4*slots s+8 ≤ _
  unfold allBits
  omega

theorem producer_flight {s : Heads} {q : Strip} (small : slots s ≤ totalRoom n)
    (h : port s = some q) (ok : (producer n).valid q) :
    Flight (runtime n) (allBits n) (perMove n) (.run s)
      (.run (move (producer n).issue s)) := by
  have sz := source_size ok
  have l : s.todo.tail.length+s.data.length ≤ totalRoom n := by
    unfold slots at small
    rw [List.length_tail]
    omega
  let z := beginWrite (sourceFor n q)
  have ws : writerSlots z ≤ sourceBound n := by
    simpa only [z,beginWrite,atPhase,writerSlots,List.length_nil,Nat.add_zero] using sz
  have start : Flight (runtime n) (allBits n) 1 (.run s) (.print s.todo.tail s.data z) := by
    refine Flight.one (run_fits small) ?_ ?_ ?_
    · intro b g
      change port s = some b at g
      rw [h] at g
      cases g
      exact ok
    · simp only [runtime,stroke,h,z]
    · simp only [runtime,stateBits,allBits]
      omega
  obtain ⟨i,li,g⟩ := write_packet (packetFor n q)
  change i ≤ 3*(sourceFor n q).length+1 at li
  have m : i+2 ≤ perMove n := by unfold perMove; omega
  rw [exchange h,issue_eq]
  exact (start.trans (write_flight g (by
    unfold allBits
    omega))).more (by omega)

end PolyspacePoset.Store.Physical
