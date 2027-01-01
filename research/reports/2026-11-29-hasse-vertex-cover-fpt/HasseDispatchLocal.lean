import HasseDispatchGrid

/-! Start at the invocation itself. The following traces have no
hypothesis about the program that reached the grid or what it does
after the table has been returned. The absolute clocks are recovered
by adding the separately accounted 758210 steps up to grid exit. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
open Routines Probes
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

variable {L : Type} {P : Program Bus L} {q : Flow Reg}

def aluLabel (site : Mount P q) :=
  addressOf (q := q) (nested site) (fun _ => site.next)

def frame (xs : List ℕ) (B : Store Bus) (k : ℕ) :=
  wire.embed B (saved xs pad k)

theorem local_signed (site : Mount P q) (xs : List ℕ) (B : Store Bus) (k : ℕ) (valid : k < 49) :
    ∃ n, n + 758210 = arrival width k ∧
      Trace P (some site.beginAt) (wire.embed B (gridFile xs))
        (some (aluLabel site (.signA false))) ((routing wire).embed (frame xs B k) (input pad)) n := by
  induction k with
  | zero =>
    have a := trace_mount_aux (placed site) B (build q xs) rfl
    have b := trace_mount_aux (inside site) B
      ((reader q xs pad).append (enter (loopSite q) xs pad 0 (by decide))) rfl
    rw [embed] at b
    refine ⟨_,?_,a.append b⟩
    rw [arrival, Nat.sub_zero]
    have time := mask_clock
    unfold sweepStart width
    omega
  | succ k ih =>
    obtain ⟨n,time,head⟩ := ih (by omega)
    have run := Trace.mount (mounted (inside site)) (frame xs B k) (finish pad (by decide))
    have b := trace_mount_aux (inside site) B
      ((store_record (loopSite q) xs pad k).append
        (enter (loopSite q) xs pad (k+1) (by omega))) rfl
    rw [embed,embed] at b
    refine ⟨_,?_,(head.append run).append b⟩
    rw [arrival,outside,show 48-k = 49-(k+1) by omega]
    unfold callTicks width at *
    omega

/-- At every offset the actual instruction and the full contents
of all stacks are determined by the grid and the compiler. -/
theorem local_position (site : Mount P q) (xs : List ℕ) (B : Store Bus)
    {p j : ℕ} (valid : p < 196) (limit : j ≤ hi p-lo p) :
    ∃ n, n + 758210 = lo p+j ∧
      Trace P (some site.beginAt) (wire.embed B (gridFile xs))
        (some (aluLabel site (.run false false (scanPC (phase p)))))
        ((routing wire).embed (frame xs B (p/4))
          (Dispatch.inside pad (Probes.index p) (phase p) (Probes.column p+j))) n := by
  obtain ⟨row,pass,positive,room,_,_,base⟩ := Probes.address p valid
  obtain ⟨n,time,head⟩ := local_signed site xs B (p/4) (by omega)
  have part := column_trace pad (Probes.index p) (phase p) (Probes.column p+j)
    row pass (by omega) (by omega)
  have path := trace_mount_aux (mounted (inside site)) (frame xs B (p/4))
    ((setup pad (by decide)).append part) rfl
  refine ⟨_,?_,head.append path⟩
  have clock := clock_eq (p/4) (by omega)
  rw [base]
  unfold Probes.start width at *
  rw [show pad+1+1 = pad+2 by omega]
  omega

theorem local_table (site : Mount P q) (xs : List ℕ) (B : Store Bus) :
    Trace P (some site.beginAt) (wire.embed B (gridFile xs))
      (some site.next) (wire.embed B (table xs pad)) (tableClock-758210) := by
  obtain ⟨n,time,head⟩ := local_signed site xs B 48 (by decide)
  have run := Trace.mount (mounted (inside site)) (frame xs B 48) (finish pad (by decide))
  have last := trace_mount_aux (inside site) B (depart q xs pad) rfl
  rw [embed,result_eq] at last
  have cost : tableClock-758210 =
      exitTicks pad + (11*(pad+2)+Div.ticks (pad+1) (pad+1)+n) := by
    rw [← table_clock]
    unfold callTicks width at *
    omega
  rw [cost]
  exact (head.append run).append last

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
