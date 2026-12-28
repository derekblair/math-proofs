import HasseForkWindow
import HassePairedMinimum

/-! One common contract for sparse and packed cursors.
A request after halt returns the halted state without inventing an edge. -/
namespace HasseCounting.Stack.Packed

theorem advance_trace {K L : Type} [DecidableEq K] (P : Program K L)
    (n : ℕ) (i : Option L) (s : Memory K) :
    let r := advance P n i s
    ∃ a ≤ n, Trace P i (unpack s) r.1 (unpack r.2) a ∧ (r.1 ≠ none → a = n) := by
  induction n generalizing i s with
  | zero => exact ⟨0, le_rfl, .refl, fun _ => rfl⟩
  | succ n ih =>
    cases i with
    | none => exact ⟨0, Nat.zero_le _, .refl, fun h => (h rfl).elim⟩
    | some j =>
      obtain ⟨a, le, tr, spent⟩ := ih (issue (P j) s).1 (issue (P j) s).2
      exact ⟨a+1, Nat.succ_le_succ le, .step (issue_eq (P j) s) tr,
        fun live => congrArg Nat.succ (spent live)⟩

end HasseCounting.Stack.Packed

namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev Cursor := Option (Label pairedBody.Lbl) × Packed.Memory Bus

def Located (I : Input) (rank : ℕ) (r : Cursor) : Prop :=
  ∃ a ≤ rank, Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
    r.1 (Packed.unpack r.2) a ∧ (r.1 ≠ none → a = rank)

def cursorEdge (r : Cursor) : Option PairedEdge :=
  r.1.map fun l => Packed.edge pairedCode l r.2

theorem Located.log {I : Input} {rank : ℕ} {r : Cursor} (loc : Located I rank r) :
    (pairedLog I)[rank]? = cursorEdge r := by
  obtain ⟨a, le, tr, spent⟩ := loc
  cases pc : r.1 with
  | none =>
    rw [pc] at tr
    have len : (pairedLog I).length ≤ rank :=
      (paired_log I).2.le.trans ((tr.halt_length (paired_exact I)).symm.le.trans le)
    rw [List.getElem?_eq_none len, cursorEdge, pc] <;> rfl
  | some l =>
    have same := spent (by rw [pc]; simp)
    rw [same, pc] at tr
    rw [cursorEdge, pc]
    exact Packed.log_edge (paired_log I).1 tr

def sparseCursor (pc : Option (Label pairedBody.Lbl)) (cells : Replay.Cells Bus) (k : ℕ) :
    Cursor :=
  let r := Replay.run pairedCode k pc cells
  (r.2.1, fun x => Packed.plain (Replay.store r.2.2 x))

theorem sparse_cursor {I : Input} {a : ℕ} {pc : Option (Label pairedBody.Lbl)}
    {cells : Replay.Cells Bus}
    (front : Trace pairedCode (some .header) (slots (encodeInput I) [] [] [])
      pc (Replay.store cells) a) (k : ℕ) :
    Located I (k+a) (sparseCursor pc cells k) := by
  let r := Replay.run pairedCode k pc cells
  have tail := (Replay.run_trace pairedCode k pc cells).2
  have mem : Packed.unpack (sparseCursor pc cells k).2 = Replay.store r.2.2 :=
    funext fun x => Packed.expand_plain (Replay.store r.2.2 x)
  refine ⟨k-r.1+a, Nat.add_le_add_right (Nat.sub_le _ _) _, ?_, ?_⟩
  · rw [mem]
    exact front.append tail
  · intro live
    rcases Replay.halt_or_live pairedCode k pc cells with dead | running
    · exact (live dead).elim
    have used : r.1 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp running).1
    rw [used, Nat.sub_zero]

theorem packed_cursor (I : Input) (h : (Exec.core I).length = 0)
    (i : ℕ) (hi : i ≤ Reader.pairWidth 0 I.n) (k : ℕ) :
    Located I (k + (recordBoundary I.n+i)) (recordWindow I i k) := by
  obtain ⟨a, le, tail, spent⟩ := Packed.advance_trace pairedCode k
    (some pairedSite.right.right.beginAt) (forkMemory I i)
  exact ⟨a + (recordBoundary I.n+i), Nat.add_le_add_right le _,
    (fork_trace I h i hi).append tail, fun live => by rw [spent live]⟩

end HasseCounting.Stack.SampleSweep.Segment
