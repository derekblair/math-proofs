import HasseSegmentValues

/-! Locate one prescribed entry without knowing its distance. A label may
recur, but the same label and complete store cannot recur on a terminating
run. The guard inspects the current configuration even at zero fuel. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {L : Type} {P : Program Bus (Label L)}

/-- On success return the unused fuel and the actual sparse store.
The guard ignores the distance field of its target. -/
def seek (site : Site P pairedInterpolation) (I : Input) (d : Cut) :
    ℕ → Option (Label L) → Replay.Cells Bus → Option (ℕ × Replay.Cells Bus)
  | 0, pc, cells =>
    if atCall site I d (0, pc, cells) then some (0, cells) else none
  | _+1, none, _ => none
  | f+1, some i, cells =>
    if atCall site I d (0, some i, cells) then some (f+1, cells)
    else
      let next := Replay.issue (P i) cells
      seek site I d f next.1 next.2

variable {site : Site P pairedInterpolation} {I : Input} {d : Cut}
variable {pc : Option (Label L)} {cells : Replay.Cells Bus} {n t : ℕ} {u : Store Bus}

private theorem no_early_hit
    (hit : atCall site I d (Replay.run P (n+1) pc cells) = true)
    (halt : Trace P (some site.beginAt) (before I d) none u t) :
    ¬ atCall site I d (0, pc, cells) = true := by
  intro early
  obtain ⟨⟨⟨used, label⟩, _⟩, store⟩ := (atCall_iff _ _ _ _).mp hit
  obtain ⟨⟨⟨_, here⟩, _⟩, same⟩ := (atCall_iff _ _ _ _).mp early
  change pc = some site.beginAt at here
  change Replay.store cells = before I d at same
  have tr := (Replay.run_trace P (n+1) pc cells).2
  rw [used, Nat.sub_zero, label, store, here, same] at tr
  have eq := (tr.append halt).halt_length halt
  omega

/-- Even an earlier visit to the right label cannot make this search
stop short. The suffix need only terminate, with no bound on its time. -/
theorem seek_cutoff (hit : atCall site I d (Replay.run P n pc cells) = true)
    (halt : Trace P (some site.beginAt) (before I d) none u t) (fuel : ℕ) :
    seek site I d fuel pc cells =
      if n ≤ fuel then some (fuel-n, (Replay.run P n pc cells).2.2) else none := by
  induction n generalizing pc cells fuel with
  | zero =>
    rw [Replay.run] at hit ⊢
    rw [if_pos (Nat.zero_le _), Nat.sub_zero]
    cases fuel with
    | zero => rw [seek, if_pos hit]
    | succ f =>
      cases pc with
      | none => simp [atCall_iff] at hit
      | some i => rw [seek, if_pos hit]
  | succ n ih =>
    have miss := no_early_hit hit halt
    cases pc with
    | none => simp [Replay.run_none, atCall_iff] at hit
    | some i =>
      cases fuel with
      | zero => rw [seek, if_neg miss, if_neg (show ¬ n+1 ≤ 0 by omega)]
      | succ f =>
        rw [seek, if_neg miss, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
        apply ih (pc := (Replay.issue (P i) cells).1) (cells := (Replay.issue (P i) cells).2)
        exact hit

/-- No further cuts. Observe the output port and require the full
halted store. Spare fuel is excluded from the last distance. -/
def finishSearch (P : Program Bus (Label L)) (fuel : ℕ) (pc : Option (Label L))
    (cells : Replay.Cells Bus) : Option Schedule :=
  let r := Replay.run P fuel pc cells
  let y := Replay.store r.2.2 .output
  if Replay.accepts r y then some ⟨y, fuel-r.1, []⟩ else none

theorem finishSearch_cutoff {y : List Bool}
    (halt : Trace P pc (Replay.store cells) none (slots [] [] [] y) n) (fuel : ℕ) :
    finishSearch P fuel pc cells = if n ≤ fuel then some ⟨y, n, []⟩ else none := by
  unfold finishSearch
  by_cases enough : n ≤ fuel
  · obtain ⟨v, store, eq⟩ := Replay.follow halt cells rfl (fuel-n)
    rw [Nat.sub_add_cancel enough, Replay.run_none] at eq
    have ok : Replay.accepts (fuel-n, (none : Option (Label L)), v) y = true :=
      (Replay.accepts_iff _ _).mpr ⟨rfl, store⟩
    have out : Replay.store v .output = y := congrFun store .output
    rw [eq, if_pos enough]
    change (if Replay.accepts (fuel-n, (none : Option (Label L)), v) (Replay.store v .output)
      then some (Schedule.mk (Replay.store v .output) (fuel-(fuel-n)) []) else none) = _
    rw [out, if_pos ok, show fuel-(fuel-n) = n by omega]
  · have live : ∀ word, ¬ Replay.accepts (Replay.run P fuel pc cells) word = true := by
      intro word ok
      have stop := ((Replay.accepts_iff _ _).mp ok).1
      have tr := (Replay.run_trace P fuel pc cells).2
      rw [stop] at tr
      have eq := tr.halt_length halt
      omega
    rw [if_neg enough]
    exact if_neg (live _)

end HasseCounting.Stack.SampleSweep.Segment
