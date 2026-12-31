import HasseEntryHalt

/-! Follow the compiled program into its mounted routine. Stop after
the scale builder and before the first instruction of finishWidth.
The mask, grid size and scale are still on the machine's stacks. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {L : Type} {P : Program Bus L}

/-- A live internal address of a mounted routine is enough. The
routine need not run all the way to its private exit. -/
private theorem invoke_inside (p : Flow Reg) (a : p.Lbl)
    (site : Site P (invoke p a wire)) (rest : Store Bus) {s t : Store Reg}
    {b : p.Lbl ⊕ Unit} {m : ℕ}
    (tr : Trace (asRoutine p).prog (some (.inl a)) s (some b) t m) :
    ∃ l, Trace P (some site.beginAt) (wire.embed rest s) (some l) (wire.embed rest t) m := by
  let r := (asRoutine p).onto wire.map
  have inner : Mounted r.prog wire (asRoutine p) Sum.inl Sum.inr :=
    fun x => by rw [Sum.elim_inl_inr]; rfl
  have outer : Mounted P (Rename.id Bus) r (fun x => site.addr (.inl x))
      (fun _ => site.next) := fun x => site.placed (.inl x)
  have first := trace_mount_aux inner rest tr rfl
  rw [Sum.elim_inl_inr] at first
  have renamed : Trace r.prog (some (.inl a)) (wire.embed rest s)
      (some b) (wire.embed rest t) m := first
  exact ⟨_, trace_mount_aux outer rest renamed rfl⟩

private def localSite (p : Flow Reg) : Site (asRoutine p).prog p where
  addr := Sum.inl
  next := .inr ()
  read := Sum.elim some (fun _ => none)
  read_eq := by intro i x; cases i <;> simp
  placed _ := rfl

def entryGridTicks (n : ℕ) := 4*n^3 + 688*n^2 + 39572*n + 758147

def entryFrontTicks (n : ℕ) := entryGridTicks n + (n+60 + 333893)

/-- Transfer any live instruction boundary inside finishWidth back
through the two stack renamings and the original interpolation grid. -/
theorem entry_width_trace (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) (t : Store Reg) (extra : ℕ)
    (cont : ∀ {M : Type} {Q : Program Reg M} (w : Site Q finishWidth),
      ∃ l, Trace Q (some w.beginAt)
        (scaled (context I d.index) (limit I) (bit I d.index) (Reader.scale 0))
        (some l) t extra) :
    ∃ l, Trace P (some site.beginAt) (before I d) (some l)
      (wire.embed (before I d) t) (entryFrontTicks I.n + extra) := by
  have grid := (gridDuration_spec I d).2
  rw [gridDuration_eq, h, gridTicks_compact, Minor.zero_grid_visits, zero_grid] at grid
  have cleanEq : cleanCost 0 I.n = I.n+60 := by
    change 1*(2*1+(I.n+49+1))+1 + 2 + 0 + 2*(0*2*(1*(2*1+(I.n+49+1))+1)) + 5 = _
    ring
  let p := Flow.seq clean (.seq prepare pairedSweep)
  let loc := localSite p
  have left := (clean_runs (context I d.index) (limit I) (bit I d.index)).trace loc.left.placed
  have right := (buildScale_exact (context I d.index) (limit I) (bit I d.index)).trace
    loc.right.left.left.placed
  have scale := left.append right
  rw [show (context I d.index).h = 0 from h, zero_scale,
    show (context I d.index).n = I.n from rfl, cleanEq] at scale
  obtain ⟨_, more⟩ := cont loc.right.left.right
  obtain ⟨l, tr⟩ := invoke_inside p (Sum.inl (Sum.inl (Sum.inl ()))) site.right.left
    (before I d) (scale.append more)
  rw [show entryFrontTicks I.n + extra =
    extra + (333893 + (I.n+60)) + entryGridTicks I.n by unfold entryFrontTicks; omega]
  exact ⟨l, (grid.trace site.left.placed).append tr⟩

theorem entry_scale_trace (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) :
    ∃ l, Trace P (some site.beginAt) (before I d) (some l)
      (wire.embed (before I d)
        (scaled (context I d.index) (limit I) (bit I d.index) (Reader.scale 0)))
      (entryFrontTicks I.n) := by
  have w := entry_width_trace site I h d
    (scaled (context I d.index) (limit I) (bit I d.index) (Reader.scale 0)) 0 (fun _ => ⟨_, .refl⟩)
  obtain ⟨l, tr⟩ := w
  have tr' : Trace P (some site.beginAt) (before I d) (some l)
      (wire.embed (before I d) (scaled (context I d.index) (limit I) (bit I d.index) (Reader.scale 0)))
      (entryFrontTicks I.n + 0) := tr
  rw [Nat.add_zero] at tr'
  exact ⟨l, tr'⟩

/-- A stack contains the largest candidate's bit first. -/
def maskPoints : List Bool → List ℕ
  | [] => []
  | b :: bs => maskPoints bs ++ (if b then [bs.length+1] else [])

theorem mask_points (f : ℕ → Bool) (G : ℕ) :
    maskPoints (Reader.bits f G) = Reader.kept f G := by
  induction G with
  | zero => rfl
  | succ G ih =>
    rw [Reader.bits_succ, maskPoints, ih, Reader.kept_succ]
    simp only [Reader.bits, List.length_reverse, List.length_map, List.length_range]

/-- Read the result of actually executing the first part of the call. -/
theorem entry_scale (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) :
    let r := entryView site I d (entryFrontTicks I.n)
    r.1 = 0 ∧ r.2.1.isSome = true ∧
    maskPoints (r.2.2 (slot .mask)) = Reader.retained I ∧
    r.2.2 (slot .grid) = unary (I.n+49) ∧
    r.2.2 (slot .base) = unary (Reader.scale 0) := by
  obtain ⟨l, tr⟩ := entry_scale_trace site I h d
  obtain ⟨u, store, run⟩ := Replay.follow tr (callCells I d) (callCells_eq I d) 0
  rw [Nat.zero_add] at run
  change Replay.run P (entryFrontTicks I.n) (some site.beginAt) (callCells I d) =
    (0, some l, u) at run
  dsimp only [entryView, Replay.view]
  rw [run]
  dsimp only
  rw [store]
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · change maskPoints (Reader.bits (bit I d.index) (limit I)) = _
    rw [mask_points]
    have kept := Reader.retained_round I d.index
    rw [show (Points.order I d.index).length = (Exec.core I).length from
      Points.pick_length I d.index] at kept
    unfold bit limit
    simpa only [vertex_card] using kept
  · change unary (limit I) = _
    rw [limit, h]; rfl

end HasseCounting.Stack.SampleSweep.Segment
