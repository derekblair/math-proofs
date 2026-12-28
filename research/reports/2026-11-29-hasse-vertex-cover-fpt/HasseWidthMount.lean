import HasseWidthRoute
import HasseEntryScale

/-! Keep the *address* of an arbitrary source in finishWidth when
passing through the two routine embeddings. This determines the
instruction to issue at a packed state, including its continuation. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def inside (p : Flow Reg) : Site (asRoutine p).prog p where
  addr := Sum.inl
  next := .inr ()
  read := Sum.elim some (fun _ => none)
  read_eq := by intro i x; cases i <;> simp
  placed _ := rfl

variable {L : Type} {P : Program Bus L}

private theorem lift_to (p : Flow Reg) (a b : p.Lbl)
    (site : Site P (invoke p a wire)) (rest : Store Bus) {s t : Store Reg} {m : ℕ}
    (tr : Trace (asRoutine p).prog (some (.inl a)) s (some (.inl b)) t m) :
    Trace P (some site.beginAt) (wire.embed rest s)
      (some (site.addr (.inl b))) (wire.embed rest t) m := by
  let r := (asRoutine p).onto wire.map
  have inner : Mounted r.prog wire (asRoutine p) Sum.inl Sum.inr :=
    fun x => by rw [Sum.elim_inl_inr]; rfl
  have outer : Mounted P (Rename.id Bus) r (fun x => site.addr (.inl x))
      (fun _ => site.next) := fun x => site.placed (.inl x)
  have first := trace_mount_aux inner rest tr rfl
  rw [Sum.elim_inl_inr] at first
  have renamed : Trace r.prog (some (.inl a)) (wire.embed rest s)
      (some (.inl b)) (wire.embed rest t) m := first
  exact trace_mount_aux outer rest renamed rfl

def widthLabel (site : Site P pairedInterpolation) (x : finishWidth.Lbl) : L :=
  site.right.left.addr (.inl (.inr (.inl (.inr x))))

/-- The height calculations use the actual scale, size and parked
words. Neither a duration for the solver nor a label equality
oracle is required. -/
theorem width_position (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) (s : Store Reg)
    (seed : s = scaled (context I d.index) (limit I) (bit I d.index) (Reader.scale 0))
    (j : ℕ) (lt : j < finishCost 66283 I.n) :
    let x := (widthRoute 66283 I.n s).point j
    Trace P (some site.beginAt) (before I d) (some (widthLabel site x.1))
      (wire.embed (before I d) (Packed.unpack x.2)) (entryFrontTicks I.n + j) := by
  have grid := (gridDuration_spec I d).2
  rw [gridDuration_eq, h, gridTicks_compact, Minor.zero_grid_visits, zero_grid] at grid
  have cleanEq : cleanCost 0 I.n = I.n+60 := by
    change 1*(2*1+(I.n+49+1))+1 + 2 + 0 + 2*(0*2*(1*(2*1+(I.n+49+1))+1)) + 5 = _
    ring
  let p := Flow.seq clean (.seq prepare pairedSweep)
  let loc := inside p
  have left := (clean_runs (context I d.index) (limit I) (bit I d.index)).trace loc.left.placed
  have right := (buildScale_exact (context I d.index) (limit I) (bit I d.index)).trace
    loc.right.left.left.placed
  have scale := left.append right
  rw [show (context I d.index).h = 0 from h, zero_scale,
    show (context I d.index).n = I.n from rfl, cleanEq] at scale
  have more := (width_route_valid 66283 I.n s loc.right.left.right).2 j lt
  have read : Packed.unpack (widthSeed 66283 I.n s) =
      scaled (context I d.index) (limit I) (bit I d.index) (Reader.scale 0) := by
    rw [seed]
    exact width_seed (context I d.index) (limit I) (bit I d.index) (Reader.scale 0)
  rw [read] at more
  let x := (widthRoute 66283 I.n s).point j
  have tr := lift_to p (.inl (.inl (.inl ()))) (.inr (.inl (.inr x.1)))
    site.right.left (before I d) (scale.append more)
  rw [show entryFrontTicks I.n + j =
    j + (333893 + (I.n+60)) + entryGridTicks I.n by unfold entryFrontTicks; omega]
  exact (grid.trace site.left.placed).append tr

end HasseCounting.Stack.SampleSweep.Segment
