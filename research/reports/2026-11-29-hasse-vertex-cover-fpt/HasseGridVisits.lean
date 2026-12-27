import HasseGridClock

/-! The original grid duration as finite sums over table positions,
grid points and tuples of the minor and determinant sweeps. Each point
contributes independently, including its determinant bits and failures.
The isolated bounded trials serve as comparisons for the formulas. -/
namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

def gridWire (i : Grid.Reg) : Bus := layout (.grid i)
def minorWire (i : Minor.Reg) : Bus := gridWire (.minor i)

theorem gridWire_inj : Function.Injective gridWire :=
  fun _ _ e => Layout.Reg.grid.inj (mount.inj e)

theorem minorWire_inj : Function.Injective minorWire :=
  fun _ _ e => Grid.Reg.minor.inj (gridWire_inj e)

private def minorBack : Bus → Minor.Reg
  | .work (.reg .a) => .Mz
  | .work (.reg .b) => .Cn
  | .work (.reg .z) => .det .wid
  | .work (.grid (.grid (.minor x))) => x
  | _ => .Bad

def minorPort (k : Bus) := decide (minorWire (minorBack k) = k)

theorem minor_support : (Minor.minors minorWire).onStacks minorPort = true := by
  rfl

def minorCells (M c W : ℕ) (P : ℕ → ℕ → ℤ) : Replay.Cells Bus :=
  [(minorWire .Mz, unary M), (minorWire .Cn, unary c),
   (minorWire (.det .wid), unary (W+1)),
   (minorWire .Ptab, (Minor.pTable M c W P).flatten)]

/-- Return both the sweep duration and the length of the failure stack.
Use a time outside the budget to indicate a timeout. -/
def minorTrial (M c W : ℕ) (P : ℕ → ℕ → ℤ) : ℕ × ℕ :=
  let limit := Minor.minorsCost M c W
  match Replay.flowTrial (Minor.minors minorWire) (minorCells M c W P) limit with
  | none => (limit+1, 0)
  | some (m, u) => (m, (u (minorWire .Bad)).length)

/-- Evaluate each minor formula on the integer table at this point. -/
def minorStats (M c W : ℕ) (P : ℕ → ℕ → ℤ) : ℕ × ℕ :=
  (Minor.minorsTicks M c W P, Minor.minorsBad W P c M)

private theorem minorCells_clear (M c W : ℕ) (P : ℕ → ℕ → ℤ)
    (x : Minor.Reg) (hx : x ∉ [Minor.Reg.Mz,.Cn,.det .wid,.Ptab]) :
    Replay.store (minorCells M c W P) (minorWire x) = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  simp [minorCells, Replay.store, minorWire_inj.ne hx.1, minorWire_inj.ne hx.2.1,
    minorWire_inj.ne hx.2.2.1, minorWire_inj.ne hx.2.2.2]

theorem minorTrial_eq (M c W : ℕ) (P : ℕ → ℕ → ℤ) :
    minorTrial M c W P = minorStats M c W P := by
  have clear := minorCells_clear M c W P
  have fr : Minor.Frame minorWire M c W (Minor.pTable M c W P)
      (Replay.store (minorCells M c W P)) :=
    ⟨rfl, rfl, rfl, rfl, fun x hx => clear x (fun h => hx (List.mem_append_left _ h))⟩
  have run := Minor.minors_exact minorWire_inj fr (fun x hx => by
    refine clear x ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide)
  have finished := Replay.flowTrial_cutoff (v := minorCells M c W P) run rfl
    (Minor.minorsCost M c W)
  rw [ite_eq_left (Minor.minorsTicks_le M c W P)] at finished
  simp only [minorTrial, minorStats, finished, Function.update_self, clear .Bad (by decide),
    List.append_nil, length_unary]

theorem minorStats_eq {M c W m : ℕ} {P : ℕ → ℕ → ℤ}
    (visit : Grid.MinorVisit gridWire M c W P m) :
    minorStats M c W P = (m, Minor.minorsBad W P c M) := by
  obtain ⟨bound, s, u, run, bad, mz, cn, wid, tab, clear⟩ := visit
  change Runs (Minor.minors minorWire) s u m at run
  have same (x : Minor.Reg) : Replay.store (minorCells M c W P) (minorWire x) =
      s (minorWire x) := by
    by_cases hx : x ∈ [Minor.Reg.Mz,.Cn,.det .wid,.Ptab]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mz.symm
      · exact cn.symm
      · exact wid.symm
      · exact tab.symm
    · exact (minorCells_clear M c W P x hx).trans (clear x hx).symm
  obtain ⟨v, isolated, agree⟩ := run.onStacks minor_support (Replay.store (minorCells M c W P))
    (fun k hk => by
      have eq : minorWire (minorBack k) = k := of_decide_eq_true hk
      simpa only [eq] using same (minorBack k))
  have out : v (minorWire .Bad) = unary (Minor.minorsBad W P c M) :=
    (agree (minorWire .Bad) rfl).trans bad
  have finished := Replay.flowTrial_cutoff (v := minorCells M c W P) isolated rfl
    (Minor.minorsCost M c W)
  rw [ite_eq_left bound] at finished
  rw [← minorTrial_eq]
  simp only [minorTrial, finished, out, length_unary]

def measuredFilter (M c W G : ℕ) (D B : ℕ → ℕ → ℤ) :=
  Grid.filterTicks M c W G fun j => minorStats M c W (Grid.pt D B (j+1))

theorem measuredFilter_le (M c W G : ℕ) (D B : ℕ → ℕ → ℤ) :
    measuredFilter M c W G D B ≤ Grid.filterCost M c W G :=
  Grid.filterTicks_le
    (m := fun j => Minor.minorsTicks M c W (Grid.pt D B (j+1)))
    (failures := fun j => Minor.minorsBad W (Grid.pt D B (j+1)) c M)
    (fun j _ => Minor.minorsTicks_le M c W (Grid.pt D B (j+1)))
    (fun j _ => Grid.minorsBad_le W (Grid.pt D B (j+1)) c M)

theorem measuredFilter_runs {M c W G : ℕ} {D B : ℕ → ℕ → ℤ} {s : Store Bus}
    (hs : Grid.Start gridWire M c W G D B s) :
    Runs (Grid.filter gridWire) s
      (Function.update s (gridWire .Mask) (Grid.maskBits W D B c M G ++ s (gridWire .Mask)))
      (measuredFilter M c W G D B) := by
  obtain ⟨m, visits, run⟩ := Grid.filter_exact gridWire_inj hs
  refine run.congr rfl ?_
  unfold measuredFilter
  exact Grid.filterTicks_congr fun j hj => (minorStats_eq (visits j hj)).symm

/-- Begin after the sizes flow by writing its two output stacks. -/
def tableCells (h n : ℕ) :=
  Replay.write (layout .Wd) (unary (Layout.width h n + 1))
    (Replay.write (layout (.grid .G)) (unary (Layout.points h n)) (gridCells h n))

def tableTicks (h n : ℕ) :=
  let limit := Layout.tablesCost (Layout.width h n) h
  match Replay.flowTrial (Layout.tables layout) (tableCells h n) limit with
  | none => limit+1
  | some (m, _) => m

/-- The table trial agrees with the arithmetic formula at the original width. -/
theorem tableTicks_eq (h n : ℕ) : tableTicks h n = Layout.tablesTicks (Layout.width h n) h := by
  have ready := Layout.start_of_sizes mount.inj (gridCells_input h n)
  have tab := Layout.tables_exact mount.inj ready
  have eq := Replay.flowTrial_cutoff (v := tableCells h n) tab
    (by simp only [tableCells, Replay.store_write]) (Layout.tablesCost (Layout.width h n) h)
  rw [ite_eq_left (Layout.tablesTicks_le (Layout.width h n) h)] at eq
  simp only [tableTicks, eq]

/-- The whole grid at the original width, without replaying any flow. -/
def splitGridTicks (h n : ℕ) :=
  Layout.sizesTicks h n + (Layout.tablesTicks (Layout.width h n) h +
    measuredFilter (2*h+2) (h*(h+3)) (Layout.width h n) (Layout.points h n)
      (Grid.acceptZ h) Grid.powerZ)

theorem splitGridTicks_le (h n : ℕ) : splitGridTicks h n ≤ Layout.gridOfCost h n :=
  Nat.add_le_add (Layout.sizesTicks_le h n)
    (Nat.add_le_add (Layout.tablesTicks_le (Layout.width h n) h)
      (measuredFilter_le (2*h+2) (h*(h+3)) (Layout.width h n) (Layout.points h n)
        (Grid.acceptZ h) Grid.powerZ))

theorem gridCells_exact (h n : ℕ) :
    ∃ t, Runs (Layout.gridOf layout) (Replay.store (gridCells h n)) t (splitGridTicks h n) := by
  have hs := gridCells_input h n
  have sized := Layout.sizes_exact mount.inj hs
  have ready := Layout.start_of_sizes mount.inj hs
  have tab := Layout.tables_exact mount.inj ready
  have filterRun := measuredFilter_runs (Layout.grid_start mount.inj ready)
  exact ⟨_, sized.seq (tab.seq filterRun)⟩

theorem gridTicks_split (h n : ℕ) : gridTicks h n = splitGridTicks h n := by
  obtain ⟨t, run⟩ := gridCells_exact h n
  have eq : (observeGrid h n).result = (splitGridTicks h n, t) :=
    (doubling_spec (gridCells_reach h n) (Replay.flowTrial_cutoff run rfl)).1
  rw [gridTicks, eq]

theorem gridDuration_split (I : HasseVertexCoverFPT.Input) (d : Cut) :
    gridDuration I d = splitGridTicks (Exec.core I).length I.n := by
  rw [gridDuration_eq, gridTicks_split]

end HasseCounting.Stack.SampleSweep.Segment
