import HasseConvolutionReplay
import HasseReplayCutoff
import HasseControllerReplay

/-! Link the independently executable convolution to the production
sample kernel, assembled record stack, interpolation word and halt.
Only the stack program is charged against the transition budget. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMGenericMinors
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- Any point can be queried without constructing the full grid. -/
def directValue (I : Input) (j t : ℕ) : ℚ :=
  let c := Points.order I j
  ConvolutionReplay.sample (matrix (Exec.accept c))
    (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)))
    I.n (Exec.tally c) t

theorem directValue_eq (I : Input) (j t : ℕ) (ht : t ∈ Reader.retained I) :
    directValue I j t =
      Exec.point (types (Points.order I j).length)
        (perturb (Points.roundD I j) (Points.roundB I j) t) (fun _ => 1) (Points.roundP I j) := by
  have mem : (t : ℚ) ∈ Exec.grid (Points.roundD I j) (Points.roundB I j)
      (Fintype.card (Vertex I)) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [Reader.retained_grid]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [List.getD_eq_getElem _ _ hi]⟩
  let N := census (Exec.kind (Points.order I j))
  have mass : CoMoMCoefficientGrowth.populationDegree N = I.n :=
    (census_mass _).trans (vertex_card I)
  have tall : Exec.tally (Points.order I j) = ⇑N := funext fun u => (census_apply _ _).symm
  have pop : Points.roundP I j = ⇑(signed N) := by
    funext u
    simp [Points.roundP, signed, N]
  change ConvolutionReplay.sample (Points.roundD I j) (Points.roundB I j) I.n
    (Exec.tally (Points.order I j)) t = _
  rw [tall, pop]
  have eq := ConvolutionReplay.sample_point _ _ N _ mem
  rw [mass] at eq
  exact eq

/-- The original recursive kernel writes the predicted numerator even
with unrelated pending points and completed records on its stacks. -/
theorem directKernel (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) :
    Kernel pairedSample (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) (fun t => (directValue I j t).num)
      (pairedPrograms.multiplier k * (I.n+1)^7) := by
  intro t ht rest out
  dsimp only
  rw [directValue_eq I j t ht]
  exact pairedSample_runs I k hk j hj hv t ht rest out

/-- All records in the order read by Lagrange, on the full mask. -/
theorem directSweep (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) :
    RunsLE pairedSweep
      (masked (context I j) (width I) (limit I)
        (Reader.gridBit (Points.order I j) (Fintype.card (Vertex I))))
      (output (context I j) (width I) (Reader.retained I) (fun t => (directValue I j t).num))
      (factor pairedPrograms.multiplier k * (I.n+1)^8) :=
  (round_with I j _ pairedSample _ (directKernel I k hk j hj hv)).mono
    (round_bound I hk pairedPrograms.multiplier 7 _ le_rfl)

/-- The check evaluates n+1 points. The run on the left still includes
the complete original grid and its own unary width preparation. -/
theorem directInterpolation_clock (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true)
    (B : Store Bus) (hb : ∀ x ∈ scratch, B x = []) (ho : B (.work .out) = []) :
    ∃ t, 4 * (Reader.retained I).length^2 * (width I)^2 ≤ t ∧
      t ≤ (Points.gridFactor k + pointFactor pairedPrograms k) * (I.n+1)^8 ∧
    Runs pairedInterpolation (rest I j B)
      (Function.update (rest I j B) (.work .out)
        (enc (Points.interpWidth I.n) (ConvolutionReplay.orderValue (Points.order I j)).num)) t := by
  have value : ConvolutionReplay.orderValue (Points.order I j) =
      (Cons.interpNat (Points.order I j) : ℚ) := by
    rw [ConvolutionReplay.orderValue_eq, Cons.interpNat_eq]
    simp only [Cons.tally_census]
  rw [value, Rat.num_natCast]
  have grid := Points.grid_round loop_inj mount I j (Points.interpWidth I.n) B hb
  rw [Points.pick_length, vertex_card] at grid
  obtain ⟨g, hg, gr⟩ := grid
  obtain ⟨u, hu, ub, ur⟩ := Points.pointsOf_clock (stage pairedPrograms) I j hj hv B hb ho
  have bound := pointCost_labels pairedPrograms I k hk
  rw [pairedPrograms_degree] at bound
  refine ⟨g+u, hu.trans (Nat.le_add_left _ _), ?_, ?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add (hg.trans (raise (Points.gridOfCost_labels I hk) (Nat.succ_pos _)
      (show 3 ≤ 8 by decide))) (ub.trans bound)
  · rw [← pairedInterpolation_eq]
    exact gr.seq ur

theorem directInterpolation (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true)
    (B : Store Bus) (hb : ∀ x ∈ scratch, B x = []) (ho : B (.work .out) = []) :
    RunsLE pairedInterpolation (rest I j B)
      (Function.update (rest I j B) (.work .out)
        (enc (Points.interpWidth I.n) (ConvolutionReplay.orderValue (Points.order I j)).num))
      ((Points.gridFactor k + pointFactor pairedPrograms k) * (I.n+1)^8) := by
  obtain ⟨t, _, upper, run⟩ := directInterpolation_clock I k hk j hj hv B hb ho
  exact ⟨t, upper, run⟩

end HasseCounting.Stack.SampleSweep
