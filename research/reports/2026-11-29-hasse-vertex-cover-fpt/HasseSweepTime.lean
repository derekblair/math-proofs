import HasseSampleRound

/-! Exact time from the grid mask to the sample records. Each point
is presented to the kernel with the pending points and the records
already written. Its observed numerator supplies the next context. -/
namespace HasseCounting.Stack.SampleSweep
open Arith Routines Reg
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- Point, pending points and table so far ↦ elapsed time and numerator word. -/
abbrev Measurement := ℕ → List ℕ → List Bool → ℕ × List Bool

def Measures (read : Measurement) (p : Flow Reg) (u : Context) (W k : ℕ)
    (ts : List ℕ) (num : ℕ → ℤ) : Prop :=
  ∀ t ∈ ts, ∀ rest out,
    let v := bank u W k rest out
    (read t rest out).2 = enc W (num t) ∧
      Runs p (v[point ↦ unary t][z ↦ enc W t])
        (v[z ↦ enc W t][total ↦ enc W (num t)]) (read t rest out).1

/-- The actual order of calls is the reverse of the stored table. -/
def solveLog (read : Measurement) (W : ℕ) : List ℕ → List Bool → List ℕ
  | [], _ => []
  | t :: ts, out =>
    let r := read t ts out
    r.1 :: solveLog read W ts ((enc W t ++ r.2) ++ out)

theorem solveLog_length (read : Measurement) (W : ℕ) (ts : List ℕ) (out : List Bool) :
    (solveLog read W ts out).length = ts.length := by
  induction ts generalizing out with
  | nil => rfl
  | cons t ts ih => simp only [solveLog, List.length_cons, ih]

/-- Reader, reversal, loop tests, point conversions, record writes and
the common denominator. W includes the sign bit. -/
def sweepCharge (G W a S : ℕ) :=
  (9*W+16)*S + (11*W+23)*a + 3*G + 3*W + 7

variable {read : Measurement} {p : Flow Reg} {u : Context} {w k : ℕ}
  {ts : List ℕ} {num : ℕ → ℤ}

theorem sweep_exact (H : Measures read p u (w+1) k ts num) (out : List Bool) :
    Runs (sweep p) (bank u (w+1) k ts out)
      (bank u (w+1) k List.nil ((ts.reverse.map (record (w+1) num)).flatten ++ out))
      ((9*(w+1)+12)*ts.sum + (11*(w+1)+15)*ts.length + 1 +
        (solveLog read (w+1) ts out).sum) := by
  induction ts generalizing out with
  | nil =>
    simp only [List.length_nil, List.sum_nil, mul_zero, zero_add, add_zero,
      List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append, solveLog]
    refine Runs.exit (Prod.ext rfl ?_)
    funext x
    cases x <;> rfl
  | cons t ts ih =>
    have tailRun := ih (fun x hx => H x (List.mem_cons_of_mem _ hx))
      (record (w+1) num t ++ out)
    obtain ⟨word, run⟩ := H t List.mem_cons_self ts out
    have step := emit_exact (num := num) t ts out run
    have test := Census.peek_ulist_cons samples t ts (s := bank u (w+1) k (t::ts) out) rfl
    refine (Runs.again test step tailRun).congr ?_ ?_
    · simp [List.append_assoc]
    · simp only [solveLog, word, record, List.sum_cons, List.length_cons, overhead]
      ring

/-- Reverse the unary list, run the measured kernels and write one.
The two failed loop tests are included even with no retained points. -/
theorem evaluate_exact (H : Measures read p u (w+1) ts.length ts num) :
    Runs (evaluate p) (input u (w+1) ts) (output u (w+1) ts num)
      (2*ts.sum + 4*ts.length + 1 +
        ((9*(w+1)+12)*ts.sum + (11*(w+1)+15)*ts.length + 1 +
          (solveLog read (w+1) ts.reverse List.nil).sum + (3*w+7))) := by
  have transfer := transferAll_runs (A := source) (B := samples) (T := tmp)
    (by decide) (by decide) (by decide) ts (s := input u (w+1) ts) rfl rfl
  have eq : (input u (w+1) ts)[source ↦ []][samples ↦
      ulist ts.reverse ++ input u (w+1) ts samples] =
      bank u (w+1) ts.length ts.reverse List.nil := by
    rw [show input u (w+1) ts samples = [] from rfl, List.append_nil]
    funext x
    cases x <;> rfl
  rw [eq, sum_map_affine] at transfer
  have rev : Measures read p u (w+1) ts.length ts.reverse num :=
    fun t ht => H t (List.mem_reverse.mp ht)
  have run := sweep_exact rev List.nil
  rw [List.reverse_reverse, List.append_nil, List.sum_reverse, List.length_reverse,
    records_eq] at run
  exact transfer.seq (run.seq (oneWord_runs (W := pw) (W' := tmp) (A := den)
    (by decide) w (s := bank u (w+1) ts.length List.nil _) rfl rfl rfl))

theorem fromMask_exact (test : ℕ → Bool) (G : ℕ)
    (H : Measures read p u (w+1) (Reader.kept test G).length (Reader.kept test G) num) :
    let nodes := Reader.kept test G
    Runs (fromMask p) (masked u (w+1) G test) (output u (w+1) nodes num)
      (sweepCharge G (w+1) nodes.length nodes.sum +
        (solveLog read (w+1) nodes.reverse List.nil).sum) := by
  let v := masked u (w+1) G test
  have scan := Reader.reader_exact (Mask := mask) (G := grid) (F := save) (P := source)
    (C := idx) (T := aux) (by decide) test G v rfl rfl rfl rfl
  rw [show v source = [] from rfl, show v idx = [] from rfl,
    List.append_nil, List.append_nil] at scan
  have first : Runs (Reader.reader mask grid save source idx aux) v
      (input u (w+1) (Reader.kept test G)) (Reader.readerTicks G (Reader.kept test G)) := by
    refine scan.congr ?_ rfl
    funext x
    cases x <;> rfl
  dsimp only
  refine (first.seq (evaluate_exact H)).congr rfl ?_
  unfold Reader.readerTicks sweepCharge
  ring

end HasseCounting.Stack.SampleSweep
