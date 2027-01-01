import HasseSlotFrames

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Reg Arith Routines Odometer
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def initSlots : Flow Reg :=
  .seq (copyWord core (work 10) tmp aux) <|
  .seq (copyWord core (work 10) tmp aux) <|
  .seq (put (work 10) true) <|
  .seq (put (work 10) true) seedSlots

noncomputable def packedRoot (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :=
  (bank (context I j) (width I) (Reader.retained I).length rest out)
    [point ↦ unary t][z ↦ enc (width I) t][work 0 ↦ Child.packed (width I) _ (Points.roundP I j)]

noncomputable def seededRoot (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :=
  let M := 2*(Exec.core I).length+2
  slotState (packedRoot I j t rest out) M (List.ofFn (fun _ : Fin M => 1)) List.nil 0

/-- Two copies of the core length, two pushes and the slot seeding loop. -/
def initTicks (h : ℕ) := 2*(3*h+3)+2+((2*h+2)*3+(2*h+2)+2)

theorem initSlots_exact (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :
    Runs initSlots (packedRoot I j t rest out) (seededRoot I j t rest out)
      (initTicks (Exec.core I).length) := by
  let v := packedRoot I j t rest out
  let h := (Exec.core I).length
  let M := 2*h+2
  have a1 := copyWord_runs (A := core) (B := work 10) (T := tmp) (T' := aux)
    (by decide) (s := v) rfl rfl
  rw [show v core = unary h from rfl,show v (work 10) = List.nil from rfl,
    List.append_nil,length_unary] at a1
  let u := v[work 10 ↦ unary h]
  have a2 := copyWord_runs (A := core) (B := work 10) (T := tmp) (T' := aux)
    (by decide) (s := u) rfl rfl
  rw [show u core = unary h from rfl,show u (work 10) = unary h from rfl,
    ← unary_add,length_unary] at a2
  let q := u[work 10 ↦ unary (h+h)]
  have eq : q[work 10 ↦ true :: q (work 10)][work 10 ↦ true ::
      (q[work 10 ↦ true :: q (work 10)]) (work 10)] = slotState v M List.nil List.nil 0 := by
    funext x
    by_cases e : x = work 10
    · subst x
      change true :: true :: unary (h+h) = unary M
      rw [show M = h+h+1+1 by unfold M; omega,unary_succ,unary_succ]
    by_cases e4 : x = work 4
    · subst x; rfl
    by_cases e5 : x = work 5
    · subst x; rfl
    by_cases e6 : x = work 6
    · subst x; rfl
    by_cases e7 : x = work 7
    · subst x; rfl
    by_cases e8 : x = work 8
    · subst x; rfl
    by_cases e9 : x = work 9
    · subst x; rfl
    simp [q,u,slotState,e,e4,e5,e6,e7,e8,e9]
  have a4 := seedSlots_exact v M List.nil
  rw [← eq] at a4
  refine (a1.seq (a2.seq ((put_runs (work 10) true q).seq
    ((put_runs (work 10) true _).seq a4)))).congr rfl ?_
  unfold initTicks M h
  omega

theorem initSlots_runs (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :
    RunsLE initSlots (packedRoot I j t rest out) (seededRoot I j t rest out) (emptyTime I) := by
  refine (initSlots_exact I j t rest out).le ?_
  have hh := Finset.card_le_univ (Exec.core I).toFinset
  rw [List.toFinset_card_of_nodup (core_nodup I),vertex_card] at hh
  have hw : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
  unfold Points.interpWidth at hw
  refine le_trans ?_ (emptyTime_square I)
  have hc : width I ≤ (width I)^2 := Nat.le_self_pow (by decide) _
  unfold initTicks
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) I.n]

structure SeededSolver where
  solve : Flow Reg
  time : Input → ℕ
  point : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out,
    let v := bank (context I j) (width I) (Reader.retained I).length rest out
    RunsLE solve (seededRoot I j t rest out)
      (v[z ↦ enc (width I) t][total ↦ enc (width I) (numerator I j t)]) (time I)
  multiplier : ℕ → ℕ
  prim : Nat.Primrec multiplier
  degree : ℕ
  bound : ∀ I k, hasCoverAtMost I k →
    time I ≤ multiplier k * (I.n+1)^degree

noncomputable def SeededSolver.complete (s : SeededSolver) : NonemptySolver where
  solve := .seq initSlots s.solve
  time := fun I => emptyTime I + s.time I
  point := fun I j hj hv ho t ht rest out =>
    ((initSlots_runs I j t rest out).seq (s.point I j hj hv ho t ht rest out))
  multiplier := fun k => emptyFactor k + s.multiplier k
  prim := plus emptyFactor_prim s.prim
  degree := max 7 s.degree
  bound := by
    intro I k hk
    rw [Nat.add_mul]
    have pos : 0 < I.n + 1 := Nat.succ_pos _
    exact Nat.add_le_add
      ((emptyTime_bound I hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_left _ _))))
      ((s.bound I k hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_right _ _))))

theorem headline_of_seeded (s : SeededSolver) : HasseCoverCountingFPT :=
  headline_of_nonempty s.complete

end HasseCounting.Stack.SampleSweep
