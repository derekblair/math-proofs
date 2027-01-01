import HasseWidthBuilder
import HasseUnaryPower

/-! Construct the core-dependent parameter on the sample bank. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Layout CoMoMParameterDegree HasseVertexCoverFPT
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

private def bench (u : Context) (G : ℕ) (test : ℕ → Bool)
    (A B C D E F J M : ℕ) : Store Reg
  | .a => unary A
  | .b => unary B
  | .c => unary C
  | .d => unary D
  | .e => unary E
  | .f => unary F
  | .g => unary J
  | .base => unary M
  | i => masked u 0 G test i

private def rows (h : ℕ) := types (2*h)
private def cols (h : ℕ) := 4*h+2

private def dimensions : Flow Reg :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (copyAll core a tmp)
    (dbl a aux tmp))
    (copyAll a b tmp))
    (put b true))
    (copyAll b c tmp))
    (mulU b save c d tmp))
    (copyAll a e tmp))
    (copyAll d e tmp))
    (copyAll b f tmp))
    (dbl f aux tmp))
    (copyAll f g tmp))
    (put g true))
    (dropAll a))
    (dropAll b))
    (dropAll c)

def dimensionsCost (h : ℕ) :=
  (2*h+2) +
  dblCost h +
  (2*(2*h)+2) +
  1 +
  (2*((2*h)+1)+2) +
  mulUCost ((2*h)+1) ((2*h)+1) +
  (2*(2*h)+2) +
  (2*(((2*h)+1)*((2*h)+1))+2) +
  (2*((2*h)+1)+2) +
  dblCost ((2*h)+1) +
  (2*(2*((2*h)+1))+2) +
  1 +
  ((2*h)+1) +
  (((2*h)+1)+1) +
  (((2*h)+1)+1)

private theorem dimensions_exact (u : Context) (G : ℕ) (test : ℕ → Bool) :
    Runs dimensions (bench u G test 0 0 0 0 0 0 0 0)
      (bench u G test 0 0 0 ((2*u.h+1)^2) (rows u.h) (cols u.h) (cols u.h+1) 0) (dimensionsCost u.h) := by
  let h := u.h
  have r0 := copyU_exact (s := bench u G test 0 0 0 0 0 0 0 0) (X := core) (Y := a) (T := tmp) (by decide) (x := h) (y := 0) (v := h) rfl rfl rfl rfl
  have r1 := r0.seq (dbl_exact (P := a) (D := aux) (T := tmp) (by decide) (p := h) rfl rfl rfl)
  have r2 := r1.seq (copyU_exact (X := a) (Y := b) (T := tmp) (by decide) (x := (2*h)) (y := 0) (v := (2*h)) rfl rfl rfl rfl)
  have r3 := r2.seq (putU_exact (A := b) (a := (2*h)) rfl)
  have r4 := r3.seq (copyU_exact (X := b) (Y := c) (T := tmp) (by decide) (x := ((2*h)+1)) (y := 0) (v := ((2*h)+1)) rfl rfl rfl rfl)
  have r5 := r4.seq (mulU_exact' (X := b) (X' := save) (Y := c) (Z := d) (T := tmp) (by decide) (x := ((2*h)+1)) (y := ((2*h)+1)) (z := 0) (v := (((2*h)+1)*((2*h)+1))) rfl rfl rfl rfl rfl rfl)
  have r6 := r5.seq (copyU_exact (X := a) (Y := e) (T := tmp) (by decide) (x := (2*h)) (y := 0) (v := (2*h)) rfl rfl rfl rfl)
  have r7 := r6.seq (copyU_exact (X := d) (Y := e) (T := tmp) (by decide) (x := (((2*h)+1)*((2*h)+1))) (y := (2*h)) (v := ((((2*h)+1)*((2*h)+1))+(2*h))) rfl rfl rfl rfl)
  have r8 := r7.seq (copyU_exact (X := b) (Y := f) (T := tmp) (by decide) (x := ((2*h)+1)) (y := 0) (v := ((2*h)+1)) rfl rfl rfl rfl)
  have r9 := r8.seq (dbl_exact (P := f) (D := aux) (T := tmp) (by decide) (p := ((2*h)+1)) rfl rfl rfl)
  have r10 := r9.seq (copyU_exact (X := f) (Y := g) (T := tmp) (by decide) (x := (2*((2*h)+1))) (y := 0) (v := (2*((2*h)+1))) rfl rfl rfl rfl)
  have r11 := r10.seq (putU_exact (A := g) (a := (2*((2*h)+1))) rfl)
  have r12 := r11.seq (dropU_exact (A := a) (a := (2*h)) rfl)
  have r13 := r12.seq (dropU_exact (A := b) (a := ((2*h)+1)) rfl)
  have r14 := r13.seq (dropU_exact (A := c) (a := ((2*h)+1)) rfl)
  refine r14.congr ?_ rfl
  rw [show (2*h+1)*(2*h+1) = (2*u.h+1)^2 by rw [pow_two],
    show 2*(2*h+1) = cols u.h by unfold cols h; ring,
    show (2*u.h+1)^2 + 2*h = rows u.h by unfold rows types h; ring]
  funext k
  cases k <;> rfl

private def sampleFactorFlow : Flow Reg :=
  .seq (.seq (.seq (.seq (.seq (.seq (dbl d aux tmp)
    (dbl d aux tmp))
    (dbl d aux tmp))
    (dbl d aux tmp))
    (pow2U d save base aux tmp))
    (put base true))
    (dropAll d)

def sampleFactorCharge (h exponentTime : ℕ) :=
  dblCost ((2*h+1)^2) +
  dblCost (2*((2*h+1)^2)) +
  dblCost (2*(2*((2*h+1)^2))) +
  dblCost (2*(2*(2*((2*h+1)^2)))) +
  exponentTime +
  1 +
  ((2*(2*(2*(2*((2*h+1)^2)))))+1)

def sampleFactorFlowCost (h : ℕ) :=
  sampleFactorCharge h (pow2Cost (2*(2*(2*(2*((2*h+1)^2))))))

def sampleFactorFlowTicks (h : ℕ) :=
  sampleFactorCharge h (pow2Ticks (2*(2*(2*(2*((2*h+1)^2))))))

private theorem sampleFactorFlow_exact (u : Context) (G : ℕ) (test : ℕ → Bool) :
    Runs sampleFactorFlow (bench u G test 0 0 0 ((2*u.h+1)^2) (rows u.h) (cols u.h) (cols u.h+1) 0)
      (bench u G test 0 0 0 0 (rows u.h) (cols u.h) (cols u.h+1) (1+Reader.countFactor u.h)) (sampleFactorFlowTicks u.h) := by
  unfold Reader.countFactor sampleFactorFlowTicks sampleFactorCharge
  generalize (2*u.h+1)^2 = q
  let h := u.h
  have r0 := dbl_exact (s := bench u G test 0 0 0 q (rows h) (cols h) (cols h+1) 0) (P := d) (D := aux) (T := tmp) (by decide) (p := q) rfl rfl rfl
  have r1 := r0.seq (dbl_exact (P := d) (D := aux) (T := tmp) (by decide) (p := (2*q)) rfl rfl rfl)
  have r2 := r1.seq (dbl_exact (P := d) (D := aux) (T := tmp) (by decide) (p := (2*(2*q))) rfl rfl rfl)
  have r3 := r2.seq (dbl_exact (P := d) (D := aux) (T := tmp) (by decide) (p := (2*(2*(2*q)))) rfl rfl rfl)
  have r4 := r3.seq (pow2U_exact (E := d) (E' := save) (P := base) (D := aux) (T := tmp) (by decide) (e := (2*(2*(2*(2*q))))) rfl rfl rfl rfl rfl)
  have r5 := r4.seq (putU_exact (A := base) (a := (2^(2*(2*(2*(2*q)))))) rfl)
  have r6 := r5.seq (dropU_exact (A := d) (a := (2*(2*(2*(2*q))))) rfl)
  refine r6.congr ?_ rfl
  funext k
  cases k <;> simp [bench, masked, bank, h, show unary 0 = [] from rfl]
  apply congrArg unary
  rw [Nat.add_comm]
  congr 2
  ring

private def degreeFlow : Flow Reg :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (pow2U e save a aux tmp)
    (pow2U f save c aux tmp))
    (mulU a save c b tmp))
    (dropAll a))
    (dropAll c))
    (mulU g save f d tmp))
    (mulU b save d a tmp))
    (dropAll b))
    (dropAll d)

def degreeCharge (h rowTime colTime : ℕ) :=
  rowTime +
  colTime +
  mulUCost (2^(rows h)) (2^(cols h)) +
  ((2^(rows h))+1) +
  ((2^(cols h))+1) +
  mulUCost (cols h+1) (cols h) +
  mulUCost ((2^(rows h))*(2^(cols h))) ((cols h+1)*(cols h)) +
  (((2^(rows h))*(2^(cols h)))+1) +
  (((cols h+1)*(cols h))+1)

def degreeFlowCost (h : ℕ) :=
  degreeCharge h (pow2Cost (rows h)) (pow2Cost (cols h))

def degreeFlowTicks (h : ℕ) :=
  degreeCharge h (pow2Ticks (rows h)) (pow2Ticks (cols h))

private theorem degreeFlow_exact (u : Context) (G : ℕ) (test : ℕ → Bool) :
    Runs degreeFlow (bench u G test 0 0 0 0 (rows u.h) (cols u.h) (cols u.h+1) (1+Reader.countFactor u.h))
      (bench u G test (degreeBound (rows u.h) (cols u.h)) 0 0 0 (rows u.h) (cols u.h) (cols u.h+1) (1+Reader.countFactor u.h)) (degreeFlowTicks u.h) := by
  let h := u.h
  have r0 := pow2U_exact (s := bench u G test 0 0 0 0 (rows h) (cols h) (cols h+1) (1+Reader.countFactor h)) (E := e) (E' := save) (P := a) (D := aux) (T := tmp) (by decide) (e := (rows h)) rfl rfl rfl rfl rfl
  have r1 := r0.seq (pow2U_exact (E := f) (E' := save) (P := c) (D := aux) (T := tmp) (by decide) (e := (cols h)) rfl rfl rfl rfl rfl)
  have r2 := r1.seq (mulU_exact' (X := a) (X' := save) (Y := c) (Z := b) (T := tmp) (by decide) (x := (2^(rows h))) (y := (2^(cols h))) (z := 0) (v := ((2^(rows h))*(2^(cols h)))) rfl rfl rfl rfl rfl rfl)
  have r3 := r2.seq (dropU_exact (A := a) (a := (2^(rows h))) rfl)
  have r4 := r3.seq (dropU_exact (A := c) (a := (2^(cols h))) rfl)
  have r5 := r4.seq (mulU_exact' (X := g) (X' := save) (Y := f) (Z := d) (T := tmp) (by decide) (x := (cols h+1)) (y := (cols h)) (z := 0) (v := ((cols h+1)*(cols h))) rfl rfl rfl rfl rfl rfl)
  have r6 := r5.seq (mulU_exact' (X := b) (X' := save) (Y := d) (Z := a) (T := tmp) (by decide) (x := ((2^(rows h))*(2^(cols h)))) (y := ((cols h+1)*(cols h))) (z := 0) (v := (((2^(rows h))*(2^(cols h)))*((cols h+1)*(cols h)))) rfl rfl rfl rfl rfl rfl)
  have r7 := r6.seq (dropU_exact (A := b) (a := ((2^(rows h))*(2^(cols h)))) rfl)
  have r8 := r7.seq (dropU_exact (A := d) (a := ((cols h+1)*(cols h))) rfl)
  refine r8.congr ?_ rfl
  funext k
  cases k <;> simp [bench, masked, bank, h, show unary 0 = [] from rfl]
  rfl

private def entryFlow : Flow Reg :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (mulU e save a b tmp)
    (put b true))
    (dropAll a))
    (powerU e save c g aux one tmp))
    (mulU b save c a tmp))
    (put a true))
    (dropAll b))
    (dropAll c))
    (dropAll g)

def entryCharge (h entryTime : ℕ) :=
  mulUCost (rows h) (degreeBound (rows h) (cols h)) +
  1 +
  ((degreeBound (rows h) (cols h))+1) +
  entryTime +
  mulUCost (((rows h)*(degreeBound (rows h) (cols h)))+1) ((cols h+1)^(rows h)) +
  1 +
  ((((rows h)*(degreeBound (rows h) (cols h)))+1)+1) +
  (((cols h+1)^(rows h))+1) +
  ((cols h+1)+1)

def entryFlowCost (h : ℕ) :=
  entryCharge h (powerCost (cols h+1) (rows h))

def entryFlowTicks (h : ℕ) :=
  entryCharge h (powerTicks (cols h+1) (rows h))

private theorem entryFlow_exact (u : Context) (G : ℕ) (test : ℕ → Bool) :
    Runs entryFlow (bench u G test (degreeBound (rows u.h) (cols u.h)) 0 0 0 (rows u.h) (cols u.h) (cols u.h+1) (1+Reader.countFactor u.h))
      (bench u G test (entryFactor (rows u.h) (cols u.h)) 0 0 0 (rows u.h) (cols u.h) 0 (1+Reader.countFactor u.h)) (entryFlowTicks u.h) := by
  let h := u.h
  have r0 := mulU_exact' (s := bench u G test (degreeBound (rows h) (cols h)) 0 0 0 (rows h) (cols h) (cols h+1) (1+Reader.countFactor h)) (X := e) (X' := save) (Y := a) (Z := b) (T := tmp) (by decide) (x := (rows h)) (y := (degreeBound (rows h) (cols h))) (z := 0) (v := ((rows h)*(degreeBound (rows h) (cols h)))) rfl rfl rfl rfl rfl rfl
  have r1 := r0.seq (putU_exact (A := b) (a := ((rows h)*(degreeBound (rows h) (cols h)))) rfl)
  have r2 := r1.seq (dropU_exact (A := a) (a := (degreeBound (rows h) (cols h))) rfl)
  have r3 := r2.seq (powerU_exact (E := e) (E' := save) (P := c) (B := g) (D := aux) (U := one) (T := tmp) (by decide) (e := (rows h)) (b := (cols h+1)) rfl rfl rfl rfl rfl rfl rfl)
  have r4 := r3.seq (mulU_exact' (X := b) (X' := save) (Y := c) (Z := a) (T := tmp) (by decide) (x := (((rows h)*(degreeBound (rows h) (cols h)))+1)) (y := ((cols h+1)^(rows h))) (z := 0) (v := ((((rows h)*(degreeBound (rows h) (cols h)))+1)*((cols h+1)^(rows h)))) rfl rfl rfl rfl rfl rfl)
  have r5 := r4.seq (putU_exact (A := a) (a := ((((rows h)*(degreeBound (rows h) (cols h)))+1)*((cols h+1)^(rows h)))) rfl)
  have r6 := r5.seq (dropU_exact (A := b) (a := (((rows h)*(degreeBound (rows h) (cols h)))+1)) rfl)
  have r7 := r6.seq (dropU_exact (A := c) (a := ((cols h+1)^(rows h))) rfl)
  have r8 := r7.seq (dropU_exact (A := g) (a := (cols h+1)) rfl)
  refine r8.congr ?_ rfl
  funext k
  cases k <;> simp [bench, masked, bank, h, show unary 0 = [] from rfl]
  apply congrArg unary
  unfold entryFactor gridFactor
  ac_rfl

private def scaleFlow : Flow Reg :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (mulU e save a b tmp)
    (put b true))
    (dropAll a))
    (copyAll e f tmp))
    (put f true))
    (copyAll e f tmp))
    (mulU b save f c tmp))
    (put c true))
    (dropAll b))
    (dropAll e))
    (dropAll f))
    (copyAll c base tmp))
    (dropAll c)

def scaleFlowCost (h : ℕ) :=
  mulUCost (rows h) (entryFactor (rows h) (cols h)) +
  1 +
  ((entryFactor (rows h) (cols h))+1) +
  (2*(rows h)+2) +
  1 +
  (2*(rows h)+2) +
  mulUCost (((rows h)*(entryFactor (rows h) (cols h)))+1) ((rows h)+(((rows h)+(cols h))+1)) +
  1 +
  ((((rows h)*(entryFactor (rows h) (cols h)))+1)+1) +
  ((rows h)+1) +
  (((rows h)+(((rows h)+(cols h))+1))+1) +
  (2*(((((rows h)*(entryFactor (rows h) (cols h)))+1)*((rows h)+(((rows h)+(cols h))+1)))+1)+2) +
  ((((((rows h)*(entryFactor (rows h) (cols h)))+1)*((rows h)+(((rows h)+(cols h))+1)))+1)+1)

private theorem scaleFlow_exact (u : Context) (G : ℕ) (test : ℕ → Bool) :
    Runs scaleFlow (bench u G test (entryFactor (rows u.h) (cols u.h)) 0 0 0 (rows u.h) (cols u.h) 0 (1+Reader.countFactor u.h))
      (bench u G test 0 0 0 0 0 0 0 (Reader.scale u.h)) (scaleFlowCost u.h) := by
  unfold scaleFlowCost Reader.scale bitFactor
  change Runs _ _ (bench u G test 0 0 0 0 0 0 0
    (1 + Reader.countFactor u.h + ((1+rows u.h*entryFactor (rows u.h) (cols u.h))*
      (cols u.h+rows u.h+1+rows u.h)+1))) _
  generalize entryFactor (rows u.h) (cols u.h) = v
  generalize Reader.countFactor u.h = w
  generalize rows u.h = r
  generalize cols u.h = m
  have r0 := mulU_exact' (s := bench u G test v 0 0 0 r m 0 (1+w)) (X := e) (X' := save) (Y := a) (Z := b) (T := tmp) (by decide) (x := r) (y := v) (z := 0) (v := (r*v)) rfl rfl rfl rfl rfl rfl
  have r1 := r0.seq (putU_exact (A := b) (a := (r*v)) rfl)
  have r2 := r1.seq (dropU_exact (A := a) (a := v) rfl)
  have r3 := r2.seq (copyU_exact (X := e) (Y := f) (T := tmp) (by decide) (x := r) (y := m) (v := (r+m)) rfl rfl rfl rfl)
  have r4 := r3.seq (putU_exact (A := f) (a := (r+m)) rfl)
  have r5 := r4.seq (copyU_exact (X := e) (Y := f) (T := tmp) (by decide) (x := r) (y := ((r+m)+1)) (v := (r+((r+m)+1))) rfl rfl rfl rfl)
  have r6 := r5.seq (mulU_exact' (X := b) (X' := save) (Y := f) (Z := c) (T := tmp) (by decide) (x := ((r*v)+1)) (y := (r+((r+m)+1))) (z := 0) (v := (((r*v)+1)*(r+((r+m)+1)))) rfl rfl rfl rfl rfl rfl)
  have r7 := r6.seq (putU_exact (A := c) (a := (((r*v)+1)*(r+((r+m)+1)))) rfl)
  have r8 := r7.seq (dropU_exact (A := b) (a := ((r*v)+1)) rfl)
  have r9 := r8.seq (dropU_exact (A := e) (a := r) rfl)
  have r10 := r9.seq (dropU_exact (A := f) (a := (r+((r+m)+1))) rfl)
  have r11 := r10.seq (copyU_exact (X := c) (Y := base) (T := tmp) (by decide) (x := ((((r*v)+1)*(r+((r+m)+1)))+1)) (y := (1+w)) (v := (((((r*v)+1)*(r+((r+m)+1)))+1)+(1+w))) rfl rfl rfl rfl)
  have r12 := r11.seq (dropU_exact (A := c) (a := ((((r*v)+1)*(r+((r+m)+1)))+1)) rfl)
  refine r12.congr ?_ rfl
  funext k
  cases k <;> simp [bench, masked, bank, show unary 0 = [] from rfl]
  apply congrArg unary
  ac_rfl


def buildScale : Flow Reg :=
  .seq dimensions (.seq sampleFactorFlow (.seq degreeFlow (.seq entryFlow scaleFlow)))

def scaleCost (h : ℕ) := dimensionsCost h + (sampleFactorFlowCost h +
  (degreeFlowCost h + (entryFlowCost h + scaleFlowCost h)))

/-- The three powers of two and the entry factor use their actual
geometric progressions. All other charges already count exact runs. -/
def scaleTicks (h : ℕ) := dimensionsCost h + (sampleFactorFlowTicks h +
  (degreeFlowTicks h + (entryFlowTicks h + scaleFlowCost h)))

theorem scaleTicks_le (h : ℕ) : scaleTicks h ≤ scaleCost h := by
  have sample := pow2Ticks_le (2*(2*(2*(2*((2*h+1)^2)))))
  have row := pow2Ticks_le (rows h)
  have col := pow2Ticks_le (cols h)
  have entry := powerTicks_le (Nat.succ_pos (cols h)) (rows h)
  unfold scaleTicks scaleCost sampleFactorFlowTicks sampleFactorFlowCost
    degreeFlowTicks degreeFlowCost entryFlowTicks entryFlowCost
    sampleFactorCharge degreeCharge entryCharge
  gcongr

theorem buildScale_exact (u : Context) (G : ℕ) (test : ℕ → Bool) :
    Runs buildScale (masked u 0 G test)
      (scaled u G test (Reader.scale u.h)) (scaleTicks u.h) := by
  have first := dimensions_exact u G test
  have init : bench u G test 0 0 0 0 0 0 0 0 = masked u 0 G test := by
    funext k
    cases k <;> rfl
  rw [init] at first
  refine (first.seq ((sampleFactorFlow_exact u G test).seq
    ((degreeFlow_exact u G test).seq ((entryFlow_exact u G test).seq
      (scaleFlow_exact u G test))))).congr ?_ rfl
  funext k
  cases k <;> rfl

theorem buildScale_runs (u : Context) (G : ℕ) (test : ℕ → Bool) :
    RunsLE buildScale (masked u 0 G test)
      (scaled u G test (Reader.scale u.h)) (scaleCost u.h) :=
  (buildScale_exact u G test).le (scaleTicks_le u.h)

def prepare : Flow Reg := .seq buildScale finishWidth

/-- Pair-width construction can be charged without producing its unary word. -/
def prepareTicks (h n : ℕ) := scaleTicks h + finishCost (Reader.scale h) n

theorem prepare_exact (u : Context) (G : ℕ) (test : ℕ → Bool) :
    Runs prepare (masked u 0 G test) (masked u (Reader.pairWidth u.h u.n) G test)
      (prepareTicks u.h u.n) :=
  (buildScale_exact u G test).seq (finish_exact u G test (Reader.scale u.h))

noncomputable def prepTime (I : Input) := scaleCost (Exec.core I).length + 12 * width I

theorem prepare_correct (I : Input) (j : ℕ) :
    RunsLE prepare (masked (context I j) 0 (limit I) (bit I j))
      (masked (context I j) (width I) (limit I) (bit I j)) (prepTime I) :=
  prepare_runs buildScale I j _ (buildScale_runs (context I j) _ _)

set_option maxHeartbeats 6000000
/-! Separate the parameter-only scale cost from the cubic label dependence. -/
theorem scaleCost_prim : Nat.Primrec scaleCost := by
  unfold scaleCost dimensionsCost sampleFactorFlowCost degreeFlowCost entryFlowCost
    sampleFactorCharge degreeCharge entryCharge scaleFlowCost powerCost pow2Cost
    advanceCost dblCost mulUCost entryFactor gridFactor
    degreeBound rows cols types
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | apply HasseCounting.plus
    | apply HasseCounting.times
    | apply HasseCounting.power
  all_goals exact Nat.Primrec.id

theorem scaleCost_mono : Monotone scaleCost := by
  intro x y hxy
  unfold scaleCost dimensionsCost sampleFactorFlowCost degreeFlowCost entryFlowCost
    sampleFactorCharge degreeCharge entryCharge scaleFlowCost powerCost pow2Cost
    advanceCost dblCost mulUCost entryFactor gridFactor
    degreeBound rows cols types
  gcongr <;> omega

def prepFactor (k : ℕ) := scaleCost (2*k) + 12 * (8 * Reader.scale (2*k)^3)

theorem prepFactor_prim : Nat.Primrec prepFactor :=
  plus (scaleCost_prim.comp (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id))
    (HasseCounting.times (Nat.Primrec.const 12) Reader.width_primitive)

theorem prep_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    prepTime I ≤ prepFactor k * (I.n+1)^3 := by
  have hh : (Exec.core I).length ≤ 2*k := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  unfold prepTime prepFactor
  rw [Nat.add_mul, Nat.mul_assoc 12]
  exact Nat.add_le_add ((scaleCost_mono hh).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (Nat.mul_le_mul_left 12 (Reader.width_labels I hk))

end HasseCounting.Stack.SampleSweep
