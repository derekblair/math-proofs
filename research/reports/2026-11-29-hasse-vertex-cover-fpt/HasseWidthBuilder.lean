import HasseSweepStage

/-! Finish width preparation from the unary core factor on the base stack. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Layout
set_option maxHeartbeats 2000000

def finishWidth : Flow Reg :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.seq (copyAll size a tmp)
    (put a true))
    (mulU base save a b tmp))
    (copyAll b c tmp))
    (mulU b save c d tmp))
    (mulU d save b pw tmp))
    (dbl pw aux tmp))
    (dbl pw aux tmp))
    (dbl pw aux tmp))
    (dropAll d))
    (dropAll c))
    (dropAll b))
    (dropAll a))
    (dropAll base)

def finishCost (m n : ℕ) :=
  let x := m * (n+1)
  (2*n+2) + 1 + mulUCost m (n+1) + (2*x+2) + mulUCost x x +
    mulUCost (x*x) x + dblCost (x*x*x) + dblCost (2*(x*x*x)) +
    dblCost (2*(2*(x*x*x))) + (x*x+1) + (x+1) + (x+1) + (n+1+1) + (m+1)

def scaled (u : Context) (G : ℕ) (test : ℕ → Bool) (m : ℕ) :=
  Function.update (masked u 0 G test) base (unary m)

/-- State at the head of the square loop after i copies of the
second factor. The input, mask, grid and untouched cells survive. -/
def squareState (u : Context) (G : ℕ) (test : ℕ → Bool) (m i : ℕ) : Store Reg
  | .a => unary (u.n+1)
  | .b => unary (m*(u.n+1) - i)
  | .c => unary (m*(u.n+1))
  | .d => unary (m*(u.n+1)*i)
  | .save => unary i
  | r => scaled u G test m r

def widthSetupTicks (m n : ℕ) :=
  (2*n+2) + 1 + mulUCost m (n+1) + (2*(m*(n+1))+2)

/-- Isolate the exact prefix shared by the full width proof and the
instruction observer. The original program remains unchanged. -/
theorem width_setup (u : Context) (G : ℕ) (test : ℕ → Bool) (m : ℕ) :
    Runs (.seq (.seq (.seq (copyAll size a tmp) (put a true))
      (mulU base save a b tmp)) (copyAll b c tmp)) (scaled u G test m)
      (squareState u G test m 0) (widthSetupTicks m u.n) := by
  let x := m * (u.n+1)
  have r1 := copyU_exact (X := size) (Y := a) (T := tmp) (by decide)
    (s := scaled u G test m) (x := u.n) (y := 0) rfl rfl rfl (v := u.n) rfl
  have r2 := r1.seq (putU_exact (A := a) (a := u.n) rfl)
  have r3 := r2.seq (mulU_exact' (X := base) (X' := save) (Y := a) (Z := b) (T := tmp)
    (by decide) (x := m) (y := u.n+1) (z := 0) rfl rfl rfl rfl rfl (v := x) rfl)
  have r4 := r3.seq (copyU_exact (X := b) (Y := c) (T := tmp) (by decide)
    (x := x) (y := 0) rfl rfl rfl (v := x) rfl)
  refine r4.congr ?_ rfl
  funext i
  cases i <;> rfl

theorem finish_exact (u : Context) (G : ℕ) (test : ℕ → Bool) (m : ℕ) :
    Runs finishWidth (scaled u G test m)
      (masked u (8 * (m * (u.n+1))^3) G test) (finishCost m u.n) := by
  let x := m * (u.n+1)
  have r4 := width_setup u G test m
  have r5 := r4.seq (mulU_exact' (X := b) (X' := save) (Y := c) (Z := d) (T := tmp)
    (by decide) (x := x) (y := x) (z := 0) rfl rfl rfl rfl rfl (v := x*x) rfl)
  have r6 := r5.seq (mulU_exact' (X := d) (X' := save) (Y := b) (Z := pw) (T := tmp)
    (by decide) (x := x*x) (y := x) (z := 0) rfl rfl rfl rfl rfl (v := x*x*x) rfl)
  have r7 := r6.seq (dbl_exact (P := pw) (D := aux) (T := tmp) (by decide)
    (p := x*x*x) rfl rfl rfl)
  have r8 := r7.seq (dbl_exact (P := pw) (D := aux) (T := tmp) (by decide)
    (p := 2*(x*x*x)) rfl rfl rfl)
  have r9 := r8.seq (dbl_exact (P := pw) (D := aux) (T := tmp) (by decide)
    (p := 2*(2*(x*x*x))) rfl rfl rfl)
  have r10 := r9.seq (dropU_exact (A := d) (a := x*x) rfl)
  have r11 := r10.seq (dropU_exact (A := c) (a := x) rfl)
  have r12 := r11.seq (dropU_exact (A := b) (a := x) rfl)
  have r13 := r12.seq (dropU_exact (A := a) (a := u.n+1) rfl)
  have r14 := r13.seq (dropU_exact (A := base) (a := m) rfl)
  refine r14.congr ?_ rfl
  rw [show 8 * (m * (u.n+1))^3 = 2*(2*(2*(x*x*x))) by unfold x; ring]
  funext i
  cases i <;> rfl

theorem finish_runs (u : Context) (G : ℕ) (test : ℕ → Bool) (m : ℕ) :
    RunsLE finishWidth (scaled u G test m)
      (masked u (8 * (m * (u.n+1))^3) G test) (finishCost m u.n) :=
  (finish_exact u G test m).le le_rfl

theorem finish_bound (m n : ℕ) (hm : 1 ≤ m) :
    finishCost m n ≤ 12 * (8 * (m * (n+1))^3) := by
  let x := m * (n+1)
  have eq : finishCost m n = 37*x^3 + 7*x^2 + 10*x + 5*m + 3*n + 32 := by
    unfold finishCost mulUCost dblCost x
    ring
  have h₁ : m ≤ x := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : n+1 ≤ x := Nat.le_mul_of_pos_left _ hm
  have h₃ : x ≤ x^2 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < x by omega) (show 1 ≤ 2 by decide))
  have h₄ : x^2 ≤ x^3 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [eq]
  change _ ≤ 12 * (8 * x^3)
  omega

open HasseVertexCoverFPT

theorem prepare_runs (p : Flow Reg) (I : Input) (j t : ℕ)
    (h : RunsLE p (masked (context I j) 0 (limit I) (bit I j))
      (scaled (context I j) (limit I) (bit I j) (Reader.scale (Exec.core I).length)) t) :
    RunsLE (.seq p finishWidth) (masked (context I j) 0 (limit I) (bit I j))
      (masked (context I j) (width I) (limit I) (bit I j)) (t + 12 * width I) := by
  exact (h.seq (finish_runs _ _ _ _)).mono
    (Nat.add_le_add_left (finish_bound _ _ (by unfold Reader.scale; omega)) _)

end HasseCounting.Stack.SampleSweep
