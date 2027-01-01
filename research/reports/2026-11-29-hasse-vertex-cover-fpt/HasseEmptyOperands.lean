import HassePointSolver

/-! Extract the two operands before the record writer concatenates words. -/
namespace HasseCounting.Stack.PointEval.Two
open Arith Routines Reg
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def seed : Flow Reg :=
  .seq (put samples false) <| .seq (moveWord point samples tmp) (oneWord pairWidth tmp den)

def blank (W n : ℕ) := bank W n List.nil List.nil List.nil 0

theorem seed_runs (w n t : ℕ) :
    Runs seed ((blank (w+1) n)[point ↦ unary t])
      (bank (w+1) n (t::List.nil) List.nil (enc (w+1) 1) 0) (1 + (2*t+2 + (3*w+7))) := by
  let v := (blank (w+1) n)[point ↦ unary t]
  have a1 := put_runs samples false v
  have a2 := moveWord_runs (A := point) (B := samples) (T := tmp) (by decide)
    (unary t) (s := v[samples ↦ [false]]) rfl rfl
  have a3 := oneWord_runs (W := pairWidth) (W' := tmp) (A := den) (by decide) w
    (s := v[samples ↦ [false]][point ↦ List.nil][samples ↦ ulist (t::List.nil)]) rfl rfl rfl
  refine (a1.seq (a2.seq a3)).congr ?_ (by simp [unary])
  funext A
  cases A <;> rfl

def strip : Flow Reg :=
  .seq (dropAll z) <| .seq (dropAll x) <| .seq (dropAll y) <|
  .seq (dropAll q) <| .seq (dropAll level) (dropAll one)

def operands (W n t : ℕ) :=
  (blank W n)[total ↦ enc W (numerator (entries t) n)][den ↦ enc W n.factorial]

theorem strip_runs (W n t : ℕ) :
    Runs strip (atLevel W 0 (entries t) n (blank W n)) (operands W n t) (6*(W+1)) := by
  let Z := entries t
  let v := atLevel W 0 Z n (blank W n)
  let u := v[z ↦ List.nil]
  have h0 := eraseWord z W (Z 0) (v := v) rfl
  have h1 := eraseWord x W (nums unitMass Z n 0) (v := u) rfl
  have h2 := eraseWord y W (nums unitMass Z n 1) (v := u[x ↦ List.nil]) rfl
  have h3 := eraseWord q W (Z 1) (v := u[x ↦ List.nil][y ↦ List.nil]) rfl
  have h4 := eraseWord level W n (v := u[x ↦ List.nil][y ↦ List.nil][q ↦ List.nil]) rfl
  have h5 := eraseWord one W 1 (v := u[x ↦ List.nil][y ↦ List.nil][q ↦ List.nil][level ↦ List.nil]) rfl
  refine (h0.seq (h1.seq (h2.seq (h3.seq (h4.seq h5))))).congr ?_ (by omega)
  funext A
  cases A <;> rfl

def assemble : Flow Reg := .seq seed <| .seq prepare <| .seq levels strip

def assembleCost (w n t : ℕ) :=
  (1 + (2*t+2 + (3*w+7))) + (prepCost w n t + (n*(stepCost (w+1)+1)+1 + 6*(w+2)))

theorem assemble_runs (w n t : ℕ) :
    Runs assemble ((blank (w+1) n)[point ↦ unary t]) (operands (w+1) n t)
      (assembleCost w n t) :=
  (seed_runs w n t).seq ((prepare_runs w n t 0 List.nil List.nil 1).seq
    ((levels_runs (w+1) n (entries t) (blank (w+1) n)).seq (strip_runs (w+1) n t)))

end HasseCounting.Stack.PointEval.Two
