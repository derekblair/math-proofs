import MathProofs.HasseJump.BagClockRun
import MathProofs.HasseJump.BagGrowthJoint

/-! # A finite, clocked interface for the width question

The weaker allowance is exponential in a quadratic, the sharper one
is a power of k+2 with a linear exponent. The input carries neither
a time bound nor a decomposition. Generating the clock, serializing
the question, and every tick are charged on every question.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Clock
open HasseTreedepth Param Transfer.Traversal

def unary (i : ℕ) := ((List.range i).map fun _ => true) ++ [false]

/-- The budget and order size terminated by zeros, followed by the
row-major strict order matrix. The first bit is under the head. -/
def word (q : Question) : List Bool :=
  (unary q.1 ++ unary q.2.val.code.N) ++ (rowsOf q.2.val.code.lt).flatten

def base (quadratic : Bool) (k : ℕ) := bif quadratic then 2 else k+2

def exponent (quadratic : Bool) (k : ℕ) := bif quadratic then (k+1)^2 else k+1

def scale (quadratic : Bool) (k : ℕ) := (base quadratic k)^(exponent quadratic k)

theorem scale_mono (quadratic : Bool) : Monotone (scale quadratic) := by
  intro i j h
  cases quadratic
  · change (i+2)^(i+1) ≤ (j+2)^(j+1)
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ h))
  · change 2^((i+1)^2) ≤ 2^((j+1)^2)
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)

def ticks (quadratic : Bool) (d : ℕ) (q : Question) :=
  (scale quadratic q.1 * (q.2.val.code.N + 1))^d

def reply (quadratic : Bool) (p : Program) (d : ℕ) (q : Question) :=
  accepts p (ticks quadratic d q) (word q)

variable {M : CostModel} {A : Type} [Code A] {K : A → ℕ}

theorem pts_unary : PTS M unary :=
  PTS.append' (PTS.map₂ (F := fun (_ : ℕ) (_ : ℕ) => true)
    (PTS.range' PTS.ident) (PTS.const true)) (PTS.const [false])

theorem pts_word : PTS M word := by
  have order : PTS M fun q : Question => q.2.val.code := Growth.pts_source.comp pts_posetCode
  exact PTS.append' (PTS.append' (PTS.fst.comp pts_unary) ((order.comp pts_N).comp pts_unary))
    ((order.comp pts_rowsOf).comp PTS.flatten)

theorem pts_base (quadratic : Bool) (k : PTS M K) :
    PTS M fun x => base quadratic (K x) :=
  PTS.cond' (PTS.const quadratic) (PTS.const 2) (k.add (PTS.const 2))

theorem pts_exponent (quadratic : Bool) (k : PTS M K) :
    PTS M fun x => exponent quadratic (K x) :=
  PTS.cond' (PTS.const quadratic) ((k.add (PTS.const 1)).pow 2) (k.add (PTS.const 1))

abbrev Space (quadratic : Bool) :=
  PowerPad (fun q : Question => base quadratic q.1) (fun q => exponent quadratic q.1)

theorem pts_scale (quadratic : Bool) :
    PTS M fun y : Space quadratic => scale quadratic y.val.1.1 := by
  have v : PTS M fun y : Space quadratic => y.val := PTS.ident.recode fun _ => rfl
  have mul : PTS M fun z : ℕ × ℕ × ℕ => z.2.1 * z.1 := PTS.snd.fst'.mul PTS.fst
  have run : PTS M fun y : Space quadratic =>
      powF (base quadratic y.val.1.1) (exponent quadratic y.val.1.1) := by
    refine pts_foldl_gen mul (pts_base quadratic v.fst'.fst') (PTS.const 1)
      (PTS.range' (pts_exponent quadratic v.fst'.fst')) v.snd'.2 ?_
    intro y i _
    let k := y.val.1.1
    have pos : 0 < base quadratic k := by cases quadratic <;> simp [base]
    rw [List.take_range]
    change csize (powF (base quadratic k) (min i (exponent quadratic k))) ≤ csize y.val.2
    rw [powF_eq,csize_nat,csize_nat]
    exact Nat.succ_le_succ ((Nat.pow_le_pow_right pos (min_le_right _ _)).trans y.property)
  exact run.of_eq fun _ => (powF_eq _ _).symm

theorem pts_padded (quadratic : Bool) (p : Program) (d : ℕ) :
    PTS M fun y : Space quadratic => reply quadratic p d y.val.1 := by
  have v : PTS M fun y : Space quadratic => y.val := PTS.ident.recode fun _ => rfl
  have n := ((v.fst'.comp Growth.pts_source).comp pts_posetCode).comp pts_N
  have fuel := ((pts_scale quadratic).mul (n.add (PTS.const 1))).pow d
  exact (fuel.pair (v.fst'.comp pts_word)).comp (pts_accepts p)

theorem reply_time (quadratic : Bool) (p : Program) (d : ℕ) :
    ∃ t, M.Runs (reply quadratic p d) t ∧
      PolyIn t (fun q => scale quadratic q.1 + csize q) :=
  unpadPower (f := reply quadratic p d) (pts_base quadratic PTS.fst)
    (pts_exponent quadratic PTS.fst) (pts_padded quadratic p d)

end HasseJump.Frontier.Exact.Incidence.Coded.Clock
