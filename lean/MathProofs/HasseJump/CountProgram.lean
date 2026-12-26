import MathProofs.HasseJump.CountWord

/-! # Arithmetic shared by the two signed table constructions

An instruction sums products of earlier entries. The newest entry gets
address zero, and missing entries read as zero. The initial entries are
one and minus one. Generation of the instructions and tests on scores
are separate from the arithmetic.
-/

namespace HasseJump.CountProgram
open Binary (Word value)
open CountWord HasseTreedepth Param

abbrev Line := List (ℕ × ℕ)
abbrev Plan := List Line

def integerLine (s : List ℤ) (l : Line) : ℤ :=
  (l.map fun e => s.getD e.1 0 * s.getD e.2 0).sum

def integers (p : Plan) : List ℤ :=
  p.foldl (fun s l => integerLine s l :: s) [1,-1]

def accumulate (k : ℕ) (s : List Word) (a : Word) (e : ℕ × ℕ) :=
  plus k a (times k (s.getD e.1 []) (s.getD e.2 []))

def line (k : ℕ) (s : List Word) (l : Line) : Word :=
  l.foldl (accumulate k s) (takeB k [])

def push (k : ℕ) (s : List Word) (l : Line) := line k s l :: s

def memory (k : ℕ) (p : Plan) := p.foldl (push k) [takeB k [true],minusOne k]

def run (k : ℕ) (p : Plan) (out : Line) := line k (memory k p) out

def Agrees (k : ℕ) (s : List Word) (z : List ℤ) : Prop :=
  ∀ i : ℕ, Represents k (s.getD i []) (z.getD i 0)

variable {k : ℕ} {s : List Word} {z : List ℤ}

private theorem cons {w : Word} {a : ℤ} (h : Represents k w a) (ok : Agrees k s z) :
    Agrees k (w :: s) (a :: z) := by
  intro i
  cases i with
  | zero => exact h
  | succ j => exact ok j

theorem line_length (k : ℕ) (s : List Word) (l : Line) : (line k s l).length = k := by
  induction l using List.reverseRecOn with
  | nil => simp [line,takeB]
  | append_singleton l e _ =>
    rw [line,List.foldl_append,List.foldl_cons,List.foldl_nil,accumulate,plus_length]

theorem line_spec (h : Agrees k s z) (l : Line) :
    Represents k (line k s l) (integerLine z l) := by
  induction l using List.reverseRecOn with
  | nil =>
    have zero : Represents k (takeB k []) 0 := CountWord.reduce k []
    simpa only [line,List.foldl_nil,integerLine,List.map_nil,List.sum_nil] using zero
  | append_singleton l e ih =>
    rw [line,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [integerLine,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    exact plus_spec ih (times_spec (h e.1) (h e.2))

theorem memory_spec (k : ℕ) (p : Plan) : Agrees k (memory k p) (integers p) := by
  induction p using List.reverseRecOn with
  | nil =>
    have empty : Agrees k [] [] := by
      intro i
      simp [Represents,List.getD,Binary.value]
    have one : Represents k (takeB k [true]) 1 := CountWord.reduce k [true]
    exact cons one (cons (minusOne_spec k) empty)
  | append_singleton p l ih =>
    rw [memory,integers,List.foldl_append,List.foldl_append]
    exact cons (line_spec ih l) ih

/-- Only the output bound is required, even with repeated squaring,
negative intermediate entries and cancellation at the last instruction. -/
theorem run_exact {p : Plan} {out : Line} {n : ℕ}
    (eq : integerLine (integers p) out = (n : ℤ)) (small : n < 2^k) :
    value (run k p out) = n := by
  have h := line_spec (memory_spec k p) out
  rw [eq] at h
  exact exact_value h (line_length _ _ _).le small

theorem memory_size (k : ℕ) (p : Plan) :
    csize (memory k p) ≤ (p.length+2)*(3*k+2)+1 := by
  induction p using List.reverseRecOn with
  | nil =>
    have a := csize_bools (takeB k [true])
    have b := csize_bools (minusOne k)
    simp only [takeB,minusOne,List.length_map,List.length_range] at a b
    simp only [memory,List.foldl_nil,csize_cons,csize_nil,List.length_nil,takeB,minusOne]
    omega
  | append_singleton p l ih =>
    have h := csize_bools (line k (memory k p) l)
    rw [line_length] at h
    rw [memory,List.foldl_append,List.foldl_cons,List.foldl_nil,push,csize_cons,
      List.length_append,List.length_singleton,Nat.add_right_comm p.length 1 2,
      Nat.add_mul,one_mul]
    unfold memory at ih h
    omega

section Cost
variable {M : CostModel}

private theorem pts_accumulate : PTS M fun q : (ℕ × List Word) × Word × ℕ × ℕ =>
    accumulate q.1.1 q.1.2 q.2.1 q.2.2 := by
  have a : PTS M fun q : (ℕ × List Word) × Word × ℕ × ℕ => q.1.2.getD q.2.2.1 [] :=
    PTS.getD' PTS.fst.snd' PTS.snd.snd'.fst' []
  have b : PTS M fun q : (ℕ × List Word) × Word × ℕ × ℕ => q.1.2.getD q.2.2.2 [] :=
    PTS.getD' PTS.fst.snd' PTS.snd.snd'.snd' []
  unfold accumulate
  exact pts_plus PTS.fst.fst' PTS.snd.fst' (pts_times PTS.fst.fst' a b)

theorem pts_line : PTS M fun q : ℕ × List Word × Line => line q.1 q.2.1 q.2.2 := by
  have n : PTS M fun q : ℕ × List Word × Line => q.1 := PTS.fst
  have pk : PolyIn (fun q : ℕ × List Word × Line => q.1) csize := n.2.mono fun q => Nat.le_succ q.1
  unfold line
  refine pts_fold_pair accumulate pts_accumulate n PTS.snd.fst'
    (pts_takeB n (PTS.const ([] : Word))) PTS.snd.snd'
    (((PolyIn.const 3).mul pk).add (PolyIn.const 1)) ?_
  intro q i _
  exact (csize_bools (line q.1 q.2.1 (q.2.2.take i))).trans_eq
    (congrArg (fun d => 3*d+1) (line_length _ _ _))

theorem pts_memory : PTS M fun q : ℕ × Plan => memory q.1 q.2 := by
  have step : PTS M fun q : ℕ × List Word × Line => push q.1 q.2.1 q.2.2 :=
    PTS.cons' pts_line PTS.snd.fst'
  have n : PTS M fun q : ℕ × Plan => q.1 := PTS.fst
  have init := PTS.cons' (pts_takeB n (PTS.const [true]))
    (PTS.cons' (pts_minusOne n) (PTS.const []))
  have pk : PolyIn (fun q : ℕ × Plan => q.1) csize := n.2.mono fun q => Nat.le_succ q.1
  have len : PolyIn (fun q : ℕ × Plan => q.2.length) csize :=
    PolyIn.self.mono fun q => (length_le_csize _).trans (csize_snd_le q)
  have width := ((PolyIn.const 3).mul pk).add (PolyIn.const 2)
  unfold memory
  refine pts_fold push step n init PTS.snd
    (((len.add (PolyIn.const 2)).mul width).add (PolyIn.const 1)) ?_
  intro q i _
  refine (memory_size q.1 (q.2.take i)).trans ?_
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (by rw [List.length_take]; exact min_le_right _ _) 2))

theorem pts_run : PTS M fun q : ℕ × Plan × Line => run q.1 q.2.1 q.2.2 :=
  (PTS.fst.pair (((PTS.fst.pair PTS.snd.fst').comp pts_memory).pair PTS.snd.snd')).comp pts_line

end Cost
end HasseJump.CountProgram
