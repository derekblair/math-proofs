import MathProofs.HasseJump.VertexOrder

/-! # Polynomial decoding of a slot word on a coded order

The input bits alternate incoming and outgoing in numerical vertex order.
Every pass reads the previous square and writes a fresh row-major square.
The program and its cost bound are total even on malformed words.
-/

namespace HasseJump.Clique.Slots.Machine
open HasseTreedepth Param

abbrev Input := PosetCode × List Bool

def square (n : ℕ) (f : ℕ → ℕ → Bool) :=
  (List.range n ×ˢ List.range n).map fun e => f e.1 e.2

def cell (n : ℕ) (w : List Bool) (x y : ℕ) := w.getD (x * n + y) false

def seed (q : Input) :=
  let g := coverRows q.1
  square q.1.N fun x y =>
    entry g x y && (q.2.getD (x*2+1) false && q.2.getD (y*2) false)

def impliesB (a b : Bool) := !a || b

/-- Row u reserves y precisely when y is its only candidate. -/
def forced (n : ℕ) (w : List Bool) (u y : ℕ) :=
  cell n w u y && (List.range n).all fun v =>
    impliesB (cell n w u v) (decide (v = y))

def advance (n : ℕ) (w : List Bool) :=
  square n fun x y => cell n w x y && (List.range n).all fun u =>
    impliesB (forced n w u y) (decide (u = x))

def run (q : Input) :=
  (List.range q.1.N).foldl (fun w _ => advance q.1.N w) (seed q)

def vertices (q : Input) := Refinement.finish q.1 (run q)

theorem square_length (n : ℕ) (f : ℕ → ℕ → Bool) : (square n f).length = n*n := by
  rw [square,List.length_map,List.length_product,List.length_range]

theorem prefix_length (q : Input) (l : List ℕ) :
    (l.foldl (fun w _ => advance q.1.N w) (seed q)).length = q.1.N * q.1.N := by
  induction l using List.reverseRecOn with
  | nil => simp only [List.foldl_nil,seed,square_length]
  | append_singleton l i _ =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,advance,square_length]

theorem prefix_size (q : Input) (l : List ℕ) :
    csize (l.foldl (fun w _ => advance q.1.N w) (seed q)) ≤ 3 * (q.1.N * q.1.N) + 1 := by
  apply (csize_bools _).trans
  rw [prefix_length]

section Cost
variable {M : CostModel} {A : Type} [Code A] {N X Y : A → ℕ} {W : A → List Bool}

private theorem pts_square {F : A → ℕ → ℕ → Bool} (n : PTS M N)
    (f : PTS M fun q : A × ℕ × ℕ => F q.1 q.2.1 q.2.2) :
    PTS M fun i => square (N i) (F i) :=
  PTS.map₂ (F := fun i (e : ℕ × ℕ) => F i e.1 e.2) (PTS.product' (PTS.range' n) (PTS.range' n)) f

private theorem pts_cell (n : PTS M N) (w : PTS M W) (x : PTS M X) (y : PTS M Y) :
    PTS M fun i => cell (N i) (W i) (X i) (Y i) :=
  PTS.getD' w ((x.mul n).add y) false

theorem pts_seed : PTS M seed := by
  have n : PTS M fun q : Input => q.1.N := PTS.fst.comp pts_N
  have g : PTS M fun q : Input => coverRows q.1 := PTS.fst.comp pts_coverRows
  have b : PTS M fun q : Input × ℕ × ℕ => q.1.2 := PTS.fst.snd'
  unfold seed
  refine pts_square n ?_
  exact (pts_entry (pts_up g) PTS.snd.fst' PTS.snd.snd').and'
    ((PTS.getD' b ((PTS.snd.fst'.mul (PTS.const 2)).add (PTS.const 1)) false).and'
      (PTS.getD' b (PTS.snd.snd'.mul (PTS.const 2)) false))

private theorem pts_forced (n : PTS M N) (w : PTS M W) (u : PTS M X) (y : PTS M Y) :
    PTS M fun i => forced (N i) (W i) (X i) (Y i) :=
  (pts_cell n w u y).and' (pts_allB (PTS.range' n)
    ((pts_cell (pts_up n) (pts_up w) (pts_up u) PTS.snd).not'.or'
      (PTS.eq' PTS.snd (pts_up y))))

theorem pts_advance (n : PTS M N) (w : PTS M W) :
    PTS M fun i => advance (N i) (W i) := by
  unfold advance
  refine pts_square n ?_
  have d := pts_up (β := ℕ × ℕ) n
  have b := pts_up (β := ℕ × ℕ) w
  exact (pts_cell d b PTS.snd.fst' PTS.snd.snd').and' (pts_allB (PTS.range' d)
    ((pts_forced (pts_up d) (pts_up b) PTS.snd PTS.fst.snd'.snd').not'.or'
      (PTS.eq' PTS.snd PTS.fst.snd'.fst')))

theorem pts_run : PTS M run := by
  have n : PTS M fun q : Input => q.1.N := PTS.fst.comp pts_N
  have p : PolyIn (fun q : Input => q.1.N) csize := n.2.mono fun _ => by simp
  have step : PTS M fun q : ℕ × List Bool × ℕ => advance q.1 q.2.1 :=
    pts_advance PTS.fst PTS.snd.fst'
  exact pts_foldl_gen step n pts_seed (PTS.range' n)
    (((PolyIn.const 3).mul (p.mul p)).add (PolyIn.const 1)) (fun q _ _ => prefix_size q _)

theorem pts_vertices : PTS M vertices :=
  (PTS.fst.pair pts_run).comp Refinement.pts_finish

end Cost

/-- The time bound uses only the vertex count for words of at most two bits
per vertex. It starts with the order matrix and the word already supplied. -/
theorem vertices_time (M : CostModel) :
    ∃ (τ : Input → ℕ) (C e : ℕ), M.Runs vertices τ ∧
      ∀ q : Input, q.2.length ≤ 2*q.1.N → τ q ≤ C * (q.1.N+1)^e := by
  obtain ⟨τ,exec,C,e,time⟩ := (pts_vertices (M := M)).1
  refine ⟨τ,C * 12^e,2*e,exec,?_⟩
  rintro ⟨p,b⟩ h
  change b.length ≤ 2*p.N at h
  have sz : csize (p,b) + 1 ≤ 12 * (p.N+1)^2 := by
    rw [csize_prod]
    nlinarith [PosetCode.csize_le p,csize_bools b]
  refine (time (p,b)).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left sz e)).trans ?_)
  change C * (12 * (p.N+1)^2)^e ≤ C * 12^e * (p.N+1)^(2*e)
  rw [mul_pow,← pow_mul,Nat.mul_assoc]

end HasseJump.Clique.Slots.Machine
