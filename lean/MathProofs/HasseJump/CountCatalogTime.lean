import MathProofs.HasseJump.CountCatalogCost

/-! # Time from binary input through all target rows and score flags

The composition theorem separates layout generation from the polynomial
emitter on supplied sheets. Requests and weights have binary codes.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param
open Frontier.Transfer.Traversal (universeIndex width_factor product_time)
open Targets (Source signed)
open Scores (Pair)

variable {M : CostModel} {A B : Type} [Code A] [Code B]

theorem pts_test : PTS M fun q : List Key × Pair => test q.1 q.2 := by
  have scores : PTS M fun q : List Key × Pair => q.1.map Prod.snd :=
    PTS.map₂ (F := fun _ (e : Key) => e.2) PTS.fst PTS.snd.snd'
  have j : PTS M fun q : (List Key × Pair) × ℕ => q.2 := PTS.snd
  have bit := ((PTS.getD' (pts_up scores) j ([],[])).pair PTS.fst.snd').comp Scores.pts_equal
  exact PTS.map₂ (F := fun (q : List Key × Pair) i =>
    (2*i+1,Scores.equal ((q.1.map Prod.snd).getD i ([],[])) q.2))
    (PTS.range' (PTS.length' scores)) ((((PTS.const 2).mul j).add (PTS.const 1)).pair bit)

theorem pts_finish : PTS M fun q : Data × List Pair => finish q.1 q.2 := by
  have rows : PTS M fun q : Data × List Pair => root q.1.2 :=
    (PTS.getD' (Frontier.pts_reverse PTS.fst.snd') (PTS.const 0)
      (false,[],[],[])).snd'.snd'.snd'
  have cols := PTS.map₂ (F := fun q : Data × List Pair => test (root q.1.2)) PTS.snd
    (((pts_up rows).pair PTS.snd).comp pts_test)
  exact PTS.fst.fst'.pair (cols.pair PTS.fst.snd')

theorem rawPipeline {src : A → Source} {D : A → ℕ} {post : A × Raw → B}
    (p : PTS M src) (size : PolyIn csize D) (enough : PolyIn (fun x => Scores.measure (src x)) D)
    (last : PTS M post) :
    ∃ (t : A → ℕ) (C e : ℕ),
      M.Runs (fun x => post (x,raw (src x))) t ∧
      ∀ x, t x ≤ C * (Guarded.factor (src x).1 * (D x + 1))^e := by
  let U := fun x => Q (universeIndex (treewidth (HasseAdj (src x).1.code.rel)))
  let z := fun x => U x + D x
  have self : PolyIn z z := PolyIn.self
  have d : PolyIn D z := self.mono fun _ => Nat.le_add_left _ _
  have width : PolyIn U z := self.mono fun _ => Nat.le_add_right _ _
  have h : PolyIn (fun x => scale (src x)) z :=
    width.add (PolyIn.comp (f := fun x : A => x) enough d)
  have data := PolyIn.comp (f := fun x : A => x) size d
  obtain ⟨⟨_,gen,cost⟩,out⟩ := raw_cost M
  let input := fun x => (x,raw (src x))
  have packed : PolyIn (fun x => csize (input x)) z :=
    (data.add (PolyIn.comp (f := src) out h)).add (PolyIn.const 1)
  obtain ⟨_,read,readTime⟩ := p.1
  obtain ⟨i,ident⟩ := M.ident (α := A)
  obtain ⟨_,execute,work⟩ := last.1
  have total : ∃ t, M.Runs (fun x => post (x,raw (src x))) t ∧ PolyIn t z :=
    ⟨_,M.comp (M.pair ident (M.comp read gen)) execute,
      ((PolyIn.const i).add ((PolyIn.comp (f := fun x : A => x) readTime data).add
        (PolyIn.comp (f := src) cost h))).add (PolyIn.comp (f := input) work packed)⟩
  obtain ⟨t,C,e,run,bound⟩ := product_time (U := U) (D := D) total
  refine ⟨t,C,e,run,fun x => (bound x).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (width_factor (treewidth (HasseAdj (src x).1.code.rel)))) _)

private theorem pipeline {src : A → Source} {D : A → ℕ} {post : A × Data → B}
    (p : PTS M src) (size : PolyIn csize D) (enough : ∀ x, Scores.measure (src x) ≤ D x)
    (last : PTS M post) :
    ∃ (t : A → ℕ) (C e : ℕ),
      M.Runs (fun x => post (x,generate (src x))) t ∧
      ∀ x, t x ≤ C * (Guarded.factor (src x).1 * (D x + 1))^e := by
  have room : PolyIn D D := PolyIn.self
  exact rawPipeline (src := src) (D := D) (post := fun q : A × Raw => post (q.1,fromRaw q.2))
    p size (room.mono enough) ((PTS.fst.pair (PTS.snd.comp pts_expand)).comp last)

def extent (q : Request) := Scores.measure q.1 + csize q.2

theorem request_size : PolyIn (fun q : Request => csize q) extent := by
  have self : PolyIn extent extent := PolyIn.self
  have m : PolyIn (fun q : Request => Scores.measure q.1) extent :=
    self.mono fun _ => Nat.le_add_right _ _
  have l : PolyIn (fun q : Request => csize q.2) extent :=
    self.mono fun _ => Nat.le_add_left _ _
  exact ((PolyIn.comp (f := Prod.fst) Scores.input_poly m).add l).add (PolyIn.const 1)

/-- No arithmetic program or width bound is supplied. -/
theorem prepare_time (M : CostModel) :
    ∃ (t : Request → ℕ) (C e : ℕ), M.Runs prepare t ∧
      ∀ q, t q ≤ C * (Guarded.factor q.1.1 * (extent q + 1))^e :=
  pipeline (src := Prod.fst) (post := fun q : Request × Data => finish q.2 q.1.2)
    PTS.fst request_size (fun _ => Nat.le_add_right _ _)
    ((PTS.snd.pair PTS.fst.snd').comp pts_finish)

abbrev Emitter := Source × List Sheet → Guarded.Program

def CorrectEmitter (emit : Emitter) : Prop :=
  ∀ s : Source, emit (s,(generate s).2) =
    (block (windowOf s) s.1 (effective s.1 (signed s.1.code.N s.2))).1

def attach (emit : Emitter) (q : Request) (d : Data) : Packet :=
  complete q.1.1.code.N (finish d q.2) (emit (q.1,d.2))

theorem pts_attach {emit : Emitter} (cost : PTS M emit) :
    PTS M fun x : Request × Data => attach emit x.1 x.2 := by
  have src : PTS M fun x : Request × Data => x.1.1 := PTS.fst.fst'
  have n := src.fst'.comp (pts_posetCode.comp pts_N)
  have p := (src.pair PTS.snd.snd').comp cost
  have d : PTS M fun x : Request × Data => finish x.2 x.1.2 :=
    (PTS.snd.pair PTS.fst.snd').comp pts_finish
  exact n.pair (d.fst'.pair (p.pair d.snd'.fst'))

theorem attach_time {emit : Emitter} (cost : PTS M emit) :
    ∃ (t : Request → ℕ) (C e : ℕ),
      M.Runs (fun q : Request => attach emit q (generate q.1)) t ∧
      ∀ q, t q ≤ C * (Guarded.factor q.1.1 * (extent q + 1))^e :=
  pipeline (src := Prod.fst) (post := fun q : Request × Data => attach emit q.1 q.2)
    PTS.fst request_size (fun _ => Nat.le_add_right _ _) (pts_attach cost)

theorem assemble (emit : Emitter) (ok : CorrectEmitter emit) (q : Request) :
    attach emit q (generate q.1) =
      trimmed q.1.1 (signed q.1.1.code.N q.1.2) (q.2.map Scores.decode) := by
  rw [attach,ok q.1]
  have h := complete_eq q
  simp only [prepare,trimmed,compile_eq,packet] at h ⊢
  exact h

/-- Charge generation once, followed by any polynomial query. -/
theorem query_time {emit : Emitter} (emitCost : PTS M emit) (ok : CorrectEmitter emit)
    {post : Packet × A → B} (postCost : PTS M post) :
    ∃ (t : Request × A → ℕ) (C e : ℕ),
      M.Runs (fun x : Request × A => post
        (trimmed x.1.1.1 (signed x.1.1.1.code.N x.1.1.2) (x.1.2.map Scores.decode),x.2)) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1.1 * (extent x.1 + csize x.2 + 1))^e := by
  let D := fun x : Request × A => extent x.1 + csize x.2
  have self : PolyIn D D := PolyIn.self
  have first : PolyIn (fun x : Request × A => extent x.1) D :=
    self.mono fun _ => Nat.le_add_right _ _
  have arg : PolyIn (fun x : Request × A => csize x.2) D :=
    self.mono fun _ => Nat.le_add_left _ _
  have size : PolyIn csize D :=
    ((PolyIn.comp (f := Prod.fst) request_size first).add arg).add (PolyIn.const 1)
  let make := fun q : (Request × A) × Data => attach emit q.1.1 q.2
  have pack : PTS M make := (PTS.fst.fst'.pair PTS.snd).comp (pts_attach emitCost)
  obtain ⟨t,C,e,run,bound⟩ := pipeline (src := fun x : Request × A => x.1.1)
    (post := fun q => post (make q,q.1.2)) PTS.fst.fst' size
    (fun x => (Nat.le_add_right _ (csize x.1.2)).trans (Nat.le_add_right _ _))
    ((pack.pair PTS.fst.snd').comp postCost)
  refine ⟨t,C,e,M.of_eq run ?_,bound⟩
  intro x
  exact congrArg (fun u => post (u,x.2)) (assemble emit ok x.1).symm

end HasseJump.CountProgram.Window.Catalog
