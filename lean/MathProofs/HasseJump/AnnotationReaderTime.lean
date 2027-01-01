import MathProofs.HasseJump.AnnotationReaderSpec

/-! # Separating palette preparation from the instance

The running time of the numerical reader has one exponent for every
palette. Its size variable omits the directory and even the palette size.
One can put a directory into a different constant program at each size,
or charge a single run of a generator on the palette size alone. The
existence of a correct directory at every size does not supply this run.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open HasseTreedepth Param
open Binary (Word)

variable {A B : Type} [Code A] [Code B] {M : CostModel}

def attach (f : Arg × A → B) (x : (Book × ℕ) × Routes.Input × A) :=
  f ((x.1.1,x.1.2,x.2.1),x.2.2)

def supplied (g : ℕ → Book) (f : Arg × A → B) (x : ℕ × Routes.Input × A) :=
  attach f ((g x.1,x.1),x.2)

def byPalette (A : Type) [Code A] : Parameterized where
  I := ℕ × Routes.Input × A
  size := fun x => csize x.2
  param := Prod.fst

/-- One program, which takes the directory as data. -/
def Advised (M : CostModel) (g : ℕ → Book) (f : Arg × A → B) : Prop :=
  ∃ (τ : (Book × ℕ) × Routes.Input × A → ℕ) (c : ℕ → ℕ) (e : ℕ),
    M.Runs (attach f) τ ∧
    ∀ k x, τ ((g k,k),x) ≤ c k * (csize x+1)^e

variable {f : Arg × A → B} {g : ℕ → Book}

theorem advised (h : PTS M f) (g : ℕ → Book) : Advised M g f := by
  have cost : PTS M (attach f) :=
    ((PTS.fst.fst'.pair (PTS.fst.snd'.pair PTS.snd.fst')).pair PTS.snd.snd').comp h
  obtain ⟨τ,run,C,e,le⟩ := cost.1
  refine ⟨τ,fun k => C * (csize (g k,k) + 2)^e,e,run,fun k x => ?_⟩
  apply (le ((g k,k),x)).trans
  rw [csize_prod (g k,k) x,Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

/-- Removing the advice from the input by compiling separate constants
preserves a common exponent, even in models with arbitrary constant costs. -/
theorem Advised.slices (h : Advised M g f) :
    ∃ e : ℕ, ∀ k : ℕ, ∃ (t : Routes.Input × A → ℕ) (C : ℕ),
      M.Runs (fun x => supplied g f (k,x)) t ∧ ∀ x, t x ≤ C * (csize x+1)^e := by
  obtain ⟨τ,c,e,run,le⟩ := h
  obtain ⟨a,keep⟩ := M.ident (α := Routes.Input × A)
  refine ⟨e,fun k => ?_⟩
  obtain ⟨d,book⟩ := M.const (α := Routes.Input × A) (g k,k)
  have program := M.comp (M.pair book keep) run
  refine ⟨_,d+a+c k,program,fun x => ?_⟩
  change d + a + τ ((g k,k),x) ≤ (d+a+c k) * (csize x+1)^e
  rw [Nat.add_mul (d+a)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))) (le k x)

/-- The generator may have any time bound. It runs once before the
complete query, including all calls inside a rank or seek walk. -/
theorem Advised.generate (h : Advised M g f) {u : ℕ → ℕ} (gen : M.Runs g u) :
    FPTComputable M (byPalette A) (supplied g f) := by
  obtain ⟨τ,c,e,run,le⟩ := h
  obtain ⟨a,key⟩ := M.fst (α := ℕ) (β := Routes.Input × A)
  obtain ⟨d,rest⟩ := M.snd (α := ℕ) (β := Routes.Input × A)
  have prep := M.pair (M.pair (M.comp key gen) key) rest
  have program := M.comp prep run
  refine ⟨_,program,fun k => a + u k + a + d + c k,e,fun x => ?_⟩
  change a + u x.1 + a + d + τ ((g x.1,x.1),x.2) ≤
    (a + u x.1 + a + d + c x.1) * (csize x.2+1)^e
  rw [Nat.add_mul (a + u x.1 + a + d)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))) (le x.1 x.2)

/-- One choice of palette directories suffices for all the applications.
This existential statement makes no computability assertion about g. -/
theorem palette_advice (M : CostModel) :
    ∃ g : ℕ → Book, (∀ k, Good k (g k)) ∧
      Advised M g columns ∧ Advised M g rank ∧ Advised M g seek ∧ Advised M g solve := by
  let g := generate
  have good : ∀ k, Good k (g k) := generate_good
  exact ⟨g,good,advised pts_columns g,advised pts_rank g,advised pts_seek g,advised pts_solve g⟩

/-- Unconditional common degree for the checked solver. Each palette may
use its own machine, whose input has no directory and no palette size. -/
theorem solver_slices (M : CostModel) :
    ∃ e : ℕ, ∀ (k : ℕ) [NeZero k], ∃ (F : Routes.Input × Word → Answer)
      (t : Routes.Input × Word → ℕ) (C : ℕ), M.Runs F t ∧
      (∀ x, t x ≤ C * (csize x+1)^e) ∧
      ∀ (q : Dense.Input k) (i : Word), F (Dense.route q,i) = Dense.solve (q,i) := by
  obtain ⟨g,good,_,_,_,cost⟩ := palette_advice M
  obtain ⟨e,each⟩ := cost.slices
  refine ⟨e,?_⟩
  intro k _
  obtain ⟨t,C,run,le⟩ := each k
  exact ⟨_,t,C,run,le,fun q i => solve_eq (good k) q i⟩

/-- The time bound is independent of correctness. The semantic
statements in AnnotationReaderSpec use Good at the actual palette. -/
theorem queries_fpt {u : ℕ → ℕ} (gen : M.Runs g u) :
    FPTComputable M (byPalette (Word × List ℕ)) (supplied g columns) ∧
    FPTComputable M (byPalette (ℕ × Word)) (supplied g rank) ∧
    FPTComputable M (byPalette (ℕ × Word)) (supplied g seek) ∧
    FPTComputable M (byPalette Word) (supplied g solve) :=
  ⟨(advised pts_columns g).generate gen,(advised pts_rank g).generate gen,
    (advised pts_seek g).generate gen,(advised pts_solve g).generate gen⟩

/-- Conditional uniform implementation of the checked solver on every
positive palette, including its failure results on cycles and bad indices. -/
theorem solver_fpt {u : ℕ → ℕ} (good : ∀ k, Good k (g k)) (gen : M.Runs g u) :
    ∃ F : ℕ × Routes.Input × Word → Answer, FPTComputable M (byPalette Word) F ∧
      ∀ (k : ℕ) [NeZero k] (q : Dense.Input k) (i : Word),
        F (k,Dense.route q,i) = Dense.solve (q,i) := by
  refine ⟨supplied g solve,(queries_fpt gen).2.2.2,?_⟩
  intro k _ q i
  exact solve_eq (good k) q i

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
