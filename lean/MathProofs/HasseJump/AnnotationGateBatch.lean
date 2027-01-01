import MathProofs.HasseJump.AnnotationGateCost

/-! # Uniform preparation and batches of queries

Charge both preparation time and the size of the packet with no
directory supplied. The polynomial bound for using a packet holds
independently of how it was obtained.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
open HasseTreedepth Param
open Binary (Word value)
open Slots.Syntax.Shortcut (Valid order)

def byTape : Parameterized where
  I := Data
  size := fun q => csize q.2
  param := Prod.fst

noncomputable def build (x : Data) := prepare (generate x.1,x)

theorem build_time (M : CostModel) :
    ∃ t, M.Runs build t ∧ FPTBound byTape (fun x => t x + csize (build x)) := by
  obtain ⟨v,gen⟩ := Wire.generate_runs M
  obtain ⟨a,palette⟩ := M.fst (α := ℕ) (β := Routes.Input)
  obtain ⟨b,keep⟩ := M.ident (α := Data)
  obtain ⟨⟨t,run,time⟩,size⟩ := pts_prepare (M := M)
  obtain ⟨C,d,le⟩ := time.add size
  let factor := fun k => csize (generate k) + csize k + 3
  have program := M.comp (M.pair (M.comp palette gen) keep) run
  refine ⟨_,program,
    fun k => a + v k + b + C * (factor k)^d,d,fun x => ?_⟩
  change (a + v x.1 + b + t (generate x.1,x)) + csize (prepare (generate x.1,x)) ≤
    (a + v x.1 + b + C * (factor x.1)^d) * (csize x.2+1)^d
  rw [Nat.add_assoc (a + v x.1 + b),Nat.add_mul (a + v x.1 + b)]
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    ((le (generate x.1,x)).trans ?_)
  rw [Nat.mul_assoc,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  change csize (generate x.1) + (csize x.1 + csize x.2 + 1) + 1 + 1 ≤
    factor x.1 * (csize x.2 + 1)
  unfold factor
  nlinarith

variable {A B : Type} [Code A] [Code B] {M : CostModel}

def batch (f : Packet × A → B) (x : Packet × List A) :=
  x.2.map fun a => f (x.1,a)

noncomputable def answer (f : Packet × A → B) (x : ℕ × Routes.Input × List A) :=
  batch f (build (x.1,x.2.1),x.2.2)

theorem batch_time {f : Packet × A → B} (h : PTS M f) :
    FPTComputable M (byPalette (List A)) (answer f) := by
  have cost : PTS M fun x : Arg × List A => batch f (prepare x.1,x.2) :=
    ((PTS.fst.comp pts_prepare).pair PTS.snd).comp (PTS.map h)
  obtain ⟨_,gen⟩ := Wire.generate_runs M
  exact (advised cost generate).generate gen

theorem all_batches (M : CostModel) :
    FPTComputable M (byPalette (List (Word × List ℕ))) (answer columns) ∧
    FPTComputable M (byPalette (List (ℕ × Word))) (answer rank) ∧
    FPTComputable M (byPalette (List (ℕ × Word))) (answer seek) ∧
    FPTComputable M (byPalette (List Word)) (answer solve) :=
  ⟨batch_time pts_columns,batch_time pts_rank,batch_time pts_seek,batch_time pts_solve⟩

variable {k n : ℕ} [NeZero k] {ks : List (Fin k)} {t : Term (Fin n) (Fin k)}

theorem histogram (all : ∀ i, i ∈ ks) (h : Valid t) (w : Word) (js : List ℕ) :
    (columns (build (data (Dense.input ks t)),w,js)).map value =
      js.map fun j => (Counter.family (V := Fin (order h).code.N) ks t (order h).code.rel w j).card := by
  rw [build,columns_eq]
  exact Reader.histogram (generate_good k) all h w js

theorem indices (q : Dense.Input k) (j : ℕ) (z : Word) :
    rank (build (data q),j,z) = Dense.rank (q,j,z) ∧
    seek (build (data q),j,z) =
      Dense.seek (q,j,Slots.Syntax.Shortcut.matrix (Dense.raw q),z) := by
  rw [build,rank_eq,seek_eq]
  exact ⟨Reader.rank_eq (generate_good k) q j z,Reader.seek_eq (generate_good k) q j z⟩

/-- Failure on a cycle or on an excessive index is preserved as well. -/
theorem answers_eq (q : Dense.Input k) (is : List Word) :
    answer solve (k,Dense.route q,is) = is.map fun i => Dense.solve (q,i) := by
  unfold answer batch build
  apply List.map_congr_left
  intro i _
  exact (solve_eq (generate k,data q) i).trans (Reader.solve_eq (generate_good k) q i)

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
