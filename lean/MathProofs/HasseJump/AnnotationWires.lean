import MathProofs.HasseJump.AnnotationLayout
import MathProofs.HasseJump.CountGuard

/-! # Compiling a ledger to stable pairs of signed cells

The block starts at a question offset and may follow arbitrary earlier
instructions. The starting program must still contain both constants.
-/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open CountProgram CountProgram.Builder CountProgram.Guarded
open Binary (Word)

abbrev Writer (A : Type) := ℕ → Program → Guarded.Block A

variable {A : Type} [DecidableEq A]

structure Works (a : Ledger A) (writeRows : Writer A) : Prop where
  dom : a.Dominated
  run : ∀ (w : Word) (o : ℕ) (p : Program), Keeps [] (strip w p) →
    let b := writeRows o p
    Keeps (strip w p) (strip w b.1) ∧
      ∀ u ∈ a.layout, Signed (strip w b.1) (b.2 u) (a.coeff (w.drop o) u)

private theorem batch_mem {p : Plan} (base : Keeps [] p) (f : A → Line) (g : A → ℤ)
    (xs : List A) (h : ∀ u ∈ xs, Denotes p (f u) (g u)) :
    ∀ u ∈ xs, Signed (batch p f xs).1 ((batch p f xs).2 u) (g u) := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    intro u hu
    simp only [batch]
    by_cases e : u = v
    · subst u
      rw [ite_eq_left rfl]
      have k := keep_batch p f vs
      exact saved (base.trans k) (fun q t => h v List.mem_cons_self q (k.trans t))
    · rw [ite_eq_right e]
      exact (ih (fun x m => h x (List.mem_cons_of_mem v m)) u
        ((List.mem_cons.mp hu).resolve_left e)).keep (keep_save _ _)

theorem emit_spec {p : Program} {w : Word} (base : Keeps [] (strip w p))
    (xs : List A) (f : A → RowLine) (g : A → ℕ)
    (h : ∀ u ∈ xs, Denotes (strip w p) (resolve w (f u)) (g u)) :
    Keeps (strip w p) (strip w (emit p f xs).1) ∧
      ∀ u ∈ xs, Signed (strip w (emit p f xs).1) ((emit p f xs).2 u) (g u) := by
  let lines := fun u => resolve w (f u)
  have eq := read_emit w p f lines xs (fun _ => rfl)
  change Keeps (strip w p) (readBlock w (emit p f xs)).1 ∧
    ∀ u ∈ xs, Signed (readBlock w (emit p f xs)).1 ((readBlock w (emit p f xs)).2 u) (g u)
  rw [eq]
  exact ⟨keep_batch _ _ _,batch_mem base lines (fun u => (g u : ℤ)) xs h⟩

theorem one_cell {p : Plan} (base : Keeps [] p) : Holds p 1 1 :=
  base 1 1 ⟨by decide,rfl⟩

omit [DecidableEq A] in
theorem sum_lines {p : Plan} (xs : List A) (f : A → Line) (g : A → ℕ)
    (h : ∀ u ∈ xs, Denotes p (f u) (g u)) :
    Denotes p (xs.flatMap f) ((xs.map g).sum : ℕ) := by
  induction xs with
  | nil =>
    rw [List.flatMap_nil,List.map_nil,List.sum_nil,Nat.cast_zero]
    exact Builder.zero p
  | cons u us ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,Nat.cast_add]
    exact (h u List.mem_cons_self).add (ih fun v m => h v (List.mem_cons_of_mem u m))

def wire (name : ℕ) (active : Bool) : Line := bif active then [(name,1)] else []

theorem read_sum {a : Ledger A} (dom : a.Dominated) {p : Plan} (base : Keeps [] p)
    (w : Word) (i : A → Builder.Names) (h : ∀ u ∈ a.layout, Signed p (i u) (a.coeff w u))
    (test : A → Bool) :
    Denotes p (a.layout.flatMap fun u => wire (i u).1 (test u))
      (a.eval w (fun u => if test u then 1 else 0)) := by
  rw [← dom.expand]
  apply sum_lines
  intro u hu
  cases test u with
  | false =>
    simp only [wire,Bool.cond_false,ite_eq_right Bool.false_ne_true,mul_zero,Nat.cast_zero]
    exact Builder.zero _
  | true =>
    simp only [wire,Bool.cond_true,ite_true,mul_one]
    simpa only [mul_one] using Builder.product (h u hu).1 (one_cell base)

end HasseJump.Clique.Verifier.Sparse.Circuit
