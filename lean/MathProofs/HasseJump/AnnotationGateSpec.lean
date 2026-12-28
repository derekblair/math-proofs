import MathProofs.HasseJump.AnnotationGates

/-! # Agreement of specialized blocks with the book interpreter

The statement covers all numerical directories, including repetitions,
and every input stack whose frames were packed on the given grid.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
open Binary (Word)
open Slots.Syntax (OpCode Tape)

private theorem mapped {A B C D : Type} (xs : List A) (ys : List B)
    (f : A → C) (g : B → D) :
    (xs.map f).product (ys.map g) = (xs.product ys).map (Prod.map f g) :=
  HasseTreedepth.List.map_product xs ys f g

theorem product_eq (b : Book) (cs : List ℕ) (w : Word) (o d : ℕ)
    {g : List Key} {l r : Sheet} (hl : Realizes g l) (hr : Realizes g r) :
    ((products b cs g).map fun z => (z.1,CountWord.times d
      (CountWord.times d (cell l z.2.1.1) (cell r z.2.1.2))
      (CountWord.times d (literal w o z.2.2.1) (literal w (o + square cs) z.2.2.2)))) =
    mergeSheets b cs w o d l r := by
  refine Eq.trans ?_ (congrArg₂ (mergeSheets b cs w o d) hl.read hr.read)
  simp only [products,mergeSheets,choices,send,cross,mapped,List.map_map] <;> rfl

theorem copy_eq (t : Cube) (i j : ℕ) {g : List Key} {r : Sheet} (hr : Realizes g r) :
    ((copies g t i j).map fun z => (z.1,cell r z.2.1.1)) =
      send r (transform t i j) := by
  refine Eq.trans ?_ (congrArg (fun xs => send xs (transform t i j)) hr.read)
  simp only [copies,send,List.map_map] <;> rfl

def Packed (g : List Key) (fs : List Sheet) := ∀ x ∈ fs, Realizes g x

theorem Packed.tail {g : List Key} {fs : List Sheet} (h : Packed g fs) :
    Packed g fs.tail := by
  cases fs with
  | nil => exact h
  | cons _ _ => exact fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Packed.keep {g : List Key} {fs : List Sheet} (h : Packed g fs) (a : ℕ) :
    Packed g (Reader.keep fs a) := by
  unfold Reader.keep
  cases decide (a ≤ 1) <;> cases decide (a = 2) <;>
    first | exact h | exact h.tail | exact h.tail.tail

theorem evaluate_eq (e : Context) (o : ℕ) (fs : List Sheet) (a : OpCode)
    (h : Packed (keys e) fs) :
    evaluate (config e) (o,fs) (emit e a) = propose e (o,fs) a := by
  dsimp only [evaluate,config,emit,propose]
  by_cases h0 : a.1 = 0
  · simp only [decide_eq_true h0,decide_eq_true (show a.1 ≤ 1 by omega),
      Bool.cond_true,literals,List.map_map] <;> rfl
  simp only [decide_eq_false h0,Bool.cond_false]
  by_cases h1 : a.1 = 1
  · simp only [decide_eq_true h1,decide_eq_true (show a.1 ≤ 1 by omega),
      Bool.cond_true,literals,List.map_map] <;> rfl
  simp only [decide_eq_false h1,decide_eq_false (show ¬ a.1 ≤ 1 by omega),Bool.cond_false]
  by_cases h2 : a.1 = 2
  · simp only [decide_eq_true h2,Bool.cond_true]
    cases fs with
    | nil => rfl
    | cons r rest =>
      cases rest with
      | nil => rfl
      | cons l ys =>
        exact product_eq _ _ _ _ _ (h l (by simp)) (h r (by simp))
  simp only [decide_eq_false h2,Bool.cond_false]
  cases fs with
  | nil => cases decide (a.1 = 3) <;> rfl
  | cons r ys =>
    cases decide (a.1 = 3) <;> exact copy_eq _ _ _ (h r List.mem_cons_self)

theorem step_eq (e : Context) (s : Pile) (a : OpCode) (h : Packed (keys e) s.2) :
    step (config e) s (emit e a) = push e s a := by
  rcases s with ⟨o,fs⟩
  rw [step,evaluate_eq e o fs a h] <;> rfl

theorem scan (e : Context) (xs : Tape) :
    (xs.map (emit e)).foldl (step (config e)) (0,[]) = xs.foldl (push e) (0,[]) ∧
      Packed (keys e) (xs.foldl (push e) (0,[])).2 := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl,by simp [Packed]⟩
  | append_singleton xs a ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,
      List.foldl_cons,List.foldl_nil,ih.1]
    refine ⟨step_eq e _ a ih.2,?_⟩
    intro x hx
    dsimp only [push] at hx
    rcases List.mem_cons.mp hx with eq | mem
    · subst x
      exact pack_realizes _ _ _
    · exact ih.2.keep a.1 x mem

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
