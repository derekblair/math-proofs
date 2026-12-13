import MathProofs.CompressedJump.Depth

/-! # Filling a finite table in order of increasing dependencies -/
namespace CompressedJump.Scheduler

variable {κ β : Type*} [DecidableEq κ]

/-- Evaluate the cheapest dependencies first, saving one value per row. -/
def fill (init : β) (step : κ → (κ → β) → β) : List κ → (κ → β)
  | [] => fun _ => init
  | x :: xs =>
    let old := fill init step xs
    let v := step x old
    fun y => if y = x then v else old y

def solve (xs : List κ) (d : κ → Nat) (init : β) (step : κ → (κ → β) → β) :=
  fill init step (xs.mergeSort (fun a b => decide (d b ≤ d a)))

theorem solve_eq (xs : List κ) (all : ∀ x, x ∈ xs) (d : κ → Nat) (init : β)
    (step : κ → (κ → β) → β) (target : κ → β)
    (ok : ∀ x t, (∀ y, d y < d x → t y = target y) → step x t = target x) :
    solve xs d init step = target := by
  have build (s : List κ) (sorted : s.Pairwise (fun a b => d b ≤ d a))
      (closed : ∀ x ∈ s, ∀ y, d y < d x → y ∈ s) :
      ∀ x ∈ s, fill init step s x = target x := by
    induction s with
    | nil => simp
    | cons a s ih =>
      obtain ⟨le,sorted⟩ := List.pairwise_cons.mp sorted
      have lower (y) (lt : d y < d a) : y ∈ s :=
        (List.mem_cons.mp (closed a (by simp) y lt)).resolve_left
          (fun e => lt.ne (congrArg d e))
      have rest := ih sorted (fun x hx y lt => lower y (lt.trans_le (le x hx)))
      intro x hx
      rw [fill]
      by_cases eq : x = a
      · subst x
        simp only [ite_true]
        exact ok a _ fun y lt => rest y (lower y lt)
      · simp only [ite_eq_right eq]
        exact rest x ((List.mem_cons.mp hx).resolve_left eq)
  let cmp := fun a b => decide (d b ≤ d a)
  have sorted := List.pairwise_mergeSort (le := cmp)
    (by simp only [cmp,decide_eq_true_eq]; intros; omega)
    (by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; intros; omega) xs
  simp only [cmp,decide_eq_true_eq] at sorted
  have mem (x) : x ∈ xs.mergeSort cmp := (List.mergeSort_perm _ _).mem_iff.mpr (all x)
  exact funext (fun x => build _ sorted (fun _ _ y _ => mem y) x (mem x))

open Batch
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]

def aboveCount (types : List α) (a : α) := (types.filter (fun b => decide (a < b))).length

omit [DecidableEq α] in
theorem fewer_above (types : List α) (all : ∀ a, a ∈ types) {a b : α} (lt : a < b) :
    aboveCount types b < aboveCount types a := by
  have sub : (types.filter (fun c => decide (b < c))).Sublist
      (types.filter (fun c => decide (a < c))) :=
    by
      clear all
      induction types with
      | nil => exact .slnil
      | cons c s ih =>
        by_cases bc : b < c
        · simp only [List.filter_cons,decide_eq_true bc,decide_eq_true (lt.trans bc),ite_true]
          exact ih.cons_cons _
        · simp only [List.filter_cons,decide_eq_true_eq,bc,ite_false]
          split
          · exact ih.cons _
          · exact ih
  refine lt_of_le_of_ne sub.length_le fun eq => ?_
  have e := sub.eq_of_length eq
  have m : b ∈ types.filter (fun c => decide (a < c)) := List.mem_filter.mpr ⟨all b,decide_eq_true lt⟩
  rw [← e] at m
  exact lt_irrefl b (of_decide_eq_true (List.mem_filter.mp m).2)

def upperMax (v : α → Nat) : List α → Nat
  | [] => 0
  | x :: s => max (v x) (upperMax v s)

omit [PartialOrder α] [DecidableEq α] [DecidableLT α] in
theorem upperMax_le {v : α → Nat} {s : List α} {n : Nat} :
    upperMax v s ≤ n ↔ ∀ a ∈ s, v a ≤ n := by
  induction s with
  | nil => simp [upperMax]
  | cons a s ih => simp [upperMax,ih]

def heights (types : List α) (L : α → Nat) :=
  solve types (aboveCount types) 0 (fun a t => upperMax (fun b => if a < b then t b + L b else 0) types)

theorem heights_eq (types : List α) (all : ∀ a, a ∈ types) (L h : α → Nat)
    {w : List α} (full : ∀ a, a ∈ w) (o : Offsets L h w) :
    heights types L = h := by
  refine solve_eq _ all _ _ _ _ ?_
  intro a t ih
  apply le_antisymm
  · apply upperMax_le.mpr
    intro b _
    split
    · next lt =>
      rw [ih b (fewer_above types all lt)]
      exact o.above _ (full a) _ (full b) lt
    · exact Nat.zero_le _
  · by_cases pos : 0 < h a
    · obtain ⟨b,_,lt,e⟩ := o.attains _ (full a) pos
      have le := upperMax_le.mp (le_refl (upperMax (fun b => if a < b then t b + L b else 0) types))
        b (all b)
      rw [ite_eq_left lt,ih b (fewer_above types all lt),← e] at le
      exact le
    · omega

end CompressedJump.Scheduler
