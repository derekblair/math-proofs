import MathProofs.HasseJump.BagLeafMany
import Mathlib.Algebra.BigOperators.Fin

/-! # Listing products of slot choices, with multiplicities

The weight of a vector is the product of its component weights. This
allows summing the sizes of all local directories without assuming any
uniqueness in the incoming lists, even when the degree is zero.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many

variable {α β : Type} {m : ℕ}

def vectors : (m : ℕ) → (Fin m → List α) → List (Fin m → α)
  | 0, _ => [Fin.elim0]
  | m+1, f => (f 0).flatMap fun x =>
      (vectors m (fun i => f i.succ)).map fun t => Fin.cons x t

theorem mem_vectors {f : Fin m → List α} {v : Fin m → α} :
    v ∈ vectors m f ↔ ∀ i, v i ∈ f i := by
  induction m with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    intro _
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ m ih =>
    rw [vectors]
    constructor
    · intro hit
      obtain ⟨x,p,h⟩ := List.mem_flatMap.mp hit
      obtain ⟨t,q,rfl⟩ := List.mem_map.mp h
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using p
      | succ i => simpa only [Fin.cons_succ] using (ih.mp q i)
    intro h
    exact List.mem_flatMap.mpr ⟨_,h 0,List.mem_map.mpr
      ⟨Fin.tail v,ih.mpr (fun i => h i.succ),Fin.cons_self_tail _⟩⟩

theorem flat_size (xs : List α) (f : α → List β) (d : ℕ) (e : ∀ x, (f x).length = d) :
    (xs.flatMap f).length = xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,e,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem vectors_length (f : Fin m → List α) :
    (vectors m f).length = ∏ i, (f i).length := by
  induction m with
  | zero => simp [vectors]
  | succ m ih =>
    rw [vectors,Fin.prod_univ_succ]
    apply flat_size
    intro x
    rw [List.length_map,ih]

theorem scaled_sum (w : α → ℕ) (l : List α) (a b : ℕ) :
    (l.map (fun x => a * w x * b)).sum = a * (l.map w).sum * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul]

theorem flat_sum (l : List α) (f : α → List β) (w : β → ℕ) :
    ((l.flatMap f).map w).sum = (l.map (fun x => ((f x).map w).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem vectors_sum (f : Fin m → List α) (w : α → ℕ) :
    ((vectors m f).map fun v => ∏ i, w (v i)).sum =
      ∏ i, ((f i).map w).sum := by
  induction m with
  | zero => simp [vectors]
  | succ m ih =>
    rw [vectors,flat_sum,Fin.prod_univ_succ (fun i => ((f i).map w).sum)]
    have eq (x : α) :
        (((vectors m fun i => f i.succ).map fun t => (Fin.cons x t : Fin (m+1) → α)).map
          fun v => ∏ i, w (v i)).sum = w x * ∏ i : Fin m, ((f i.succ).map w).sum := by
      simp only [List.map_map,Function.comp_def,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      have a := scaled_sum (fun t : Fin m → α => ∏ i, w (t i))
        (vectors m fun i => f i.succ) (w x) 1
      simp only [Nat.mul_one,ih] at a
      exact a
    simp only [eq]
    simpa only [Nat.one_mul] using scaled_sum w (f 0) 1
      (∏ i : Fin m, ((f i.succ).map w).sum)

end HasseJump.Frontier.Detour.Leaf.Port.Many
