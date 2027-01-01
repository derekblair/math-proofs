import MathProofs.DyadicRank.MomentLocalFilter

/-! Delete a perfect matching from the complete loopless graph.
Each vertex loses just one neighbor beside itself. The graph on
each side of a crossing matching is a clique. -/
noncomputable section
namespace DyadicRank.MomentDense
open Finset
open Route (Input)
open Sieve.Pinned (sources)
variable {n : ℕ} {f : Fin n → Fin n}

def neighbors (f : Fin n → Fin n) (x : Fin n) := (univ.erase x).erase (f x)

def host (f : Fin n → Fin n) : Input n := fun x => (neighbors f x).toList

theorem degree (ha : ∀ x, f x ≠ x) (x : Fin n) : (neighbors f x).card = n-2 := by
  rw [neighbors,card_erase_of_mem (mem_erase.mpr ⟨ha x,mem_univ _⟩),
    card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
  omega

theorem entries (ha : ∀ x, f x ≠ x) : Arena.entries (host f) = n*(n-2) := by
  simp only [Arena.entries,host,length_toList,degree ha,sum_const,card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul]

theorem loopless (f : Fin n → Fin n) (x : Fin n) : x ∉ host f x := by
  simp [host,neighbors]

theorem incoming (hf : Function.Involutive f) (x : Fin n) :
    sources (host f) x = neighbors f x := by
  ext y
  simp only [sources,mem_filter,mem_univ,true_and,host,mem_toList,neighbors,mem_erase,and_true]
  have he : x = f y ↔ y = f x := by
    constructor
    · intro h
      rw [h,hf y]
    · intro h
      rw [h,hf x]
  exact and_congr (not_congr he) ne_comm

end DyadicRank.MomentDense
