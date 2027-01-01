import MathProofs.Erdos151.RamseyColor103

/-! A cut certificate can split the quadratic construction of the
disjointness masks from the recursive search. Only the values of the
lookup function on actual row positions need to be certified. -/
namespace Erdos151.ActiveCuts.RowMasks.Color104
open Color103

def read (table : List (List ℕ)) (i : ℕ) : ℕ :=
  (table.getD (i / 24) []).getD (i % 24) 0

def lookup (xs : List ℕ) (table : List (List ℕ)) (i : ℕ) : ℕ :=
  if i < xs.length then read table i else Color102.masksOf xs i

theorem of_masks {xs ms : List ℕ} {table : List (List ℕ)} {d : ℕ}
    (masks : maskList xs xs = ms)
    (positions : (List.range xs.length).all (fun i => read table i == ms.getD i 0) = true)
    (nz : xs.all (fun x => x != 0) = true)
    (search : noClique (lookup xs table) d (2^xs.length - 1) = true) :
    listCheck d xs = true := by
  have eq : lookup xs table = maskFun xs := by
    funext i
    unfold lookup maskFun
    split
    next h =>
      rw [masks]
      simpa using List.all_eq_true.mp positions i (List.mem_range.mpr h)
    rfl
  rw [eq] at search
  exact Bool.and_eq_true_iff.mpr ⟨nz,search⟩

end Erdos151.ActiveCuts.RowMasks.Color104
