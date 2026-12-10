import Haar319ConcretePorts
namespace Haar319Matrix

theorem coordinates_upper :
    ∀ k : Fin coordinates.size, coordinates[k].1 < coordinates[k].2 := by
  decide +kernel

theorem index_at :
    ∀ k : Fin coordinates.size, index coordinates[k].1 coordinates[k].2 = k.val := by
  decide +kernel

theorem packed_eq_of_entries (x y : Array Nat) (hx : x.size = 28) (hy : y.size = 28)
    (h : ∀ i j : Fin 8, i < j → x[index i j]! = y[index i j]!) : x = y := by
  apply Array.ext (hx.trans hy.symm)
  intro k hk hk'
  let c : Fin coordinates.size := ⟨k, by rw [coordinates_size]; exact hx ▸ hk⟩
  have ev := h coordinates[c].1 coordinates[c].2 (coordinates_upper c)
  rw [index_at c] at ev
  change x[k]! = y[k]! at ev
  rwa [getElem!_pos x k hk, getElem!_pos y k hk'] at ev

#print axioms packed_eq_of_entries
end Haar319Matrix
