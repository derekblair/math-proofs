import Mathproofs.Cubefull.IntBatch000
import Mathproofs.Cubefull.IntBatch001
import Mathproofs.Cubefull.IntBatch002
import Mathproofs.Cubefull.IntBatch003
import Mathproofs.Cubefull.IntBatch004
import Mathproofs.Cubefull.IntBatch005
import Mathproofs.Cubefull.IntBatch006
import Mathproofs.Cubefull.IntBatch007
import Mathproofs.Cubefull.IntBatch008
import Mathproofs.Cubefull.IntBatch009
import Mathproofs.Cubefull.IntBatch010
import Mathproofs.Cubefull.IntBatch011
import Mathproofs.Cubefull.IntBatch012
import Mathproofs.Cubefull.IntBatch013
import Mathproofs.Cubefull.IntBatch014
import Mathproofs.Cubefull.IntBatch015
import Mathproofs.Cubefull.IntBatch016
import Mathproofs.Cubefull.IntBatch017
import Mathproofs.Cubefull.IntBatch018
import Mathproofs.Cubefull.IntBatch019
import Mathproofs.Cubefull.IntBatch020
import Mathproofs.Cubefull.IntBatch021
import Mathproofs.Cubefull.IntBatch022
import Mathproofs.Cubefull.IntBatch023
import Mathproofs.Cubefull.IntBatch024
import Mathproofs.Cubefull.IntBatch025

namespace CubefullSearch.IntBox

def batches : List (List (List (ℕ × Row))) := [
  IntBatch000.payload,
  IntBatch001.payload,
  IntBatch002.payload,
  IntBatch003.payload,
  IntBatch004.payload,
  IntBatch005.payload,
  IntBatch006.payload,
  IntBatch007.payload,
  IntBatch008.payload,
  IntBatch009.payload,
  IntBatch010.payload,
  IntBatch011.payload,
  IntBatch012.payload,
  IntBatch013.payload,
  IntBatch014.payload,
  IntBatch015.payload,
  IntBatch016.payload,
  IntBatch017.payload,
  IntBatch018.payload,
  IntBatch019.payload,
  IntBatch020.payload,
  IntBatch021.payload,
  IntBatch022.payload,
  IntBatch023.payload,
  IntBatch024.payload,
  IntBatch025.payload
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem total_count : (batches.map List.length).sum = 1650 := by decide

theorem all_batches_checked : batches.all (fun certs => certs.all check) = true := by
  simp [batches,
    IntBatch000.validated,
    IntBatch001.validated,
    IntBatch002.validated,
    IntBatch003.validated,
    IntBatch004.validated,
    IntBatch005.validated,
    IntBatch006.validated,
    IntBatch007.validated,
    IntBatch008.validated,
    IntBatch009.validated,
    IntBatch010.validated,
    IntBatch011.validated,
    IntBatch012.validated,
    IntBatch013.validated,
    IntBatch014.validated,
    IntBatch015.validated,
    IntBatch016.validated,
    IntBatch017.validated,
    IntBatch018.validated,
    IntBatch019.validated,
    IntBatch020.validated,
    IntBatch021.validated,
    IntBatch022.validated,
    IntBatch023.validated,
    IntBatch024.validated,
    IntBatch025.validated]

theorem sound_in_any_batch (batch : List (List (ℕ × Row))) (hb : batch ∈ batches)
    (cert : List (ℕ × Row)) (hc : cert ∈ batch) :
    ¬ ∃ x : Fin 6 → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ p ∈ cert, p.2.eval x ≤ 0) :=
  all_sound batch (List.all_eq_true.mp all_batches_checked batch hb) cert hc

end CubefullSearch.IntBox

#print axioms CubefullSearch.IntBox.total_count
#print axioms CubefullSearch.IntBox.sound_in_any_batch
