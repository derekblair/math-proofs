namespace PetersenFiveBase

theorem enumerated_pump_catalogue_verified :
    ∀ mask<64, ∃ codes : List (List Nat), PetersenFivePump.test mask codes=true := by
  intro mask mb
  have present : mask ∈ PetersenFivePump.wholeTable.map Prod.fst := by
    rw [PetersenFivePump.all_masks]
    exact List.mem_range.mpr mb
  obtain ⟨entry,em,eq⟩ := List.mem_map.mp present
  have good := List.all_eq_true.mp PetersenFivePump.all_local_extensions entry em
  exact ⟨entry.2,by simpa [eq] using good⟩

theorem jump_five_actual_lift : LiftStrip :=
  liftStrip_of_finite_certificates enumerated_pump_catalogue_verified

/-- Odd orders are Hamilton-connected, even orders Hamilton-laceable, covering
all defined jump-five orders except the known non-Hamiltonian order 11. -/
theorem generalized_petersen_jump_five {n : Nat} (hn : 12≤n)
    (s t : Fin (2*n)) (distinct : s≠t) (parity : admissible n s.val t.val) :
    ∃ p : (graph n hn).Walk s t, p.IsHamiltonian :=
  all_orders_of_splice baseTable full_base_window_checked jump_five_actual_lift n hn s t distinct parity

#print axioms generalized_petersen_jump_five
end PetersenFiveBase
