import HasseEdgeVisitData

/-! Verify ten components in each of the 256 batches before summing
them. No grid or sign total is taken as a hypothesis. -/
namespace HasseCounting.Stack.Minor.Residue
set_option maxRecDepth 8000
set_option maxHeartbeats 32000000

private theorem group0 (i : Fin 16) : checkBatch (16*0+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group1 (i : Fin 16) : checkBatch (16*1+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group2 (i : Fin 16) : checkBatch (16*2+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group3 (i : Fin 16) : checkBatch (16*3+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group4 (i : Fin 16) : checkBatch (16*4+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group5 (i : Fin 16) : checkBatch (16*5+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group6 (i : Fin 16) : checkBatch (16*6+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group7 (i : Fin 16) : checkBatch (16*7+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group8 (i : Fin 16) : checkBatch (16*8+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group9 (i : Fin 16) : checkBatch (16*9+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group10 (i : Fin 16) : checkBatch (16*10+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group11 (i : Fin 16) : checkBatch (16*11+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group12 (i : Fin 16) : checkBatch (16*12+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group13 (i : Fin 16) : checkBatch (16*13+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group14 (i : Fin 16) : checkBatch (16*14+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group15 (i : Fin 16) : checkBatch (16*15+i.val) = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3000000

private theorem checked (g i : Fin 16) : checkBatch (16*g.val+i.val) = true := by
  fin_cases g
  · exact group0 i
  · exact group1 i
  · exact group2 i
  · exact group3 i
  · exact group4 i
  · exact group5 i
  · exact group6 i
  · exact group7 i
  · exact group8 i
  · exact group9 i
  · exact group10 i
  · exact group11 i
  · exact group12 i
  · exact group13 i
  · exact group14 i
  · exact group15 i

private theorem collected (j : ℕ) (hj : j < 10) :
    total (metric j) = ((List.range 256).map fun b => sample b j).sum := by
  rw [sum_range_list]
  refine Finset.sum_congr rfl fun b hb => ?_
  have lt := Finset.mem_range.mp hb
  have h : checkBatch (16*(b/16)+b%16) = true :=
    checked ⟨b/16, by omega⟩ ⟨b%16, by omega⟩
  rw [show 16*(b/16)+b%16 = b by omega] at h
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

theorem visit_count : edgeVisits 1 (fun _ => 1) = 26025 := by
  rw [edge_total (by decide : 1 ≤ 60555271)]
  exact (collected 0 (by decide)).trans (by decide +kernel)

theorem first_zeros : edgeVisits 1 zeroVisit = 5 := by
  rw [edge_total (by decide : 1 ≤ 60555271)]
  exact (collected 1 (by decide)).trans (by decide +kernel)

theorem edge_signs : EdgeSigns := by
  constructor
  · rw [prefix_total (by decide : 20 ≤ 60555271)]
    exact (collected 2 (by decide)).trans (by decide +kernel)
  · rw [edge_total (by decide : 21 ≤ 60555271)]
    exact (collected 3 (by decide)).trans (by decide +kernel)

theorem first_charge : edgeVisits 1 (inspection 320) = 2848955 := by
  rw [short_total (by decide : 1 ≤ 60555271)]
  exact (collected 4 (by decide)).trans (by decide +kernel)

theorem last_charge_4 : edgeVisits 60555269 (inspection 320) = 3182458 := by
  rw [short_total (by decide : 60555269 ≤ 60555271)]
  exact (collected 5 (by decide)).trans (by decide +kernel)

theorem last_charge_5 : edgeVisits 60555270 (inspection 320) = 3161708 := by
  rw [short_total (by decide : 60555270 ≤ 60555271)]
  exact (collected 6 (by decide)).trans (by decide +kernel)

theorem last_charge_6 : edgeVisits 60555271 (inspection 320) = 3183419 := by
  rw [short_total (by decide : 60555271 ≤ 60555271)]
  exact (collected 7 (by decide)).trans (by decide +kernel)

theorem affine_count : total (fun x => if Affine.selected x then 1 else 0) = 366 :=
  (collected 8 (by decide)).trans (by decide +kernel)

theorem affine_charge : total Affine.charge = 2961841881949 :=
  (collected 9 (by decide)).trans (by decide +kernel)

end HasseCounting.Stack.Minor.Residue
