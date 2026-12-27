import HasseEdgeTailData

/-! Check each small batch independently. The first test certifies the
code identities and width bounds even for zero-length prefixes. -/
namespace HasseCounting.Stack.Minor.Tails
set_option maxRecDepth 8000
set_option maxHeartbeats 32000000

private theorem group0 (i : Fin 16) : checkRow (16*0+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group1 (i : Fin 16) : checkRow (16*1+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group2 (i : Fin 16) : checkRow (16*2+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group3 (i : Fin 16) : checkRow (16*3+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group4 (i : Fin 16) : checkRow (16*4+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group5 (i : Fin 16) : checkRow (16*5+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group6 (i : Fin 16) : checkRow (16*6+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group7 (i : Fin 16) : checkRow (16*7+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group8 (i : Fin 16) : checkRow (16*8+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group9 (i : Fin 16) : checkRow (16*9+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group10 (i : Fin 16) : checkRow (16*10+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group11 (i : Fin 16) : checkRow (16*11+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group12 (i : Fin 16) : checkRow (16*12+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group13 (i : Fin 16) : checkRow (16*13+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group14 (i : Fin 16) : checkRow (16*14+i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem group15 (i : Fin 16) : checkRow (16*15+i.val) = true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3000000

private theorem checked (g i : Fin 16) : checkRow (16*g.val+i.val) = true := by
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

private theorem row (b : ℕ) (hb : b ∈ Finset.range 256) : checkRow b = true := by
  have small := Finset.mem_range.mp hb
  have h : checkRow (16*(b/16)+b%16) = true :=
    checked ⟨b/16, by omega⟩ ⟨b%16, by omega⟩
  rwa [show 16*(b/16)+b%16 = b by omega] at h

theorem codes_valid (b : ℕ) (hb : b ∈ Finset.range 256) : testCodes b = true :=
  (Bool.and_eq_true_iff.mp (row b hb)).1

private theorem collected (j : ℕ) (hj : j < 6) :
    (∑ b ∈ Finset.range 256, metric b j) = ((List.range 256).map fun b => sample b j).sum := by
  rw [sum_range_list]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h := (Bool.and_eq_true_iff.mp (row b hb)).2
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

theorem tail_totals :
    (∑ b ∈ Finset.range 256, metric b 0) = 7776 ∧
    (∑ b ∈ Finset.range 256, metric b 1) = 1999517823491 ∧
    (∑ b ∈ Finset.range 256, metric b 2) = 10107 ∧
    (∑ b ∈ Finset.range 256, metric b 3) = 2074 ∧
    (∑ b ∈ Finset.range 256, metric b 4) = 203649 :=
  ⟨(collected 0 (by decide)).trans (by decide +kernel),
   (collected 1 (by decide)).trans (by decide +kernel),
   (collected 2 (by decide)).trans (by decide +kernel),
   (collected 3 (by decide)).trans (by decide +kernel),
   (collected 4 (by decide)).trans (by decide +kernel)⟩

theorem width_total : (∑ b ∈ Finset.range 256, metric b 5) = 77962725999390 :=
  (collected 5 (by decide)).trans (by decide +kernel)

end HasseCounting.Stack.Minor.Tails
