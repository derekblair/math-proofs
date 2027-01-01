import HasseEdgeBlock252

/-! Recompute the remaining block counts independently and add them.
Each comparison is against the entire natural value, without truncation. -/
namespace HasseCounting.Stack.Minor.Tails.Block252
set_option maxRecDepth 8000
set_option maxHeartbeats 32000000

private theorem part1 : slice 1 = 361693418 := by decide +kernel

private theorem part2 : slice 2 = 370321334 := by decide +kernel

private theorem part3 : slice 3 = 375761763 := by decide +kernel

private theorem part4 : slice 4 = 380056607 := by decide +kernel

private theorem part5 : slice 5 = 383279399 := by decide +kernel

private theorem part6 : slice 6 = 385789700 := by decide +kernel

private theorem part7 : slice 7 = 388461502 := by decide +kernel

private theorem part8 : slice 8 = 390375523 := by decide +kernel

private theorem part9 : slice 9 = 392439228 := by decide +kernel

private theorem part10 : slice 10 = 393466977 := by decide +kernel

private theorem part11 : slice 11 = 395801134 := by decide +kernel

private theorem part12 : slice 12 = 396839614 := by decide +kernel

private theorem part13 : slice 13 = 397472972 := by decide +kernel

private theorem part14 : slice 14 = 400062671 := by decide +kernel

private theorem part15 : slice 15 = 399566890 := by decide +kernel

private def word252 : ℕ :=
  0xbe874155f61e33ef61e9997a74abebcbb9175dcf5186ec84b79744a863b93b9df5bfabc12db0c24f6a7341fb32d5b1d84a9edab1e01d54346c9b

private def entry252 (i : ℕ) : ℕ :=
  (word252 >>> (29*i)) % 536870912

private theorem part (i : Fin 16) : slice i.val = entry252 i.val := by
  fin_cases i
  · exact first
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15

theorem total : (∑ i ∈ Finset.range 16, slice i) = 6150368727 := by
  have sum : ((List.range 16).map entry252).sum = 6150368727 := by decide +kernel
  rw [sum_range_list] at sum
  exact (Finset.sum_congr rfl fun i hi => part ⟨i, Finset.mem_range.mp hi⟩).trans sum

end HasseCounting.Stack.Minor.Tails.Block252
