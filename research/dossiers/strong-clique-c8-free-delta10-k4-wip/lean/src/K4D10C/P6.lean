import K4D10C.P1
open K4D10C
set_option Elab.async false
def c0 : Ctx := { q := 6, cq := cq0, F := F0, m := m0, degQ := [5, 5, 5, 5, 5, 5], r1forb := [[278, 31710, 31710, 31710, 31710, 31710], [31710, 278, 31710, 31710, 31710, 31710], [31710, 31710, 278, 31710, 31710, 31710], [31710, 31710, 31710, 278, 31710, 31710], [31710, 31710, 31710, 31710, 278, 31710], [31710, 31710, 31710, 31710, 31710, 278]], r2bad := [[[62, 63, 63, 63], [61, 63, 63, 63], [59, 63, 63, 63], [55, 63, 63, 63], [47, 63, 63, 63], [31, 63, 63, 63]], [[63, 62, 63, 63], [63, 61, 63, 63], [63, 59, 63, 63], [63, 55, 63, 63], [63, 47, 63, 63], [63, 31, 63, 63]], [[63, 63, 62, 63], [63, 63, 61, 63], [63, 63, 59, 63], [63, 63, 55, 63], [63, 63, 47, 63], [63, 63, 31, 63]], [[63, 63, 63, 62], [63, 63, 63, 61], [63, 63, 63, 59], [63, 63, 63, 55], [63, 63, 63, 47], [63, 63, 63, 31]]], h7 := [0, 0, 0, 0, 0, 0], conf := [[[62, 61, 59, 55, 47, 31], [62, 61, 59, 55, 47, 31], [62, 61, 59, 55, 47, 31], [62, 61, 59, 55, 47, 31]], [[62, 61, 59, 55, 47, 31], [62, 61, 59, 55, 47, 31], [63, 63, 63, 63, 63, 63], [63, 63, 63, 63, 63, 63]], [[62, 61, 59, 55, 47, 31], [63, 63, 63, 63, 63, 63], [62, 61, 59, 55, 47, 31], [63, 63, 63, 63, 63, 63]], [[62, 61, 59, 55, 47, 31], [63, 63, 63, 63, 63, 63], [63, 63, 63, 63, 63, 63], [62, 61, 59, 55, 47, 31]]] }
theorem s0 : (popc 4 0 + getL c0.degQ 5 ≤ 10 && c0.r1 5 0 5 0 && c0.recL [4, 3, 2, 1, 0] [(5, 0)]) = false := by decide +kernel
theorem s1 : (popc 4 1 + getL c0.degQ 5 ≤ 10 && c0.r1 5 1 5 1 && c0.recL [4, 3, 2, 1, 0] [(5, 1)]) = false := by decide +kernel
theorem s2 : (popc 4 2 + getL c0.degQ 5 ≤ 10 && c0.r1 5 2 5 2 && c0.recL [4, 3, 2, 1, 0] [(5, 2)]) = false := by decide +kernel
theorem s3 : (popc 4 3 + getL c0.degQ 5 ≤ 10 && c0.r1 5 3 5 3 && c0.recL [4, 3, 2, 1, 0] [(5, 3)]) = false := by decide +kernel
theorem s4 : (popc 4 4 + getL c0.degQ 5 ≤ 10 && c0.r1 5 4 5 4 && c0.recL [4, 3, 2, 1, 0] [(5, 4)]) = false := by decide +kernel
theorem s5 : (popc 4 5 + getL c0.degQ 5 ≤ 10 && c0.r1 5 5 5 5 && c0.recL [4, 3, 2, 1, 0] [(5, 5)]) = false := by decide +kernel
theorem s6 : (popc 4 6 + getL c0.degQ 5 ≤ 10 && c0.r1 5 6 5 6 && c0.recL [4, 3, 2, 1, 0] [(5, 6)]) = false := by decide +kernel
theorem s7 : (popc 4 7 + getL c0.degQ 5 ≤ 10 && c0.r1 5 7 5 7 && c0.recL [4, 3, 2, 1, 0] [(5, 7)]) = false := by decide +kernel
theorem s8 : (popc 4 8 + getL c0.degQ 5 ≤ 10 && c0.r1 5 8 5 8 && c0.recL [4, 3, 2, 1, 0] [(5, 8)]) = false := by decide +kernel
theorem s9 : (popc 4 9 + getL c0.degQ 5 ≤ 10 && c0.r1 5 9 5 9 && c0.recL [4, 3, 2, 1, 0] [(5, 9)]) = false := by decide +kernel
theorem s10 : (popc 4 10 + getL c0.degQ 5 ≤ 10 && c0.r1 5 10 5 10 && c0.recL [4, 3, 2, 1, 0] [(5, 10)]) = false := by decide +kernel
theorem s11 : (popc 4 11 + getL c0.degQ 5 ≤ 10 && c0.r1 5 11 5 11 && c0.recL [4, 3, 2, 1, 0] [(5, 11)]) = false := by decide +kernel
theorem s12 : (popc 4 12 + getL c0.degQ 5 ≤ 10 && c0.r1 5 12 5 12 && c0.recL [4, 3, 2, 1, 0] [(5, 12)]) = false := by decide +kernel
theorem s13 : (popc 4 13 + getL c0.degQ 5 ≤ 10 && c0.r1 5 13 5 13 && c0.recL [4, 3, 2, 1, 0] [(5, 13)]) = false := by decide +kernel
theorem s14 : (popc 4 14 + getL c0.degQ 5 ≤ 10 && c0.r1 5 14 5 14 && c0.recL [4, 3, 2, 1, 0] [(5, 14)]) = false := by decide +kernel
theorem s15 : (popc 4 15 + getL c0.degQ 5 ≤ 10 && c0.r1 5 15 5 15 && c0.recL [4, 3, 2, 1, 0] [(5, 15)]) = false := by decide +kernel
