import SharpKLResidualCover

namespace SharpKL
open SharpKL.Cover Real

/-- Closed dyadic certificate with 117 leaves. -/
def inwardTree9 : Tree :=
  (.splitA 11264 (.splitA 3072 .leaf (.splitA 5632 .leaf (.splitA 7680 .leaf (.splitP 283341988972178712821760 .leaf .leaf)))) (.splitA 36864 (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 20480 .leaf .leaf)) (.splitA 20480 (.splitP 1662273001970115115220992 (.splitA 
  14336 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitA 14336 .leaf (.splitP 3929008913747544817795072 (.splitA 16384 .leaf (.splitP 
  2417851639229258349412352 .leaf .leaf)) .leaf))) (.splitP 1662273001970115115220992 (.splitA 26624 (.splitP 680020773533228910772224 .leaf .leaf) 
  (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 26624 (.splitP 2417851639229258349412352 .leaf (.splitA 
  22528 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 30720 .leaf .leaf))) (.splitA 26624 (.splitP 6044629098073145873530880 
  (.splitA 22528 .leaf .leaf) .leaf) (.splitP 6044629098073145873530880 (.splitA 30720 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 32768 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 
  30720 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 30720 .leaf .leaf)))))))) (.splitP 283341988972178712821760 (.splitP 
  18446744073709551616 .leaf (.splitA 65536 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 65536 (.splitP 680020773533228910772224 .leaf 
  (.splitA 49152 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf (.splitA 98304 (.splitP 1057810092162800527867904 .leaf .leaf) .leaf))) 
  (.splitA 65536 (.splitP 3929008913747544817795072 (.splitA 49152 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf 
  .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 49152 
  (.splitP 4533471823554859405148160 .leaf (.splitA 40960 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf 
  .leaf)))) (.splitP 4533471823554859405148160 .leaf (.splitA 57344 .leaf .leaf))) (.splitA 49152 (.splitP 7858017827495089635590144 (.splitA 40960 
  (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 45056 .leaf .leaf))) (.splitA 40960 (.splitP 
  8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 .leaf (.splitA 45056 .leaf .leaf)))) (.splitP 7858017827495089635590144 
  (.splitA 57344 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf 
  .leaf)) (.splitA 57344 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 
  .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))) (.splitP 3929008913747544817795072 (.splitA 98304 (.splitP 2417851639229258349412352 
  .leaf (.splitA 81920 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 
  6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitA 81920 (.splitP 4835703278458516698824704 .leaf .leaf) 
  .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) 
  (.splitA 98304 (.splitP 7858017827495089635590144 (.splitA 81920 (.splitP 6649092007880460460883968 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf .leaf)) (.splitA 81920 (.splitP 8462480737302404222943232 .leaf (.splitA 73728 (.splitP 9066943647109718810296320 
  .leaf .leaf) .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 
  (.splitP 6649092007880460460883968 .leaf (.splitA 114688 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitA 114688 .leaf 
  .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree9_pass : check (censusLeafOK 9 (2^84)) inwardTree9 (residualRoot 896) = true := by
  simp only [inwardTree9,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n9_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(9:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 9 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree9 inwardTree9_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n9_inward_rectangle_sharp

/-- Closed dyadic certificate with 122 leaves. -/
def inwardTree10 : Tree :=
  (.splitA 10240 (.splitA 2816 .leaf (.splitA 5120 .leaf (.splitP 283341988972178712821760 .leaf .leaf))) (.splitA 36864 (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 18432 .leaf .leaf)) (.splitA 18432 (.splitP 1662273001970115115220992 (.splitA 
  13312 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitA 13312 .leaf (.splitP 3929008913747544817795072 (.splitA 15360 .leaf .leaf) 
  .leaf))) (.splitP 1662273001970115115220992 (.splitA 26624 (.splitP 680020773533228910772224 .leaf (.splitA 22528 .leaf .leaf)) (.splitP 
  680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 26624 (.splitP 2417851639229258349412352 (.splitA 22528 .leaf 
  .leaf) (.splitA 22528 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 30720 .leaf .leaf))) (.splitA 26624 (.splitP 
  6044629098073145873530880 (.splitA 22528 .leaf (.splitP 4533471823554859405148160 .leaf .leaf)) .leaf) (.splitP 6044629098073145873530880 (.splitA 
  30720 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 
  32768 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 30720 .leaf (.splitP 6649092007880460460883968 .leaf (.splitA 32768 .leaf .leaf))) 
  (.splitA 30720 .leaf (.splitP 8462480737302404222943232 .leaf .leaf))))))))) (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf 
  (.splitA 65536 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 65536 (.splitP 680020773533228910772224 .leaf (.splitA 49152 .leaf .leaf)) 
  (.splitP 680020773533228910772224 .leaf (.splitA 98304 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf 
  .leaf)))) (.splitA 65536 (.splitP 3929008913747544817795072 (.splitA 49152 (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 
  6044629098073145873530880 (.splitA 49152 (.splitP 4533471823554859405148160 .leaf (.splitA 40960 .leaf (.splitP 4835703278458516698824704 .leaf 
  .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 57344 .leaf .leaf)))) (.splitA 49152 (.splitP 
  7858017827495089635590144 (.splitA 40960 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 45056 
  .leaf .leaf))) (.splitA 40960 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 .leaf (.splitA 45056 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 57344 .leaf .leaf) 
  (.splitA 57344 (.splitP 7253554917687775048237056 .leaf .leaf) .leaf)) (.splitA 57344 (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))) (.splitP 
  3929008913747544817795072 (.splitA 98304 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 
  4533471823554859405148160 .leaf (.splitA 81920 (.splitP 4835703278458516698824704 .leaf .leaf) .leaf)) (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) (.splitA 98304 (.splitP 7858017827495089635590144 
  (.splitA 81920 (.splitP 6649092007880460460883968 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 81920 
  (.splitP 8462480737302404222943232 .leaf (.splitA 73728 (.splitP 9066943647109718810296320 .leaf .leaf) .leaf)) (.splitP 8462480737302404222943232 
  .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 114688 
  .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitA 114688 .leaf .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree10_pass : check (censusLeafOK 10 (2^84)) inwardTree10 (residualRoot 768) = true := by
  simp only [inwardTree10,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n10_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(10:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 10 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree10 inwardTree10_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n10_inward_rectangle_sharp

/-- Closed dyadic certificate with 127 leaves. -/
def inwardTree11 : Tree :=
  (.splitA 9216 (.splitA 2560 .leaf (.splitA 4608 .leaf (.splitP 283341988972178712821760 .leaf .leaf))) (.splitA 32768 (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 16384 .leaf .leaf)) (.splitA 16384 (.splitP 1662273001970115115220992 (.splitA 
  12288 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 12288 .leaf (.splitP 
  2417851639229258349412352 .leaf .leaf)) .leaf)) (.splitP 1662273001970115115220992 (.splitA 24576 (.splitP 680020773533228910772224 .leaf (.splitA 
  20480 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 24576 (.splitA 20480 (.splitP 
  2417851639229258349412352 .leaf .leaf) (.splitP 2417851639229258349412352 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 28672 
  .leaf .leaf))) (.splitA 24576 (.splitP 6044629098073145873530880 (.splitA 20480 .leaf (.splitP 4533471823554859405148160 .leaf .leaf)) (.splitP 
  7858017827495089635590144 .leaf .leaf)) (.splitP 6044629098073145873530880 (.splitP 4533471823554859405148160 .leaf (.splitA 28672 .leaf .leaf)) 
  (.splitP 7858017827495089635590144 (.splitA 28672 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf .leaf)) 
  (.splitA 28672 .leaf .leaf)))))))) (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 65536 .leaf .leaf)) (.splitP 
  1662273001970115115220992 (.splitA 65536 (.splitA 49152 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf 
  .leaf)) (.splitP 680020773533228910772224 (.splitA 98304 .leaf .leaf) (.splitA 98304 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 
  1057810092162800527867904 .leaf .leaf)))) (.splitA 65536 (.splitP 3929008913747544817795072 (.splitA 49152 (.splitP 2417851639229258349412352 .leaf 
  (.splitA 40960 (.splitP 3022314549036572936765440 .leaf .leaf) .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 
  .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 49152 (.splitA 40960 (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 36864 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf 
  .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 57344 .leaf .leaf)))) (.splitA 49152 (.splitP 
  7858017827495089635590144 (.splitA 40960 (.splitP 6649092007880460460883968 .leaf (.splitA 36864 .leaf .leaf)) (.splitP 6649092007880460460883968 
  .leaf (.splitA 45056 .leaf .leaf))) (.splitA 40960 (.splitP 8462480737302404222943232 (.splitA 36864 .leaf .leaf) (.splitA 36864 .leaf .leaf)) 
  (.splitP 8462480737302404222943232 .leaf (.splitA 45056 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf 
  .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 57344 (.splitP 7253554917687775048237056 .leaf 
  .leaf) .leaf)) (.splitP 8462480737302404222943232 (.splitA 57344 .leaf .leaf) (.splitA 57344 (.splitP 9066943647109718810296320 .leaf .leaf) 
  (.splitP 9066943647109718810296320 .leaf .leaf))))))) (.splitP 3929008913747544817795072 (.splitP 2417851639229258349412352 (.splitA 98304 .leaf 
  .leaf) (.splitA 98304 (.splitP 3022314549036572936765440 .leaf .leaf) (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 
  6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitA 81920 (.splitP 4835703278458516698824704 .leaf .leaf) 
  .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) 
  (.splitA 98304 (.splitP 7858017827495089635590144 (.splitA 81920 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf 
  .leaf)) (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 81920 (.splitP 8462480737302404222943232 .leaf (.splitA 73728 .leaf .leaf)) 
  (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitP 
  6649092007880460460883968 .leaf (.splitA 114688 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitA 114688 .leaf .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree11_pass : check (censusLeafOK 11 (2^84)) inwardTree11 (residualRoot 704) = true := by
  simp only [inwardTree11,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n11_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(11:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 11 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree11 inwardTree11_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n11_inward_rectangle_sharp

/-- Closed dyadic certificate with 134 leaves. -/
def inwardTree12 : Tree :=
  (.splitA 9216 (.splitA 2304 .leaf (.splitA 4608 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 6656 .leaf 
  .leaf)) .leaf))) (.splitA 32768 (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 16384 .leaf .leaf)) (.splitA 16384 
  (.splitP 1662273001970115115220992 (.splitA 12288 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 
  12288 .leaf (.splitP 2417851639229258349412352 .leaf .leaf)) .leaf)) (.splitP 1662273001970115115220992 (.splitA 24576 (.splitP 
  680020773533228910772224 .leaf (.splitA 20480 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 
  (.splitA 24576 (.splitP 2417851639229258349412352 (.splitA 20480 .leaf .leaf) (.splitA 20480 (.splitP 3022314549036572936765440 .leaf .leaf) .leaf)) 
  (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitA 24576 (.splitP 6044629098073145873530880 
  (.splitA 20480 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 4533471823554859405148160 .leaf .leaf)) (.splitP 7858017827495089635590144 
  (.splitA 20480 .leaf .leaf) .leaf)) (.splitP 6044629098073145873530880 (.splitP 4533471823554859405148160 .leaf (.splitA 28672 (.splitP 
  4835703278458516698824704 .leaf .leaf) .leaf)) (.splitP 7858017827495089635590144 (.splitA 28672 (.splitP 6649092007880460460883968 .leaf .leaf) 
  (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 28672 .leaf (.splitP 8462480737302404222943232 .leaf .leaf))))))))) (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 65536 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 65536 (.splitA 
  49152 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 680020773533228910772224 (.splitA 
  98304 .leaf .leaf) (.splitA 98304 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf)))) (.splitA 65536 
  (.splitP 3929008913747544817795072 (.splitA 49152 (.splitP 2417851639229258349412352 .leaf (.splitA 40960 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 49152 (.splitA 40960 
  (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 36864 .leaf .leaf))) (.splitP 4533471823554859405148160 
  .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 
  57344 .leaf .leaf)))) (.splitA 49152 (.splitP 7858017827495089635590144 (.splitA 40960 (.splitP 6649092007880460460883968 .leaf (.splitA 36864 .leaf 
  .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 40960 (.splitP 8462480737302404222943232 
  (.splitA 36864 .leaf .leaf) (.splitA 36864 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitA 
  45056 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))) (.splitP 7858017827495089635590144 
  (.splitP 6649092007880460460883968 .leaf (.splitA 57344 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 57344 .leaf .leaf) (.splitA 57344 
  (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))))) (.splitP 3929008913747544817795072 (.splitP 
  2417851639229258349412352 (.splitA 98304 .leaf .leaf) (.splitA 98304 (.splitP 3022314549036572936765440 .leaf (.splitA 81920 .leaf .leaf)) (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitA 81920 
  (.splitP 4835703278458516698824704 .leaf .leaf) .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 
  5440166188265831286177792 .leaf .leaf)))) (.splitA 98304 (.splitP 7858017827495089635590144 (.splitA 81920 (.splitP 6649092007880460460883968 .leaf 
  (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 81920 (.splitP 8462480737302404222943232 
  .leaf (.splitA 73728 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  8462480737302404222943232 .leaf (.splitA 114688 .leaf .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree12_pass : check (censusLeafOK 12 (2^84)) inwardTree12 (residualRoot 640) = true := by
  simp only [inwardTree12,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n12_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(12:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 12 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree12 inwardTree12_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n12_inward_rectangle_sharp

/-- Closed dyadic certificate with 138 leaves. -/
def inwardTree13 : Tree :=
  (.splitA 8192 (.splitA 2048 .leaf (.splitA 4096 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf .leaf) .leaf))) (.splitA 
  32768 (.splitP 283341988972178712821760 (.splitA 16384 (.splitP 18446744073709551616 .leaf (.splitA 12288 .leaf .leaf)) .leaf) (.splitA 16384 
  (.splitP 1662273001970115115220992 (.splitA 12288 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf .leaf)) 
  (.splitP 3929008913747544817795072 (.splitA 12288 .leaf (.splitP 2417851639229258349412352 .leaf .leaf)) .leaf)) (.splitP 1662273001970115115220992 
  (.splitA 24576 (.splitP 680020773533228910772224 .leaf (.splitA 20480 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 
  3929008913747544817795072 (.splitA 24576 (.splitP 2417851639229258349412352 (.splitA 20480 .leaf .leaf) (.splitA 20480 (.splitP 
  3022314549036572936765440 .leaf .leaf) .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitA 
  24576 (.splitP 6044629098073145873530880 (.splitA 20480 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 7858017827495089635590144 (.splitA 20480 .leaf (.splitP 6649092007880460460883968 .leaf 
  .leaf)) .leaf)) (.splitP 6044629098073145873530880 (.splitP 4533471823554859405148160 .leaf (.splitA 28672 (.splitP 4835703278458516698824704 .leaf 
  .leaf) .leaf)) (.splitP 7858017827495089635590144 (.splitA 28672 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 
  .leaf .leaf)) (.splitA 28672 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 .leaf .leaf))))))))) (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 65536 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 65536 (.splitP 
  680020773533228910772224 (.splitA 49152 .leaf .leaf) (.splitA 49152 .leaf .leaf)) (.splitP 680020773533228910772224 (.splitA 98304 .leaf .leaf) 
  (.splitA 98304 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf)))) (.splitA 65536 (.splitP 
  3929008913747544817795072 (.splitA 49152 (.splitP 2417851639229258349412352 .leaf (.splitA 40960 .leaf .leaf)) (.splitP 2417851639229258349412352 
  .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 49152 (.splitA 40960 (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 36864 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 57344 
  .leaf .leaf)))) (.splitA 49152 (.splitP 7858017827495089635590144 (.splitA 40960 (.splitP 6649092007880460460883968 .leaf (.splitA 36864 .leaf 
  .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 40960 (.splitP 8462480737302404222943232 
  (.splitA 36864 .leaf .leaf) (.splitA 36864 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) 
  (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf (.splitA 45056 .leaf .leaf))))) (.splitP 7858017827495089635590144 
  (.splitP 6649092007880460460883968 .leaf (.splitA 57344 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 57344 .leaf .leaf) (.splitA 57344 
  (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))))) (.splitP 3929008913747544817795072 (.splitP 
  2417851639229258349412352 (.splitA 98304 .leaf .leaf) (.splitA 98304 (.splitP 3022314549036572936765440 .leaf (.splitA 81920 .leaf .leaf)) (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitA 81920 
  (.splitP 4835703278458516698824704 .leaf .leaf) .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 
  5440166188265831286177792 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 98304 (.splitA 81920 (.splitP 6649092007880460460883968 .leaf 
  (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 98304 (.splitA 81920 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 
  .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf 
  (.splitP 9066943647109718810296320 .leaf .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree13_pass : check (censusLeafOK 13 (2^84)) inwardTree13 (residualRoot 576) = true := by
  simp only [inwardTree13,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n13_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(13:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 13 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree13 inwardTree13_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n13_inward_rectangle_sharp

/-- Closed dyadic certificate with 148 leaves. -/
def inwardTree14 : Tree :=
  (.splitA 8192 (.splitA 2048 .leaf (.splitA 4096 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 6144 .leaf 
  .leaf)) .leaf))) (.splitA 32768 (.splitP 283341988972178712821760 (.splitA 16384 (.splitP 18446744073709551616 .leaf (.splitA 12288 .leaf .leaf)) 
  .leaf) (.splitA 16384 (.splitP 1662273001970115115220992 (.splitA 12288 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 
  680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 12288 .leaf (.splitP 2417851639229258349412352 .leaf (.splitA 
  14336 .leaf .leaf))) (.splitA 12288 .leaf (.splitP 6044629098073145873530880 .leaf .leaf)))) (.splitP 1662273001970115115220992 (.splitA 24576 
  (.splitP 680020773533228910772224 .leaf (.splitA 20480 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 
  3929008913747544817795072 (.splitA 24576 (.splitP 2417851639229258349412352 (.splitA 20480 .leaf .leaf) (.splitA 20480 (.splitP 
  3022314549036572936765440 .leaf .leaf) .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 
  6044629098073145873530880 (.splitA 24576 (.splitA 20480 (.splitP 4533471823554859405148160 .leaf (.splitA 18432 .leaf .leaf)) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitA 28672 (.splitP 
  4835703278458516698824704 .leaf .leaf) .leaf))) (.splitA 24576 (.splitP 7858017827495089635590144 (.splitA 20480 .leaf (.splitP 
  6649092007880460460883968 .leaf .leaf)) (.splitA 20480 .leaf .leaf)) (.splitP 7858017827495089635590144 (.splitA 28672 (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 28672 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 .leaf 
  (.splitP 9066943647109718810296320 .leaf .leaf)))))))))) (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 65536 .leaf 
  .leaf)) (.splitP 1662273001970115115220992 (.splitA 65536 (.splitP 680020773533228910772224 (.splitA 49152 .leaf .leaf) (.splitA 49152 (.splitP 
  1057810092162800527867904 .leaf .leaf) .leaf)) (.splitP 680020773533228910772224 (.splitA 98304 .leaf .leaf) (.splitA 98304 (.splitP 
  1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf)))) (.splitA 65536 (.splitP 3929008913747544817795072 (.splitA 
  49152 (.splitP 2417851639229258349412352 .leaf (.splitA 40960 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 49152 (.splitA 40960 (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf (.splitA 36864 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 
  .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 57344 .leaf .leaf)))) (.splitA 49152 
  (.splitP 7858017827495089635590144 (.splitA 40960 (.splitP 6649092007880460460883968 .leaf (.splitA 36864 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 40960 (.splitP 8462480737302404222943232 (.splitA 36864 
  .leaf .leaf) (.splitA 36864 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 
  8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf (.splitA 45056 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitP 
  6649092007880460460883968 .leaf (.splitA 57344 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 57344 .leaf .leaf) (.splitA 57344 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))))) (.splitP 3929008913747544817795072 (.splitP 
  2417851639229258349412352 (.splitA 98304 .leaf .leaf) (.splitA 98304 (.splitP 3022314549036572936765440 .leaf (.splitA 81920 .leaf .leaf)) (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitA 81920 
  (.splitP 4835703278458516698824704 .leaf .leaf) .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 
  5440166188265831286177792 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 98304 (.splitP 6649092007880460460883968 (.splitA 81920 .leaf 
  .leaf) (.splitA 81920 (.splitP 7253554917687775048237056 .leaf .leaf) .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 98304 (.splitA 81920 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 
  .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf 
  (.splitP 9066943647109718810296320 .leaf .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree14_pass : check (censusLeafOK 14 (2^84)) inwardTree14 (residualRoot 576) = true := by
  simp only [inwardTree14,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n14_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(14:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 14 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree14 inwardTree14_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n14_inward_rectangle_sharp

/-- Closed dyadic certificate with 150 leaves. -/
def inwardTree15 : Tree :=
  (.splitA 8192 (.splitA 2048 .leaf (.splitA 4096 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 6144 .leaf 
  .leaf)) .leaf))) (.splitA 32768 (.splitP 283341988972178712821760 (.splitA 16384 (.splitP 18446744073709551616 .leaf (.splitA 12288 .leaf .leaf)) 
  .leaf) (.splitA 16384 (.splitP 1662273001970115115220992 (.splitA 12288 (.splitP 680020773533228910772224 .leaf (.splitA 10240 .leaf .leaf)) 
  (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 12288 (.splitA 10240 .leaf .leaf) (.splitP 
  2417851639229258349412352 .leaf (.splitA 14336 .leaf .leaf))) (.splitA 12288 .leaf (.splitP 6044629098073145873530880 (.splitA 14336 .leaf .leaf) 
  .leaf)))) (.splitP 1662273001970115115220992 (.splitA 24576 (.splitP 680020773533228910772224 .leaf (.splitA 20480 .leaf .leaf)) (.splitP 
  680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 24576 (.splitP 2417851639229258349412352 (.splitA 20480 .leaf 
  .leaf) (.splitA 20480 (.splitP 3022314549036572936765440 .leaf .leaf) .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 24576 (.splitA 20480 (.splitP 4533471823554859405148160 .leaf 
  (.splitA 18432 .leaf .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 
  4533471823554859405148160 .leaf (.splitA 28672 (.splitP 4835703278458516698824704 .leaf .leaf) .leaf))) (.splitA 24576 (.splitP 
  7858017827495089635590144 (.splitA 20480 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 20480 .leaf .leaf)) (.splitP 
  7858017827495089635590144 (.splitA 28672 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 28672 (.splitP 8462480737302404222943232 .leaf .leaf) 
  (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))))))))) (.splitP 283341988972178712821760 (.splitP 
  18446744073709551616 .leaf (.splitA 65536 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 65536 (.splitP 680020773533228910772224 (.splitA 
  49152 .leaf .leaf) (.splitA 49152 (.splitP 1057810092162800527867904 .leaf .leaf) .leaf)) (.splitP 680020773533228910772224 (.splitA 98304 .leaf 
  .leaf) (.splitA 98304 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf)))) (.splitA 65536 (.splitP 
  3929008913747544817795072 (.splitA 49152 (.splitP 2417851639229258349412352 .leaf (.splitA 40960 .leaf .leaf)) (.splitP 2417851639229258349412352 
  .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 49152 (.splitP 4533471823554859405148160 
  (.splitA 40960 .leaf .leaf) (.splitA 40960 (.splitP 4835703278458516698824704 .leaf (.splitA 36864 .leaf .leaf)) .leaf)) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 57344 .leaf .leaf)))) (.splitA 49152 (.splitP 
  7858017827495089635590144 (.splitA 40960 (.splitP 6649092007880460460883968 .leaf (.splitA 36864 .leaf .leaf)) (.splitP 6649092007880460460883968 
  .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 40960 (.splitP 8462480737302404222943232 (.splitA 36864 .leaf .leaf) (.splitA 36864 
  (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf (.splitA 45056 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 
  57344 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 57344 .leaf .leaf) (.splitA 57344 (.splitP 9066943647109718810296320 .leaf .leaf) 
  (.splitP 9066943647109718810296320 .leaf .leaf))))))) (.splitP 3929008913747544817795072 (.splitP 2417851639229258349412352 (.splitA 98304 .leaf 
  .leaf) (.splitA 98304 (.splitP 3022314549036572936765440 .leaf (.splitA 81920 .leaf .leaf)) (.splitP 3022314549036572936765440 .leaf .leaf))) 
  (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 81920 
  .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) 
  (.splitP 7858017827495089635590144 (.splitA 98304 (.splitP 6649092007880460460883968 (.splitA 81920 .leaf .leaf) (.splitA 81920 (.splitP 
  7253554917687775048237056 .leaf .leaf) .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 
  98304 (.splitA 81920 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 
  .leaf (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf 
  .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree15_pass : check (censusLeafOK 15 (2^84)) inwardTree15 (residualRoot 512) = true := by
  simp only [inwardTree15,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n15_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(15:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 15 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree15 inwardTree15_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n15_inward_rectangle_sharp

/-- Closed dyadic certificate with 149 leaves. -/
def inwardTree16 : Tree :=
  (.splitA 7680 (.splitA 1920 .leaf (.splitA 3840 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 5632 .leaf 
  .leaf)) .leaf))) (.splitA 30720 (.splitP 283341988972178712821760 (.splitA 15360 (.splitP 18446744073709551616 .leaf (.splitA 11264 .leaf .leaf)) 
  .leaf) (.splitA 15360 (.splitP 1662273001970115115220992 (.splitA 11264 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 
  680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 11264 (.splitA 9216 .leaf .leaf) (.splitP 
  2417851639229258349412352 .leaf (.splitA 13312 .leaf .leaf))) (.splitA 11264 .leaf (.splitP 6044629098073145873530880 (.splitA 13312 .leaf .leaf) 
  .leaf)))) (.splitP 1662273001970115115220992 (.splitA 22528 (.splitP 680020773533228910772224 .leaf (.splitA 18432 .leaf .leaf)) (.splitP 
  680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 22528 (.splitP 2417851639229258349412352 (.splitA 18432 .leaf 
  .leaf) (.splitA 18432 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 22528 (.splitA 18432 (.splitP 4533471823554859405148160 .leaf 
  .leaf) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 20480 .leaf .leaf)))) (.splitP 
  4533471823554859405148160 .leaf (.splitA 26624 (.splitP 4835703278458516698824704 .leaf .leaf) .leaf))) (.splitA 22528 (.splitP 
  7858017827495089635590144 (.splitA 18432 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 18432 .leaf .leaf)) (.splitP 
  7858017827495089635590144 (.splitA 26624 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 26624 (.splitP 8462480737302404222943232 .leaf .leaf) 
  (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))))))))) (.splitP 283341988972178712821760 (.splitP 
  18446744073709551616 .leaf (.splitA 61440 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 680020773533228910772224 (.splitA 
  45056 .leaf .leaf) (.splitA 45056 .leaf .leaf)) (.splitP 680020773533228910772224 (.splitA 90112 .leaf .leaf) (.splitA 90112 (.splitP 
  1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf)))) (.splitA 61440 (.splitP 3929008913747544817795072 (.splitA 
  45056 (.splitP 2417851639229258349412352 .leaf (.splitA 36864 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 45056 (.splitP 4533471823554859405148160 .leaf (.splitA 36864 
  (.splitP 4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 53248 .leaf .leaf)))) (.splitA 45056 (.splitP 7858017827495089635590144 (.splitA 36864 (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 36864 (.splitP 8462480737302404222943232 .leaf (.splitA 32768 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitA 40960 (.splitP 9066943647109718810296320 .leaf .leaf) 
  (.splitP 9066943647109718810296320 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 53248 .leaf 
  .leaf)) (.splitP 8462480737302404222943232 (.splitA 53248 .leaf .leaf) (.splitA 53248 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))))))) (.splitP 3929008913747544817795072 (.splitP 2417851639229258349412352 (.splitA 90112 .leaf (.splitP 
  1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 
  3022314549036572936765440 .leaf (.splitA 106496 .leaf .leaf)))) (.splitP 6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 
  .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 73728 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 106496 .leaf .leaf)))) (.splitA 90112 (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 
  .leaf (.splitA 73728 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 
  .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 
  106496 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf 
  (.splitP 9066943647109718810296320 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree16_pass : check (censusLeafOK 16 (2^84)) inwardTree16 (residualRoot 480) = true := by
  simp only [inwardTree16,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n16_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(16:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 16 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree16 inwardTree16_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n16_inward_rectangle_sharp
end SharpKL
