import SharpKLResidualCover

namespace SharpKL
open SharpKL.Cover Real

/-- Closed dyadic certificate with 179 leaves. -/
def inwardTree25 : Tree :=
  (.splitA 6656 (.splitA 1408 .leaf (.splitA 3072 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 4096 .leaf 
  .leaf)) (.splitA 4096 .leaf (.splitP 1662273001970115115220992 (.splitA 5120 .leaf .leaf) .leaf))))) (.splitA 28672 (.splitP 
  283341988972178712821760 (.splitA 13312 (.splitP 18446744073709551616 .leaf (.splitA 9216 .leaf .leaf)) (.splitP 18446744073709551616 .leaf (.splitA 
  18432 .leaf .leaf))) (.splitA 13312 (.splitP 1662273001970115115220992 (.splitA 9216 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 
  680020773533228910772224 .leaf (.splitA 11264 .leaf .leaf))) (.splitP 3929008913747544817795072 (.splitA 9216 (.splitP 2417851639229258349412352 
  .leaf (.splitA 7680 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 11264 .leaf .leaf))) (.splitA 9216 .leaf (.splitP 
  6044629098073145873530880 (.splitA 11264 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 4533471823554859405148160 .leaf .leaf)) (.splitP 
  7858017827495089635590144 (.splitA 11264 .leaf .leaf) .leaf))))) (.splitP 1662273001970115115220992 (.splitA 18432 (.splitP 680020773533228910772224 
  .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 22528 .leaf .leaf))) (.splitP 3929008913747544817795072 (.splitA 18432 (.splitP 
  2417851639229258349412352 .leaf (.splitA 15360 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 22528 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)))) (.splitA 18432 (.splitP 6044629098073145873530880 (.splitP 4533471823554859405148160 (.splitA 15360 .leaf 
  .leaf) (.splitA 15360 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) (.splitP 
  7858017827495089635590144 (.splitA 15360 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 16384 
  .leaf .leaf))) (.splitA 15360 .leaf (.splitP 8462480737302404222943232 .leaf (.splitA 16384 .leaf .leaf))))) (.splitP 6044629098073145873530880 
  (.splitA 22528 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))) 
  (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 24576 .leaf .leaf)))) (.splitP 7858017827495089635590144 
  (.splitA 22528 (.splitP 6649092007880460460883968 .leaf (.splitA 20480 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 24576 .leaf 
  .leaf))) (.splitA 22528 (.splitP 8462480737302404222943232 .leaf (.splitA 20480 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 24576 
  .leaf .leaf) (.splitA 24576 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 283341988972178712821760 (.splitP 
  18446744073709551616 .leaf (.splitA 61440 (.splitA 40960 .leaf .leaf) .leaf)) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 
  680020773533228910772224 (.splitA 40960 .leaf .leaf) (.splitA 40960 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 
  1057810092162800527867904 .leaf .leaf))) (.splitP 680020773533228910772224 (.splitA 90112 .leaf (.splitP 453347182355485940514816 .leaf .leaf)) 
  (.splitA 90112 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf (.splitP 1208925819614629174706176 .leaf 
  .leaf))))) (.splitP 3929008913747544817795072 (.splitA 61440 (.splitA 40960 (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf (.splitA 49152 .leaf 
  .leaf)))) (.splitP 2417851639229258349412352 (.splitA 90112 (.splitP 1964504456873772408897536 .leaf .leaf) (.splitP 1964504456873772408897536 .leaf 
  .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 3022314549036572936765440 .leaf (.splitP 
  3324546003940230230441984 .leaf .leaf))))) (.splitA 61440 (.splitP 6044629098073145873530880 (.splitA 40960 (.splitP 4533471823554859405148160 .leaf 
  (.splitA 32768 .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 
  .leaf (.splitA 49152 .leaf .leaf)))) (.splitA 40960 (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 32768 .leaf 
  .leaf) (.splitA 32768 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 32768 (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf (.splitA 36864 .leaf 
  .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 49152 .leaf .leaf) (.splitA 49152 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 49152 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) 
  (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))))) (.splitP 6044629098073145873530880 (.splitA 90112 
  (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) (.splitP 
  7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 .leaf (.splitA 73728 .leaf (.splitP 7253554917687775048237056 .leaf 
  .leaf))) (.splitP 6649092007880460460883968 (.splitA 106496 .leaf .leaf) (.splitP 7253554917687775048237056 (.splitA 106496 .leaf .leaf) (.splitA 
  106496 .leaf .leaf)))) (.splitA 90112 (.splitP 8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf 
  .leaf) (.splitP 9066943647109718810296320 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree25_pass : check (censusLeafOK 25 (2^84)) inwardTree25 (residualRoot 320) = true := by
  simp only [inwardTree25,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n25_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(25:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 25 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree25 inwardTree25_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n25_inward_rectangle_sharp

/-- Closed dyadic certificate with 188 leaves. -/
def inwardTree26 : Tree :=
  (.splitA 6144 (.splitA 1280 .leaf (.splitA 2816 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 3840 .leaf 
  .leaf)) (.splitA 3840 .leaf (.splitP 1662273001970115115220992 (.splitA 4608 .leaf .leaf) .leaf))))) (.splitA 28672 (.splitP 
  283341988972178712821760 (.splitA 13312 (.splitP 18446744073709551616 .leaf (.splitA 8192 .leaf .leaf)) (.splitP 18446744073709551616 .leaf (.splitA 
  18432 .leaf .leaf))) (.splitA 13312 (.splitP 1662273001970115115220992 (.splitA 8192 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 
  680020773533228910772224 .leaf (.splitA 10240 .leaf .leaf))) (.splitA 8192 (.splitP 3929008913747544817795072 (.splitP 2417851639229258349412352 
  .leaf .leaf) .leaf) (.splitP 3929008913747544817795072 (.splitA 10240 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 
  .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 
  10240 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 4533471823554859405148160 .leaf (.splitA 11264 .leaf (.splitP 
  4835703278458516698824704 .leaf .leaf)))) (.splitA 10240 .leaf (.splitP 7858017827495089635590144 (.splitA 11264 .leaf (.splitP 
  6649092007880460460883968 .leaf .leaf)) .leaf)))))) (.splitP 1662273001970115115220992 (.splitA 18432 (.splitP 680020773533228910772224 .leaf .leaf) 
  (.splitP 680020773533228910772224 .leaf (.splitA 22528 .leaf .leaf))) (.splitP 3929008913747544817795072 (.splitA 18432 (.splitP 
  2417851639229258349412352 .leaf (.splitA 15360 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 22528 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)))) (.splitP 6044629098073145873530880 (.splitA 18432 (.splitP 4533471823554859405148160 (.splitA 15360 .leaf 
  .leaf) (.splitA 15360 (.splitP 4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitA 22528 (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 24576 .leaf .leaf))))) (.splitA 18432 (.splitP 
  7858017827495089635590144 (.splitA 15360 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 16384 
  .leaf .leaf))) (.splitA 15360 .leaf (.splitP 8462480737302404222943232 .leaf (.splitA 16384 .leaf .leaf)))) (.splitP 7858017827495089635590144 
  (.splitA 22528 (.splitP 6649092007880460460883968 .leaf (.splitA 20480 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 24576 .leaf 
  .leaf))) (.splitA 22528 (.splitP 8462480737302404222943232 .leaf (.splitA 20480 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 
  8462480737302404222943232 (.splitA 24576 .leaf .leaf) (.splitA 24576 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 61440 (.splitA 40960 
  .leaf .leaf) (.splitA 90112 .leaf .leaf))) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 680020773533228910772224 (.splitA 40960 .leaf 
  .leaf) (.splitA 40960 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf))) (.splitP 
  680020773533228910772224 (.splitA 90112 .leaf (.splitP 453347182355485940514816 .leaf .leaf)) (.splitA 90112 (.splitP 1057810092162800527867904 
  .leaf .leaf) (.splitP 1057810092162800527867904 .leaf (.splitP 1208925819614629174706176 .leaf .leaf))))) (.splitP 3929008913747544817795072 
  (.splitA 61440 (.splitA 40960 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf (.splitA 49152 .leaf .leaf)))) (.splitP 2417851639229258349412352 (.splitA 
  90112 (.splitP 1964504456873772408897536 .leaf .leaf) (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 
  3022314549036572936765440 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 3022314549036572936765440 .leaf (.splitP 3324546003940230230441984 .leaf 
  .leaf))))) (.splitA 61440 (.splitP 6044629098073145873530880 (.splitA 40960 (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 32768 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf 
  (.splitA 49152 .leaf .leaf)))) (.splitA 40960 (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 32768 .leaf .leaf) 
  (.splitA 32768 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 32768 (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 49152 .leaf .leaf) (.splitA 49152 .leaf (.splitP 7253554917687775048237056 
  .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 49152 .leaf .leaf) (.splitA 49152 (.splitP 9066943647109718810296320 .leaf .leaf) 
  (.splitP 9066943647109718810296320 .leaf .leaf)))))) (.splitP 6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf (.splitA 106496 .leaf .leaf))))) (.splitP 7858017827495089635590144 
  (.splitA 90112 (.splitP 6649092007880460460883968 .leaf (.splitA 73728 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 
  6649092007880460460883968 (.splitA 106496 .leaf .leaf) (.splitP 7253554917687775048237056 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf 
  .leaf)))) (.splitA 90112 (.splitP 8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 .leaf 
  .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitP 
  9066943647109718810296320 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree26_pass : check (censusLeafOK 26 (2^84)) inwardTree26 (residualRoot 288) = true := by
  simp only [inwardTree26,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n26_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(26:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 26 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree26 inwardTree26_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n26_inward_rectangle_sharp

/-- Closed dyadic certificate with 192 leaves. -/
def inwardTree27 : Tree :=
  (.splitA 6144 (.splitA 1280 .leaf (.splitA 2816 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 3840 .leaf 
  .leaf)) (.splitA 3840 .leaf (.splitP 1662273001970115115220992 (.splitA 4608 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) .leaf))))) 
  (.splitA 28672 (.splitP 283341988972178712821760 (.splitA 13312 (.splitP 18446744073709551616 .leaf (.splitA 8192 .leaf .leaf)) (.splitP 
  18446744073709551616 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 13312 (.splitP 1662273001970115115220992 (.splitA 8192 (.splitP 
  680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 10240 .leaf .leaf))) (.splitA 8192 (.splitP 
  3929008913747544817795072 (.splitP 2417851639229258349412352 .leaf .leaf) .leaf) (.splitP 3929008913747544817795072 (.splitA 10240 (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 10240 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 
  4533471823554859405148160 .leaf (.splitA 11264 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)))) (.splitA 10240 .leaf (.splitP 
  7858017827495089635590144 (.splitA 11264 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) .leaf)))))) (.splitP 1662273001970115115220992 
  (.splitA 18432 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitP 1057810092162800527867904 .leaf 
  .leaf))) (.splitP 3929008913747544817795072 (.splitA 18432 (.splitP 2417851639229258349412352 .leaf (.splitA 15360 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf (.splitA 22528 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)))) (.splitP 6044629098073145873530880 (.splitA 
  18432 (.splitP 4533471823554859405148160 .leaf (.splitA 15360 (.splitP 4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 
  .leaf .leaf))) (.splitA 22528 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))))) (.splitA 18432 (.splitP 
  7858017827495089635590144 (.splitA 15360 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 16384 
  .leaf .leaf))) (.splitA 15360 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 .leaf (.splitA 16384 .leaf 
  .leaf)))) (.splitP 7858017827495089635590144 (.splitA 22528 (.splitP 6649092007880460460883968 .leaf (.splitA 20480 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitA 24576 .leaf .leaf))) (.splitA 22528 (.splitP 8462480737302404222943232 .leaf (.splitA 20480 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 24576 .leaf 
  .leaf) (.splitA 24576 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 61440 (.splitA 40960 .leaf .leaf) (.splitA 90112 .leaf .leaf))) (.splitP 
  1662273001970115115220992 (.splitA 61440 (.splitP 680020773533228910772224 (.splitA 40960 .leaf .leaf) (.splitA 40960 (.splitP 
  1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf))) (.splitP 680020773533228910772224 (.splitA 90112 .leaf 
  (.splitP 453347182355485940514816 .leaf .leaf)) (.splitA 90112 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 
  .leaf (.splitP 1208925819614629174706176 .leaf .leaf))))) (.splitP 3929008913747544817795072 (.splitA 61440 (.splitA 40960 (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 (.splitA 49152 .leaf .leaf) 
  (.splitP 3022314549036572936765440 .leaf (.splitA 49152 .leaf .leaf)))) (.splitP 2417851639229258349412352 (.splitA 90112 (.splitP 
  1964504456873772408897536 .leaf .leaf) (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 .leaf 
  (.splitP 3324546003940230230441984 .leaf .leaf)) (.splitP 3022314549036572936765440 (.splitA 106496 .leaf .leaf) (.splitP 3324546003940230230441984 
  .leaf .leaf))))) (.splitA 61440 (.splitP 6044629098073145873530880 (.splitA 40960 (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 32768 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf 
  (.splitA 49152 .leaf .leaf)))) (.splitA 40960 (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 32768 .leaf .leaf) 
  (.splitA 32768 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 32768 (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 49152 .leaf .leaf) (.splitA 49152 .leaf (.splitP 7253554917687775048237056 
  .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 49152 .leaf .leaf) (.splitA 49152 (.splitP 9066943647109718810296320 .leaf .leaf) 
  (.splitP 9066943647109718810296320 .leaf .leaf)))))) (.splitP 6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))) (.splitP 
  7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 .leaf (.splitA 73728 .leaf (.splitP 7253554917687775048237056 .leaf 
  .leaf))) (.splitP 6649092007880460460883968 (.splitA 106496 .leaf .leaf) (.splitP 7253554917687775048237056 (.splitA 106496 .leaf .leaf) (.splitA 
  106496 .leaf .leaf)))) (.splitA 90112 (.splitP 8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf 
  .leaf) (.splitP 9066943647109718810296320 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree27_pass : check (censusLeafOK 27 (2^84)) inwardTree27 (residualRoot 288) = true := by
  simp only [inwardTree27,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n27_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(27:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 27 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree27 inwardTree27_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n27_inward_rectangle_sharp

/-- Closed dyadic certificate with 192 leaves. -/
def inwardTree28 : Tree :=
  (.splitA 6144 (.splitA 1280 .leaf (.splitA 2816 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 3840 .leaf 
  .leaf)) (.splitA 3840 .leaf (.splitP 1662273001970115115220992 (.splitA 4608 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) .leaf))))) 
  (.splitA 28672 (.splitP 283341988972178712821760 (.splitA 13312 (.splitP 18446744073709551616 .leaf (.splitA 8192 .leaf .leaf)) (.splitP 
  18446744073709551616 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 13312 (.splitP 1662273001970115115220992 (.splitA 8192 (.splitP 
  680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 10240 .leaf .leaf))) (.splitA 8192 (.splitP 
  3929008913747544817795072 (.splitP 2417851639229258349412352 .leaf .leaf) .leaf) (.splitP 3929008913747544817795072 (.splitA 10240 (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 10240 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 
  4533471823554859405148160 .leaf (.splitA 11264 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)))) (.splitA 10240 .leaf (.splitP 
  7858017827495089635590144 (.splitA 11264 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) .leaf)))))) (.splitP 1662273001970115115220992 
  (.splitA 18432 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitP 1057810092162800527867904 .leaf 
  .leaf))) (.splitP 3929008913747544817795072 (.splitA 18432 (.splitP 2417851639229258349412352 .leaf (.splitA 15360 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf (.splitA 22528 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)))) (.splitP 6044629098073145873530880 (.splitA 
  18432 (.splitP 4533471823554859405148160 .leaf (.splitA 15360 (.splitP 4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 
  .leaf .leaf))) (.splitA 22528 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))))) (.splitA 18432 (.splitP 
  7858017827495089635590144 (.splitA 15360 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 15360 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 .leaf 
  (.splitA 16384 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 22528 (.splitP 6649092007880460460883968 .leaf (.splitA 20480 .leaf 
  .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 24576 .leaf .leaf))) (.splitA 22528 (.splitP 8462480737302404222943232 .leaf (.splitA 
  20480 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 
  24576 .leaf .leaf) (.splitA 24576 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 283341988972178712821760 (.splitP 
  18446744073709551616 .leaf (.splitA 61440 (.splitA 40960 .leaf .leaf) (.splitA 90112 .leaf .leaf))) (.splitP 1662273001970115115220992 (.splitA 
  61440 (.splitP 680020773533228910772224 (.splitA 40960 .leaf .leaf) (.splitA 40960 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 
  1057810092162800527867904 .leaf .leaf))) (.splitP 680020773533228910772224 (.splitA 90112 .leaf (.splitP 453347182355485940514816 .leaf .leaf)) 
  (.splitA 90112 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf (.splitP 1208925819614629174706176 .leaf 
  .leaf))))) (.splitP 3929008913747544817795072 (.splitA 61440 (.splitA 40960 (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 (.splitA 49152 .leaf .leaf) (.splitP 3022314549036572936765440 .leaf 
  (.splitA 49152 .leaf .leaf)))) (.splitP 2417851639229258349412352 (.splitA 90112 (.splitP 1964504456873772408897536 .leaf .leaf) (.splitP 
  1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 .leaf (.splitP 3324546003940230230441984 .leaf .leaf)) 
  (.splitP 3022314549036572936765440 (.splitA 106496 .leaf .leaf) (.splitP 3324546003940230230441984 .leaf (.splitA 106496 .leaf .leaf)))))) (.splitA 
  61440 (.splitP 6044629098073145873530880 (.splitA 40960 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 
  32768 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 49152 .leaf .leaf)))) (.splitA 40960 
  (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 32768 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) 
  (.splitA 32768 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf 
  (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 49152 .leaf .leaf) 
  (.splitA 49152 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 49152 .leaf .leaf) (.splitA 49152 
  (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf)))))) (.splitP 6044629098073145873530880 (.splitA 
  90112 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))) (.splitP 
  4533471823554859405148160 (.splitA 106496 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 (.splitA 106496 
  .leaf .leaf) (.splitA 106496 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 .leaf (.splitA 
  73728 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 6649092007880460460883968 (.splitA 106496 .leaf .leaf) (.splitP 
  7253554917687775048237056 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf)))) (.splitA 90112 (.splitP 8462480737302404222943232 (.splitA 
  73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 
  8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitP 9066943647109718810296320 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf 
  .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree28_pass : check (censusLeafOK 28 (2^84)) inwardTree28 (residualRoot 288) = true := by
  simp only [inwardTree28,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n28_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(28:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 28 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree28 inwardTree28_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n28_inward_rectangle_sharp
end SharpKL
