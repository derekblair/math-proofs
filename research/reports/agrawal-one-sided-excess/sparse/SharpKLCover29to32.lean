import SharpKLResidualCover

namespace SharpKL
open SharpKL.Cover Real

/-- Closed dyadic certificate with 200 leaves. -/
def inwardTree29 : Tree :=
  (.splitA 6144 (.splitA 1280 .leaf (.splitA 2816 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 3840 .leaf 
  .leaf)) (.splitA 3840 .leaf (.splitP 1662273001970115115220992 (.splitA 4608 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 
  3929008913747544817795072 .leaf .leaf)))))) (.splitA 28672 (.splitP 283341988972178712821760 (.splitA 13312 (.splitP 18446744073709551616 .leaf 
  (.splitA 8192 .leaf .leaf)) (.splitP 18446744073709551616 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 13312 (.splitP 1662273001970115115220992 
  (.splitA 8192 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 10240 .leaf .leaf))) (.splitA 8192 
  (.splitP 3929008913747544817795072 (.splitP 2417851639229258349412352 .leaf (.splitA 7168 .leaf .leaf)) (.splitP 6044629098073145873530880 .leaf 
  .leaf)) (.splitP 3929008913747544817795072 (.splitA 10240 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) 
  (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 10240 
  (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 4533471823554859405148160 .leaf (.splitA 11264 .leaf (.splitP 4835703278458516698824704 
  .leaf .leaf)))) (.splitA 10240 .leaf (.splitP 7858017827495089635590144 (.splitA 11264 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) 
  (.splitA 11264 .leaf .leaf))))))) (.splitP 1662273001970115115220992 (.splitA 18432 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 
  680020773533228910772224 .leaf (.splitP 1057810092162800527867904 .leaf .leaf))) (.splitP 3929008913747544817795072 (.splitA 18432 (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf (.splitA 15360 .leaf .leaf))) (.splitP 2417851639229258349412352 .leaf 
  (.splitA 22528 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)))) (.splitP 6044629098073145873530880 (.splitA 18432 (.splitP 
  4533471823554859405148160 .leaf (.splitA 15360 (.splitP 4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf .leaf))) 
  (.splitA 22528 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)) (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))))) (.splitA 18432 (.splitP 7858017827495089635590144 
  (.splitA 15360 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf 
  .leaf))) (.splitA 15360 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 .leaf (.splitA 16384 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitA 22528 (.splitP 6649092007880460460883968 .leaf (.splitA 20480 
  .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 24576 .leaf .leaf))) (.splitA 22528 (.splitP 8462480737302404222943232 .leaf 
  (.splitA 20480 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 
  (.splitA 24576 .leaf .leaf) (.splitA 24576 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 283341988972178712821760 
  (.splitP 18446744073709551616 .leaf (.splitA 61440 (.splitA 40960 .leaf .leaf) (.splitA 90112 .leaf .leaf))) (.splitP 1662273001970115115220992 
  (.splitA 61440 (.splitP 680020773533228910772224 (.splitA 40960 .leaf .leaf) (.splitA 40960 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 
  1057810092162800527867904 .leaf .leaf))) (.splitP 680020773533228910772224 (.splitA 90112 .leaf (.splitP 453347182355485940514816 .leaf .leaf)) 
  (.splitA 90112 (.splitP 1057810092162800527867904 .leaf (.splitP 1208925819614629174706176 .leaf .leaf)) (.splitP 1057810092162800527867904 .leaf 
  (.splitP 1208925819614629174706176 .leaf .leaf))))) (.splitP 3929008913747544817795072 (.splitA 61440 (.splitA 40960 (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 (.splitA 49152 .leaf .leaf) 
  (.splitP 3022314549036572936765440 .leaf (.splitA 49152 .leaf .leaf)))) (.splitP 2417851639229258349412352 (.splitA 90112 (.splitP 
  1964504456873772408897536 .leaf .leaf) (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 .leaf 
  (.splitP 3324546003940230230441984 .leaf .leaf)) (.splitP 3022314549036572936765440 (.splitA 106496 .leaf .leaf) (.splitP 3324546003940230230441984 
  .leaf (.splitA 106496 .leaf .leaf)))))) (.splitA 61440 (.splitP 6044629098073145873530880 (.splitA 40960 (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf (.splitA 32768 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 
  .leaf (.splitA 49152 .leaf .leaf)))) (.splitA 40960 (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 32768 .leaf 
  (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 32768 .leaf .leaf) (.splitA 32768 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitP 
  6649092007880460460883968 (.splitA 49152 .leaf .leaf) (.splitA 49152 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 
  8462480737302404222943232 (.splitA 49152 .leaf .leaf) (.splitA 49152 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf)))))) (.splitP 6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))) (.splitP 4533471823554859405148160 (.splitA 106496 .leaf .leaf) 
  (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))) (.splitP 
  7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 (.splitA 73728 .leaf .leaf) (.splitA 73728 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitP 6649092007880460460883968 (.splitA 106496 .leaf .leaf) (.splitP 7253554917687775048237056 (.splitA 
  106496 .leaf .leaf) (.splitA 106496 .leaf .leaf)))) (.splitA 90112 (.splitP 8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 
  (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 
  .leaf .leaf) (.splitP 9066943647109718810296320 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree29_pass : check (censusLeafOK 29 (2^84)) inwardTree29 (residualRoot 256) = true := by
  simp only [inwardTree29,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n29_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(29:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 29 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree29 inwardTree29_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n29_inward_rectangle_sharp

/-- Closed dyadic certificate with 204 leaves. -/
def inwardTree30 : Tree :=
  (.splitA 6144 (.splitA 1280 .leaf (.splitA 2816 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 3840 .leaf 
  .leaf)) (.splitA 3840 .leaf (.splitP 1662273001970115115220992 (.splitA 4608 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 
  3929008913747544817795072 (.splitA 4608 .leaf .leaf) .leaf)))))) (.splitA 28672 (.splitP 283341988972178712821760 (.splitA 13312 (.splitP 
  18446744073709551616 .leaf (.splitA 8192 .leaf .leaf)) (.splitP 18446744073709551616 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 13312 (.splitP 
  1662273001970115115220992 (.splitA 8192 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 10240 .leaf 
  .leaf))) (.splitP 3929008913747544817795072 (.splitA 8192 (.splitP 2417851639229258349412352 .leaf (.splitA 7168 .leaf .leaf)) (.splitA 10240 
  (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)))) (.splitA 8192 (.splitP 6044629098073145873530880 .leaf .leaf) (.splitP 6044629098073145873530880 (.splitA 
  10240 (.splitP 4533471823554859405148160 .leaf (.splitA 9216 .leaf .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitA 11264 .leaf (.splitP 
  4835703278458516698824704 .leaf .leaf)))) (.splitA 10240 (.splitP 7858017827495089635590144 .leaf .leaf) (.splitP 7858017827495089635590144 (.splitA 
  11264 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 11264 .leaf .leaf))))))) (.splitP 1662273001970115115220992 (.splitA 18432 
  (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitP 1057810092162800527867904 .leaf .leaf))) (.splitP 
  3929008913747544817795072 (.splitA 18432 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf (.splitA 15360 .leaf 
  .leaf))) (.splitP 2417851639229258349412352 .leaf (.splitA 22528 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)))) (.splitP 
  6044629098073145873530880 (.splitA 18432 (.splitP 4533471823554859405148160 .leaf (.splitA 15360 (.splitP 4835703278458516698824704 .leaf .leaf) 
  (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitA 22528 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf 
  .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))))) 
  (.splitA 18432 (.splitP 7858017827495089635590144 (.splitA 15360 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 
  .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 15360 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 
  8462480737302404222943232 .leaf (.splitA 16384 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitA 
  22528 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 
  24576 .leaf .leaf))) (.splitA 22528 (.splitP 8462480737302404222943232 .leaf (.splitA 20480 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 24576 .leaf .leaf) (.splitA 24576 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 61440 (.splitA 40960 
  .leaf .leaf) (.splitA 90112 .leaf .leaf))) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 680020773533228910772224 (.splitA 40960 .leaf 
  .leaf) (.splitA 40960 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf))) (.splitP 
  680020773533228910772224 (.splitA 90112 .leaf (.splitP 453347182355485940514816 .leaf .leaf)) (.splitP 1057810092162800527867904 (.splitA 90112 
  .leaf .leaf) (.splitA 90112 (.splitP 1208925819614629174706176 .leaf .leaf) (.splitP 1208925819614629174706176 .leaf .leaf))))) (.splitP 
  3929008913747544817795072 (.splitA 61440 (.splitA 40960 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) 
  (.splitP 2417851639229258349412352 (.splitA 49152 .leaf .leaf) (.splitP 3022314549036572936765440 .leaf (.splitA 49152 .leaf .leaf)))) (.splitP 
  2417851639229258349412352 (.splitA 90112 (.splitP 1964504456873772408897536 .leaf .leaf) (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitA 
  90112 (.splitP 3022314549036572936765440 .leaf (.splitP 3324546003940230230441984 .leaf .leaf)) (.splitP 3022314549036572936765440 (.splitA 106496 
  .leaf .leaf) (.splitP 3324546003940230230441984 .leaf (.splitA 106496 .leaf .leaf)))))) (.splitA 61440 (.splitP 6044629098073145873530880 (.splitA 
  40960 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 32768 .leaf .leaf))) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 49152 .leaf .leaf)))) (.splitA 40960 (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 32768 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 
  8462480737302404222943232 (.splitA 32768 .leaf .leaf) (.splitA 32768 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 49152 .leaf .leaf) (.splitA 
  49152 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 49152 .leaf .leaf) (.splitA 49152 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf)))))) (.splitP 6044629098073145873530880 (.splitP 
  4533471823554859405148160 (.splitA 90112 .leaf (.splitA 106496 .leaf .leaf)) (.splitA 90112 (.splitP 4835703278458516698824704 .leaf (.splitP 
  5440166188265831286177792 .leaf .leaf)) (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 (.splitA 106496 .leaf .leaf) 
  (.splitA 106496 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 (.splitA 73728 .leaf .leaf) 
  (.splitP 7253554917687775048237056 (.splitA 73728 .leaf .leaf) (.splitA 73728 .leaf .leaf))) (.splitP 6649092007880460460883968 (.splitA 106496 
  .leaf .leaf) (.splitP 7253554917687775048237056 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf)))) (.splitA 90112 (.splitP 
  8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitP 9066943647109718810296320 (.splitA 
  106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree30_pass : check (censusLeafOK 30 (2^84)) inwardTree30 (residualRoot 256) = true := by
  simp only [inwardTree30,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n30_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(30:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 30 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree30 inwardTree30_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n30_inward_rectangle_sharp

/-- Closed dyadic certificate with 203 leaves. -/
def inwardTree31 : Tree :=
  (.splitA 6144 (.splitA 1280 .leaf (.splitA 2816 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 3840 .leaf 
  .leaf)) (.splitA 3840 .leaf (.splitP 1662273001970115115220992 (.splitA 4608 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 
  3929008913747544817795072 (.splitA 4608 .leaf .leaf) .leaf)))))) (.splitA 28672 (.splitP 283341988972178712821760 (.splitA 13312 (.splitP 
  18446744073709551616 .leaf (.splitA 8192 .leaf .leaf)) (.splitP 18446744073709551616 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 13312 (.splitP 
  1662273001970115115220992 (.splitA 8192 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 10240 .leaf 
  .leaf))) (.splitP 3929008913747544817795072 (.splitA 8192 (.splitP 2417851639229258349412352 .leaf (.splitA 7168 .leaf .leaf)) (.splitA 10240 
  (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)))) (.splitA 8192 (.splitP 6044629098073145873530880 .leaf .leaf) (.splitP 6044629098073145873530880 (.splitA 
  10240 (.splitP 4533471823554859405148160 .leaf (.splitA 9216 .leaf .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitA 11264 .leaf (.splitP 
  4835703278458516698824704 .leaf .leaf)))) (.splitA 10240 (.splitP 7858017827495089635590144 .leaf .leaf) (.splitP 7858017827495089635590144 (.splitA 
  11264 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 11264 .leaf (.splitP 8462480737302404222943232 .leaf .leaf)))))))) (.splitP 
  1662273001970115115220992 (.splitA 18432 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitP 
  1057810092162800527867904 .leaf .leaf))) (.splitP 3929008913747544817795072 (.splitA 18432 (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 22528 .leaf (.splitP 3022314549036572936765440 .leaf 
  .leaf)))) (.splitP 6044629098073145873530880 (.splitA 18432 (.splitP 4533471823554859405148160 .leaf (.splitA 15360 (.splitP 
  4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitA 22528 (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)))) 
  (.splitA 18432 (.splitP 7858017827495089635590144 (.splitA 15360 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 
  .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 15360 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 
  8462480737302404222943232 .leaf (.splitA 16384 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitA 
  22528 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 
  24576 .leaf .leaf))) (.splitA 22528 (.splitP 8462480737302404222943232 .leaf (.splitA 20480 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitA 24576 .leaf (.splitP 9066943647109718810296320 .leaf 
  .leaf))))))))))) (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 61440 (.splitA 40960 .leaf .leaf) (.splitA 90112 
  .leaf .leaf))) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 680020773533228910772224 (.splitA 40960 .leaf .leaf) (.splitA 40960 
  (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf))) (.splitP 680020773533228910772224 (.splitA 90112 
  .leaf (.splitP 453347182355485940514816 .leaf .leaf)) (.splitP 1057810092162800527867904 (.splitA 90112 .leaf .leaf) (.splitA 90112 (.splitP 
  1208925819614629174706176 .leaf .leaf) (.splitP 1208925819614629174706176 .leaf .leaf))))) (.splitP 3929008913747544817795072 (.splitA 61440 
  (.splitA 40960 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 (.splitA 
  49152 .leaf .leaf) (.splitP 3022314549036572936765440 .leaf (.splitA 49152 .leaf .leaf)))) (.splitP 2417851639229258349412352 (.splitA 90112 
  (.splitP 1964504456873772408897536 .leaf .leaf) (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 
  .leaf (.splitP 3324546003940230230441984 .leaf .leaf)) (.splitP 3022314549036572936765440 (.splitA 106496 .leaf .leaf) (.splitP 
  3324546003940230230441984 .leaf (.splitA 106496 .leaf .leaf)))))) (.splitA 61440 (.splitP 6044629098073145873530880 (.splitA 40960 (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 32768 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf (.splitA 49152 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))))) (.splitA 40960 (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 32768 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 
  8462480737302404222943232 (.splitA 32768 .leaf .leaf) (.splitA 32768 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 49152 .leaf .leaf) (.splitA 
  49152 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 49152 .leaf .leaf) (.splitA 49152 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf)))))) (.splitP 6044629098073145873530880 (.splitP 
  4533471823554859405148160 (.splitA 90112 .leaf (.splitA 106496 .leaf .leaf)) (.splitA 90112 (.splitP 4835703278458516698824704 .leaf (.splitP 
  5440166188265831286177792 .leaf .leaf)) (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 (.splitA 106496 .leaf .leaf) 
  (.splitA 106496 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 (.splitA 73728 .leaf .leaf) 
  (.splitP 7253554917687775048237056 (.splitA 73728 .leaf .leaf) (.splitA 73728 .leaf .leaf))) (.splitP 6649092007880460460883968 (.splitA 106496 
  .leaf .leaf) (.splitP 7253554917687775048237056 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf)))) (.splitA 90112 (.splitP 
  8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitP 9066943647109718810296320 (.splitA 
  106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree31_pass : check (censusLeafOK 31 (2^84)) inwardTree31 (residualRoot 256) = true := by
  simp only [inwardTree31,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n31_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(31:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 31 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree31 inwardTree31_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n31_inward_rectangle_sharp

/-- Closed dyadic certificate with 206 leaves. -/
def inwardTree32 : Tree :=
  (.splitA 5632 (.splitA 1152 .leaf (.splitA 2560 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 3584 .leaf 
  .leaf)) (.splitA 3584 .leaf (.splitP 1662273001970115115220992 (.splitA 4096 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 
  3929008913747544817795072 .leaf .leaf)))))) (.splitA 26624 (.splitP 283341988972178712821760 (.splitA 12288 (.splitP 18446744073709551616 .leaf 
  (.splitA 7680 .leaf .leaf)) (.splitP 18446744073709551616 .leaf (.splitA 16384 .leaf .leaf))) (.splitA 12288 (.splitP 1662273001970115115220992 
  (.splitA 7680 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 9216 .leaf .leaf))) (.splitP 
  3929008913747544817795072 (.splitA 7680 (.splitP 2417851639229258349412352 .leaf (.splitA 6656 .leaf .leaf)) (.splitA 9216 (.splitP 
  2417851639229258349412352 .leaf .leaf) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)))) (.splitA 7680 
  (.splitP 6044629098073145873530880 .leaf .leaf) (.splitP 6044629098073145873530880 (.splitA 9216 (.splitP 4533471823554859405148160 .leaf .leaf) 
  (.splitP 4533471823554859405148160 .leaf (.splitA 10240 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)))) (.splitA 9216 .leaf (.splitP 
  7858017827495089635590144 (.splitA 10240 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 10240 .leaf .leaf))))))) (.splitP 
  1662273001970115115220992 (.splitA 16384 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 20480 .leaf 
  .leaf))) (.splitP 3929008913747544817795072 (.splitA 16384 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) 
  (.splitP 2417851639229258349412352 (.splitA 20480 .leaf .leaf) (.splitA 20480 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)))) (.splitP 
  6044629098073145873530880 (.splitA 16384 (.splitP 4533471823554859405148160 .leaf (.splitA 14336 (.splitP 4835703278458516698824704 .leaf .leaf) 
  .leaf)) (.splitA 20480 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 18432 .leaf .leaf))) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 22528 .leaf .leaf))))) (.splitA 16384 (.splitP 
  7858017827495089635590144 (.splitA 14336 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf .leaf)) (.splitA 14336 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 .leaf 
  (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 20480 (.splitP 6649092007880460460883968 .leaf 
  (.splitA 18432 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 22528 .leaf .leaf))) (.splitA 20480 (.splitP 
  8462480737302404222943232 (.splitA 18432 .leaf .leaf) (.splitA 18432 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 22528 .leaf .leaf) (.splitA 22528 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 283341988972178712821760 (.splitP 
  18446744073709551616 .leaf (.splitA 57344 (.splitA 36864 .leaf .leaf) (.splitA 90112 .leaf .leaf))) (.splitP 1662273001970115115220992 (.splitA 
  57344 (.splitP 680020773533228910772224 (.splitA 36864 .leaf .leaf) (.splitA 36864 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 
  1057810092162800527867904 .leaf .leaf))) (.splitP 680020773533228910772224 (.splitA 90112 (.splitP 453347182355485940514816 .leaf .leaf) (.splitP 
  453347182355485940514816 .leaf .leaf)) (.splitA 90112 (.splitP 1057810092162800527867904 .leaf (.splitA 65536 .leaf .leaf)) (.splitP 
  1057810092162800527867904 .leaf (.splitP 1208925819614629174706176 .leaf .leaf))))) (.splitP 3929008913747544817795072 (.splitA 57344 (.splitA 36864 
  (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 (.splitA 45056 .leaf 
  .leaf) (.splitP 3022314549036572936765440 .leaf (.splitA 45056 .leaf .leaf)))) (.splitP 2417851639229258349412352 (.splitA 90112 (.splitA 65536 
  .leaf (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 
  3022314549036572936765440 (.splitA 65536 .leaf .leaf) (.splitA 65536 .leaf (.splitP 3324546003940230230441984 .leaf .leaf))) (.splitP 
  3022314549036572936765440 (.splitA 106496 .leaf .leaf) (.splitP 3324546003940230230441984 .leaf (.splitA 106496 .leaf .leaf)))))) (.splitA 57344 
  (.splitP 6044629098073145873530880 (.splitA 36864 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 30720 
  .leaf .leaf))) (.splitP 4533471823554859405148160 (.splitA 45056 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf (.splitA 45056 .leaf (.splitP 
  5440166188265831286177792 .leaf .leaf))))) (.splitA 36864 (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 30720 
  .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 30720 .leaf .leaf) (.splitA 30720 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 (.splitA 45056 .leaf .leaf) (.splitA 
  45056 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 45056 (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))))) (.splitP 
  6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 (.splitA 65536 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf 
  (.splitA 65536 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) (.splitP 4533471823554859405148160 (.splitA 106496 .leaf .leaf) (.splitP 
  4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))) (.splitP 
  7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 (.splitA 65536 .leaf .leaf) (.splitA 65536 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitP 6649092007880460460883968 (.splitA 106496 .leaf .leaf) (.splitP 7253554917687775048237056 (.splitA 
  106496 .leaf .leaf) (.splitA 106496 .leaf .leaf)))) (.splitA 90112 (.splitP 8462480737302404222943232 (.splitA 65536 .leaf .leaf) (.splitA 65536 
  .leaf (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitP 
  9066943647109718810296320 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree32_pass : check (censusLeafOK 32 (2^84)) inwardTree32 (residualRoot 240) = true := by
  simp only [inwardTree32,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n32_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(32:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 32 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree32 inwardTree32_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n32_inward_rectangle_sharp
end SharpKL
