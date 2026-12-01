import SharpKLResidualCover

namespace SharpKL
open SharpKL.Cover Real

/-- Closed dyadic certificate with 154 leaves. -/
def inwardTree17 : Tree :=
  (.splitA 7680 (.splitA 1920 .leaf (.splitA 3840 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 5632 .leaf 
  .leaf)) (.splitA 5632 .leaf (.splitP 1662273001970115115220992 .leaf .leaf))))) (.splitA 30720 (.splitP 283341988972178712821760 (.splitA 15360 
  (.splitP 18446744073709551616 .leaf (.splitA 11264 .leaf .leaf)) .leaf) (.splitA 15360 (.splitP 1662273001970115115220992 (.splitA 11264 (.splitP 
  680020773533228910772224 .leaf (.splitA 9216 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 
  (.splitA 11264 (.splitA 9216 .leaf .leaf) (.splitP 2417851639229258349412352 .leaf (.splitA 13312 .leaf .leaf))) (.splitA 11264 .leaf (.splitP 
  6044629098073145873530880 (.splitA 13312 .leaf .leaf) .leaf)))) (.splitP 1662273001970115115220992 (.splitA 22528 (.splitP 680020773533228910772224 
  .leaf (.splitA 18432 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 22528 (.splitP 
  2417851639229258349412352 .leaf (.splitA 18432 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 2417851639229258349412352 .leaf 
  (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 22528 (.splitA 18432 (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 20480 .leaf .leaf)))) (.splitP 4533471823554859405148160 .leaf (.splitA 26624 (.splitP 
  4835703278458516698824704 .leaf .leaf) .leaf))) (.splitA 22528 (.splitP 7858017827495089635590144 (.splitA 18432 .leaf (.splitP 
  6649092007880460460883968 .leaf (.splitA 20480 .leaf .leaf))) (.splitA 18432 .leaf (.splitP 8462480737302404222943232 .leaf .leaf))) (.splitP 
  7858017827495089635590144 (.splitA 26624 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 26624 (.splitP 8462480737302404222943232 .leaf (.splitA 
  24576 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))))))))) (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 61440 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 
  680020773533228910772224 (.splitA 45056 .leaf .leaf) (.splitA 45056 .leaf .leaf)) (.splitP 680020773533228910772224 (.splitA 90112 .leaf .leaf) 
  (.splitA 90112 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf)))) (.splitA 61440 (.splitP 
  3929008913747544817795072 (.splitA 45056 (.splitP 2417851639229258349412352 .leaf (.splitA 36864 .leaf .leaf)) (.splitP 2417851639229258349412352 
  .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 45056 (.splitP 4533471823554859405148160 .leaf 
  (.splitA 36864 (.splitP 4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 
  .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 53248 .leaf .leaf)))) (.splitA 45056 (.splitP 7858017827495089635590144 (.splitA 36864 
  (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 36864 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf (.splitA 
  32768 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitA 40960 (.splitP 9066943647109718810296320 .leaf .leaf) .leaf)))) (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 53248 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 53248 
  .leaf .leaf) (.splitA 53248 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))))) (.splitP 
  3929008913747544817795072 (.splitP 2417851639229258349412352 (.splitA 90112 .leaf (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitA 90112 
  (.splitP 3022314549036572936765440 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 3022314549036572936765440 .leaf (.splitA 106496 .leaf .leaf)))) 
  (.splitP 6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 73728 
  .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) 
  (.splitP 7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitA 106496 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)))) (.splitA 90112 (.splitP 
  8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree17_pass : check (censusLeafOK 17 (2^84)) inwardTree17 (residualRoot 480) = true := by
  simp only [inwardTree17,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n17_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(17:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 17 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree17 inwardTree17_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n17_inward_rectangle_sharp

/-- Closed dyadic certificate with 159 leaves. -/
def inwardTree18 : Tree :=
  (.splitA 7680 (.splitA 1792 .leaf (.splitA 3584 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 5120 .leaf 
  .leaf)) (.splitA 5120 .leaf (.splitP 1662273001970115115220992 .leaf .leaf))))) (.splitA 30720 (.splitP 283341988972178712821760 (.splitA 15360 
  (.splitP 18446744073709551616 .leaf (.splitA 11264 .leaf .leaf)) .leaf) (.splitA 15360 (.splitP 1662273001970115115220992 (.splitA 11264 (.splitP 
  680020773533228910772224 .leaf (.splitA 9216 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 
  (.splitA 11264 (.splitA 9216 .leaf (.splitP 2417851639229258349412352 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 13312 .leaf 
  .leaf))) (.splitA 11264 .leaf (.splitP 6044629098073145873530880 (.splitA 13312 .leaf (.splitP 4533471823554859405148160 .leaf .leaf)) .leaf)))) 
  (.splitP 1662273001970115115220992 (.splitA 22528 (.splitP 680020773533228910772224 .leaf (.splitA 18432 .leaf .leaf)) (.splitP 
  680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 22528 (.splitP 2417851639229258349412352 .leaf (.splitA 18432 
  .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) 
  (.splitP 6044629098073145873530880 (.splitA 22528 (.splitA 18432 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf 
  .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 20480 .leaf .leaf)))) (.splitP 
  4533471823554859405148160 .leaf (.splitA 26624 (.splitP 4835703278458516698824704 .leaf .leaf) .leaf))) (.splitA 22528 (.splitP 
  7858017827495089635590144 (.splitA 18432 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 20480 
  .leaf .leaf))) (.splitA 18432 .leaf (.splitP 8462480737302404222943232 .leaf .leaf))) (.splitP 7858017827495089635590144 (.splitA 26624 (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 26624 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) 
  (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))))))))) (.splitP 283341988972178712821760 (.splitP 
  18446744073709551616 .leaf (.splitA 61440 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 680020773533228910772224 (.splitA 
  45056 .leaf .leaf) (.splitA 45056 (.splitP 1057810092162800527867904 .leaf .leaf) .leaf)) (.splitP 680020773533228910772224 (.splitA 90112 .leaf 
  .leaf) (.splitA 90112 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf)))) (.splitA 61440 (.splitP 
  3929008913747544817795072 (.splitA 45056 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf (.splitA 36864 .leaf 
  .leaf))) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 
  45056 (.splitP 4533471823554859405148160 .leaf (.splitA 36864 (.splitP 4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 
  .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 53248 .leaf .leaf)))) (.splitA 45056 
  (.splitP 7858017827495089635590144 (.splitA 36864 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 36864 (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf (.splitA 32768 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf 
  (.splitA 40960 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 53248 .leaf .leaf)) (.splitP 
  8462480737302404222943232 (.splitA 53248 .leaf .leaf) (.splitA 53248 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))))))) (.splitP 3929008913747544817795072 (.splitP 2417851639229258349412352 (.splitA 90112 .leaf (.splitP 
  1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 
  3022314549036572936765440 .leaf (.splitA 106496 .leaf .leaf)))) (.splitP 6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 
  .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 73728 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 90112 (.splitP 
  6649092007880460460883968 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 106496 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf)))) (.splitA 90112 (.splitP 8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf 
  .leaf) (.splitA 106496 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree18_pass : check (censusLeafOK 18 (2^84)) inwardTree18 (residualRoot 448) = true := by
  simp only [inwardTree18,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n18_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(18:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 18 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree18 inwardTree18_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n18_inward_rectangle_sharp

/-- Closed dyadic certificate with 162 leaves. -/
def inwardTree19 : Tree :=
  (.splitA 7168 (.splitA 1664 .leaf (.splitA 3328 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 4608 .leaf 
  .leaf)) (.splitA 4608 .leaf (.splitP 1662273001970115115220992 .leaf .leaf))))) (.splitA 30720 (.splitP 283341988972178712821760 (.splitA 14336 
  (.splitP 18446744073709551616 .leaf (.splitA 10240 .leaf .leaf)) .leaf) (.splitA 14336 (.splitP 1662273001970115115220992 (.splitA 10240 (.splitP 
  680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 10240 (.splitA 
  8192 .leaf (.splitP 2417851639229258349412352 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 12288 .leaf .leaf))) (.splitA 10240 
  .leaf (.splitP 6044629098073145873530880 (.splitA 12288 .leaf (.splitP 4533471823554859405148160 .leaf .leaf)) .leaf)))) (.splitP 
  1662273001970115115220992 (.splitA 20480 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 24576 .leaf 
  .leaf))) (.splitP 3929008913747544817795072 (.splitA 20480 (.splitP 2417851639229258349412352 .leaf (.splitA 16384 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 2417851639229258349412352 .leaf (.splitA 24576 .leaf .leaf))) (.splitA 20480 (.splitP 
  6044629098073145873530880 (.splitA 16384 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 18432 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 16384 .leaf (.splitP 
  6649092007880460460883968 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 16384 .leaf (.splitA 18432 .leaf .leaf)))) (.splitP 6044629098073145873530880 
  (.splitA 24576 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf))) 
  (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 26624 .leaf .leaf)))) (.splitP 7858017827495089635590144 
  (.splitA 24576 (.splitP 6649092007880460460883968 .leaf (.splitA 22528 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 26624 .leaf 
  (.splitP 7253554917687775048237056 .leaf .leaf)))) (.splitA 24576 (.splitP 8462480737302404222943232 .leaf (.splitA 22528 .leaf .leaf)) (.splitP 
  8462480737302404222943232 (.splitA 26624 .leaf .leaf) (.splitA 26624 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 61440 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 
  680020773533228910772224 (.splitA 45056 .leaf .leaf) (.splitA 45056 (.splitP 1057810092162800527867904 .leaf .leaf) .leaf)) (.splitP 
  680020773533228910772224 (.splitA 90112 .leaf .leaf) (.splitA 90112 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 
  1057810092162800527867904 .leaf .leaf)))) (.splitA 61440 (.splitP 3929008913747544817795072 (.splitA 45056 (.splitP 2417851639229258349412352 .leaf 
  (.splitP 3022314549036572936765440 .leaf (.splitA 36864 .leaf .leaf))) (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 
  .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 45056 (.splitP 4533471823554859405148160 .leaf (.splitA 36864 (.splitP 
  4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 53248 .leaf .leaf)))) (.splitA 45056 (.splitP 7858017827495089635590144 (.splitA 36864 (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf))) (.splitA 36864 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf (.splitA 
  32768 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf (.splitA 40960 .leaf .leaf))))) (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 53248 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 53248 
  .leaf .leaf) (.splitA 53248 (.splitP 9066943647109718810296320 .leaf .leaf) .leaf)))))) (.splitP 3929008913747544817795072 (.splitP 
  2417851639229258349412352 (.splitA 90112 .leaf (.splitP 1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 
  .leaf (.splitA 73728 .leaf .leaf)) (.splitP 3022314549036572936765440 .leaf (.splitP 3324546003940230230441984 .leaf .leaf)))) (.splitP 
  6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 73728 .leaf 
  .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) 
  (.splitP 7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitA 106496 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)))) (.splitA 90112 (.splitP 
  8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree19_pass : check (censusLeafOK 19 (2^84)) inwardTree19 (residualRoot 416) = true := by
  simp only [inwardTree19,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n19_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(19:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 19 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree19 inwardTree19_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n19_inward_rectangle_sharp

/-- Closed dyadic certificate with 165 leaves. -/
def inwardTree20 : Tree :=
  (.splitA 7168 (.splitA 1664 .leaf (.splitA 3328 .leaf (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 4608 .leaf 
  .leaf)) (.splitA 4608 .leaf (.splitP 1662273001970115115220992 (.splitA 5632 .leaf .leaf) .leaf))))) (.splitA 30720 (.splitP 
  283341988972178712821760 (.splitA 14336 (.splitP 18446744073709551616 .leaf (.splitA 10240 .leaf .leaf)) (.splitP 18446744073709551616 .leaf 
  (.splitA 20480 .leaf .leaf))) (.splitA 14336 (.splitP 1662273001970115115220992 (.splitA 10240 (.splitP 680020773533228910772224 .leaf .leaf) 
  (.splitP 680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 10240 (.splitA 8192 .leaf (.splitP 
  2417851639229258349412352 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 12288 .leaf .leaf))) (.splitA 10240 .leaf (.splitP 
  6044629098073145873530880 (.splitA 12288 .leaf (.splitP 4533471823554859405148160 .leaf .leaf)) .leaf)))) (.splitP 1662273001970115115220992 
  (.splitA 20480 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitP 1057810092162800527867904 .leaf 
  .leaf))) (.splitP 3929008913747544817795072 (.splitA 20480 (.splitP 2417851639229258349412352 .leaf (.splitA 16384 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 2417851639229258349412352 .leaf (.splitA 24576 .leaf .leaf))) (.splitA 20480 (.splitP 
  6044629098073145873530880 (.splitA 16384 (.splitP 4533471823554859405148160 .leaf .leaf) (.splitP 4533471823554859405148160 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 18432 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 16384 .leaf (.splitP 
  6649092007880460460883968 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 16384 .leaf (.splitP 8462480737302404222943232 .leaf .leaf)))) (.splitP 
  6044629098073145873530880 (.splitA 24576 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 26624 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 
  24576 (.splitP 6649092007880460460883968 .leaf (.splitA 22528 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 26624 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf)))) (.splitA 24576 (.splitP 8462480737302404222943232 .leaf (.splitA 22528 .leaf .leaf)) (.splitP 
  8462480737302404222943232 (.splitA 26624 .leaf .leaf) (.splitA 26624 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))))))) (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 61440 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 61440 (.splitP 
  680020773533228910772224 (.splitA 45056 .leaf .leaf) (.splitA 45056 (.splitP 1057810092162800527867904 .leaf .leaf) (.splitP 
  1057810092162800527867904 .leaf .leaf))) (.splitP 680020773533228910772224 (.splitA 90112 .leaf .leaf) (.splitA 90112 (.splitP 
  1057810092162800527867904 .leaf .leaf) (.splitP 1057810092162800527867904 .leaf .leaf)))) (.splitP 3929008913747544817795072 (.splitA 61440 (.splitA 
  45056 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf (.splitA 36864 .leaf .leaf))) (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 2417851639229258349412352 (.splitA 90112 .leaf (.splitP 
  1964504456873772408897536 .leaf .leaf)) (.splitA 90112 (.splitP 3022314549036572936765440 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 
  3022314549036572936765440 .leaf (.splitP 3324546003940230230441984 .leaf .leaf))))) (.splitA 61440 (.splitP 6044629098073145873530880 (.splitA 45056 
  (.splitP 4533471823554859405148160 .leaf (.splitA 36864 (.splitP 4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf 
  .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 53248 .leaf .leaf)))) (.splitA 45056 (.splitP 
  7858017827495089635590144 (.splitA 36864 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitA 36864 (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf (.splitA 32768 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf 
  .leaf)))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 53248 .leaf .leaf)) (.splitP 
  8462480737302404222943232 (.splitA 53248 .leaf .leaf) (.splitA 53248 (.splitP 9066943647109718810296320 .leaf .leaf) .leaf))))) (.splitP 
  6044629098073145873530880 (.splitA 90112 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 73728 .leaf 
  .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitP 5440166188265831286177792 .leaf .leaf)))) 
  (.splitP 7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf (.splitA 106496 .leaf .leaf)))) (.splitA 90112 (.splitP 
  8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 106496 .leaf .leaf) (.splitA 106496 (.splitP 
  9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree20_pass : check (censusLeafOK 20 (2^84)) inwardTree20 (residualRoot 384) = true := by
  simp only [inwardTree20,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n20_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(20:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 20 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree20 inwardTree20_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n20_inward_rectangle_sharp
end SharpKL
