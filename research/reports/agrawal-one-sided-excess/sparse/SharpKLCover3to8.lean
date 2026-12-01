import SharpKLResidualCover

namespace SharpKL
open SharpKL.Cover Real

/-- Closed dyadic certificate with 66 leaves. -/
def inwardTree3 : Tree :=
  (.splitA 18432 .leaf (.splitA 49152 (.splitA 28672 .leaf (.splitP 283341988972178712821760 .leaf (.splitP 1662273001970115115220992 (.splitA 36864 
  .leaf .leaf) (.splitA 36864 .leaf (.splitP 3929008913747544817795072 (.splitA 40960 .leaf .leaf) .leaf))))) (.splitP 283341988972178712821760 .leaf 
  (.splitP 1662273001970115115220992 (.splitA 81920 (.splitA 61440 .leaf .leaf) .leaf) (.splitA 81920 (.splitP 3929008913747544817795072 (.splitA 
  61440 (.splitP 2417851639229258349412352 .leaf .leaf) (.splitP 2417851639229258349412352 .leaf (.splitA 65536 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf)))) (.splitA 61440 (.splitP 6044629098073145873530880 .leaf .leaf) (.splitP 6044629098073145873530880 (.splitA 
  65536 .leaf (.splitP 4533471823554859405148160 .leaf (.splitA 73728 .leaf .leaf))) (.splitA 65536 .leaf (.splitP 7858017827495089635590144 (.splitA 
  73728 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) .leaf))))) (.splitP 3929008913747544817795072 (.splitA 106496 (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf .leaf)) (.splitP 
  6044629098073145873530880 (.splitA 106496 (.splitP 4533471823554859405148160 .leaf (.splitA 90112 .leaf .leaf)) (.splitP 4533471823554859405148160 
  .leaf .leaf)) (.splitA 106496 (.splitP 7858017827495089635590144 (.splitA 90112 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 
  6649092007880460460883968 .leaf (.splitA 98304 .leaf .leaf))) (.splitA 90112 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 
  8462480737302404222943232 (.splitA 98304 .leaf .leaf) (.splitA 98304 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 114688 .leaf 
  (.splitP 7253554917687775048237056 .leaf .leaf))) (.splitP 8462480737302404222943232 (.splitA 114688 .leaf (.splitA 122880 .leaf .leaf)) (.splitA 
  114688 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 (.splitA 122880 .leaf .leaf) (.splitA 122880 .leaf 
  .leaf)))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree3_pass : check (censusLeafOK 3 (2^84)) inwardTree3 (residualRoot 2560) = true := by
  simp only [inwardTree3,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n3_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(3:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 3 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree3 inwardTree3_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n3_inward_rectangle_sharp

/-- Closed dyadic certificate with 76 leaves. -/
def inwardTree4 : Tree :=
  (.splitA 15360 .leaf (.splitA 45056 (.splitA 26624 (.splitP 283341988972178712821760 .leaf .leaf) (.splitP 283341988972178712821760 .leaf (.splitP 
  1662273001970115115220992 (.splitA 32768 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitA 32768 .leaf (.splitP 
  3929008913747544817795072 (.splitP 2417851639229258349412352 .leaf (.splitA 36864 .leaf .leaf)) .leaf))))) (.splitP 283341988972178712821760 .leaf 
  (.splitP 1662273001970115115220992 (.splitA 73728 (.splitA 57344 .leaf .leaf) (.splitA 98304 .leaf .leaf)) (.splitA 73728 (.splitP 
  3929008913747544817795072 (.splitA 57344 (.splitP 2417851639229258349412352 .leaf (.splitA 49152 .leaf .leaf)) (.splitP 2417851639229258349412352 
  .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 57344 (.splitP 4533471823554859405148160 .leaf 
  (.splitA 49152 .leaf .leaf)) (.splitP 4533471823554859405148160 .leaf (.splitA 61440 .leaf (.splitP 4835703278458516698824704 .leaf .leaf)))) 
  (.splitA 57344 (.splitP 7858017827495089635590144 .leaf .leaf) (.splitP 7858017827495089635590144 (.splitA 61440 .leaf (.splitP 
  6649092007880460460883968 .leaf (.splitA 65536 .leaf .leaf))) (.splitA 61440 .leaf (.splitP 8462480737302404222943232 .leaf .leaf)))))) (.splitP 
  3929008913747544817795072 (.splitA 98304 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf .leaf)) (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitA 81920 
  .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitA 114688 .leaf .leaf))) (.splitA 98304 
  (.splitP 7858017827495089635590144 (.splitA 81920 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 
  90112 .leaf .leaf))) (.splitA 81920 (.splitP 8462480737302404222943232 .leaf .leaf) (.splitP 8462480737302404222943232 (.splitA 90112 .leaf .leaf) 
  (.splitA 90112 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf .leaf))))) (.splitP 
  7858017827495089635590144 (.splitA 114688 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf .leaf)) (.splitA 114688 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf (.splitA 
  106496 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree4_pass : check (censusLeafOK 4 (2^84)) inwardTree4 (residualRoot 1920) = true := by
  simp only [inwardTree4,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n4_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(4:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 4 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree4 inwardTree4_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n4_inward_rectangle_sharp

/-- Closed dyadic certificate with 86 leaves. -/
def inwardTree5 : Tree :=
  (.splitA 14336 .leaf (.splitA 45056 (.splitA 24576 (.splitP 283341988972178712821760 .leaf (.splitP 1662273001970115115220992 (.splitA 18432 .leaf 
  .leaf) .leaf)) (.splitP 283341988972178712821760 .leaf (.splitP 1662273001970115115220992 (.splitA 30720 .leaf (.splitP 680020773533228910772224 
  .leaf (.splitA 36864 .leaf .leaf))) (.splitA 30720 (.splitP 3929008913747544817795072 .leaf .leaf) (.splitP 3929008913747544817795072 (.splitA 36864 
  (.splitP 2417851639229258349412352 .leaf .leaf) (.splitP 2417851639229258349412352 .leaf .leaf)) (.splitP 6044629098073145873530880 (.splitA 36864 
  .leaf (.splitP 4533471823554859405148160 .leaf .leaf)) .leaf)))))) (.splitP 283341988972178712821760 .leaf (.splitP 1662273001970115115220992 
  (.splitA 73728 (.splitA 57344 .leaf .leaf) (.splitA 98304 .leaf .leaf)) (.splitA 73728 (.splitP 3929008913747544817795072 (.splitA 57344 (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 57344 (.splitP 4533471823554859405148160 .leaf (.splitA 49152 
  .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitA 61440 .leaf (.splitP 
  4835703278458516698824704 .leaf (.splitA 65536 .leaf .leaf))))) (.splitA 57344 (.splitP 7858017827495089635590144 (.splitA 49152 .leaf (.splitP 
  6649092007880460460883968 .leaf .leaf)) .leaf) (.splitP 7858017827495089635590144 (.splitA 61440 .leaf (.splitP 6649092007880460460883968 .leaf 
  (.splitA 65536 .leaf .leaf))) (.splitA 61440 .leaf (.splitP 8462480737302404222943232 .leaf (.splitA 65536 .leaf (.splitP 9066943647109718810296320 
  .leaf .leaf)))))))) (.splitP 3929008913747544817795072 (.splitA 98304 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 
  .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf .leaf)) (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 
  .leaf (.splitA 81920 .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitA 114688 .leaf .leaf))) 
  (.splitA 98304 (.splitP 7858017827495089635590144 (.splitA 81920 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 
  .leaf (.splitA 90112 .leaf .leaf))) (.splitA 81920 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) 
  (.splitP 8462480737302404222943232 .leaf (.splitA 90112 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 9066943647109718810296320 .leaf 
  .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 114688 .leaf .leaf)) (.splitA 114688 (.splitP 
  8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree5_pass : check (censusLeafOK 5 (2^84)) inwardTree5 (residualRoot 1536) = true := by
  simp only [inwardTree5,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n5_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(5:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 5 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree5 inwardTree5_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n5_inward_rectangle_sharp

/-- Closed dyadic certificate with 91 leaves. -/
def inwardTree6 : Tree :=
  (.splitA 13312 .leaf (.splitA 40960 (.splitA 22528 (.splitP 283341988972178712821760 .leaf (.splitP 1662273001970115115220992 (.splitA 16384 .leaf 
  .leaf) .leaf)) (.splitP 283341988972178712821760 .leaf (.splitP 1662273001970115115220992 (.splitA 28672 .leaf (.splitP 680020773533228910772224 
  .leaf (.splitA 32768 .leaf .leaf))) (.splitP 3929008913747544817795072 (.splitA 28672 (.splitP 2417851639229258349412352 .leaf .leaf) (.splitP 
  2417851639229258349412352 .leaf (.splitA 32768 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)))) (.splitA 28672 .leaf (.splitP 
  6044629098073145873530880 (.splitA 32768 .leaf (.splitP 4533471823554859405148160 .leaf .leaf)) .leaf)))))) (.splitP 283341988972178712821760 .leaf 
  (.splitP 1662273001970115115220992 (.splitA 73728 (.splitA 53248 .leaf .leaf) (.splitA 98304 .leaf .leaf)) (.splitA 73728 (.splitP 
  3929008913747544817795072 (.splitA 53248 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf (.splitA 61440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 53248 (.splitP 4533471823554859405148160 
  .leaf (.splitA 45056 .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitA 61440 (.splitP 
  4835703278458516698824704 .leaf .leaf) (.splitP 4835703278458516698824704 .leaf .leaf)))) (.splitA 53248 (.splitP 7858017827495089635590144 (.splitA 
  45056 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 45056 .leaf (.splitP 8462480737302404222943232 .leaf .leaf))) (.splitP 
  7858017827495089635590144 (.splitA 61440 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 .leaf .leaf)) (.splitP 
  6649092007880460460883968 .leaf (.splitA 65536 .leaf .leaf))) (.splitA 61440 (.splitP 8462480737302404222943232 .leaf (.splitP 
  9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitA 65536 .leaf (.splitP 9066943647109718810296320 .leaf 
  .leaf)))))))) (.splitP 3929008913747544817795072 (.splitP 2417851639229258349412352 (.splitA 98304 .leaf .leaf) (.splitA 98304 .leaf .leaf)) 
  (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitA 81920 .leaf .leaf)) (.splitP 
  4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 114688 .leaf .leaf)))) (.splitA 98304 (.splitP 
  7858017827495089635590144 (.splitA 81920 (.splitP 6649092007880460460883968 .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 90112 
  .leaf .leaf))) (.splitA 81920 (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) (.splitP 
  8462480737302404222943232 .leaf (.splitA 90112 (.splitP 9066943647109718810296320 .leaf .leaf) .leaf)))) (.splitP 7858017827495089635590144 (.splitP 
  6649092007880460460883968 .leaf (.splitA 114688 .leaf .leaf)) (.splitP 8462480737302404222943232 (.splitA 114688 .leaf .leaf) (.splitA 114688 
  (.splitP 9066943647109718810296320 .leaf .leaf) .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree6_pass : check (censusLeafOK 6 (2^84)) inwardTree6 (residualRoot 1280) = true := by
  simp only [inwardTree6,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n6_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(6:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 6 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree6 inwardTree6_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n6_inward_rectangle_sharp

/-- Closed dyadic certificate with 99 leaves. -/
def inwardTree7 : Tree :=
  (.splitA 12288 .leaf (.splitA 40960 (.splitA 22528 (.splitP 283341988972178712821760 .leaf (.splitA 15360 .leaf (.splitP 1662273001970115115220992 
  (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 3929008913747544817795072 .leaf .leaf)))) (.splitP 283341988972178712821760 .leaf (.splitP 
  1662273001970115115220992 (.splitA 28672 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 680020773533228910772224 .leaf (.splitA 32768 .leaf 
  .leaf))) (.splitP 3929008913747544817795072 (.splitA 28672 (.splitP 2417851639229258349412352 .leaf .leaf) (.splitP 2417851639229258349412352 .leaf 
  (.splitA 32768 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)))) (.splitA 28672 .leaf (.splitP 6044629098073145873530880 (.splitA 32768 .leaf 
  (.splitP 4533471823554859405148160 .leaf (.splitA 36864 .leaf .leaf))) (.splitA 32768 .leaf (.splitP 7858017827495089635590144 (.splitA 36864 .leaf 
  .leaf) .leaf)))))))) (.splitP 283341988972178712821760 .leaf (.splitP 1662273001970115115220992 (.splitA 73728 (.splitA 53248 .leaf (.splitP 
  680020773533228910772224 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf (.splitA 98304 .leaf .leaf))) (.splitA 73728 (.splitP 
  3929008913747544817795072 (.splitA 53248 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf (.splitA 61440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 53248 (.splitP 4533471823554859405148160 
  .leaf (.splitA 45056 .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitA 61440 .leaf (.splitP 
  4835703278458516698824704 .leaf .leaf)))) (.splitA 53248 (.splitP 7858017827495089635590144 (.splitA 45056 (.splitP 6649092007880460460883968 .leaf 
  .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 49152 .leaf .leaf))) (.splitA 45056 .leaf (.splitP 8462480737302404222943232 .leaf (.splitA 
  49152 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 61440 (.splitP 6649092007880460460883968 .leaf (.splitP 7253554917687775048237056 
  .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf (.splitA 65536 .leaf .leaf))) (.splitA 61440 (.splitP 8462480737302404222943232 .leaf 
  (.splitP 9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitA 65536 .leaf (.splitP 9066943647109718810296320 
  .leaf .leaf)))))))) (.splitP 3929008913747544817795072 (.splitP 2417851639229258349412352 (.splitA 98304 .leaf .leaf) (.splitA 98304 .leaf .leaf)) 
  (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 81920 
  .leaf .leaf))) (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitA 98304 (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 81920 .leaf .leaf)) (.splitA 81920 (.splitP 8462480737302404222943232 
  .leaf (.splitP 9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf (.splitA 
  90112 .leaf .leaf))))) (.splitP 7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 114688 .leaf .leaf)) (.splitP 
  8462480737302404222943232 .leaf (.splitA 114688 (.splitP 9066943647109718810296320 .leaf .leaf) .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree7_pass : check (censusLeafOK 7 (2^84)) inwardTree7 (residualRoot 1152) = true := by
  simp only [inwardTree7,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n7_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(7:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 7 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree7 inwardTree7_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n7_inward_rectangle_sharp

/-- Closed dyadic certificate with 109 leaves. -/
def inwardTree8 : Tree :=
  (.splitA 11264 .leaf (.splitA 36864 (.splitP 283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 20480 .leaf .leaf)) (.splitA 
  20480 (.splitP 1662273001970115115220992 (.splitA 14336 .leaf (.splitP 680020773533228910772224 .leaf .leaf)) (.splitA 14336 .leaf (.splitP 
  3929008913747544817795072 .leaf .leaf))) (.splitP 1662273001970115115220992 (.splitA 26624 (.splitP 680020773533228910772224 .leaf .leaf) (.splitP 
  680020773533228910772224 .leaf .leaf)) (.splitP 3929008913747544817795072 (.splitA 26624 (.splitP 2417851639229258349412352 .leaf (.splitA 22528 
  .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitA 30720 .leaf .leaf))) (.splitA 26624 (.splitP 6044629098073145873530880 .leaf .leaf) 
  (.splitP 6044629098073145873530880 (.splitA 30720 .leaf (.splitP 4533471823554859405148160 .leaf (.splitP 4835703278458516698824704 .leaf .leaf))) 
  (.splitP 7858017827495089635590144 (.splitA 30720 .leaf (.splitP 6649092007880460460883968 .leaf .leaf)) .leaf))))))) (.splitP 
  283341988972178712821760 (.splitP 18446744073709551616 .leaf (.splitA 65536 .leaf .leaf)) (.splitP 1662273001970115115220992 (.splitA 65536 (.splitP 
  680020773533228910772224 .leaf (.splitA 49152 .leaf .leaf)) (.splitA 98304 (.splitP 680020773533228910772224 .leaf (.splitP 
  1057810092162800527867904 .leaf .leaf)) (.splitP 680020773533228910772224 .leaf .leaf))) (.splitA 65536 (.splitP 3929008913747544817795072 (.splitA 
  49152 (.splitP 2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf)) (.splitP 2417851639229258349412352 .leaf (.splitP 
  3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 49152 (.splitP 4533471823554859405148160 .leaf (.splitA 40960 
  .leaf (.splitP 4835703278458516698824704 .leaf (.splitA 45056 .leaf .leaf)))) (.splitP 4533471823554859405148160 .leaf (.splitA 57344 (.splitP 
  4835703278458516698824704 .leaf .leaf) .leaf))) (.splitA 49152 (.splitP 7858017827495089635590144 (.splitA 40960 (.splitP 6649092007880460460883968 
  .leaf .leaf) (.splitP 6649092007880460460883968 .leaf (.splitA 45056 .leaf .leaf))) (.splitA 40960 .leaf (.splitP 8462480737302404222943232 .leaf 
  (.splitA 45056 .leaf .leaf)))) (.splitP 7858017827495089635590144 (.splitA 57344 (.splitP 6649092007880460460883968 .leaf (.splitP 
  7253554917687775048237056 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 57344 (.splitP 8462480737302404222943232 .leaf 
  (.splitP 9066943647109718810296320 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf))))))) 
  (.splitP 3929008913747544817795072 (.splitA 98304 (.splitP 2417851639229258349412352 .leaf (.splitA 81920 .leaf .leaf)) (.splitP 
  2417851639229258349412352 .leaf (.splitP 3022314549036572936765440 .leaf .leaf))) (.splitP 6044629098073145873530880 (.splitA 98304 (.splitP 
  4533471823554859405148160 .leaf (.splitA 81920 (.splitP 4835703278458516698824704 .leaf .leaf) .leaf)) (.splitP 4533471823554859405148160 .leaf 
  (.splitP 4835703278458516698824704 .leaf .leaf))) (.splitA 98304 (.splitP 7858017827495089635590144 (.splitA 81920 (.splitP 
  6649092007880460460883968 .leaf (.splitA 73728 .leaf .leaf)) (.splitP 6649092007880460460883968 .leaf .leaf)) (.splitA 81920 (.splitP 
  8462480737302404222943232 (.splitA 73728 .leaf .leaf) (.splitA 73728 (.splitP 9066943647109718810296320 .leaf .leaf) (.splitP 
  9066943647109718810296320 .leaf .leaf))) (.splitP 8462480737302404222943232 .leaf (.splitP 9066943647109718810296320 .leaf .leaf)))) (.splitP 
  7858017827495089635590144 (.splitP 6649092007880460460883968 .leaf (.splitA 114688 .leaf .leaf)) (.splitP 8462480737302404222943232 .leaf (.splitA 
  114688 .leaf .leaf)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inwardTree8_pass : check (censusLeafOK 8 (2^84)) inwardTree8 (residualRoot 960) = true := by
  simp only [inwardTree8,residualRoot,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n8_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(8:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 8 p) (1-a) ≤ 2/exp 1 := by
  exact residual_of_tree inwardTree8 inwardTree8_pass (by norm_num [tiltScale17]) hpL hpU haL haU

#print axioms n8_inward_rectangle_sharp
end SharpKL
