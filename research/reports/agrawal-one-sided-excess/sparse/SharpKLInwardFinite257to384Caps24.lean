import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box659 : InwardFiniteBox := ⟨353,384,1747396655419752448,2774217370460225536,1888,2368⟩
def InwardFinite257to384Tree659 : InwardFiniteTree := (.splitN 368 (.splitQ 2260807012939988992 (.splitQ 1999598234552500224 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf))) (.splitN 360 (.splitQ 2513008592072736768 (.splitA 2048 .leaf .leaf) (.splitA 2048 (.splitN 356 .leaf .leaf) (.splitA 2176 .leaf .leaf))) (.splitQ 2513008592072736768 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf))))) (.splitQ 2260807012939988992 (.splitQ 1999598234552500224 .leaf (.splitA 2048 .leaf .leaf)) (.splitQ 2513008592072736768 (.splitA 2048 .leaf (.splitN 376 .leaf .leaf)) (.splitN 376 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) (.splitA 2048 .leaf .leaf)))))
theorem InwardFinite257to384Pass659 : InwardFinite257to384Tree659.checkFold InwardFinite257to384Box659=true := by decide +kernel
theorem InwardFinite257to384Cert659 : InwardFinite257to384Box659.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree659 InwardFinite257to384Pass659

def InwardFinite257to384Box660 : InwardFiniteBox := ⟨353,384,1747396655419752448,2774217370460225536,2368,3072⟩
def InwardFinite257to384Tree660 : InwardFiniteTree := (.splitQ 2260807012939988992 (.splitQ 1999598234552500224 (.splitA 2688 .leaf .leaf) (.splitA 2688 (.splitN 368 .leaf .leaf) .leaf)) (.splitN 368 (.splitQ 2513008592072736768 (.splitA 2688 (.splitN 360 .leaf .leaf) .leaf) (.splitA 2688 (.splitN 360 .leaf .leaf) (.splitN 360 .leaf .leaf))) (.splitQ 2513008592072736768 (.splitA 2688 .leaf .leaf) (.splitA 2688 (.splitN 376 .leaf .leaf) .leaf))))
theorem InwardFinite257to384Pass660 : InwardFinite257to384Tree660.checkFold InwardFinite257to384Box660=true := by decide +kernel
theorem InwardFinite257to384Cert660 : InwardFinite257to384Box660.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree660 InwardFinite257to384Pass660

def InwardFinite257to384Box661 : InwardFiniteBox := ⟨353,384,720575940379279360,2774217370460225536,3072,4736⟩
def InwardFinite257to384Tree661 : InwardFiniteTree := (.splitQ 1747396655419752448 (.splitQ 1233986297899515904 (.splitQ 972777519512027136 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf)) (.splitQ 1486187877032263680 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf))) (.splitQ 2260807012939988992 (.splitA 3712 (.splitQ 1999598234552500224 .leaf .leaf) (.splitQ 1999598234552500224 .leaf (.splitQ 2125699024118874112 .leaf .leaf))) (.splitA 3712 (.splitQ 2513008592072736768 (.splitA 3392 .leaf .leaf) (.splitN 368 (.splitA 3392 .leaf .leaf) .leaf)) (.splitQ 2513008592072736768 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitQ 2639109381639110656 .leaf .leaf))))))
theorem InwardFinite257to384Pass661 : InwardFinite257to384Tree661.checkFold InwardFinite257to384Box661=true := by decide +kernel
theorem InwardFinite257to384Cert661 : InwardFinite257to384Box661.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree661 InwardFinite257to384Pass661

def InwardFinite257to384Box665 : InwardFiniteBox := ⟨353,368,2774217370460225536,3458764513820540928,1888,2368⟩
def InwardFinite257to384Tree665 : InwardFiniteTree := (.splitN 360 (.splitQ 3287627727980462080 (.splitN 356 (.splitQ 3026418949592973312 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) (.splitQ 3215570133942534144 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) .skip)) (.splitQ 3026418949592973312 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)))) .skip) (.splitQ 3116490942140383232 (.splitA 2048 (.splitN 364 (.splitQ 2945354156300304384 .leaf .leaf) (.splitQ 2945354156300304384 .leaf .leaf)) (.splitN 364 (.splitQ 2945354156300304384 .leaf .leaf) (.splitQ 2945354156300304384 .leaf .leaf))) (.splitQ 3368692521273131008 (.splitN 364 (.splitQ 3305642126489944064 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) .skip) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf))) .skip)))
theorem InwardFinite257to384Pass665 : InwardFinite257to384Tree665.checkFold InwardFinite257to384Box665=true := by decide +kernel
theorem InwardFinite257to384Cert665 : InwardFinite257to384Box665.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree665 InwardFinite257to384Pass665

def InwardFinite257to384Box666 : InwardFiniteBox := ⟨353,368,2774217370460225536,3458764513820540928,2368,3072⟩
def InwardFinite257to384Tree666 : InwardFiniteTree := (.splitN 360 (.splitQ 3287627727980462080 (.splitA 2688 (.splitQ 3026418949592973312 (.splitN 356 .leaf .leaf) (.splitN 356 .leaf .leaf)) (.splitQ 3026418949592973312 (.splitQ 2900318160026599424 .leaf .leaf) (.splitN 356 .leaf .leaf))) .skip) (.splitQ 3116490942140383232 (.splitA 2688 (.splitQ 2945354156300304384 .leaf (.splitN 364 .leaf .leaf)) (.splitQ 2945354156300304384 .leaf .leaf)) (.splitQ 3368692521273131008 (.splitA 2688 (.splitN 364 .leaf .leaf) (.splitN 364 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass666 : InwardFinite257to384Tree666.checkFold InwardFinite257to384Box666=true := by decide +kernel
theorem InwardFinite257to384Cert666 : InwardFinite257to384Box666.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree666 InwardFinite257to384Pass666

def InwardFinite257to384Box667 : InwardFiniteBox := ⟨353,368,2774217370460225536,3458764513820540928,3072,4736⟩
def InwardFinite257to384Tree667 : InwardFiniteTree := (.splitA 3712 (.splitQ 3116490942140383232 (.splitQ 2945354156300304384 (.splitA 3392 .leaf .leaf) (.splitN 360 .leaf .leaf)) (.splitQ 3368692521273131008 (.splitN 360 (.splitQ 3305642126489944064 (.splitQ 3251598930961498112 (.splitA 3392 .leaf .leaf) .skip) .skip) (.splitA 3392 .leaf .leaf)) .skip)) (.splitQ 3116490942140383232 (.splitQ 2945354156300304384 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf)) (.splitQ 3368692521273131008 (.splitA 4032 .leaf (.splitN 360 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass667 : InwardFinite257to384Tree667.checkFold InwardFinite257to384Box667=true := by decide +kernel
theorem InwardFinite257to384Cert667 : InwardFinite257to384Box667.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree667 InwardFinite257to384Pass667

end SharpKL
