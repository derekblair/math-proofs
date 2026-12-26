import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box670 : InwardFiniteBox := ⟨369,384,2774217370460225536,3458764513820540928,1888,2368⟩
def InwardFinite257to384Tree670 : InwardFiniteTree := (.splitN 376 (.splitQ 3116490942140383232 (.splitA 2048 (.splitN 372 .leaf .leaf) (.splitQ 2945354156300304384 (.splitA 2176 .leaf .leaf) (.splitN 372 .leaf .leaf))) (.splitN 372 (.splitQ 3368692521273131008 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) .skip) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)))) (.splitQ 3116490942140383232 (.splitA 2048 (.splitQ 2945354156300304384 .leaf .leaf) (.splitQ 2945354156300304384 .leaf (.splitA 2176 .leaf .leaf))) (.splitN 380 (.splitA 2048 (.splitQ 3287627727980462080 .leaf .leaf) (.splitQ 3287627727980462080 .leaf .leaf)) (.splitA 2048 (.splitQ 3287627727980462080 .leaf .leaf) (.splitQ 3287627727980462080 .leaf .leaf)))))
theorem InwardFinite257to384Pass670 : InwardFinite257to384Tree670.checkFold InwardFinite257to384Box670=true := by decide +kernel
theorem InwardFinite257to384Cert670 : InwardFinite257to384Box670.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree670 InwardFinite257to384Pass670

def InwardFinite257to384Box671 : InwardFiniteBox := ⟨369,384,2774217370460225536,3458764513820540928,2368,3072⟩
def InwardFinite257to384Tree671 : InwardFiniteTree := (.splitN 376 (.splitQ 3116490942140383232 (.splitA 2688 (.splitQ 2945354156300304384 .leaf .leaf) (.splitQ 2945354156300304384 .leaf .leaf)) (.splitA 2688 (.splitN 372 .leaf .leaf) (.splitQ 3287627727980462080 .leaf .leaf))) (.splitQ 3116490942140383232 (.splitA 2688 (.splitQ 2945354156300304384 .leaf .leaf) (.splitQ 2945354156300304384 .leaf .leaf)) (.splitA 2688 (.splitQ 3287627727980462080 .leaf (.splitN 380 .leaf .leaf)) (.splitQ 3287627727980462080 .leaf .leaf))))
theorem InwardFinite257to384Pass671 : InwardFinite257to384Tree671.checkFold InwardFinite257to384Box671=true := by decide +kernel
theorem InwardFinite257to384Cert671 : InwardFinite257to384Box671.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree671 InwardFinite257to384Pass671

def InwardFinite257to384Box672 : InwardFiniteBox := ⟨369,384,2774217370460225536,3458764513820540928,3072,4736⟩
def InwardFinite257to384Tree672 : InwardFiniteTree := (.splitA 3712 (.splitQ 3116490942140383232 (.splitQ 2945354156300304384 .leaf (.splitA 3392 .leaf .leaf)) (.splitN 376 (.splitA 3392 .leaf .leaf) (.splitQ 3287627727980462080 .leaf .leaf))) (.splitQ 3116490942140383232 (.splitQ 2945354156300304384 .leaf (.splitA 4032 .leaf .leaf)) (.splitQ 3287627727980462080 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf))))
theorem InwardFinite257to384Pass672 : InwardFinite257to384Tree672.checkFold InwardFinite257to384Box672=true := by decide +kernel
theorem InwardFinite257to384Cert672 : InwardFinite257to384Box672.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree672 InwardFinite257to384Pass672

def InwardFinite257to384Box674 : InwardFiniteBox := ⟨321,384,16,720575940379279360,4736,12032⟩
def InwardFinite257to384Tree674 : InwardFiniteTree := (.splitQ 327680 .leaf (.splitQ 1477743627730944 .leaf (.splitQ 333266372425416704 (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitA 7424 .leaf (.splitQ 15199648742375424 .leaf .leaf)) (.splitA 7424 .leaf (.splitQ 56294995342131200 .leaf .leaf))) (.splitA 7424 (.splitQ 189151184349560832 .leaf (.splitA 6016 .leaf .leaf)) (.splitQ 189151184349560832 (.splitA 9216 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf)))) (.splitA 7424 (.splitQ 522417556774977536 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 522417556774977536 (.splitQ 423338364972826624 .leaf (.splitA 9216 .leaf .leaf)) (.splitA 9216 .leaf (.splitQ 621496748577128448 .leaf .leaf)))))))
theorem InwardFinite257to384Pass674 : InwardFinite257to384Tree674.checkFold InwardFinite257to384Box674=true := by decide +kernel
theorem InwardFinite257to384Cert674 : InwardFinite257to384Box674.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree674 InwardFinite257to384Pass674

def InwardFinite257to384Box677 : InwardFiniteBox := ⟨321,384,720575940379279360,1747396655419752448,4736,12032⟩
def InwardFinite257to384Tree677 : InwardFiniteTree := (.splitQ 1233986297899515904 (.splitA 7424 (.splitQ 972777519512027136 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 972777519512027136 (.splitQ 846676729945653248 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf)) (.splitA 9216 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf .leaf)))) (.splitA 7424 (.splitQ 1486187877032263680 (.splitA 6016 (.splitQ 1360087087465889792 .leaf .leaf) .leaf) (.splitA 6016 (.splitQ 1612288666598637568 .leaf .leaf) (.splitQ 1612288666598637568 .leaf .leaf))) (.splitQ 1486187877032263680 (.splitA 9216 (.splitQ 1360087087465889792 .leaf .leaf) (.splitQ 1360087087465889792 .leaf .leaf)) (.splitA 9216 (.splitQ 1612288666598637568 .leaf .leaf) (.splitQ 1612288666598637568 .leaf .leaf)))))
theorem InwardFinite257to384Pass677 : InwardFinite257to384Tree677.checkFold InwardFinite257to384Box677=true := by decide +kernel
theorem InwardFinite257to384Cert677 : InwardFinite257to384Box677.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree677 InwardFinite257to384Pass677

def InwardFinite257to384Box679 : InwardFiniteBox := ⟨321,384,1747396655419752448,2774217370460225536,4736,7424⟩
def InwardFinite257to384Tree679 : InwardFiniteTree := (.splitQ 2260807012939988992 (.splitA 6016 (.splitQ 1999598234552500224 (.splitQ 1873497444986126336 .leaf .leaf) (.splitA 5376 (.splitQ 2125699024118874112 .leaf .leaf) (.splitQ 2125699024118874112 .leaf .leaf))) (.splitQ 1999598234552500224 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 2125699024118874112 .leaf .leaf))) (.splitA 6016 (.splitQ 2513008592072736768 (.splitN 352 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf)) (.splitN 352 (.splitA 5376 (.splitQ 2639109381639110656 .leaf .leaf) (.splitQ 2639109381639110656 .leaf .leaf)) (.splitA 5376 .leaf .leaf))) (.splitQ 2513008592072736768 (.splitQ 2386907802506362880 (.splitA 6656 .leaf .leaf) (.splitN 352 .leaf .leaf)) (.splitN 352 (.splitQ 2639109381639110656 .leaf (.splitA 6656 .leaf .leaf)) (.splitQ 2639109381639110656 .leaf .leaf)))))
theorem InwardFinite257to384Pass679 : InwardFinite257to384Tree679.checkFold InwardFinite257to384Box679=true := by decide +kernel
theorem InwardFinite257to384Cert679 : InwardFinite257to384Box679.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree679 InwardFinite257to384Pass679

end SharpKL
