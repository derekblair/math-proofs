import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box680 : InwardFiniteBox := ⟨321,384,1747396655419752448,2774217370460225536,7424,12032⟩
def InwardFinite257to384Tree680 : InwardFiniteTree := (.splitQ 2260807012939988992 (.splitQ 1999598234552500224 (.splitA 9216 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf)) (.splitA 9216 (.splitQ 2125699024118874112 .leaf .leaf) (.splitQ 2125699024118874112 .leaf (.splitA 10496 .leaf .leaf)))) (.splitQ 2513008592072736768 (.splitA 9216 (.splitQ 2386907802506362880 .leaf (.splitA 8064 .leaf .leaf)) (.splitQ 2386907802506362880 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf))) (.splitA 9216 (.splitQ 2639109381639110656 (.splitN 352 .leaf .leaf) (.splitN 352 .leaf .leaf)) (.splitQ 2639109381639110656 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf)))))
theorem InwardFinite257to384Pass680 : InwardFinite257to384Tree680.checkFold InwardFinite257to384Box680=true := by decide +kernel
theorem InwardFinite257to384Cert680 : InwardFinite257to384Box680.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree680 InwardFinite257to384Pass680

def InwardFinite257to384Box683 : InwardFiniteBox := ⟨321,352,2774217370460225536,3458764513820540928,4736,7424⟩
def InwardFinite257to384Tree683 : InwardFiniteTree := (.splitQ 3287627727980462080 (.splitN 336 (.splitQ 3152519739159347200 (.splitQ 3053440547357196288 (.splitA 6016 (.splitA 5376 (.splitQ 2909325359281340416 .leaf .leaf) (.splitQ 2909325359281340416 .leaf .leaf)) (.splitQ 2909325359281340416 .leaf .leaf)) .skip) .skip) (.splitA 6016 (.splitQ 3026418949592973312 (.splitA 5376 .leaf .leaf) (.splitQ 3215570133942534144 (.splitA 5376 .leaf .leaf) .skip)) (.splitQ 3026418949592973312 (.splitQ 2900318160026599424 .leaf .leaf) .leaf))) .skip)
theorem InwardFinite257to384Pass683 : InwardFinite257to384Tree683.checkFold InwardFinite257to384Box683=true := by decide +kernel
theorem InwardFinite257to384Cert683 : InwardFinite257to384Box683.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree683 InwardFinite257to384Pass683

def InwardFinite257to384Box684 : InwardFiniteBox := ⟨321,352,2774217370460225536,3458764513820540928,7424,12032⟩
def InwardFinite257to384Tree684 : InwardFiniteTree := (.splitQ 3287627727980462080 (.splitA 9216 (.splitQ 3026418949592973312 (.splitQ 2900318160026599424 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitN 328 .skip (.splitN 334 .skip .leaf))) (.splitQ 3026418949592973312 (.splitQ 2900318160026599424 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf)) (.splitN 328 .skip (.splitN 334 .skip (.splitQ 3215570133942534144 (.splitA 10496 .leaf .leaf) .skip))))) .skip)
theorem InwardFinite257to384Pass684 : InwardFinite257to384Tree684.checkFold InwardFinite257to384Box684=true := by decide +kernel
theorem InwardFinite257to384Cert684 : InwardFinite257to384Box684.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree684 InwardFinite257to384Pass684

def InwardFinite257to384Box686 : InwardFiniteBox := ⟨353,384,2774217370460225536,3458764513820540928,4736,7424⟩
def InwardFinite257to384Tree686 : InwardFiniteTree := (.splitQ 3116490942140383232 (.splitA 6016 (.splitQ 2945354156300304384 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf)) (.splitQ 2945354156300304384 .leaf (.splitA 6656 .leaf .leaf))) (.splitA 6016 (.splitN 368 (.splitQ 3368692521273131008 (.splitA 5376 .leaf .leaf) .skip) (.splitQ 3287627727980462080 .leaf (.splitA 5376 .leaf .leaf))) (.splitN 368 .leaf (.splitQ 3287627727980462080 .leaf .leaf))))
theorem InwardFinite257to384Pass686 : InwardFinite257to384Tree686.checkFold InwardFinite257to384Box686=true := by decide +kernel
theorem InwardFinite257to384Cert686 : InwardFinite257to384Box686.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree686 InwardFinite257to384Pass686

def InwardFinite257to384Box687 : InwardFiniteBox := ⟨353,384,2774217370460225536,3458764513820540928,7424,12032⟩
def InwardFinite257to384Tree687 : InwardFiniteTree := (.splitQ 3116490942140383232 (.splitA 9216 (.splitQ 2945354156300304384 .leaf (.splitA 8448 .leaf .leaf)) (.splitQ 2945354156300304384 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf))) (.splitA 9216 (.splitQ 3287627727980462080 (.splitA 8448 .leaf .leaf) (.splitN 360 .skip (.splitA 8448 .leaf .leaf))) (.splitQ 3287627727980462080 (.splitA 10496 .leaf .leaf) (.splitN 360 .skip (.splitA 10496 .leaf .leaf)))))
theorem InwardFinite257to384Pass687 : InwardFinite257to384Tree687.checkFold InwardFinite257to384Box687=true := by decide +kernel
theorem InwardFinite257to384Cert687 : InwardFinite257to384Box687.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree687 InwardFinite257to384Pass687

def InwardFinite257to384Box692 : InwardFiniteBox := ⟨257,320,16,327680,12032,39936⟩
def InwardFinite257to384Tree692 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass692 : InwardFinite257to384Tree692.checkFold InwardFinite257to384Box692=true := by decide +kernel
theorem InwardFinite257to384Cert692 : InwardFinite257to384Box692.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree692 InwardFinite257to384Pass692

def InwardFinite257to384Box694 : InwardFiniteBox := ⟨257,320,327680,520093696,12032,39936⟩
def InwardFinite257to384Tree694 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass694 : InwardFinite257to384Tree694.checkFold InwardFinite257to384Box694=true := by decide +kernel
theorem InwardFinite257to384Cert694 : InwardFinite257to384Box694.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree694 InwardFinite257to384Pass694

def InwardFinite257to384Box696 : InwardFiniteBox := ⟨257,320,520093696,8725724278030336,12032,39936⟩
def InwardFinite257to384Tree696 : InwardFiniteTree := (.splitA 22016 .leaf .leaf)
theorem InwardFinite257to384Pass696 : InwardFinite257to384Tree696.checkFold InwardFinite257to384Box696=true := by decide +kernel
theorem InwardFinite257to384Cert696 : InwardFinite257to384Box696.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree696 InwardFinite257to384Pass696

def InwardFinite257to384Box698 : InwardFiniteBox := ⟨257,320,8725724278030336,139611588448485376,12032,39936⟩
def InwardFinite257to384Tree698 : InwardFiniteTree := (.splitQ 69805794224242688 (.splitA 22016 (.splitQ 25895697857380352 .leaf (.splitA 15616 .leaf .leaf)) (.splitQ 25895697857380352 (.splitA 29184 .leaf .leaf) (.splitQ 42784196460019712 .leaf (.splitA 29184 .leaf .leaf)))) (.splitA 22016 (.splitA 15616 .leaf (.splitQ 103582791429521408 .leaf .leaf)) (.splitQ 103582791429521408 (.splitA 29184 .leaf .leaf) (.splitA 29184 .leaf .leaf))))
theorem InwardFinite257to384Pass698 : InwardFinite257to384Tree698.checkFold InwardFinite257to384Box698=true := by decide +kernel
theorem InwardFinite257to384Cert698 : InwardFinite257to384Box698.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree698 InwardFinite257to384Pass698

def InwardFinite257to384Box700 : InwardFiniteBox := ⟨257,320,139611588448485376,423338364972826624,12032,39936⟩
def InwardFinite257to384Tree700 : InwardFiniteTree := (.splitQ 279223176896970752 (.splitA 22016 (.splitQ 207165582859042816 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 207165582859042816 (.splitA 29184 .leaf (.splitQ 171136785840078848 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 243194379878006784 .leaf .leaf)))) (.splitA 22016 (.splitQ 351280770934898688 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 351280770934898688 (.splitA 29184 .leaf (.splitQ 315251973915934720 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 387309567953862656 .leaf .leaf)))))
theorem InwardFinite257to384Pass700 : InwardFinite257to384Tree700.checkFold InwardFinite257to384Box700=true := by decide +kernel
theorem InwardFinite257to384Cert700 : InwardFinite257to384Box700.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree700 InwardFinite257to384Pass700

def InwardFinite257to384Box701 : InwardFiniteBox := ⟨257,320,423338364972826624,720575940379279360,12032,39936⟩
def InwardFinite257to384Tree701 : InwardFiniteTree := (.splitA 22016 (.splitQ 567453553048682496 (.splitA 15616 (.splitQ 495395959010754560 .leaf .leaf) (.splitQ 495395959010754560 .leaf .leaf)) (.splitA 15616 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))) (.splitQ 567453553048682496 (.splitQ 495395959010754560 (.splitA 29184 .leaf .leaf) (.splitA 29184 .leaf .leaf)) (.splitA 29184 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf (.splitQ 675539944105574400 .leaf .leaf)))))
theorem InwardFinite257to384Pass701 : InwardFinite257to384Tree701.checkFold InwardFinite257to384Box701=true := by decide +kernel
theorem InwardFinite257to384Cert701 : InwardFinite257to384Box701.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree701 InwardFinite257to384Pass701

def InwardFinite257to384Box705 : InwardFiniteBox := ⟨257,320,720575940379279360,1062849512059437056,12032,39936⟩
def InwardFinite257to384Tree705 : InwardFiniteTree := (.splitA 22016 (.splitQ 891712726219358208 (.splitA 15616 (.splitQ 801640733671948288 .leaf .leaf) (.splitQ 801640733671948288 .leaf .leaf)) (.splitA 15616 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf (.splitA 18432 .leaf .leaf)))) (.splitQ 891712726219358208 (.splitA 29184 (.splitQ 801640733671948288 .leaf .leaf) (.splitQ 801640733671948288 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 846676729945653248 .leaf .leaf))) (.splitA 29184 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 (.splitA 35840 .leaf .leaf) (.splitQ 1017813515785732096 .leaf .leaf)))))
theorem InwardFinite257to384Pass705 : InwardFinite257to384Tree705.checkFold InwardFinite257to384Box705=true := by decide +kernel
theorem InwardFinite257to384Cert705 : InwardFinite257to384Box705.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree705 InwardFinite257to384Pass705

end SharpKL
