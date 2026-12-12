import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box620 : InwardFiniteBox := ⟨377,384,2585066186110664704,3458764513820540928,1536,1888⟩
def InwardFinite257to384Tree620 : InwardFiniteTree := (.splitQ 3017411750338232320 (.splitA 1696 (.splitN 380 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitQ 2801238968224448512 .leaf (.splitN 380 .leaf .leaf))) (.splitN 380 (.splitA 1696 (.splitQ 3233584532452016128 .leaf .leaf) (.splitQ 3233584532452016128 .leaf .leaf)) (.splitA 1696 (.splitQ 3233584532452016128 .leaf (.splitN 382 .leaf .leaf)) (.splitQ 3233584532452016128 .leaf (.splitN 382 .leaf .leaf)))))
theorem InwardFinite257to384Pass620 : InwardFinite257to384Tree620.checkFold InwardFinite257to384Box620=true := by decide +kernel
theorem InwardFinite257to384Cert620 : InwardFinite257to384Box620.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree620 InwardFinite257to384Pass620

def InwardFinite257to384Box624 : InwardFiniteBox := ⟨321,352,16,720575940379279360,1888,4736⟩
def InwardFinite257to384Tree624 : InwardFiniteTree := (.splitA 3072 (.splitQ 123145302310912 .leaf (.splitQ 207165582859042816 (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitQ 459367161991790592 (.splitA 2368 .leaf .leaf) (.splitA 2368 .leaf .leaf)))) (.splitQ 123145302310912 .leaf (.splitQ 207165582859042816 (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitQ 459367161991790592 (.splitQ 333266372425416704 .leaf .leaf) (.splitA 3712 .leaf .leaf)))))
theorem InwardFinite257to384Pass624 : InwardFinite257to384Tree624.checkFold InwardFinite257to384Box624=true := by decide +kernel
theorem InwardFinite257to384Cert624 : InwardFinite257to384Box624.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree624 InwardFinite257to384Pass624

def InwardFinite257to384Box628 : InwardFiniteBox := ⟨321,352,720575940379279360,1405123083739594752,1888,3072⟩
def InwardFinite257to384Tree628 : InwardFiniteTree := (.splitA 2368 (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf)) (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf)))
theorem InwardFinite257to384Pass628 : InwardFinite257to384Tree628.checkFold InwardFinite257to384Box628=true := by decide +kernel
theorem InwardFinite257to384Cert628 : InwardFinite257to384Box628.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree628 InwardFinite257to384Pass628

def InwardFinite257to384Box629 : InwardFiniteBox := ⟨321,352,1405123083739594752,2089670227099910144,1888,3072⟩
def InwardFinite257to384Tree629 : InwardFiniteTree := (.splitA 2368 (.splitN 336 (.splitQ 1747396655419752448 (.splitA 2048 .leaf (.splitQ 1576259869579673600 .leaf .leaf)) (.splitA 2048 (.splitN 328 .leaf .leaf) (.splitN 328 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 .leaf .leaf)))) (.splitQ 1747396655419752448 (.splitA 2048 .leaf .leaf) (.splitA 2048 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 .leaf .leaf)))) (.splitQ 1747396655419752448 (.splitA 2688 (.splitQ 1576259869579673600 .leaf .leaf) (.splitQ 1576259869579673600 .leaf .leaf)) (.splitN 336 (.splitA 2688 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 .leaf .leaf)) (.splitA 2688 .leaf .leaf))))
theorem InwardFinite257to384Pass629 : InwardFinite257to384Tree629.checkFold InwardFinite257to384Box629=true := by decide +kernel
theorem InwardFinite257to384Cert629 : InwardFinite257to384Box629.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree629 InwardFinite257to384Pass629

def InwardFinite257to384Box634 : InwardFiniteBox := ⟨321,328,2089670227099910144,3116490942140383232,1888,2368⟩
def InwardFinite257to384Tree634 : InwardFiniteTree := (.splitQ 2603080584620146688 (.splitQ 2341871806232657920 (.splitA 2048 (.splitN 324 .leaf .leaf) (.splitA 2176 .leaf .leaf)) (.splitA 2048 (.splitN 324 .leaf .leaf) (.splitN 324 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf)))) (.splitQ 2981382953319268352 (.splitN 324 (.splitA 2176 (.splitQ 2792231768969707520 (.splitN 322 .leaf .leaf) (.splitQ 2927339757790822400 (.splitN 322 .leaf .leaf) .skip)) (.splitQ 2792231768969707520 .leaf .leaf)) (.splitA 2176 (.splitQ 2792231768969707520 (.splitA 2048 .leaf .leaf) (.splitN 326 .leaf .leaf)) (.splitQ 2792231768969707520 .leaf .leaf))) .skip))
theorem InwardFinite257to384Pass634 : InwardFinite257to384Tree634.checkFold InwardFinite257to384Box634=true := by decide +kernel
theorem InwardFinite257to384Cert634 : InwardFinite257to384Box634.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree634 InwardFinite257to384Pass634

def InwardFinite257to384Box635 : InwardFiniteBox := ⟨321,328,2089670227099910144,3116490942140383232,2368,3072⟩
def InwardFinite257to384Tree635 : InwardFiniteTree := (.splitQ 2603080584620146688 (.splitQ 2341871806232657920 (.splitA 2688 .leaf .leaf) (.splitA 2688 (.splitN 324 .leaf .leaf) (.splitQ 2467972595799031808 .leaf .leaf))) (.splitQ 2981382953319268352 (.splitA 2688 (.splitN 324 (.splitQ 2792231768969707520 .leaf .leaf) (.splitQ 2792231768969707520 .leaf .leaf)) (.splitQ 2792231768969707520 (.splitN 324 .leaf .leaf) (.splitN 324 .leaf .leaf))) .skip))
theorem InwardFinite257to384Pass635 : InwardFinite257to384Tree635.checkFold InwardFinite257to384Box635=true := by decide +kernel
theorem InwardFinite257to384Cert635 : InwardFinite257to384Box635.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree635 InwardFinite257to384Pass635

def InwardFinite257to384Box637 : InwardFiniteBox := ⟨329,336,2089670227099910144,3116490942140383232,1888,2368⟩
def InwardFinite257to384Tree637 : InwardFiniteTree := (.splitQ 2603080584620146688 (.splitQ 2341871806232657920 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) (.splitA 2048 (.splitN 332 .leaf .leaf) (.splitN 332 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf)))) (.splitN 332 (.splitA 2176 (.splitQ 2855282163752894464 (.splitQ 2729181374186520576 .leaf (.splitN 330 .leaf .leaf)) (.splitQ 3044433348102455296 (.splitN 330 .leaf .leaf) .skip)) (.splitQ 2855282163752894464 .leaf .leaf)) (.splitQ 2855282163752894464 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) (.splitQ 3044433348102455296 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) .skip))))
theorem InwardFinite257to384Pass637 : InwardFinite257to384Tree637.checkFold InwardFinite257to384Box637=true := by decide +kernel
theorem InwardFinite257to384Cert637 : InwardFinite257to384Box637.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree637 InwardFinite257to384Pass637

def InwardFinite257to384Box638 : InwardFiniteBox := ⟨329,336,2089670227099910144,3116490942140383232,2368,3072⟩
def InwardFinite257to384Tree638 : InwardFiniteTree := (.splitQ 2603080584620146688 (.splitQ 2341871806232657920 (.splitA 2688 .leaf .leaf) (.splitA 2688 (.splitQ 2467972595799031808 .leaf .leaf) .leaf)) (.splitA 2688 (.splitQ 2855282163752894464 (.splitN 332 (.splitQ 2729181374186520576 .leaf .leaf) (.splitQ 2729181374186520576 .leaf .leaf)) (.splitQ 3044433348102455296 (.splitN 332 .leaf .leaf) .skip)) (.splitQ 2855282163752894464 (.splitQ 2729181374186520576 .leaf .leaf) (.splitQ 3044433348102455296 (.splitN 332 .leaf .leaf) .skip))))
theorem InwardFinite257to384Pass638 : InwardFinite257to384Tree638.checkFold InwardFinite257to384Box638=true := by decide +kernel
theorem InwardFinite257to384Cert638 : InwardFinite257to384Box638.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree638 InwardFinite257to384Pass638

def InwardFinite257to384Box639 : InwardFiniteBox := ⟨321,336,3116490942140383232,3458764513820540928,1888,3072⟩
def InwardFinite257to384Tree639 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass639 : InwardFinite257to384Tree639.checkFold InwardFinite257to384Box639=true := by decide +kernel
theorem InwardFinite257to384Cert639 : InwardFinite257to384Box639.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree639 InwardFinite257to384Pass639

def InwardFinite257to384Box642 : InwardFiniteBox := ⟨337,352,2089670227099910144,2774217370460225536,1888,2368⟩
def InwardFinite257to384Tree642 : InwardFiniteTree := (.splitN 344 (.splitQ 2431943798780067840 (.splitA 2048 (.splitQ 2260807012939988992 .leaf .leaf) (.splitQ 2260807012939988992 .leaf .leaf)) (.splitA 2048 (.splitN 340 (.splitQ 2603080584620146688 .leaf .leaf) (.splitQ 2603080584620146688 .leaf .leaf)) (.splitQ 2603080584620146688 (.splitA 2176 .leaf .leaf) (.splitN 340 .leaf .leaf)))) (.splitQ 2431943798780067840 (.splitA 2048 (.splitQ 2260807012939988992 .leaf .leaf) (.splitQ 2260807012939988992 .leaf .leaf)) (.splitA 2048 (.splitN 348 .leaf .leaf) (.splitQ 2603080584620146688 .leaf (.splitN 348 .leaf .leaf)))))
theorem InwardFinite257to384Pass642 : InwardFinite257to384Tree642.checkFold InwardFinite257to384Box642=true := by decide +kernel
theorem InwardFinite257to384Cert642 : InwardFinite257to384Box642.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree642 InwardFinite257to384Pass642

end SharpKL
