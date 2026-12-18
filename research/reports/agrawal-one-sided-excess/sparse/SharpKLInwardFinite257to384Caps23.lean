import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box643 : InwardFiniteBox := ⟨337,352,2774217370460225536,3458764513820540928,1888,2368⟩
def InwardFinite257to384Tree643 : InwardFiniteTree := (.splitQ 3287627727980462080 (.splitN 344 (.splitQ 3152519739159347200 (.splitN 340 (.splitA 2048 (.splitN 338 .leaf .leaf) (.splitA 2176 (.splitQ 2963368554809786368 .leaf .leaf) (.splitQ 2963368554809786368 .leaf .leaf))) (.splitA 2048 (.splitQ 2963368554809786368 .leaf .leaf) (.splitQ 2963368554809786368 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf)))) .skip) (.splitN 348 (.splitQ 3152519739159347200 (.splitA 2048 (.splitQ 2963368554809786368 .leaf .leaf) (.splitQ 2963368554809786368 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf))) .skip) (.splitA 2048 (.splitQ 3026418949592973312 .leaf .leaf) (.splitQ 3026418949592973312 (.splitA 2176 .leaf .leaf) (.splitQ 3215570133942534144 (.splitA 2176 .leaf .leaf) .skip))))) .skip)
theorem InwardFinite257to384Pass643 : InwardFinite257to384Tree643.checkFold InwardFinite257to384Box643=true := by decide +kernel
theorem InwardFinite257to384Cert643 : InwardFinite257to384Box643.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree643 InwardFinite257to384Pass643

def InwardFinite257to384Box645 : InwardFiniteBox := ⟨337,352,2089670227099910144,2774217370460225536,2368,3072⟩
def InwardFinite257to384Tree645 : InwardFiniteTree := (.splitQ 2431943798780067840 (.splitA 2688 (.splitQ 2260807012939988992 .leaf (.splitN 344 .leaf .leaf)) (.splitQ 2260807012939988992 .leaf .leaf)) (.splitA 2688 (.splitN 344 (.splitQ 2603080584620146688 .leaf (.splitN 340 .leaf .leaf)) (.splitQ 2603080584620146688 .leaf .leaf)) (.splitN 344 (.splitQ 2603080584620146688 .leaf .leaf) (.splitQ 2603080584620146688 .leaf .leaf))))
theorem InwardFinite257to384Pass645 : InwardFinite257to384Tree645.checkFold InwardFinite257to384Box645=true := by decide +kernel
theorem InwardFinite257to384Cert645 : InwardFinite257to384Box645.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree645 InwardFinite257to384Pass645

def InwardFinite257to384Box646 : InwardFiniteBox := ⟨337,352,2774217370460225536,3458764513820540928,2368,3072⟩
def InwardFinite257to384Tree646 : InwardFiniteTree := (.splitQ 3287627727980462080 (.splitN 344 (.splitQ 3152519739159347200 (.splitA 2688 (.splitN 340 (.splitQ 2963368554809786368 .leaf .leaf) (.splitQ 2963368554809786368 .leaf .leaf)) (.splitQ 2963368554809786368 (.splitN 340 .leaf .leaf) (.splitN 340 .leaf .leaf))) .skip) (.splitA 2688 (.splitQ 3026418949592973312 (.splitN 348 (.splitQ 2900318160026599424 .leaf .leaf) .leaf) (.splitQ 3215570133942534144 (.splitN 348 .leaf .leaf) .skip)) (.splitQ 3026418949592973312 (.splitQ 2900318160026599424 .leaf .leaf) (.splitQ 3215570133942534144 (.splitN 348 .leaf .leaf) .skip)))) .skip)
theorem InwardFinite257to384Pass646 : InwardFinite257to384Tree646.checkFold InwardFinite257to384Box646=true := by decide +kernel
theorem InwardFinite257to384Cert646 : InwardFinite257to384Box646.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree646 InwardFinite257to384Pass646

def InwardFinite257to384Box648 : InwardFiniteBox := ⟨321,352,720575940379279360,2089670227099910144,3072,4736⟩
def InwardFinite257to384Tree648 : InwardFiniteTree := (.splitQ 1405123083739594752 (.splitQ 1062849512059437056 (.splitQ 891712726219358208 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf)) (.splitA 3712 .leaf (.splitQ 1233986297899515904 .leaf .leaf))) (.splitQ 1747396655419752448 (.splitA 3712 (.splitQ 1576259869579673600 .leaf .leaf) (.splitQ 1576259869579673600 .leaf .leaf)) (.splitA 3712 (.splitQ 1918533441259831296 .leaf (.splitA 3392 .leaf .leaf)) (.splitQ 1918533441259831296 .leaf .leaf))))
theorem InwardFinite257to384Pass648 : InwardFinite257to384Tree648.checkFold InwardFinite257to384Box648=true := by decide +kernel
theorem InwardFinite257to384Cert648 : InwardFinite257to384Box648.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree648 InwardFinite257to384Pass648

def InwardFinite257to384Box650 : InwardFiniteBox := ⟨321,336,2089670227099910144,3458764513820540928,3072,4736⟩
def InwardFinite257to384Tree650 : InwardFiniteTree := (.splitQ 3116490942140383232 (.splitQ 2603080584620146688 (.splitA 3712 (.splitQ 2341871806232657920 (.splitA 3392 .leaf .leaf) (.splitA 3392 (.splitN 328 .leaf .leaf) .leaf)) (.splitQ 2341871806232657920 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitQ 2467972595799031808 .leaf .leaf)))) (.splitA 3712 (.splitN 328 (.splitQ 2981382953319268352 (.splitQ 2792231768969707520 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf)) .skip) (.splitQ 2855282163752894464 (.splitA 3392 .leaf .leaf) (.splitQ 3044433348102455296 (.splitA 3392 .leaf .leaf) .skip))) (.splitQ 2855282163752894464 (.splitA 4032 (.splitQ 2729181374186520576 .leaf .leaf) (.splitQ 2729181374186520576 .leaf .leaf)) (.splitQ 3044433348102455296 (.splitN 328 (.splitQ 2990390152574009344 (.splitA 4032 .leaf .leaf) .skip) (.splitA 4032 .leaf .leaf)) .skip)))) .skip)
theorem InwardFinite257to384Pass650 : InwardFinite257to384Tree650.checkFold InwardFinite257to384Box650=true := by decide +kernel
theorem InwardFinite257to384Cert650 : InwardFinite257to384Box650.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree650 InwardFinite257to384Pass650

def InwardFinite257to384Box651 : InwardFiniteBox := ⟨337,352,2089670227099910144,3458764513820540928,3072,4736⟩
def InwardFinite257to384Tree651 : InwardFiniteTree := (.splitQ 2774217370460225536 (.splitA 3712 (.splitQ 2431943798780067840 (.splitQ 2260807012939988992 .leaf .leaf) (.splitQ 2603080584620146688 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf))) (.splitQ 2431943798780067840 (.splitQ 2260807012939988992 .leaf .leaf) (.splitQ 2603080584620146688 .leaf (.splitA 4032 .leaf .leaf)))) (.splitQ 3287627727980462080 (.splitA 3712 (.splitN 344 (.splitQ 3152519739159347200 (.splitQ 2963368554809786368 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf)) .skip) (.splitQ 3026418949592973312 (.splitA 3392 .leaf .leaf) (.splitQ 3215570133942534144 (.splitA 3392 .leaf .leaf) .skip))) (.splitQ 3026418949592973312 (.splitA 4032 (.splitQ 2900318160026599424 .leaf .leaf) (.splitQ 2900318160026599424 .leaf .leaf)) (.splitQ 3215570133942534144 (.splitN 344 .leaf (.splitA 4032 .leaf .leaf)) .skip))) .skip))
theorem InwardFinite257to384Pass651 : InwardFinite257to384Tree651.checkFold InwardFinite257to384Box651=true := by decide +kernel
theorem InwardFinite257to384Cert651 : InwardFinite257to384Box651.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree651 InwardFinite257to384Pass651

def InwardFinite257to384Box653 : InwardFiniteBox := ⟨353,384,16,720575940379279360,1888,4736⟩
def InwardFinite257to384Tree653 : InwardFiniteTree := (.splitA 3072 (.splitQ 123145302310912 .leaf (.splitQ 207165582859042816 (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitQ 459367161991790592 (.splitA 2368 .leaf .leaf) (.splitA 2368 .leaf .leaf)))) (.splitQ 123145302310912 .leaf (.splitQ 207165582859042816 (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitQ 459367161991790592 (.splitQ 333266372425416704 .leaf .leaf) (.splitA 3712 .leaf .leaf)))))
theorem InwardFinite257to384Pass653 : InwardFinite257to384Tree653.checkFold InwardFinite257to384Box653=true := by decide +kernel
theorem InwardFinite257to384Cert653 : InwardFinite257to384Box653.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree653 InwardFinite257to384Pass653

def InwardFinite257to384Box657 : InwardFiniteBox := ⟨353,384,720575940379279360,1747396655419752448,1888,3072⟩
def InwardFinite257to384Tree657 : InwardFiniteTree := (.splitQ 1233986297899515904 (.splitA 2368 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitA 2368 (.splitQ 1486187877032263680 .leaf (.splitA 2048 .leaf .leaf)) (.splitQ 1486187877032263680 .leaf (.splitA 2688 .leaf .leaf))))
theorem InwardFinite257to384Pass657 : InwardFinite257to384Tree657.checkFold InwardFinite257to384Box657=true := by decide +kernel
theorem InwardFinite257to384Cert657 : InwardFinite257to384Box657.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree657 InwardFinite257to384Pass657

end SharpKL
