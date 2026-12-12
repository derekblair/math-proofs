import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box332 : InwardFiniteBox := ⟨289,296,2089670227099910144,2774217370460225536,1888,2368⟩
def InwardFinite257to384Tree332 : InwardFiniteTree := (.splitN 292 (.splitQ 2431943798780067840 (.splitA 2176 (.splitQ 2260807012939988992 (.splitA 2048 .leaf .leaf) (.splitN 290 .leaf .leaf)) (.splitQ 2260807012939988992 .leaf .leaf)) (.splitQ 2684145377912815616 (.splitA 2176 (.splitN 290 .leaf .leaf) (.splitN 290 .leaf .leaf)) .skip)) (.splitQ 2431943798780067840 (.splitA 2048 (.splitQ 2260807012939988992 .leaf .leaf) (.splitQ 2260807012939988992 .leaf (.splitA 2176 .leaf .leaf))) (.splitQ 2684145377912815616 (.splitA 2176 (.splitN 294 (.splitA 2048 .leaf .leaf) (.splitQ 2558044588346441728 .leaf .leaf)) (.splitN 294 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass332 : InwardFinite257to384Tree332.checkFold InwardFinite257to384Box332=true := by decide +kernel
theorem InwardFinite257to384Cert332 : InwardFinite257to384Box332.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree332 InwardFinite257to384Pass332

def InwardFinite257to384Box333 : InwardFiniteBox := ⟨289,296,2089670227099910144,2774217370460225536,2368,3072⟩
def InwardFinite257to384Tree333 : InwardFiniteTree := (.splitQ 2431943798780067840 (.splitA 2688 (.splitN 292 (.splitQ 2260807012939988992 .leaf (.splitA 2496 .leaf .leaf)) (.splitQ 2260807012939988992 .leaf .leaf)) (.splitQ 2260807012939988992 (.splitN 292 .leaf .leaf) (.splitN 292 .leaf .leaf))) (.splitQ 2684145377912815616 (.splitN 292 (.splitA 2688 (.splitN 290 .leaf .leaf) (.splitA 2880 .leaf .leaf)) (.splitA 2688 (.splitQ 2558044588346441728 .leaf (.splitN 294 .leaf .leaf)) (.splitQ 2558044588346441728 .leaf .leaf))) .skip))
theorem InwardFinite257to384Pass333 : InwardFinite257to384Tree333.checkFold InwardFinite257to384Box333=true := by decide +kernel
theorem InwardFinite257to384Cert333 : InwardFinite257to384Box333.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree333 InwardFinite257to384Pass333

def InwardFinite257to384Box335 : InwardFiniteBox := ⟨297,304,2089670227099910144,2774217370460225536,1888,2368⟩
def InwardFinite257to384Tree335 : InwardFiniteTree := (.splitQ 2431943798780067840 (.splitN 300 (.splitA 2048 (.splitQ 2260807012939988992 .leaf .leaf) (.splitQ 2260807012939988992 .leaf (.splitA 2176 .leaf .leaf))) (.splitA 2048 (.splitQ 2260807012939988992 .leaf .leaf) (.splitQ 2260807012939988992 .leaf (.splitA 2176 .leaf .leaf)))) (.splitN 300 (.splitA 2176 (.splitN 298 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf .leaf)) (.splitN 298 .leaf .leaf)) (.splitA 2176 (.splitN 302 (.splitQ 2603080584620146688 .leaf .leaf) (.splitQ 2603080584620146688 .leaf .leaf)) (.splitQ 2603080584620146688 .leaf .leaf))))
theorem InwardFinite257to384Pass335 : InwardFinite257to384Tree335.checkFold InwardFinite257to384Box335=true := by decide +kernel
theorem InwardFinite257to384Cert335 : InwardFinite257to384Box335.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree335 InwardFinite257to384Pass335

def InwardFinite257to384Box336 : InwardFiniteBox := ⟨297,304,2089670227099910144,2774217370460225536,2368,3072⟩
def InwardFinite257to384Tree336 : InwardFiniteTree := (.splitQ 2431943798780067840 (.splitA 2688 (.splitQ 2260807012939988992 (.splitN 300 .leaf .leaf) (.splitN 300 .leaf .leaf)) (.splitQ 2260807012939988992 .leaf (.splitN 300 .leaf .leaf))) (.splitN 300 (.splitA 2688 (.splitQ 2603080584620146688 (.splitA 2496 .leaf .leaf) .leaf) (.splitQ 2603080584620146688 .leaf .leaf)) (.splitA 2688 (.splitQ 2603080584620146688 (.splitA 2496 .leaf .leaf) (.splitN 302 .leaf .leaf)) (.splitQ 2603080584620146688 .leaf .leaf))))
theorem InwardFinite257to384Pass336 : InwardFinite257to384Tree336.checkFold InwardFinite257to384Box336=true := by decide +kernel
theorem InwardFinite257to384Cert336 : InwardFinite257to384Box336.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree336 InwardFinite257to384Pass336

def InwardFinite257to384Box337 : InwardFiniteBox := ⟨289,304,2774217370460225536,3458764513820540928,1888,3072⟩
def InwardFinite257to384Tree337 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass337 : InwardFinite257to384Tree337.checkFold InwardFinite257to384Box337=true := by decide +kernel
theorem InwardFinite257to384Cert337 : InwardFinite257to384Box337.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree337 InwardFinite257to384Pass337

def InwardFinite257to384Box339 : InwardFiniteBox := ⟨305,320,720575940379279360,2089670227099910144,1888,3072⟩
def InwardFinite257to384Tree339 : InwardFiniteTree := (.splitQ 1405123083739594752 (.splitA 2368 (.splitQ 1062849512059437056 .leaf (.splitQ 1233986297899515904 .leaf .leaf)) (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf))) (.splitA 2368 (.splitQ 1747396655419752448 (.splitA 2048 (.splitQ 1576259869579673600 .leaf .leaf) (.splitQ 1576259869579673600 .leaf .leaf)) (.splitN 312 (.splitA 2048 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 .leaf .leaf)) (.splitA 2048 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 .leaf .leaf)))) (.splitQ 1747396655419752448 (.splitA 2688 (.splitQ 1576259869579673600 .leaf .leaf) .leaf) (.splitA 2688 (.splitQ 1918533441259831296 .leaf (.splitN 312 .leaf .leaf)) (.splitQ 1918533441259831296 .leaf .leaf)))))
theorem InwardFinite257to384Pass339 : InwardFinite257to384Tree339.checkFold InwardFinite257to384Box339=true := by decide +kernel
theorem InwardFinite257to384Cert339 : InwardFinite257to384Box339.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree339 InwardFinite257to384Pass339

def InwardFinite257to384Box344 : InwardFiniteBox := ⟨305,312,2089670227099910144,2855282163752894464,1888,2368⟩
def InwardFinite257to384Tree344 : InwardFiniteTree := (.splitQ 2467972595799031808 (.splitN 308 (.splitQ 2278821411449470976 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf))) (.splitQ 2278821411449470976 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)))) (.splitN 308 (.splitA 2176 (.splitN 306 (.splitQ 2657123780148592640 .leaf .leaf) (.splitQ 2657123780148592640 .leaf .leaf)) (.splitQ 2657123780148592640 .leaf .leaf)) (.splitA 2176 (.splitQ 2657123780148592640 (.splitN 310 .leaf .leaf) (.splitN 310 .leaf .leaf)) (.splitQ 2657123780148592640 .leaf .leaf))))
theorem InwardFinite257to384Pass344 : InwardFinite257to384Tree344.checkFold InwardFinite257to384Box344=true := by decide +kernel
theorem InwardFinite257to384Cert344 : InwardFinite257to384Box344.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree344 InwardFinite257to384Pass344

def InwardFinite257to384Box345 : InwardFiniteBox := ⟨305,312,2089670227099910144,2855282163752894464,2368,3072⟩
def InwardFinite257to384Tree345 : InwardFiniteTree := (.splitQ 2467972595799031808 (.splitA 2688 (.splitQ 2278821411449470976 .leaf (.splitN 308 .leaf .leaf)) (.splitQ 2278821411449470976 .leaf (.splitN 308 .leaf .leaf))) (.splitA 2688 (.splitN 308 (.splitQ 2657123780148592640 (.splitA 2496 .leaf .leaf) .leaf) (.splitQ 2657123780148592640 .leaf (.splitN 310 .leaf .leaf))) (.splitN 308 (.splitQ 2657123780148592640 .leaf .leaf) (.splitQ 2657123780148592640 .leaf .leaf))))
theorem InwardFinite257to384Pass345 : InwardFinite257to384Tree345.checkFold InwardFinite257to384Box345=true := by decide +kernel
theorem InwardFinite257to384Cert345 : InwardFinite257to384Box345.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree345 InwardFinite257to384Pass345

def InwardFinite257to384Box346 : InwardFiniteBox := ⟨305,312,2855282163752894464,3116490942140383232,1888,3072⟩
def InwardFinite257to384Tree346 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass346 : InwardFinite257to384Tree346.checkFold InwardFinite257to384Box346=true := by decide +kernel
theorem InwardFinite257to384Cert346 : InwardFinite257to384Box346.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree346 InwardFinite257to384Pass346

def InwardFinite257to384Box348 : InwardFiniteBox := ⟨313,320,2089670227099910144,3116490942140383232,1888,2368⟩
def InwardFinite257to384Tree348 : InwardFiniteTree := (.splitQ 2603080584620146688 (.splitQ 2341871806232657920 (.splitA 2048 (.splitN 316 .leaf .leaf) (.splitN 316 (.splitQ 2215771016666284032 .leaf .leaf) .leaf)) (.splitN 316 (.splitA 2048 (.splitQ 2467972595799031808 .leaf .leaf) (.splitA 2176 .leaf .leaf)) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)))) (.splitQ 2981382953319268352 (.splitN 316 (.splitQ 2882303761517117440 (.splitA 2176 (.splitN 314 (.splitA 2048 .leaf .leaf) (.splitQ 2738188573441261568 .leaf .leaf)) (.splitQ 2738188573441261568 .leaf .leaf)) .skip) (.splitA 2176 (.splitN 318 (.splitQ 2882303761517117440 (.splitQ 2738188573441261568 .leaf .leaf) .skip) (.splitA 2048 .leaf .leaf)) (.splitQ 2792231768969707520 .leaf .leaf))) .skip))
theorem InwardFinite257to384Pass348 : InwardFinite257to384Tree348.checkFold InwardFinite257to384Box348=true := by decide +kernel
theorem InwardFinite257to384Cert348 : InwardFinite257to384Box348.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree348 InwardFinite257to384Pass348

end SharpKL
