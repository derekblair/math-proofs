import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box349 : InwardFiniteBox := ⟨313,320,2089670227099910144,3116490942140383232,2368,3072⟩
def InwardFinite257to384Tree349 : InwardFiniteTree := (.splitQ 2603080584620146688 (.splitQ 2341871806232657920 (.splitA 2688 (.splitQ 2215771016666284032 .leaf .leaf) .leaf) (.splitA 2688 (.splitN 316 (.splitQ 2467972595799031808 .leaf .leaf) (.splitQ 2467972595799031808 .leaf .leaf)) (.splitQ 2467972595799031808 .leaf .leaf))) (.splitQ 2981382953319268352 (.splitA 2688 (.splitN 316 (.splitQ 2882303761517117440 (.splitQ 2738188573441261568 .leaf .leaf) .skip) (.splitQ 2792231768969707520 (.splitA 2496 .leaf .leaf) .leaf)) (.splitN 316 (.splitQ 2882303761517117440 (.splitQ 2738188573441261568 .leaf .leaf) .skip) (.splitQ 2792231768969707520 .leaf .leaf))) .skip))
theorem InwardFinite257to384Pass349 : InwardFinite257to384Tree349.checkFold InwardFinite257to384Box349=true := by decide +kernel
theorem InwardFinite257to384Cert349 : InwardFinite257to384Box349.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree349 InwardFinite257to384Pass349

def InwardFinite257to384Box350 : InwardFiniteBox := ⟨305,320,3116490942140383232,3458764513820540928,1888,3072⟩
def InwardFinite257to384Tree350 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass350 : InwardFinite257to384Tree350.checkFold InwardFinite257to384Box350=true := by decide +kernel
theorem InwardFinite257to384Cert350 : InwardFinite257to384Box350.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree350 InwardFinite257to384Pass350

def InwardFinite257to384Box352 : InwardFiniteBox := ⟨289,320,720575940379279360,2089670227099910144,3072,4736⟩
def InwardFinite257to384Tree352 : InwardFiniteTree := (.splitQ 1405123083739594752 (.splitQ 1062849512059437056 (.splitA 3712 .leaf (.splitQ 891712726219358208 .leaf .leaf)) (.splitA 3712 (.splitQ 1233986297899515904 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf))) (.splitA 3712 (.splitQ 1747396655419752448 (.splitQ 1576259869579673600 .leaf (.splitN 304 .leaf .leaf)) (.splitN 304 (.splitQ 1918533441259831296 .leaf (.splitA 3392 .leaf .leaf)) (.splitQ 1918533441259831296 .leaf .leaf))) (.splitQ 1747396655419752448 (.splitQ 1576259869579673600 .leaf (.splitA 4032 .leaf .leaf)) (.splitQ 1918533441259831296 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitN 304 .leaf .leaf))))))
theorem InwardFinite257to384Pass352 : InwardFinite257to384Tree352.checkFold InwardFinite257to384Box352=true := by decide +kernel
theorem InwardFinite257to384Cert352 : InwardFinite257to384Box352.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree352 InwardFinite257to384Pass352

def InwardFinite257to384Box355 : InwardFiniteBox := ⟨289,304,2089670227099910144,2774217370460225536,3072,4736⟩
def InwardFinite257to384Tree355 : InwardFiniteTree := (.splitA 3712 (.splitN 296 (.splitQ 2431943798780067840 (.splitQ 2260807012939988992 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf)) (.splitQ 2684145377912815616 (.splitN 292 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf)) .skip)) (.splitQ 2431943798780067840 (.splitQ 2260807012939988992 .leaf (.splitA 3392 .leaf .leaf)) (.splitQ 2603080584620146688 (.splitA 3392 (.splitN 300 .leaf .leaf) .leaf) (.splitN 300 .leaf (.splitA 3392 .leaf .leaf))))) (.splitQ 2431943798780067840 (.splitQ 2260807012939988992 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitN 296 .leaf .leaf))) (.splitN 296 (.splitQ 2684145377912815616 (.splitA 4032 (.splitQ 2558044588346441728 .leaf .leaf) (.splitQ 2558044588346441728 .leaf .leaf)) .skip) (.splitQ 2603080584620146688 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf)))))
theorem InwardFinite257to384Pass355 : InwardFinite257to384Tree355.checkFold InwardFinite257to384Box355=true := by decide +kernel
theorem InwardFinite257to384Cert355 : InwardFinite257to384Box355.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree355 InwardFinite257to384Pass355

def InwardFinite257to384Box356 : InwardFiniteBox := ⟨289,304,2774217370460225536,3458764513820540928,3072,4736⟩
def InwardFinite257to384Tree356 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass356 : InwardFinite257to384Tree356.checkFold InwardFinite257to384Box356=true := by decide +kernel
theorem InwardFinite257to384Cert356 : InwardFinite257to384Box356.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree356 InwardFinite257to384Pass356

def InwardFinite257to384Box359 : InwardFiniteBox := ⟨305,320,2089670227099910144,2603080584620146688,3072,4736⟩
def InwardFinite257to384Tree359 : InwardFiniteTree := (.splitA 3712 (.splitQ 2341871806232657920 (.splitA 3392 (.splitQ 2215771016666284032 .leaf .leaf) .leaf) (.splitN 312 (.splitA 3392 (.splitQ 2467972595799031808 .leaf .leaf) .leaf) (.splitA 3392 .leaf .leaf))) (.splitQ 2341871806232657920 (.splitA 4032 .leaf .leaf) (.splitA 4032 (.splitQ 2467972595799031808 .leaf .leaf) (.splitQ 2467972595799031808 .leaf .leaf))))
theorem InwardFinite257to384Pass359 : InwardFinite257to384Tree359.checkFold InwardFinite257to384Box359=true := by decide +kernel
theorem InwardFinite257to384Cert359 : InwardFinite257to384Box359.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree359 InwardFinite257to384Pass359

def InwardFinite257to384Box360 : InwardFiniteBox := ⟨305,320,2603080584620146688,3116490942140383232,3072,4736⟩
def InwardFinite257to384Tree360 : InwardFiniteTree := (.splitQ 2981382953319268352 (.splitA 3712 (.splitN 312 (.splitQ 2882303761517117440 (.splitN 308 (.splitQ 2810246167479189504 (.splitA 3392 .leaf .leaf) .skip) (.splitA 3392 .leaf .leaf)) .skip) (.splitA 3392 (.splitN 316 .leaf .leaf) (.splitQ 2792231768969707520 .leaf .leaf))) (.splitN 312 (.splitQ 2882303761517117440 (.splitA 4032 .leaf (.splitA 4352 .leaf .leaf)) .skip) (.splitA 4032 (.splitQ 2792231768969707520 .leaf .leaf) (.splitQ 2792231768969707520 .leaf .leaf)))) .skip)
theorem InwardFinite257to384Pass360 : InwardFinite257to384Tree360.checkFold InwardFinite257to384Box360=true := by decide +kernel
theorem InwardFinite257to384Cert360 : InwardFinite257to384Box360.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree360 InwardFinite257to384Pass360

def InwardFinite257to384Box361 : InwardFiniteBox := ⟨305,320,3116490942140383232,3458764513820540928,3072,4736⟩
def InwardFinite257to384Tree361 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass361 : InwardFinite257to384Tree361.checkFold InwardFinite257to384Box361=true := by decide +kernel
theorem InwardFinite257to384Cert361 : InwardFinite257to384Box361.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree361 InwardFinite257to384Pass361

def InwardFinite257to384Box363 : InwardFiniteBox := ⟨289,320,16,720575940379279360,4736,12032⟩
def InwardFinite257to384Tree363 : InwardFiniteTree := (.splitQ 327680 .leaf (.splitQ 1477743627730944 .leaf (.splitQ 333266372425416704 (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitA 7424 .leaf (.splitQ 15199648742375424 .leaf .leaf)) (.splitA 7424 .leaf (.splitQ 56294995342131200 .leaf .leaf))) (.splitA 7424 (.splitQ 189151184349560832 .leaf (.splitA 6016 .leaf .leaf)) (.splitQ 189151184349560832 (.splitA 9216 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf)))) (.splitA 7424 (.splitQ 522417556774977536 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 522417556774977536 (.splitQ 423338364972826624 .leaf (.splitA 9216 .leaf .leaf)) (.splitA 9216 .leaf (.splitQ 621496748577128448 .leaf .leaf)))))))
theorem InwardFinite257to384Pass363 : InwardFinite257to384Tree363.checkFold InwardFinite257to384Box363=true := by decide +kernel
theorem InwardFinite257to384Cert363 : InwardFinite257to384Box363.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree363 InwardFinite257to384Pass363

def InwardFinite257to384Box366 : InwardFiniteBox := ⟨289,320,720575940379279360,1405123083739594752,4736,12032⟩
def InwardFinite257to384Tree366 : InwardFiniteTree := (.splitQ 1062849512059437056 (.splitA 7424 (.splitQ 891712726219358208 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 891712726219358208 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf))) (.splitA 7424 (.splitA 6016 (.splitQ 1233986297899515904 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf)) (.splitQ 1233986297899515904 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf))))
theorem InwardFinite257to384Pass366 : InwardFinite257to384Tree366.checkFold InwardFinite257to384Box366=true := by decide +kernel
theorem InwardFinite257to384Cert366 : InwardFinite257to384Box366.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree366 InwardFinite257to384Pass366

def InwardFinite257to384Box367 : InwardFiniteBox := ⟨289,320,1405123083739594752,2089670227099910144,4736,12032⟩
def InwardFinite257to384Tree367 : InwardFiniteTree := (.splitA 7424 (.splitQ 1747396655419752448 (.splitA 6016 (.splitQ 1576259869579673600 .leaf .leaf) (.splitQ 1576259869579673600 .leaf .leaf)) (.splitA 6016 (.splitQ 1918533441259831296 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf)) (.splitQ 1918533441259831296 .leaf .leaf))) (.splitQ 1747396655419752448 (.splitQ 1576259869579673600 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf (.splitA 10496 .leaf .leaf))) (.splitA 9216 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf)))))
theorem InwardFinite257to384Pass367 : InwardFinite257to384Tree367.checkFold InwardFinite257to384Box367=true := by decide +kernel
theorem InwardFinite257to384Cert367 : InwardFinite257to384Box367.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree367 InwardFinite257to384Pass367

end SharpKL
