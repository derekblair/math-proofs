import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box307 : InwardFiniteBox := ⟨313,316,1504202275541745664,3458764513820540928,656,1376⟩
def InwardFinite257to384Tree307 : InwardFiniteTree := (.splitQ 2963368554809786368 (.splitA 1088 (.splitN 314 (.splitQ 1864490245731385344 (.splitA 944 .leaf .leaf) (.splitA 752 .leaf (.splitQ 2134706223373615104 .leaf .leaf))) (.splitQ 1864490245731385344 (.splitA 944 .leaf .leaf) (.splitA 752 .leaf (.splitQ 2134706223373615104 .leaf .leaf)))) (.splitQ 2233785415175766016 (.splitQ 1864490245731385344 (.splitA 1216 (.splitQ 1684346260636565504 .leaf .leaf) (.splitQ 1684346260636565504 .leaf .leaf)) (.splitA 1216 (.splitN 314 .leaf .leaf) (.splitQ 2044634230826205184 .leaf .leaf))) (.splitN 314 (.splitQ 2413929400270585856 .leaf .leaf) (.splitQ 2413929400270585856 .leaf (.splitA 1280 .leaf .leaf))))) .skip)
theorem InwardFinite257to384Pass307 : InwardFinite257to384Tree307.checkFold InwardFinite257to384Box307=true := by decide +kernel
theorem InwardFinite257to384Cert307 : InwardFinite257to384Box307.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree307 InwardFinite257to384Pass307

def InwardFinite257to384Box309 : InwardFiniteBox := ⟨317,320,855683929200394240,3458764513820540928,496,656⟩
def InwardFinite257to384Tree309 : InwardFiniteTree := (.splitQ 2801238968224448512 (.splitQ 1342072688956407808 .leaf .leaf) .leaf)
theorem InwardFinite257to384Pass309 : InwardFinite257to384Tree309.checkFold InwardFinite257to384Box309=true := by decide +kernel
theorem InwardFinite257to384Cert309 : InwardFinite257to384Box309.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree309 InwardFinite257to384Pass309

def InwardFinite257to384Box311 : InwardFiniteBox := ⟨317,320,855683929200394240,1504202275541745664,656,1376⟩
def InwardFinite257to384Tree311 : InwardFiniteTree := (.splitA 928 (.splitQ 1179943102371069952 (.splitA 784 .leaf .leaf) (.splitA 784 .leaf .leaf)) (.splitA 1088 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 (.splitA 1216 .leaf .leaf) (.splitA 1216 .leaf .leaf))))
theorem InwardFinite257to384Pass311 : InwardFinite257to384Tree311.checkFold InwardFinite257to384Box311=true := by decide +kernel
theorem InwardFinite257to384Cert311 : InwardFinite257to384Box311.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree311 InwardFinite257to384Pass311

def InwardFinite257to384Box312 : InwardFiniteBox := ⟨317,320,1504202275541745664,3458764513820540928,656,1376⟩
def InwardFinite257to384Tree312 : InwardFiniteTree := (.splitQ 2963368554809786368 (.splitA 1088 (.splitQ 1864490245731385344 (.splitA 848 .leaf (.splitA 992 .leaf .leaf)) (.splitN 318 (.splitA 752 .leaf (.splitQ 2134706223373615104 .leaf .leaf)) (.splitA 752 .leaf (.splitQ 2134706223373615104 .leaf .leaf)))) (.splitQ 2233785415175766016 (.splitQ 1864490245731385344 (.splitA 1216 .leaf (.splitQ 1684346260636565504 .leaf .leaf)) (.splitA 1216 (.splitN 318 .leaf .leaf) (.splitQ 2044634230826205184 .leaf .leaf))) (.splitN 318 (.splitQ 2413929400270585856 .leaf (.splitA 1280 .leaf .leaf)) (.splitQ 2594073385365405696 (.splitA 1280 .leaf .leaf) .leaf)))) .skip)
theorem InwardFinite257to384Pass312 : InwardFinite257to384Tree312.checkFold InwardFinite257to384Box312=true := by decide +kernel
theorem InwardFinite257to384Cert312 : InwardFinite257to384Box312.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree312 InwardFinite257to384Pass312

def InwardFinite257to384Box314 : InwardFiniteBox := ⟨313,320,855683929200394240,2152720621883097088,1376,1888⟩
def InwardFinite257to384Tree314 : InwardFiniteTree := (.splitQ 1504202275541745664 (.splitQ 1179943102371069952 (.splitA 1632 .leaf .leaf) (.splitA 1632 (.splitQ 1342072688956407808 .leaf .leaf) .leaf)) (.splitA 1632 (.splitQ 1828461448712421376 (.splitN 316 (.splitQ 1666331862127083520 .leaf .leaf) (.splitQ 1666331862127083520 .leaf .leaf)) (.splitN 316 (.splitA 1504 (.splitQ 1990591035297759232 .leaf .leaf) .leaf) (.splitA 1504 .leaf .leaf))) (.splitQ 1828461448712421376 (.splitQ 1666331862127083520 .leaf .leaf) (.splitN 316 (.splitQ 1990591035297759232 .leaf .leaf) (.splitQ 1990591035297759232 .leaf .leaf)))))
theorem InwardFinite257to384Pass314 : InwardFinite257to384Tree314.checkFold InwardFinite257to384Box314=true := by decide +kernel
theorem InwardFinite257to384Cert314 : InwardFinite257to384Box314.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree314 InwardFinite257to384Pass314

def InwardFinite257to384Box317 : InwardFiniteBox := ⟨313,316,2152720621883097088,3125498141395124224,1376,1888⟩
def InwardFinite257to384Tree317 : InwardFiniteTree := (.splitQ 2882303761517117440 (.splitQ 2513008592072736768 (.splitA 1632 (.splitQ 2332864606977916928 (.splitA 1504 .leaf .leaf) (.splitN 314 .leaf .leaf)) (.splitQ 2332864606977916928 (.splitA 1760 .leaf .leaf) (.splitA 1760 .leaf .leaf))) (.splitA 1632 (.splitN 314 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf)) (.splitN 314 (.splitQ 2693152577167556608 .leaf .leaf) (.splitQ 2693152577167556608 .leaf .leaf)))) .skip)
theorem InwardFinite257to384Pass317 : InwardFinite257to384Tree317.checkFold InwardFinite257to384Box317=true := by decide +kernel
theorem InwardFinite257to384Cert317 : InwardFinite257to384Box317.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree317 InwardFinite257to384Pass317

def InwardFinite257to384Box318 : InwardFiniteBox := ⟨317,320,2152720621883097088,3125498141395124224,1376,1888⟩
def InwardFinite257to384Tree318 : InwardFiniteTree := (.splitA 1632 (.splitQ 2395915001761103872 (.splitA 1504 .leaf .leaf) (.splitQ 2936346957045563392 (.splitN 318 (.splitQ 2666130979403333632 (.splitA 1504 .leaf .leaf) .leaf) (.splitQ 2666130979403333632 (.splitA 1504 .leaf .leaf) .leaf)) .skip)) (.splitQ 2639109381639110656 (.splitQ 2395915001761103872 (.splitA 1760 .leaf .leaf) (.splitN 318 .leaf .leaf)) (.splitQ 2999397351828750336 (.splitQ 2909325359281340416 (.splitN 318 .leaf .leaf) .skip) .skip)))
theorem InwardFinite257to384Pass318 : InwardFinite257to384Tree318.checkFold InwardFinite257to384Box318=true := by decide +kernel
theorem InwardFinite257to384Cert318 : InwardFinite257to384Box318.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree318 InwardFinite257to384Pass318

def InwardFinite257to384Box319 : InwardFiniteBox := ⟨313,320,3125498141395124224,3458764513820540928,1376,1888⟩
def InwardFinite257to384Tree319 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass319 : InwardFinite257to384Tree319.checkFold InwardFinite257to384Box319=true := by decide +kernel
theorem InwardFinite257to384Cert319 : InwardFinite257to384Box319.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree319 InwardFinite257to384Pass319

def InwardFinite257to384Box322 : InwardFiniteBox := ⟨289,320,16,720575940379279360,1888,4736⟩
def InwardFinite257to384Tree322 : InwardFiniteTree := (.splitA 3072 (.splitQ 123145302310912 .leaf (.splitQ 207165582859042816 (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitQ 459367161991790592 (.splitA 2368 .leaf .leaf) (.splitA 2368 .leaf .leaf)))) (.splitQ 123145302310912 .leaf (.splitQ 207165582859042816 (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitQ 459367161991790592 (.splitQ 333266372425416704 .leaf .leaf) (.splitA 3712 .leaf .leaf)))))
theorem InwardFinite257to384Pass322 : InwardFinite257to384Tree322.checkFold InwardFinite257to384Box322=true := by decide +kernel
theorem InwardFinite257to384Cert322 : InwardFinite257to384Box322.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree322 InwardFinite257to384Pass322

def InwardFinite257to384Box327 : InwardFiniteBox := ⟨289,304,720575940379279360,1405123083739594752,1888,3072⟩
def InwardFinite257to384Tree327 : InwardFiniteTree := (.splitA 2368 (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf .leaf) (.splitQ 1233986297899515904 .leaf (.splitA 2048 .leaf .leaf))) (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf)))
theorem InwardFinite257to384Pass327 : InwardFinite257to384Tree327.checkFold InwardFinite257to384Box327=true := by decide +kernel
theorem InwardFinite257to384Cert327 : InwardFinite257to384Box327.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree327 InwardFinite257to384Pass327

def InwardFinite257to384Box328 : InwardFiniteBox := ⟨289,304,1405123083739594752,2089670227099910144,1888,3072⟩
def InwardFinite257to384Tree328 : InwardFiniteTree := (.splitA 2368 (.splitQ 1747396655419752448 (.splitN 296 (.splitA 2048 (.splitQ 1576259869579673600 .leaf .leaf) (.splitQ 1576259869579673600 .leaf .leaf)) (.splitA 2048 .leaf (.splitQ 1576259869579673600 .leaf .leaf))) (.splitN 296 (.splitA 2048 (.splitN 292 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 .leaf .leaf)) (.splitQ 1918533441259831296 (.splitA 2176 .leaf .leaf) (.splitN 292 .leaf .leaf))) (.splitA 2048 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 .leaf (.splitN 300 .leaf .leaf))))) (.splitQ 1747396655419752448 (.splitA 2688 (.splitQ 1576259869579673600 .leaf .leaf) (.splitQ 1576259869579673600 .leaf .leaf)) (.splitA 2688 (.splitN 296 (.splitQ 1918533441259831296 .leaf .leaf) (.splitQ 1918533441259831296 .leaf .leaf)) (.splitQ 1918533441259831296 .leaf (.splitN 296 .leaf .leaf)))))
theorem InwardFinite257to384Pass328 : InwardFinite257to384Tree328.checkFold InwardFinite257to384Box328=true := by decide +kernel
theorem InwardFinite257to384Cert328 : InwardFinite257to384Box328.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree328 InwardFinite257to384Pass328

end SharpKL
