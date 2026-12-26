import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box525 : InwardFiniteBox := ⟨353,360,1720375057655529472,2585066186110664704,1216,1888⟩
def InwardFinite257to384Tree525 : InwardFiniteTree := (.splitA 1536 (.splitQ 2152720621883097088 (.splitA 1376 (.splitQ 1936547839769313280 .leaf (.splitN 356 .leaf .leaf)) (.splitQ 1936547839769313280 .leaf .leaf)) (.splitN 356 (.splitA 1376 (.splitQ 2368893403996880896 .leaf .leaf) (.splitQ 2368893403996880896 .leaf .leaf)) (.splitA 1376 (.splitQ 2368893403996880896 .leaf .leaf) (.splitQ 2368893403996880896 .leaf .leaf)))) (.splitQ 2152720621883097088 (.splitQ 1936547839769313280 .leaf (.splitA 1696 .leaf .leaf)) (.splitA 1696 (.splitQ 2368893403996880896 .leaf (.splitN 356 .leaf .leaf)) (.splitQ 2368893403996880896 .leaf (.splitN 356 .leaf .leaf)))))
theorem InwardFinite257to384Pass525 : InwardFinite257to384Tree525.checkFold InwardFinite257to384Box525=true := by decide +kernel
theorem InwardFinite257to384Cert525 : InwardFinite257to384Box525.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree525 InwardFinite257to384Pass525

def InwardFinite257to384Box527 : InwardFiniteBox := ⟨353,360,2585066186110664704,3458764513820540928,1216,1536⟩
def InwardFinite257to384Tree527 : InwardFiniteTree := (.splitN 356 (.splitQ 3233584532452016128 (.splitQ 2909325359281340416 (.splitA 1376 (.splitN 354 .leaf .leaf) (.splitN 354 .leaf .leaf)) (.splitA 1376 (.splitN 354 .leaf .leaf) (.splitN 354 .leaf .leaf))) .skip) (.splitQ 2801238968224448512 (.splitA 1376 .leaf .leaf) (.splitQ 3287627727980462080 (.splitA 1376 (.splitN 358 .leaf .leaf) (.splitQ 3044433348102455296 (.splitN 358 .leaf .leaf) (.splitN 358 .leaf .leaf))) .skip)))
theorem InwardFinite257to384Pass527 : InwardFinite257to384Tree527.checkFold InwardFinite257to384Box527=true := by decide +kernel
theorem InwardFinite257to384Cert527 : InwardFinite257to384Box527.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree527 InwardFinite257to384Pass527

def InwardFinite257to384Box528 : InwardFiniteBox := ⟨353,360,2585066186110664704,3458764513820540928,1536,1888⟩
def InwardFinite257to384Tree528 : InwardFiniteTree := (.splitN 356 (.splitQ 3233584532452016128 (.splitQ 2909325359281340416 (.splitA 1696 (.splitQ 2747195772696002560 .leaf .leaf) (.splitQ 2747195772696002560 .leaf .leaf)) (.splitA 1696 (.splitN 354 .leaf .leaf) (.splitN 354 .leaf .leaf))) .skip) (.splitQ 3017411750338232320 (.splitA 1696 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitQ 3341670923508908032 (.splitQ 3260606130216239104 (.splitA 1696 (.splitN 358 .leaf .leaf) (.splitN 358 .leaf .leaf)) .skip) .skip)))
theorem InwardFinite257to384Pass528 : InwardFinite257to384Tree528.checkFold InwardFinite257to384Box528=true := by decide +kernel
theorem InwardFinite257to384Cert528 : InwardFinite257to384Box528.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree528 InwardFinite257to384Pass528

def InwardFinite257to384Box530 : InwardFiniteBox := ⟨361,368,272678883688448,3458764513820540928,192,336⟩
def InwardFinite257to384Tree530 : InwardFiniteTree := (.splitQ 69805794224242688 (.splitA 244 .leaf .leaf) (.splitQ 2585066186110664704 (.splitN 364 .leaf .leaf) .leaf))
theorem InwardFinite257to384Pass530 : InwardFinite257to384Tree530.checkFold InwardFinite257to384Box530=true := by decide +kernel
theorem InwardFinite257to384Cert530 : InwardFinite257to384Box530.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree530 InwardFinite257to384Pass530

def InwardFinite257to384Box532 : InwardFiniteBox := ⟨361,368,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree532 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass532 : InwardFinite257to384Tree532.checkFold InwardFinite257to384Box532=true := by decide +kernel
theorem InwardFinite257to384Cert532 : InwardFinite257to384Box532.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree532 InwardFinite257to384Pass532

def InwardFinite257to384Box535 : InwardFiniteBox := ⟨361,368,69805794224242688,855683929200394240,336,1216⟩
def InwardFinite257to384Tree535 : InwardFiniteTree := (.splitA 640 (.splitA 512 (.splitQ 423338364972826624 (.splitA 424 (.splitQ 207165582859042816 .leaf .leaf) .leaf) (.splitA 424 .leaf (.splitQ 639511147086610432 .leaf .leaf))) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))) (.splitA 880 (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 752 (.splitQ 639511147086610432 .leaf .leaf) .leaf)) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass535 : InwardFinite257to384Tree535.checkFold InwardFinite257to384Box535=true := by decide +kernel
theorem InwardFinite257to384Cert535 : InwardFinite257to384Box535.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree535 InwardFinite257to384Pass535

def InwardFinite257to384Box538 : InwardFiniteBox := ⟨361,364,855683929200394240,3458764513820540928,336,456⟩
def InwardFinite257to384Tree538 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass538 : InwardFinite257to384Tree538.checkFold InwardFinite257to384Box538=true := by decide +kernel
theorem InwardFinite257to384Cert538 : InwardFinite257to384Box538.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree538 InwardFinite257to384Pass538

def InwardFinite257to384Box540 : InwardFiniteBox := ⟨361,364,855683929200394240,1504202275541745664,456,1216⟩
def InwardFinite257to384Tree540 : InwardFiniteTree := (.splitA 752 (.splitA 656 (.splitA 592 (.splitQ 1179943102371069952 .leaf .leaf) .leaf) (.splitQ 1179943102371069952 .leaf .leaf)) (.splitA 928 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 .leaf (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass540 : InwardFinite257to384Tree540.checkFold InwardFinite257to384Box540=true := by decide +kernel
theorem InwardFinite257to384Cert540 : InwardFinite257to384Box540.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree540 InwardFinite257to384Pass540

def InwardFinite257to384Box541 : InwardFiniteBox := ⟨361,364,1504202275541745664,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree541 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1990591035297759232 (.splitA 848 (.splitA 704 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitA 1056 (.splitA 944 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitQ 1747396655419752448 .leaf .leaf))) (.splitA 976 (.splitN 362 (.splitA 672 .leaf (.splitQ 2350879005487398912 (.splitA 816 .leaf .leaf) (.splitQ 2621094983129628672 .leaf .leaf))) (.splitA 672 .leaf (.splitQ 2350879005487398912 (.splitA 816 .leaf .leaf) (.splitQ 2621094983129628672 .leaf .leaf)))) (.splitQ 2720174174931779584 (.splitQ 2350879005487398912 (.splitA 1120 (.splitQ 2170735020392579072 .leaf .leaf) .leaf) (.splitA 1120 (.splitN 362 .leaf .leaf) .leaf)) (.splitN 362 (.splitQ 3269613329470980096 (.splitA 1120 .leaf .leaf) .skip) (.splitQ 2900318160026599424 .leaf .leaf))))))
theorem InwardFinite257to384Pass541 : InwardFinite257to384Tree541.checkFold InwardFinite257to384Box541=true := by decide +kernel
theorem InwardFinite257to384Cert541 : InwardFinite257to384Box541.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree541 InwardFinite257to384Pass541

def InwardFinite257to384Box543 : InwardFiniteBox := ⟨365,368,855683929200394240,3458764513820540928,336,456⟩
def InwardFinite257to384Tree543 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass543 : InwardFinite257to384Tree543.checkFold InwardFinite257to384Box543=true := by decide +kernel
theorem InwardFinite257to384Cert543 : InwardFinite257to384Box543.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree543 InwardFinite257to384Pass543

def InwardFinite257to384Box545 : InwardFiniteBox := ⟨365,368,855683929200394240,1504202275541745664,456,1216⟩
def InwardFinite257to384Tree545 : InwardFiniteTree := (.splitA 752 (.splitA 656 (.splitA 592 (.splitQ 1179943102371069952 .leaf .leaf) .leaf) (.splitQ 1179943102371069952 .leaf .leaf)) (.splitA 928 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 .leaf (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass545 : InwardFinite257to384Tree545.checkFold InwardFinite257to384Box545=true := by decide +kernel
theorem InwardFinite257to384Cert545 : InwardFinite257to384Box545.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree545 InwardFinite257to384Pass545

end SharpKL
