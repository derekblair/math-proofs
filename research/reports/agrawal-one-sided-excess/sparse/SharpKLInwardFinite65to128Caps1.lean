import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box44 : InwardFiniteBox := ⟨67,68,324259173170675712,828662331436171264,3200,6528⟩
def InwardFinite65to128Tree44 : InwardFiniteTree := (.splitQ 414331165718085632 (.splitA 5376 (.splitA 4608 (.splitA 4032 .leaf (.splitN 67 .leaf .leaf)) (.splitN 67 .leaf .leaf)) (.splitQ 378302368699121664 (.splitA 5888 .leaf .leaf) (.splitA 5888 .leaf .leaf))) (.splitQ 684547143360315392 (.splitN 67 (.splitA 5376 (.splitA 3584 .leaf (.splitQ 468374361246531584 (.splitA 4736 .leaf .leaf) .leaf)) (.splitQ 522417556774977536 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 612489549322387456 .leaf .skip))) (.splitA 5376 (.splitA 3584 .leaf (.splitQ 468374361246531584 (.splitA 4736 .leaf .leaf) (.splitA 3840 .leaf (.splitQ 504403158265495552 .leaf .leaf)))) (.splitQ 522417556774977536 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)))) .skip))
theorem InwardFinite65to128Pass44 : InwardFinite65to128Tree44.checkFold InwardFinite65to128Box44=true := by decide +kernel
theorem InwardFinite65to128Cert44 : InwardFinite65to128Box44.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree44 InwardFinite65to128Pass44

def InwardFinite65to128Box45 : InwardFiniteBox := ⟨67,68,324259173170675712,828662331436171264,6528,8064⟩
def InwardFinite65to128Tree45 : InwardFiniteTree := (.splitQ 504403158265495552 (.splitQ 414331165718085632 (.splitQ 378302368699121664 (.splitA 7296 .leaf .leaf) (.splitA 7296 .leaf .leaf)) (.splitA 7296 (.splitQ 468374361246531584 (.splitN 67 .leaf .leaf) .leaf) (.splitQ 468374361246531584 .leaf .leaf))) (.splitQ 720575940379279360 (.splitQ 648518346341351424 (.splitQ 558446353793941504 (.splitN 67 (.splitA 7296 .leaf .leaf) (.splitA 7296 .leaf .leaf)) (.splitN 67 (.splitQ 612489549322387456 (.splitA 7296 .leaf .leaf) .skip) (.splitA 7296 .leaf .leaf))) .skip) .skip))
theorem InwardFinite65to128Pass45 : InwardFinite65to128Tree45.checkFold InwardFinite65to128Box45=true := by decide +kernel
theorem InwardFinite65to128Cert45 : InwardFinite65to128Box45.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree45 InwardFinite65to128Pass45

def InwardFinite65to128Box47 : InwardFiniteBox := ⟨65,68,252201579132747776,450359962737049600,8064,12032⟩
def InwardFinite65to128Tree47 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 9984 (.splitQ 324259173170675712 (.splitA 8960 .leaf .leaf) (.splitA 8960 (.splitN 66 .leaf .leaf) .leaf)) (.splitQ 324259173170675712 (.splitQ 288230376151711744 .leaf .leaf) (.splitA 11008 .leaf .leaf))) (.splitA 9984 (.splitN 66 (.splitA 8960 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitA 8960 (.splitQ 414331165718085632 .leaf .leaf) .leaf)) (.splitQ 414331165718085632 (.splitA 11008 .leaf .leaf) (.splitN 66 .leaf .leaf))))
theorem InwardFinite65to128Pass47 : InwardFinite65to128Tree47.checkFold InwardFinite65to128Box47=true := by decide +kernel
theorem InwardFinite65to128Cert47 : InwardFinite65to128Box47.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree47 InwardFinite65to128Pass47

def InwardFinite65to128Box50 : InwardFiniteBox := ⟨65,66,450359962737049600,684547143360315392,8064,12032⟩
def InwardFinite65to128Tree50 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 9984 (.splitQ 504403158265495552 (.splitA 8960 (.splitN 65 .leaf .leaf) (.splitN 65 .leaf .leaf)) (.splitA 8960 (.splitN 65 .leaf .leaf) (.splitN 65 .leaf .leaf))) (.splitQ 504403158265495552 (.splitA 11008 .leaf .leaf) (.splitA 11008 .leaf .leaf))) (.splitQ 612489549322387456 (.splitA 9984 (.splitN 65 (.splitA 8960 .leaf (.splitQ 576460752303423488 .leaf .leaf)) (.splitA 8960 .leaf (.splitQ 576460752303423488 .leaf .leaf))) (.splitN 65 (.splitA 11008 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 11008 .leaf .leaf) (.splitA 11008 .leaf .leaf)))) .skip))
theorem InwardFinite65to128Pass50 : InwardFinite65to128Tree50.checkFold InwardFinite65to128Box50=true := by decide +kernel
theorem InwardFinite65to128Cert50 : InwardFinite65to128Box50.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree50 InwardFinite65to128Pass50

def InwardFinite65to128Box51 : InwardFiniteBox := ⟨67,68,450359962737049600,684547143360315392,8064,12032⟩
def InwardFinite65to128Tree51 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 9984 (.splitQ 504403158265495552 (.splitA 8960 (.splitN 67 .leaf .leaf) .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 504403158265495552 (.splitA 11008 .leaf .leaf) (.splitA 11008 .leaf .leaf))) (.splitA 9984 (.splitQ 612489549322387456 (.splitA 8960 (.splitN 67 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)) (.splitN 67 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf))) (.splitN 67 .skip (.splitQ 648518346341351424 (.splitA 8960 .leaf .leaf) .skip))) (.splitQ 612489549322387456 (.splitA 11008 (.splitQ 576460752303423488 .leaf (.splitN 67 .leaf .leaf)) (.splitQ 576460752303423488 .leaf .leaf)) (.splitN 67 .skip (.splitQ 648518346341351424 .leaf .skip)))))
theorem InwardFinite65to128Pass51 : InwardFinite65to128Tree51.checkFold InwardFinite65to128Box51=true := by decide +kernel
theorem InwardFinite65to128Cert51 : InwardFinite65to128Box51.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree51 InwardFinite65to128Pass51

def InwardFinite65to128Box52 : InwardFiniteBox := ⟨65,68,684547143360315392,828662331436171264,8064,12032⟩
def InwardFinite65to128Tree52 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass52 : InwardFinite65to128Tree52.checkFold InwardFinite65to128Box52=true := by decide +kernel
theorem InwardFinite65to128Cert52 : InwardFinite65to128Box52.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree52 InwardFinite65to128Pass52

def InwardFinite65to128Box53 : InwardFiniteBox := ⟨65,68,828662331436171264,1152921504606846976,3200,12032⟩
def InwardFinite65to128Tree53 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass53 : InwardFinite65to128Tree53.checkFold InwardFinite65to128Box53=true := by decide +kernel
theorem InwardFinite65to128Cert53 : InwardFinite65to128Box53.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree53 InwardFinite65to128Pass53

def InwardFinite65to128Box55 : InwardFiniteBox := ⟨69,72,5497558138880,1152921504606846976,1152,1984⟩
def InwardFinite65to128Tree55 : InwardFiniteTree := (.splitQ 2533274790395904 .leaf (.splitQ 56294995342131200 (.splitA 1568 (.splitQ 25895697857380352 .leaf .leaf) (.splitQ 25895697857380352 .leaf .leaf)) (.splitN 70 .leaf .leaf)))
theorem InwardFinite65to128Pass55 : InwardFinite65to128Tree55.checkFold InwardFinite65to128Box55=true := by decide +kernel
theorem InwardFinite65to128Cert55 : InwardFinite65to128Box55.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree55 InwardFinite65to128Pass55

def InwardFinite65to128Box57 : InwardFiniteBox := ⟨69,72,5497558138880,56294995342131200,1984,12032⟩
def InwardFinite65to128Tree57 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitQ 5348024557502464 .leaf (.splitA 2560 (.splitQ 30399297484750848 .leaf .leaf) .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf))) (.splitA 7424 (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf))))
theorem InwardFinite65to128Pass57 : InwardFinite65to128Tree57.checkFold InwardFinite65to128Box57=true := by decide +kernel
theorem InwardFinite65to128Cert57 : InwardFinite65to128Box57.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree57 InwardFinite65to128Pass57

def InwardFinite65to128Box59 : InwardFiniteBox := ⟨69,72,56294995342131200,1152921504606846976,1984,3200⟩
def InwardFinite65to128Tree59 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 2560 (.splitN 70 .leaf .leaf) (.splitQ 94575592174780416 .leaf .leaf)) (.splitN 70 (.splitQ 648518346341351424 (.splitQ 180143985094819840 (.splitA 2560 .leaf .leaf) (.splitQ 243194379878006784 (.splitA 2560 .leaf .leaf) (.splitN 69 .leaf .leaf))) .skip) (.splitQ 207165582859042816 (.splitA 2560 .leaf (.splitQ 171136785840078848 .leaf .leaf)) (.splitQ 756604737398243328 (.splitN 71 (.splitQ 522417556774977536 (.splitQ 252201579132747776 .leaf .leaf) .leaf) (.splitQ 522417556774977536 (.splitQ 252201579132747776 .leaf .leaf) .leaf)) .skip))))
theorem InwardFinite65to128Pass59 : InwardFinite65to128Tree59.checkFold InwardFinite65to128Box59=true := by decide +kernel
theorem InwardFinite65to128Cert59 : InwardFinite65to128Box59.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree59 InwardFinite65to128Pass59

def InwardFinite65to128Box61 : InwardFiniteBox := ⟨69,72,56294995342131200,252201579132747776,3200,12032⟩
def InwardFinite65to128Tree61 : InwardFiniteTree := (.splitA 6144 (.splitA 4224 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 3648 .leaf .leaf) (.splitA 3648 .leaf .leaf)) (.splitA 3648 (.splitN 70 .leaf .leaf) (.splitN 70 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitA 5120 (.splitA 4608 (.splitQ 225179981368524800 .leaf .leaf) (.splitQ 225179981368524800 .leaf .leaf)) (.splitQ 225179981368524800 .leaf .leaf)))) (.splitQ 171136785840078848 (.splitA 8064 (.splitQ 126100789566373888 .leaf .leaf) (.splitQ 99079191802150912 .leaf (.splitA 9984 .leaf .leaf))) (.splitA 8064 (.splitA 7040 .leaf .leaf) (.splitA 9984 .leaf .leaf))))
theorem InwardFinite65to128Pass61 : InwardFinite65to128Tree61.checkFold InwardFinite65to128Box61=true := by decide +kernel
theorem InwardFinite65to128Cert61 : InwardFinite65to128Box61.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree61 InwardFinite65to128Pass61

def InwardFinite65to128Box66 : InwardFiniteBox := ⟨69,70,252201579132747776,324259173170675712,3200,8064⟩
def InwardFinite65to128Tree66 : InwardFiniteTree := (.splitA 5120 (.splitA 4352 (.splitA 3712 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 6528 (.splitA 5760 .leaf .leaf) (.splitA 7296 .leaf .leaf)))
theorem InwardFinite65to128Pass66 : InwardFinite65to128Tree66.checkFold InwardFinite65to128Box66=true := by decide +kernel
theorem InwardFinite65to128Cert66 : InwardFinite65to128Box66.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree66 InwardFinite65to128Pass66

def InwardFinite65to128Box68 : InwardFiniteBox := ⟨69,70,324259173170675712,828662331436171264,3200,6528⟩
def InwardFinite65to128Tree68 : InwardFiniteTree := (.splitQ 414331165718085632 (.splitA 5376 (.splitA 4608 (.splitA 4032 (.splitN 69 .leaf .leaf) (.splitN 69 .leaf .leaf)) (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 378302368699121664 (.splitA 5888 .leaf .leaf) (.splitA 5888 .leaf .leaf))) (.splitQ 684547143360315392 (.splitA 5376 (.splitN 69 (.splitA 3584 .leaf (.splitQ 468374361246531584 (.splitA 4736 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf))) (.splitQ 468374361246531584 (.splitA 4608 .leaf .leaf) (.splitA 3584 .leaf (.splitQ 504403158265495552 .leaf .leaf)))) (.splitQ 522417556774977536 (.splitQ 468374361246531584 (.splitA 5888 .leaf .leaf) (.splitN 69 .leaf .leaf)) (.splitN 69 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)))) .skip))
theorem InwardFinite65to128Pass68 : InwardFinite65to128Tree68.checkFold InwardFinite65to128Box68=true := by decide +kernel
theorem InwardFinite65to128Cert68 : InwardFinite65to128Box68.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree68 InwardFinite65to128Pass68

def InwardFinite65to128Box69 : InwardFiniteBox := ⟨69,70,324259173170675712,828662331436171264,6528,8064⟩
def InwardFinite65to128Tree69 : InwardFiniteTree := (.splitQ 504403158265495552 (.splitQ 414331165718085632 (.splitQ 378302368699121664 (.splitA 7296 .leaf .leaf) (.splitA 7296 .leaf .leaf)) (.splitA 7296 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf))) (.splitQ 720575940379279360 (.splitQ 648518346341351424 (.splitQ 576460752303423488 (.splitN 69 (.splitA 7296 .leaf .leaf) (.splitA 7296 .leaf .leaf)) (.splitN 69 (.splitA 7296 .leaf .leaf) (.splitA 7296 .leaf .leaf))) .skip) .skip))
theorem InwardFinite65to128Pass69 : InwardFinite65to128Tree69.checkFold InwardFinite65to128Box69=true := by decide +kernel
theorem InwardFinite65to128Cert69 : InwardFinite65to128Box69.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree69 InwardFinite65to128Pass69

def InwardFinite65to128Box71 : InwardFiniteBox := ⟨71,72,252201579132747776,324259173170675712,3200,8064⟩
def InwardFinite65to128Tree71 : InwardFiniteTree := (.splitA 5120 (.splitA 3904 .leaf (.splitA 4352 .leaf .leaf)) (.splitA 6528 (.splitA 5760 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass71 : InwardFinite65to128Tree71.checkFold InwardFinite65to128Box71=true := by decide +kernel
theorem InwardFinite65to128Cert71 : InwardFinite65to128Box71.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree71 InwardFinite65to128Pass71

def InwardFinite65to128Box73 : InwardFiniteBox := ⟨71,72,324259173170675712,414331165718085632,3200,8064⟩
def InwardFinite65to128Tree73 : InwardFiniteTree := (.splitA 5120 (.splitA 4352 (.splitA 3968 (.splitN 71 .leaf .leaf) .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 6528 (.splitA 5760 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 378302368699121664 .leaf .leaf)))
theorem InwardFinite65to128Pass73 : InwardFinite65to128Tree73.checkFold InwardFinite65to128Box73=true := by decide +kernel
theorem InwardFinite65to128Cert73 : InwardFinite65to128Box73.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree73 InwardFinite65to128Pass73

def InwardFinite65to128Box76 : InwardFiniteBox := ⟨71,72,414331165718085632,684547143360315392,3200,6528⟩
def InwardFinite65to128Tree76 : InwardFiniteTree := (.splitA 5376 (.splitN 71 (.splitQ 468374361246531584 (.splitA 4608 .leaf .leaf) (.splitA 4608 .leaf (.splitQ 540431955284459520 .leaf .leaf))) (.splitQ 468374361246531584 (.splitA 4608 .leaf .leaf) (.splitA 4608 .leaf (.splitQ 540431955284459520 .leaf .leaf)))) (.splitQ 522417556774977536 (.splitQ 468374361246531584 (.splitA 5888 .leaf .leaf) (.splitN 71 .leaf .leaf)) (.splitN 71 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf (.splitQ 612489549322387456 .leaf .leaf)))))
theorem InwardFinite65to128Pass76 : InwardFinite65to128Tree76.checkFold InwardFinite65to128Box76=true := by decide +kernel
theorem InwardFinite65to128Cert76 : InwardFinite65to128Box76.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree76 InwardFinite65to128Pass76

def InwardFinite65to128Box77 : InwardFiniteBox := ⟨71,72,414331165718085632,684547143360315392,6528,8064⟩
def InwardFinite65to128Tree77 : InwardFiniteTree := (.splitQ 522417556774977536 (.splitQ 468374361246531584 (.splitA 7296 .leaf .leaf) (.splitA 7296 (.splitN 71 .leaf .leaf) .leaf)) (.splitQ 576460752303423488 (.splitA 7296 (.splitN 71 .leaf .leaf) (.splitN 71 .leaf .leaf)) (.splitN 71 (.splitQ 648518346341351424 (.splitA 7296 .leaf .leaf) .skip) (.splitA 7296 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)))))
theorem InwardFinite65to128Pass77 : InwardFinite65to128Tree77.checkFold InwardFinite65to128Box77=true := by decide +kernel
theorem InwardFinite65to128Cert77 : InwardFinite65to128Box77.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree77 InwardFinite65to128Pass77

end SharpKL
