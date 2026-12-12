import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box5 : InwardFiniteBox := ⟨65,72,16,1152921504606846976,0,51⟩
def InwardFinite65to128Tree5 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass5 : InwardFinite65to128Tree5.checkFold InwardFinite65to128Box5=true := by decide +kernel
theorem InwardFinite65to128Cert5 : InwardFinite65to128Box5.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree5 InwardFinite65to128Pass5

def InwardFinite65to128Box7 : InwardFiniteBox := ⟨65,72,16,1152921504606846976,51,200⟩
def InwardFinite65to128Tree7 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass7 : InwardFinite65to128Tree7.checkFold InwardFinite65to128Box7=true := by decide +kernel
theorem InwardFinite65to128Cert7 : InwardFinite65to128Box7.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree7 InwardFinite65to128Pass7

def InwardFinite65to128Box9 : InwardFiniteBox := ⟨65,72,16,1152921504606846976,200,528⟩
def InwardFinite65to128Tree9 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass9 : InwardFinite65to128Tree9.checkFold InwardFinite65to128Box9=true := by decide +kernel
theorem InwardFinite65to128Cert9 : InwardFinite65to128Box9.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree9 InwardFinite65to128Pass9

def InwardFinite65to128Box11 : InwardFiniteBox := ⟨65,72,16,1152921504606846976,528,1152⟩
def InwardFinite65to128Tree11 : InwardFiniteTree := (.splitQ 262144 .leaf (.splitQ 402653184 .leaf (.splitN 68 (.splitQ 94489280512 .leaf .leaf) (.splitQ 94489280512 .leaf (.splitQ 334251534843904 .leaf .leaf)))))
theorem InwardFinite65to128Pass11 : InwardFinite65to128Tree11.checkFold InwardFinite65to128Box11=true := by decide +kernel
theorem InwardFinite65to128Cert11 : InwardFinite65to128Box11.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree11 InwardFinite65to128Pass11

def InwardFinite65to128Box13 : InwardFiniteBox := ⟨65,72,16,262144,1152,12032⟩
def InwardFinite65to128Tree13 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass13 : InwardFinite65to128Tree13.checkFold InwardFinite65to128Box13=true := by decide +kernel
theorem InwardFinite65to128Cert13 : InwardFinite65to128Box13.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree13 InwardFinite65to128Pass13

def InwardFinite65to128Box15 : InwardFiniteBox := ⟨65,72,262144,402653184,1152,12032⟩
def InwardFinite65to128Tree15 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass15 : InwardFinite65to128Tree15.checkFold InwardFinite65to128Box15=true := by decide +kernel
theorem InwardFinite65to128Cert15 : InwardFinite65to128Box15.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree15 InwardFinite65to128Pass15

def InwardFinite65to128Box17 : InwardFiniteBox := ⟨65,72,402653184,94489280512,1152,12032⟩
def InwardFinite65to128Tree17 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass17 : InwardFinite65to128Tree17.checkFold InwardFinite65to128Box17=true := by decide +kernel
theorem InwardFinite65to128Cert17 : InwardFinite65to128Box17.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree17 InwardFinite65to128Pass17

def InwardFinite65to128Box19 : InwardFiniteBox := ⟨65,72,94489280512,5497558138880,1152,12032⟩
def InwardFinite65to128Tree19 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass19 : InwardFinite65to128Tree19.checkFold InwardFinite65to128Box19=true := by decide +kernel
theorem InwardFinite65to128Cert19 : InwardFinite65to128Box19.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree19 InwardFinite65to128Pass19

def InwardFinite65to128Box22 : InwardFiniteBox := ⟨65,68,5497558138880,1152921504606846976,1152,1984⟩
def InwardFinite65to128Tree22 : InwardFiniteTree := (.splitQ 2533274790395904 .leaf (.splitQ 11821949021847552 .leaf (.splitN 66 (.splitQ 378302368699121664 (.splitQ 28147497671065600 .leaf .leaf) .leaf) (.splitQ 34902897112121344 .leaf .leaf))))
theorem InwardFinite65to128Pass22 : InwardFinite65to128Tree22.checkFold InwardFinite65to128Box22=true := by decide +kernel
theorem InwardFinite65to128Cert22 : InwardFinite65to128Box22.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree22 InwardFinite65to128Pass22

def InwardFinite65to128Box24 : InwardFiniteBox := ⟨65,68,5497558138880,56294995342131200,1984,12032⟩
def InwardFinite65to128Tree24 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitQ 5348024557502464 .leaf (.splitA 2560 (.splitQ 30399297484750848 .leaf .leaf) .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf))) (.splitA 7424 (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf))))
theorem InwardFinite65to128Pass24 : InwardFinite65to128Tree24.checkFold InwardFinite65to128Box24=true := by decide +kernel
theorem InwardFinite65to128Cert24 : InwardFinite65to128Box24.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree24 InwardFinite65to128Pass24

def InwardFinite65to128Box26 : InwardFiniteBox := ⟨65,68,56294995342131200,1152921504606846976,1984,3200⟩
def InwardFinite65to128Tree26 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 2560 (.splitN 66 .leaf .leaf) (.splitQ 94575592174780416 .leaf .leaf)) (.splitQ 648518346341351424 (.splitN 66 (.splitQ 180143985094819840 (.splitA 2560 .leaf .leaf) (.splitN 65 .leaf .leaf)) (.splitQ 180143985094819840 (.splitA 2560 .leaf .leaf) (.splitN 67 (.splitQ 468374361246531584 (.splitQ 225179981368524800 .leaf .leaf) .leaf) (.splitQ 468374361246531584 (.splitQ 225179981368524800 .leaf .leaf) .leaf)))) .skip))
theorem InwardFinite65to128Pass26 : InwardFinite65to128Tree26.checkFold InwardFinite65to128Box26=true := by decide +kernel
theorem InwardFinite65to128Cert26 : InwardFinite65to128Box26.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree26 InwardFinite65to128Pass26

def InwardFinite65to128Box29 : InwardFiniteBox := ⟨65,68,56294995342131200,252201579132747776,3200,6144⟩
def InwardFinite65to128Tree29 : InwardFiniteTree := (.splitA 4224 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 3648 .leaf .leaf) (.splitA 3648 .leaf .leaf)) (.splitN 66 (.splitA 3648 .leaf .leaf) (.splitA 3648 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitA 5120 (.splitN 66 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitQ 225179981368524800 (.splitA 5632 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass29 : InwardFinite65to128Tree29.checkFold InwardFinite65to128Box29=true := by decide +kernel
theorem InwardFinite65to128Cert29 : InwardFinite65to128Box29.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree29 InwardFinite65to128Pass29

def InwardFinite65to128Box30 : InwardFiniteBox := ⟨65,68,56294995342131200,252201579132747776,6144,12032⟩
def InwardFinite65to128Tree30 : InwardFiniteTree := (.splitQ 171136785840078848 (.splitA 8064 (.splitQ 126100789566373888 .leaf .leaf) (.splitQ 126100789566373888 (.splitA 9984 .leaf .leaf) (.splitA 9984 .leaf .leaf))) (.splitA 8064 (.splitA 7040 (.splitQ 225179981368524800 .leaf .leaf) .leaf) (.splitA 9984 (.splitQ 207165582859042816 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass30 : InwardFinite65to128Tree30.checkFold InwardFinite65to128Box30=true := by decide +kernel
theorem InwardFinite65to128Cert30 : InwardFinite65to128Box30.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree30 InwardFinite65to128Pass30

def InwardFinite65to128Box35 : InwardFiniteBox := ⟨65,66,252201579132747776,324259173170675712,3200,8064⟩
def InwardFinite65to128Tree35 : InwardFiniteTree := (.splitA 5120 (.splitA 4352 (.splitA 3712 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 6528 (.splitA 5760 .leaf .leaf) (.splitA 7296 .leaf .leaf)))
theorem InwardFinite65to128Pass35 : InwardFinite65to128Tree35.checkFold InwardFinite65to128Box35=true := by decide +kernel
theorem InwardFinite65to128Cert35 : InwardFinite65to128Box35.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree35 InwardFinite65to128Pass35

def InwardFinite65to128Box38 : InwardFiniteBox := ⟨65,66,324259173170675712,612489549322387456,3200,6528⟩
def InwardFinite65to128Tree38 : InwardFiniteTree := (.splitA 5376 (.splitQ 378302368699121664 (.splitA 4608 (.splitA 4032 .leaf .leaf) .leaf) (.splitN 65 (.splitA 3584 .leaf (.splitQ 432345564227567616 (.splitA 4736 .leaf .leaf) (.splitA 3840 .leaf .leaf))) (.splitA 3584 .leaf (.splitQ 432345564227567616 (.splitA 4736 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf))))) (.splitQ 450359962737049600 (.splitQ 378302368699121664 (.splitA 5888 .leaf .leaf) (.splitN 65 (.splitA 5888 .leaf .leaf) (.splitA 5888 .leaf .leaf))) (.splitQ 522417556774977536 (.splitN 65 .leaf .leaf) (.splitN 65 .leaf .leaf))))
theorem InwardFinite65to128Pass38 : InwardFinite65to128Tree38.checkFold InwardFinite65to128Box38=true := by decide +kernel
theorem InwardFinite65to128Cert38 : InwardFinite65to128Box38.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree38 InwardFinite65to128Pass38

def InwardFinite65to128Box39 : InwardFiniteBox := ⟨65,66,324259173170675712,612489549322387456,6528,8064⟩
def InwardFinite65to128Tree39 : InwardFiniteTree := (.splitQ 450359962737049600 (.splitQ 378302368699121664 (.splitA 7296 .leaf .leaf) (.splitA 7296 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf))) (.splitQ 522417556774977536 (.splitN 65 (.splitA 7296 .leaf .leaf) (.splitA 7296 .leaf .leaf)) (.splitN 65 (.splitA 7296 .leaf .leaf) (.splitQ 558446353793941504 .leaf .leaf))))
theorem InwardFinite65to128Pass39 : InwardFinite65to128Tree39.checkFold InwardFinite65to128Box39=true := by decide +kernel
theorem InwardFinite65to128Cert39 : InwardFinite65to128Box39.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree39 InwardFinite65to128Pass39

def InwardFinite65to128Box40 : InwardFiniteBox := ⟨65,66,612489549322387456,828662331436171264,3200,8064⟩
def InwardFinite65to128Tree40 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass40 : InwardFinite65to128Tree40.checkFold InwardFinite65to128Box40=true := by decide +kernel
theorem InwardFinite65to128Cert40 : InwardFinite65to128Box40.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree40 InwardFinite65to128Pass40

def InwardFinite65to128Box42 : InwardFiniteBox := ⟨67,68,252201579132747776,324259173170675712,3200,8064⟩
def InwardFinite65to128Tree42 : InwardFiniteTree := (.splitA 5120 (.splitA 4352 (.splitA 3712 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 6528 (.splitA 5760 .leaf .leaf) (.splitA 7296 .leaf .leaf)))
theorem InwardFinite65to128Pass42 : InwardFinite65to128Tree42.checkFold InwardFinite65to128Box42=true := by decide +kernel
theorem InwardFinite65to128Cert42 : InwardFinite65to128Box42.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree42 InwardFinite65to128Pass42

end SharpKL
