import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box454 : InwardFiniteBox := ⟨337,340,1143914305352105984,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree454 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1720375057655529472 (.splitA 848 (.splitA 704 .leaf (.splitQ 1432144681503817728 .leaf .leaf)) (.splitA 1056 (.splitQ 1432144681503817728 (.splitA 944 .leaf .leaf) (.splitA 944 .leaf .leaf)) (.splitQ 1432144681503817728 .leaf .leaf))) (.splitA 976 (.splitN 338 (.splitQ 3017411750338232320 (.splitA 672 .leaf (.splitQ 2044634230826205184 (.splitA 816 .leaf .leaf) .leaf)) .leaf) (.splitQ 3017411750338232320 (.splitQ 2044634230826205184 (.splitA 768 .leaf .leaf) (.splitA 672 .leaf (.splitQ 2287828610704211968 .leaf .leaf))) .leaf)) (.splitQ 2152720621883097088 (.splitA 1120 (.splitQ 1936547839769313280 .leaf .leaf) (.splitQ 1936547839769313280 .leaf .leaf)) (.splitQ 3125498141395124224 (.splitQ 2639109381639110656 (.splitN 338 (.splitA 1120 .leaf .leaf) (.splitA 1120 .leaf .leaf)) (.splitN 338 .leaf .leaf)) .skip)))))
theorem InwardFinite257to384Pass454 : InwardFinite257to384Tree454.checkFold InwardFinite257to384Box454=true := by decide +kernel
theorem InwardFinite257to384Cert454 : InwardFinite257to384Box454.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree454 InwardFinite257to384Pass454

def InwardFinite257to384Box456 : InwardFiniteBox := ⟨341,344,378302368699121664,3458764513820540928,336,456⟩
def InwardFinite257to384Tree456 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass456 : InwardFinite257to384Tree456.checkFold InwardFinite257to384Box456=true := by decide +kernel
theorem InwardFinite257to384Cert456 : InwardFinite257to384Box456.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree456 InwardFinite257to384Pass456

def InwardFinite257to384Box458 : InwardFiniteBox := ⟨341,344,378302368699121664,1143914305352105984,456,1216⟩
def InwardFinite257to384Tree458 : InwardFiniteTree := (.splitA 752 (.splitA 576 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 (.splitA 656 .leaf .leaf) (.splitA 656 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 928 .leaf .leaf) (.splitA 928 (.splitA 832 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass458 : InwardFinite257to384Tree458.checkFold InwardFinite257to384Box458=true := by decide +kernel
theorem InwardFinite257to384Cert458 : InwardFinite257to384Box458.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree458 InwardFinite257to384Pass458

def InwardFinite257to384Box460 : InwardFiniteBox := ⟨341,344,1143914305352105984,3458764513820540928,456,576⟩
def InwardFinite257to384Tree460 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass460 : InwardFinite257to384Tree460.checkFold InwardFinite257to384Box460=true := by decide +kernel
theorem InwardFinite257to384Cert460 : InwardFinite257to384Box460.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree460 InwardFinite257to384Pass460

def InwardFinite257to384Box461 : InwardFiniteBox := ⟨341,344,1143914305352105984,3458764513820540928,576,1216⟩
def InwardFinite257to384Tree461 : InwardFiniteTree := (.splitQ 1720375057655529472 (.splitA 848 (.splitA 704 .leaf (.splitQ 1432144681503817728 .leaf .leaf)) (.splitA 1056 (.splitQ 1432144681503817728 (.splitA 944 .leaf .leaf) (.splitA 944 .leaf .leaf)) (.splitQ 1432144681503817728 .leaf .leaf))) (.splitA 976 (.splitN 342 (.splitQ 3017411750338232320 (.splitQ 2044634230826205184 (.splitA 768 .leaf .leaf) (.splitA 672 .leaf (.splitQ 2287828610704211968 .leaf .leaf))) .leaf) (.splitQ 3017411750338232320 (.splitQ 2044634230826205184 (.splitA 768 .leaf .leaf) (.splitA 672 .leaf (.splitQ 2287828610704211968 .leaf .leaf))) .leaf)) (.splitQ 2152720621883097088 (.splitA 1120 (.splitQ 1936547839769313280 .leaf .leaf) (.splitQ 1936547839769313280 .leaf .leaf)) (.splitQ 3125498141395124224 (.splitQ 2639109381639110656 (.splitN 342 (.splitA 1120 .leaf .leaf) (.splitA 1120 .leaf .leaf)) (.splitN 342 .leaf .leaf)) .skip))))
theorem InwardFinite257to384Pass461 : InwardFinite257to384Tree461.checkFold InwardFinite257to384Box461=true := by decide +kernel
theorem InwardFinite257to384Cert461 : InwardFinite257to384Box461.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree461 InwardFinite257to384Pass461

def InwardFinite257to384Box463 : InwardFiniteBox := ⟨337,344,378302368699121664,1918533441259831296,1216,1888⟩
def InwardFinite257to384Tree463 : InwardFiniteTree := (.splitQ 1143914305352105984 (.splitQ 756604737398243328 (.splitA 1536 .leaf .leaf) (.splitA 1536 (.splitQ 945755921747804160 .leaf .leaf) .leaf)) (.splitA 1536 (.splitQ 1531223873305968640 (.splitA 1376 (.splitQ 1333065489701666816 .leaf .leaf) .leaf) (.splitA 1376 (.splitQ 1720375057655529472 .leaf (.splitN 340 .leaf .leaf)) (.splitQ 1720375057655529472 .leaf .leaf))) (.splitQ 1531223873305968640 (.splitQ 1333065489701666816 .leaf .leaf) (.splitA 1696 (.splitQ 1720375057655529472 .leaf .leaf) .leaf))))
theorem InwardFinite257to384Pass463 : InwardFinite257to384Tree463.checkFold InwardFinite257to384Box463=true := by decide +kernel
theorem InwardFinite257to384Cert463 : InwardFinite257to384Box463.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree463 InwardFinite257to384Pass463

def InwardFinite257to384Box465 : InwardFiniteBox := ⟨337,344,1918533441259831296,3458764513820540928,1216,1536⟩
def InwardFinite257to384Tree465 : InwardFiniteTree := (.splitQ 2684145377912815616 (.splitQ 2296835809958952960 (.splitN 340 (.splitA 1376 (.splitQ 2107684625609392128 .leaf .leaf) (.splitQ 2107684625609392128 .leaf .leaf)) (.splitA 1376 (.splitQ 2107684625609392128 .leaf .leaf) (.splitQ 2107684625609392128 .leaf .leaf))) (.splitN 340 (.splitA 1376 (.splitN 338 .leaf .leaf) (.splitQ 2485986994308513792 .leaf .leaf)) (.splitA 1376 (.splitQ 2485986994308513792 .leaf .leaf) (.splitQ 2485986994308513792 .leaf .leaf)))) (.splitQ 3260606130216239104 (.splitQ 3116490942140383232 (.splitN 340 (.splitN 338 (.splitA 1376 .leaf .leaf) (.splitA 1376 .leaf .leaf)) (.splitN 342 (.splitA 1376 .leaf .leaf) (.splitA 1376 .leaf (.splitQ 2900318160026599424 .leaf .leaf)))) .skip) .skip))
theorem InwardFinite257to384Pass465 : InwardFinite257to384Tree465.checkFold InwardFinite257to384Box465=true := by decide +kernel
theorem InwardFinite257to384Cert465 : InwardFinite257to384Box465.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree465 InwardFinite257to384Pass465

def InwardFinite257to384Box466 : InwardFiniteBox := ⟨337,344,1918533441259831296,3458764513820540928,1536,1888⟩
def InwardFinite257to384Tree466 : InwardFiniteTree := (.splitQ 2684145377912815616 (.splitQ 2296835809958952960 (.splitA 1696 (.splitQ 2107684625609392128 .leaf (.splitN 340 .leaf .leaf)) (.splitQ 2107684625609392128 .leaf .leaf)) (.splitN 340 (.splitA 1696 (.splitQ 2485986994308513792 .leaf .leaf) (.splitQ 2485986994308513792 .leaf .leaf)) (.splitA 1696 (.splitQ 2485986994308513792 .leaf .leaf) (.splitQ 2485986994308513792 .leaf .leaf)))) (.splitQ 3260606130216239104 (.splitQ 3116490942140383232 (.splitN 340 (.splitA 1696 (.splitN 338 .leaf (.splitQ 2900318160026599424 .leaf .leaf)) (.splitQ 2900318160026599424 (.splitN 338 .leaf .leaf) (.splitN 338 .leaf .leaf))) (.splitQ 2900318160026599424 (.splitA 1696 (.splitN 342 .leaf .leaf) (.splitN 342 .leaf .leaf)) (.splitA 1696 (.splitN 342 .leaf .leaf) (.splitN 342 .leaf .leaf)))) .skip) .skip))
theorem InwardFinite257to384Pass466 : InwardFinite257to384Tree466.checkFold InwardFinite257to384Box466=true := by decide +kernel
theorem InwardFinite257to384Cert466 : InwardFinite257to384Box466.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree466 InwardFinite257to384Pass466

def InwardFinite257to384Box468 : InwardFiniteBox := ⟨345,352,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree468 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 69805794224242688 (.splitA 244 .leaf .leaf) (.splitQ 2585066186110664704 (.splitN 348 .leaf .leaf) .leaf)))
theorem InwardFinite257to384Pass468 : InwardFinite257to384Tree468.checkFold InwardFinite257to384Box468=true := by decide +kernel
theorem InwardFinite257to384Cert468 : InwardFinite257to384Box468.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree468 InwardFinite257to384Pass468

end SharpKL
