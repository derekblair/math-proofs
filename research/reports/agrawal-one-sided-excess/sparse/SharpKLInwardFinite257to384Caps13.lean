import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box404 : InwardFiniteBox := ⟨321,328,378302368699121664,1918533441259831296,1216,1888⟩
def InwardFinite257to384Tree404 : InwardFiniteTree := (.splitQ 1143914305352105984 (.splitQ 756604737398243328 (.splitA 1536 .leaf .leaf) (.splitA 1536 (.splitQ 945755921747804160 .leaf .leaf) .leaf)) (.splitA 1536 (.splitQ 1531223873305968640 (.splitA 1376 (.splitQ 1333065489701666816 .leaf .leaf) (.splitQ 1333065489701666816 .leaf .leaf)) (.splitA 1376 (.splitN 324 (.splitQ 1720375057655529472 .leaf .leaf) (.splitQ 1720375057655529472 .leaf .leaf)) (.splitQ 1720375057655529472 .leaf (.splitN 324 .leaf .leaf)))) (.splitQ 1531223873305968640 (.splitQ 1333065489701666816 .leaf .leaf) (.splitA 1696 (.splitQ 1720375057655529472 .leaf .leaf) (.splitQ 1720375057655529472 .leaf .leaf)))))
theorem InwardFinite257to384Pass404 : InwardFinite257to384Tree404.checkFold InwardFinite257to384Box404=true := by decide +kernel
theorem InwardFinite257to384Cert404 : InwardFinite257to384Box404.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree404 InwardFinite257to384Pass404

def InwardFinite257to384Box407 : InwardFiniteBox := ⟨321,328,1918533441259831296,2494994193563254784,1216,1888⟩
def InwardFinite257to384Tree407 : InwardFiniteTree := (.splitA 1536 (.splitN 324 (.splitQ 2206763817411543040 (.splitA 1376 (.splitN 322 .leaf .leaf) .leaf) (.splitA 1376 (.splitN 322 .leaf .leaf) (.splitN 322 .leaf .leaf))) (.splitQ 2206763817411543040 (.splitA 1376 (.splitN 326 .leaf .leaf) .leaf) (.splitA 1376 (.splitN 326 .leaf .leaf) (.splitN 326 .leaf .leaf)))) (.splitQ 2206763817411543040 (.splitA 1696 (.splitN 324 .leaf .leaf) (.splitN 324 .leaf .leaf)) (.splitN 324 (.splitA 1696 (.splitQ 2350879005487398912 .leaf .leaf) (.splitQ 2350879005487398912 .leaf .leaf)) (.splitA 1696 (.splitQ 2350879005487398912 .leaf .leaf) (.splitQ 2350879005487398912 .leaf .leaf)))))
theorem InwardFinite257to384Pass407 : InwardFinite257to384Tree407.checkFold InwardFinite257to384Box407=true := by decide +kernel
theorem InwardFinite257to384Cert407 : InwardFinite257to384Box407.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree407 InwardFinite257to384Pass407

def InwardFinite257to384Box408 : InwardFiniteBox := ⟨321,328,2494994193563254784,3071454945866678272,1216,1888⟩
def InwardFinite257to384Tree408 : InwardFiniteTree := (.splitN 324 (.splitQ 2927339757790822400 (.splitA 1536 (.splitN 322 (.splitA 1376 .leaf .leaf) (.splitA 1376 .leaf .leaf)) (.splitQ 2711166975677038592 (.splitA 1696 (.splitN 322 .leaf .leaf) (.splitN 322 .leaf .leaf)) (.splitN 322 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)))) .skip) (.splitA 1536 (.splitN 326 (.splitA 1376 .leaf (.splitQ 2639109381639110656 .leaf .leaf)) (.splitA 1376 .leaf (.splitQ 2783224569714966528 .leaf .leaf))) (.splitQ 2783224569714966528 (.splitA 1696 (.splitN 326 .leaf .leaf) (.splitN 326 .leaf .leaf)) (.splitQ 2999397351828750336 (.splitA 1696 .leaf (.splitN 326 .leaf .leaf)) .skip))))
theorem InwardFinite257to384Pass408 : InwardFinite257to384Tree408.checkFold InwardFinite257to384Box408=true := by decide +kernel
theorem InwardFinite257to384Cert408 : InwardFinite257to384Box408.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree408 InwardFinite257to384Pass408

def InwardFinite257to384Box409 : InwardFiniteBox := ⟨321,328,3071454945866678272,3458764513820540928,1216,1888⟩
def InwardFinite257to384Tree409 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass409 : InwardFinite257to384Tree409.checkFold InwardFinite257to384Box409=true := by decide +kernel
theorem InwardFinite257to384Cert409 : InwardFinite257to384Box409.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree409 InwardFinite257to384Pass409

def InwardFinite257to384Box411 : InwardFiniteBox := ⟨329,336,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree411 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 69805794224242688 (.splitA 244 .leaf .leaf) (.splitQ 2585066186110664704 (.splitN 332 .leaf .leaf) .leaf)))
theorem InwardFinite257to384Pass411 : InwardFinite257to384Tree411.checkFold InwardFinite257to384Box411=true := by decide +kernel
theorem InwardFinite257to384Cert411 : InwardFinite257to384Box411.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree411 InwardFinite257to384Pass411

def InwardFinite257to384Box413 : InwardFiniteBox := ⟨329,336,171798691840,378302368699121664,336,1888⟩
def InwardFinite257to384Tree413 : InwardFiniteTree := (.splitA 800 (.splitA 496 (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitA 416 .leaf .leaf) (.splitA 416 .leaf .leaf))) (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitA 640 .leaf .leaf) (.splitA 640 .leaf .leaf)))) (.splitA 1216 (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 .leaf .leaf)) (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitQ 90071992547409920 .leaf .leaf) .leaf))))
theorem InwardFinite257to384Pass413 : InwardFinite257to384Tree413.checkFold InwardFinite257to384Box413=true := by decide +kernel
theorem InwardFinite257to384Cert413 : InwardFinite257to384Box413.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree413 InwardFinite257to384Pass413

def InwardFinite257to384Box417 : InwardFiniteBox := ⟨329,332,378302368699121664,3458764513820540928,336,456⟩
def InwardFinite257to384Tree417 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass417 : InwardFinite257to384Tree417.checkFold InwardFinite257to384Box417=true := by decide +kernel
theorem InwardFinite257to384Cert417 : InwardFinite257to384Box417.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree417 InwardFinite257to384Pass417

def InwardFinite257to384Box419 : InwardFiniteBox := ⟨329,332,378302368699121664,1143914305352105984,456,1216⟩
def InwardFinite257to384Tree419 : InwardFiniteTree := (.splitA 752 (.splitA 656 (.splitQ 756604737398243328 (.splitA 528 .leaf .leaf) (.splitA 592 .leaf .leaf)) (.splitQ 756604737398243328 .leaf .leaf)) (.splitQ 756604737398243328 (.splitA 928 .leaf (.splitQ 567453553048682496 .leaf .leaf)) (.splitA 928 (.splitA 832 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass419 : InwardFinite257to384Tree419.checkFold InwardFinite257to384Box419=true := by decide +kernel
theorem InwardFinite257to384Cert419 : InwardFinite257to384Box419.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree419 InwardFinite257to384Pass419

def InwardFinite257to384Box420 : InwardFiniteBox := ⟨329,332,1143914305352105984,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree420 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1720375057655529472 (.splitA 848 (.splitA 704 .leaf (.splitQ 1432144681503817728 .leaf .leaf)) (.splitA 1056 (.splitQ 1432144681503817728 (.splitA 944 .leaf .leaf) (.splitA 944 .leaf .leaf)) (.splitQ 1432144681503817728 .leaf .leaf))) (.splitQ 3017411750338232320 (.splitN 330 (.splitA 704 .leaf (.splitQ 2044634230826205184 (.splitA 1008 (.splitA 848 .leaf .leaf) .leaf) (.splitA 1008 .leaf (.splitQ 2531022990582218752 (.splitQ 2287828610704211968 .leaf .leaf) .leaf)))) (.splitA 704 .leaf (.splitQ 2044634230826205184 (.splitA 1008 (.splitA 848 .leaf .leaf) .leaf) (.splitA 1008 .leaf (.splitQ 2531022990582218752 (.splitQ 2287828610704211968 .leaf .leaf) .leaf))))) .skip)))
theorem InwardFinite257to384Pass420 : InwardFinite257to384Tree420.checkFold InwardFinite257to384Box420=true := by decide +kernel
theorem InwardFinite257to384Cert420 : InwardFinite257to384Box420.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree420 InwardFinite257to384Pass420

def InwardFinite257to384Box422 : InwardFiniteBox := ⟨333,336,378302368699121664,3458764513820540928,336,456⟩
def InwardFinite257to384Tree422 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass422 : InwardFinite257to384Tree422.checkFold InwardFinite257to384Box422=true := by decide +kernel
theorem InwardFinite257to384Cert422 : InwardFinite257to384Box422.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree422 InwardFinite257to384Pass422

def InwardFinite257to384Box424 : InwardFiniteBox := ⟨333,336,378302368699121664,1143914305352105984,456,1216⟩
def InwardFinite257to384Tree424 : InwardFiniteTree := (.splitA 752 (.splitA 656 (.splitQ 756604737398243328 (.splitA 528 .leaf .leaf) (.splitA 592 .leaf .leaf)) (.splitQ 756604737398243328 .leaf .leaf)) (.splitQ 756604737398243328 (.splitA 928 .leaf (.splitQ 567453553048682496 .leaf .leaf)) (.splitA 928 (.splitA 832 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass424 : InwardFinite257to384Tree424.checkFold InwardFinite257to384Box424=true := by decide +kernel
theorem InwardFinite257to384Cert424 : InwardFinite257to384Box424.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree424 InwardFinite257to384Pass424

end SharpKL
