import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box425 : InwardFiniteBox := ⟨333,336,1143914305352105984,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree425 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1720375057655529472 (.splitA 848 (.splitA 704 .leaf (.splitQ 1432144681503817728 .leaf .leaf)) (.splitA 1056 (.splitQ 1432144681503817728 (.splitA 944 .leaf .leaf) (.splitA 944 .leaf .leaf)) (.splitQ 1432144681503817728 .leaf .leaf))) (.splitN 334 (.splitQ 3017411750338232320 (.splitA 704 .leaf (.splitQ 2044634230826205184 (.splitA 1008 (.splitA 848 .leaf .leaf) .leaf) (.splitA 1008 (.splitQ 2287828610704211968 .leaf .leaf) (.splitQ 2531022990582218752 (.splitQ 2287828610704211968 .leaf .leaf) .leaf)))) .skip) (.splitA 704 .leaf (.splitQ 2152720621883097088 (.splitA 1008 (.splitA 848 .leaf .leaf) (.splitQ 1936547839769313280 .leaf .leaf)) (.splitQ 3125498141395124224 (.splitA 1008 .leaf (.splitQ 2395915001761103872 .leaf (.splitQ 2576058986855923712 .leaf .leaf))) .skip))))))
theorem InwardFinite257to384Pass425 : InwardFinite257to384Tree425.checkFold InwardFinite257to384Box425=true := by decide +kernel
theorem InwardFinite257to384Cert425 : InwardFinite257to384Box425.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree425 InwardFinite257to384Pass425

def InwardFinite257to384Box427 : InwardFiniteBox := ⟨329,336,378302368699121664,1918533441259831296,1216,1888⟩
def InwardFinite257to384Tree427 : InwardFiniteTree := (.splitQ 1143914305352105984 (.splitQ 756604737398243328 (.splitA 1536 .leaf .leaf) (.splitA 1536 (.splitQ 945755921747804160 .leaf .leaf) .leaf)) (.splitA 1536 (.splitQ 1531223873305968640 (.splitA 1376 (.splitQ 1333065489701666816 .leaf .leaf) .leaf) (.splitA 1376 (.splitN 332 (.splitQ 1720375057655529472 .leaf .leaf) (.splitQ 1720375057655529472 .leaf .leaf)) (.splitQ 1720375057655529472 .leaf .leaf))) (.splitQ 1531223873305968640 (.splitQ 1333065489701666816 .leaf .leaf) (.splitA 1696 (.splitQ 1720375057655529472 .leaf .leaf) (.splitQ 1720375057655529472 .leaf .leaf)))))
theorem InwardFinite257to384Pass427 : InwardFinite257to384Tree427.checkFold InwardFinite257to384Box427=true := by decide +kernel
theorem InwardFinite257to384Cert427 : InwardFinite257to384Box427.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree427 InwardFinite257to384Pass427

def InwardFinite257to384Box430 : InwardFiniteBox := ⟨329,336,1918533441259831296,2494994193563254784,1216,1888⟩
def InwardFinite257to384Tree430 : InwardFiniteTree := (.splitA 1536 (.splitN 332 (.splitQ 2206763817411543040 (.splitA 1376 (.splitQ 2062648629335687168 .leaf .leaf) .leaf) (.splitA 1376 (.splitN 330 .leaf .leaf) (.splitN 330 .leaf .leaf))) (.splitQ 2206763817411543040 (.splitA 1376 .leaf .leaf) (.splitA 1376 (.splitN 334 .leaf .leaf) (.splitN 334 .leaf .leaf)))) (.splitQ 2206763817411543040 (.splitA 1696 (.splitN 332 .leaf .leaf) (.splitN 332 .leaf .leaf)) (.splitN 332 (.splitA 1696 (.splitQ 2350879005487398912 .leaf .leaf) (.splitQ 2350879005487398912 .leaf .leaf)) (.splitA 1696 .leaf .leaf))))
theorem InwardFinite257to384Pass430 : InwardFinite257to384Tree430.checkFold InwardFinite257to384Box430=true := by decide +kernel
theorem InwardFinite257to384Cert430 : InwardFinite257to384Box430.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree430 InwardFinite257to384Pass430

def InwardFinite257to384Box431 : InwardFiniteBox := ⟨329,336,2494994193563254784,3071454945866678272,1216,1888⟩
def InwardFinite257to384Tree431 : InwardFiniteTree := (.splitA 1536 (.splitN 332 (.splitN 330 (.splitA 1376 .leaf (.splitQ 2783224569714966528 .leaf .leaf)) (.splitA 1376 .leaf (.splitQ 2783224569714966528 .leaf .leaf))) (.splitN 334 (.splitA 1376 (.splitQ 2783224569714966528 .leaf .leaf) (.splitQ 2783224569714966528 .leaf .leaf)) (.splitQ 2783224569714966528 (.splitA 1376 .leaf .leaf) (.splitA 1376 .leaf .leaf)))) (.splitN 332 (.splitQ 2783224569714966528 (.splitA 1696 (.splitN 330 .leaf .leaf) (.splitQ 2639109381639110656 .leaf .leaf)) (.splitQ 2999397351828750336 (.splitA 1696 (.splitN 330 .leaf .leaf) (.splitN 330 .leaf .leaf)) .skip)) (.splitQ 2783224569714966528 (.splitA 1696 (.splitN 334 .leaf .leaf) (.splitQ 2639109381639110656 .leaf .leaf)) (.splitA 1696 (.splitN 334 .leaf .leaf) (.splitN 334 .leaf .leaf)))))
theorem InwardFinite257to384Pass431 : InwardFinite257to384Tree431.checkFold InwardFinite257to384Box431=true := by decide +kernel
theorem InwardFinite257to384Cert431 : InwardFinite257to384Box431.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree431 InwardFinite257to384Pass431

def InwardFinite257to384Box432 : InwardFiniteBox := ⟨329,336,3071454945866678272,3458764513820540928,1216,1888⟩
def InwardFinite257to384Tree432 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass432 : InwardFinite257to384Tree432.checkFold InwardFinite257to384Box432=true := by decide +kernel
theorem InwardFinite257to384Cert432 : InwardFinite257to384Box432.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree432 InwardFinite257to384Pass432

def InwardFinite257to384Box434 : InwardFiniteBox := ⟨337,352,16,3458764513820540928,0,31⟩
def InwardFinite257to384Tree434 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass434 : InwardFinite257to384Tree434.checkFold InwardFinite257to384Box434=true := by decide +kernel
theorem InwardFinite257to384Cert434 : InwardFinite257to384Box434.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree434 InwardFinite257to384Pass434

def InwardFinite257to384Box436 : InwardFiniteBox := ⟨337,352,16,3458764513820540928,31,90⟩
def InwardFinite257to384Tree436 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass436 : InwardFinite257to384Tree436.checkFold InwardFinite257to384Box436=true := by decide +kernel
theorem InwardFinite257to384Cert436 : InwardFinite257to384Box436.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree436 InwardFinite257to384Pass436

def InwardFinite257to384Box438 : InwardFiniteBox := ⟨337,352,16,3458764513820540928,90,192⟩
def InwardFinite257to384Tree438 : InwardFiniteTree := (.splitQ 8388608 .leaf (.splitN 344 .leaf .leaf))
theorem InwardFinite257to384Pass438 : InwardFinite257to384Tree438.checkFold InwardFinite257to384Box438=true := by decide +kernel
theorem InwardFinite257to384Cert438 : InwardFinite257to384Box438.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree438 InwardFinite257to384Pass438

def InwardFinite257to384Box440 : InwardFiniteBox := ⟨337,352,16,8388608,192,1888⟩
def InwardFinite257to384Tree440 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass440 : InwardFinite257to384Tree440.checkFold InwardFinite257to384Box440=true := by decide +kernel
theorem InwardFinite257to384Cert440 : InwardFinite257to384Box440.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree440 InwardFinite257to384Pass440

def InwardFinite257to384Box442 : InwardFiniteBox := ⟨337,352,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree442 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass442 : InwardFinite257to384Tree442.checkFold InwardFinite257to384Box442=true := by decide +kernel
theorem InwardFinite257to384Cert442 : InwardFinite257to384Box442.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree442 InwardFinite257to384Pass442

def InwardFinite257to384Box445 : InwardFiniteBox := ⟨337,344,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree445 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 69805794224242688 (.splitA 244 .leaf .leaf) (.splitQ 2585066186110664704 (.splitN 340 .leaf .leaf) .leaf)))
theorem InwardFinite257to384Pass445 : InwardFinite257to384Tree445.checkFold InwardFinite257to384Box445=true := by decide +kernel
theorem InwardFinite257to384Cert445 : InwardFinite257to384Box445.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree445 InwardFinite257to384Pass445

def InwardFinite257to384Box447 : InwardFiniteBox := ⟨337,344,171798691840,378302368699121664,336,1888⟩
def InwardFinite257to384Tree447 : InwardFiniteTree := (.splitA 800 (.splitA 496 (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitA 416 .leaf .leaf) (.splitA 416 .leaf .leaf))) (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitA 640 .leaf .leaf) (.splitA 640 .leaf .leaf)))) (.splitA 1216 (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 .leaf .leaf)) (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitQ 90071992547409920 .leaf .leaf) .leaf))))
theorem InwardFinite257to384Pass447 : InwardFinite257to384Tree447.checkFold InwardFinite257to384Box447=true := by decide +kernel
theorem InwardFinite257to384Cert447 : InwardFinite257to384Box447.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree447 InwardFinite257to384Pass447

def InwardFinite257to384Box451 : InwardFiniteBox := ⟨337,340,378302368699121664,3458764513820540928,336,456⟩
def InwardFinite257to384Tree451 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass451 : InwardFinite257to384Tree451.checkFold InwardFinite257to384Box451=true := by decide +kernel
theorem InwardFinite257to384Cert451 : InwardFinite257to384Box451.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree451 InwardFinite257to384Pass451

def InwardFinite257to384Box453 : InwardFiniteBox := ⟨337,340,378302368699121664,1143914305352105984,456,1216⟩
def InwardFinite257to384Tree453 : InwardFiniteTree := (.splitA 752 (.splitA 576 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 (.splitA 656 .leaf .leaf) (.splitA 656 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 928 .leaf (.splitQ 567453553048682496 .leaf .leaf)) (.splitA 928 (.splitA 832 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass453 : InwardFinite257to384Tree453.checkFold InwardFinite257to384Box453=true := by decide +kernel
theorem InwardFinite257to384Cert453 : InwardFinite257to384Box453.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree453 InwardFinite257to384Pass453

end SharpKL
