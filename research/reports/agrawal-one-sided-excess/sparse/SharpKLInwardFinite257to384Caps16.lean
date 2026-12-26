import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box470 : InwardFiniteBox := ⟨345,352,171798691840,378302368699121664,336,1888⟩
def InwardFinite257to384Tree470 : InwardFiniteTree := (.splitA 800 (.splitA 496 (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitA 416 .leaf .leaf) (.splitA 416 .leaf .leaf))) (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitA 640 .leaf .leaf) (.splitA 640 .leaf .leaf)))) (.splitA 1216 (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 .leaf .leaf)) (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitQ 90071992547409920 .leaf .leaf) .leaf))))
theorem InwardFinite257to384Pass470 : InwardFinite257to384Tree470.checkFold InwardFinite257to384Box470=true := by decide +kernel
theorem InwardFinite257to384Cert470 : InwardFinite257to384Box470.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree470 InwardFinite257to384Pass470

def InwardFinite257to384Box474 : InwardFiniteBox := ⟨345,348,378302368699121664,3458764513820540928,336,456⟩
def InwardFinite257to384Tree474 : InwardFiniteTree := (.splitQ 2684145377912815616 (.splitQ 2107684625609392128 (.splitQ 810647932926689280 .leaf .leaf) .leaf) .leaf)
theorem InwardFinite257to384Pass474 : InwardFinite257to384Tree474.checkFold InwardFinite257to384Box474=true := by decide +kernel
theorem InwardFinite257to384Cert474 : InwardFinite257to384Box474.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree474 InwardFinite257to384Pass474

def InwardFinite257to384Box476 : InwardFiniteBox := ⟨345,348,378302368699121664,1143914305352105984,456,1216⟩
def InwardFinite257to384Tree476 : InwardFiniteTree := (.splitA 752 (.splitA 576 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 (.splitA 656 .leaf .leaf) (.splitA 656 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 928 .leaf .leaf) (.splitA 928 (.splitA 832 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass476 : InwardFinite257to384Tree476.checkFold InwardFinite257to384Box476=true := by decide +kernel
theorem InwardFinite257to384Cert476 : InwardFinite257to384Box476.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree476 InwardFinite257to384Pass476

def InwardFinite257to384Box477 : InwardFiniteBox := ⟨345,348,1143914305352105984,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree477 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1720375057655529472 (.splitA 848 (.splitA 704 .leaf (.splitQ 1432144681503817728 .leaf .leaf)) (.splitA 1056 (.splitQ 1432144681503817728 .leaf (.splitA 944 .leaf .leaf)) (.splitQ 1432144681503817728 .leaf .leaf))) (.splitA 976 (.splitN 346 (.splitQ 3017411750338232320 (.splitQ 2044634230826205184 (.splitA 768 .leaf .leaf) (.splitA 672 .leaf (.splitQ 2287828610704211968 .leaf .leaf))) .leaf) (.splitQ 3017411750338232320 (.splitQ 2044634230826205184 (.splitA 768 .leaf .leaf) (.splitA 672 .leaf (.splitQ 2287828610704211968 .leaf .leaf))) .leaf)) (.splitQ 2152720621883097088 (.splitA 1120 (.splitQ 1936547839769313280 .leaf .leaf) .leaf) (.splitQ 2476979795053772800 (.splitA 1120 .leaf .leaf) (.splitQ 3206562934687793152 (.splitN 346 (.splitQ 2657123780148592640 .leaf .leaf) (.splitQ 2657123780148592640 .leaf .leaf)) .skip))))))
theorem InwardFinite257to384Pass477 : InwardFinite257to384Tree477.checkFold InwardFinite257to384Box477=true := by decide +kernel
theorem InwardFinite257to384Cert477 : InwardFinite257to384Box477.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree477 InwardFinite257to384Pass477

def InwardFinite257to384Box479 : InwardFiniteBox := ⟨349,352,378302368699121664,3458764513820540928,336,456⟩
def InwardFinite257to384Tree479 : InwardFiniteTree := (.splitQ 2684145377912815616 (.splitQ 2107684625609392128 (.splitQ 810647932926689280 .leaf .leaf) .leaf) .leaf)
theorem InwardFinite257to384Pass479 : InwardFinite257to384Tree479.checkFold InwardFinite257to384Box479=true := by decide +kernel
theorem InwardFinite257to384Cert479 : InwardFinite257to384Box479.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree479 InwardFinite257to384Pass479

def InwardFinite257to384Box481 : InwardFiniteBox := ⟨349,352,378302368699121664,1143914305352105984,456,1216⟩
def InwardFinite257to384Tree481 : InwardFiniteTree := (.splitA 752 (.splitA 576 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 (.splitA 656 .leaf .leaf) (.splitA 656 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 928 .leaf .leaf) (.splitA 928 (.splitA 832 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass481 : InwardFinite257to384Tree481.checkFold InwardFinite257to384Box481=true := by decide +kernel
theorem InwardFinite257to384Cert481 : InwardFinite257to384Box481.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree481 InwardFinite257to384Pass481

def InwardFinite257to384Box482 : InwardFiniteBox := ⟨349,352,1143914305352105984,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree482 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1720375057655529472 (.splitA 848 (.splitA 704 (.splitQ 1432144681503817728 .leaf .leaf) (.splitQ 1432144681503817728 .leaf .leaf)) (.splitA 1056 (.splitQ 1432144681503817728 .leaf (.splitA 944 .leaf .leaf)) (.splitQ 1432144681503817728 .leaf .leaf))) (.splitA 976 (.splitN 350 (.splitQ 3017411750338232320 (.splitQ 2044634230826205184 (.splitA 768 .leaf .leaf) (.splitA 864 .leaf (.splitQ 2531022990582218752 .leaf .leaf))) .leaf) (.splitQ 2152720621883097088 (.splitA 768 .leaf (.splitA 864 .leaf .leaf)) (.splitA 672 .leaf (.splitQ 2476979795053772800 .leaf .leaf)))) (.splitQ 2152720621883097088 (.splitA 1120 (.splitQ 1936547839769313280 .leaf .leaf) .leaf) (.splitQ 2476979795053772800 (.splitA 1120 .leaf .leaf) (.splitQ 3206562934687793152 (.splitN 350 (.splitQ 2837267765243412480 .leaf .leaf) (.splitQ 2837267765243412480 .leaf .leaf)) .skip))))))
theorem InwardFinite257to384Pass482 : InwardFinite257to384Tree482.checkFold InwardFinite257to384Box482=true := by decide +kernel
theorem InwardFinite257to384Cert482 : InwardFinite257to384Box482.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree482 InwardFinite257to384Pass482

def InwardFinite257to384Box484 : InwardFiniteBox := ⟨345,352,378302368699121664,1918533441259831296,1216,1888⟩
def InwardFinite257to384Tree484 : InwardFiniteTree := (.splitQ 1143914305352105984 (.splitQ 756604737398243328 (.splitA 1536 .leaf .leaf) (.splitA 1536 (.splitQ 945755921747804160 .leaf .leaf) .leaf)) (.splitA 1536 (.splitQ 1531223873305968640 (.splitA 1376 .leaf .leaf) (.splitA 1376 (.splitQ 1720375057655529472 .leaf .leaf) (.splitQ 1720375057655529472 .leaf .leaf))) (.splitQ 1531223873305968640 (.splitQ 1333065489701666816 .leaf .leaf) (.splitA 1696 .leaf .leaf))))
theorem InwardFinite257to384Pass484 : InwardFinite257to384Tree484.checkFold InwardFinite257to384Box484=true := by decide +kernel
theorem InwardFinite257to384Cert484 : InwardFinite257to384Box484.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree484 InwardFinite257to384Pass484

def InwardFinite257to384Box486 : InwardFiniteBox := ⟨345,352,1918533441259831296,2684145377912815616,1216,1888⟩
def InwardFinite257to384Tree486 : InwardFiniteTree := (.splitA 1536 (.splitQ 2296835809958952960 (.splitA 1376 (.splitN 348 (.splitQ 2107684625609392128 .leaf .leaf) (.splitQ 2107684625609392128 .leaf .leaf)) (.splitN 348 (.splitQ 2107684625609392128 .leaf .leaf) (.splitQ 2107684625609392128 .leaf .leaf))) (.splitN 348 (.splitA 1376 (.splitQ 2485986994308513792 .leaf .leaf) (.splitQ 2485986994308513792 .leaf .leaf)) (.splitA 1376 (.splitQ 2485986994308513792 .leaf .leaf) (.splitQ 2485986994308513792 .leaf .leaf)))) (.splitQ 2296835809958952960 (.splitA 1696 (.splitQ 2107684625609392128 .leaf .leaf) (.splitQ 2107684625609392128 .leaf .leaf)) (.splitN 348 (.splitA 1696 (.splitQ 2485986994308513792 .leaf .leaf) (.splitQ 2485986994308513792 .leaf .leaf)) (.splitA 1696 (.splitQ 2485986994308513792 .leaf .leaf) (.splitQ 2485986994308513792 .leaf .leaf)))))
theorem InwardFinite257to384Pass486 : InwardFinite257to384Tree486.checkFold InwardFinite257to384Box486=true := by decide +kernel
theorem InwardFinite257to384Cert486 : InwardFinite257to384Box486.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree486 InwardFinite257to384Pass486

end SharpKL
