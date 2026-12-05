import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box579 : InwardFiniteBox := ⟨369,372,1504202275541745664,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree579 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1990591035297759232 (.splitA 848 (.splitA 704 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitA 1056 (.splitA 944 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitQ 1747396655419752448 .leaf .leaf))) (.splitA 976 (.splitN 370 (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitA 864 .leaf .leaf)) (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitA 864 .leaf (.splitQ 2621094983129628672 .leaf .leaf)))) (.splitQ 2720174174931779584 (.splitQ 2350879005487398912 (.splitA 1120 (.splitQ 2170735020392579072 .leaf .leaf) .leaf) (.splitA 1120 (.splitN 370 .leaf .leaf) .leaf)) (.splitN 370 (.splitQ 2900318160026599424 .leaf .leaf) (.splitQ 2900318160026599424 .leaf .leaf))))))
theorem InwardFinite257to384Pass579 : InwardFinite257to384Tree579.checkFold InwardFinite257to384Box579=true := by decide +kernel
theorem InwardFinite257to384Cert579 : InwardFinite257to384Box579.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree579 InwardFinite257to384Pass579

def InwardFinite257to384Box581 : InwardFiniteBox := ⟨373,376,855683929200394240,3458764513820540928,336,456⟩
def InwardFinite257to384Tree581 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass581 : InwardFinite257to384Tree581.checkFold InwardFinite257to384Box581=true := by decide +kernel
theorem InwardFinite257to384Cert581 : InwardFinite257to384Box581.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree581 InwardFinite257to384Pass581

def InwardFinite257to384Box583 : InwardFiniteBox := ⟨373,376,855683929200394240,1504202275541745664,456,1216⟩
def InwardFinite257to384Tree583 : InwardFiniteTree := (.splitA 752 (.splitA 576 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 (.splitA 656 .leaf .leaf) (.splitA 656 .leaf .leaf))) (.splitA 928 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 .leaf (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass583 : InwardFinite257to384Tree583.checkFold InwardFinite257to384Box583=true := by decide +kernel
theorem InwardFinite257to384Cert583 : InwardFinite257to384Box583.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree583 InwardFinite257to384Pass583

def InwardFinite257to384Box585 : InwardFiniteBox := ⟨373,376,1504202275541745664,3458764513820540928,456,928⟩
def InwardFinite257to384Tree585 : InwardFiniteTree := (.splitA 528 .leaf (.splitQ 1990591035297759232 (.splitA 720 (.splitA 624 .leaf .leaf) (.splitA 816 .leaf (.splitQ 1747396655419752448 .leaf .leaf))) (.splitN 374 (.splitA 624 .leaf (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitQ 2621094983129628672 .leaf .leaf))) (.splitA 624 .leaf (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitQ 2621094983129628672 .leaf .leaf))))))
theorem InwardFinite257to384Pass585 : InwardFinite257to384Tree585.checkFold InwardFinite257to384Box585=true := by decide +kernel
theorem InwardFinite257to384Cert585 : InwardFinite257to384Box585.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree585 InwardFinite257to384Pass585

def InwardFinite257to384Box586 : InwardFiniteBox := ⟨373,376,1504202275541745664,3458764513820540928,928,1216⟩
def InwardFinite257to384Tree586 : InwardFiniteTree := (.splitQ 2476979795053772800 (.splitQ 1990591035297759232 (.splitA 1024 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitA 1024 (.splitQ 2233785415175766016 .leaf .leaf) (.splitQ 2233785415175766016 .leaf (.splitA 1120 .leaf .leaf)))) (.splitQ 2963368554809786368 (.splitA 1120 (.splitN 374 (.splitQ 2720174174931779584 .leaf .leaf) (.splitQ 2720174174931779584 .leaf .leaf)) (.splitQ 2720174174931779584 .leaf .leaf)) (.splitN 374 .leaf (.splitA 1120 .leaf .leaf))))
theorem InwardFinite257to384Pass586 : InwardFinite257to384Tree586.checkFold InwardFinite257to384Box586=true := by decide +kernel
theorem InwardFinite257to384Cert586 : InwardFinite257to384Box586.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree586 InwardFinite257to384Pass586

def InwardFinite257to384Box588 : InwardFiniteBox := ⟨369,376,69805794224242688,1720375057655529472,1216,1888⟩
def InwardFinite257to384Tree588 : InwardFiniteTree := (.splitQ 855683929200394240 (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 1536 .leaf .leaf)) (.splitQ 1288029493427961856 (.splitA 1536 (.splitQ 1071856711314178048 .leaf .leaf) .leaf) (.splitA 1536 (.splitA 1376 .leaf .leaf) (.splitQ 1504202275541745664 .leaf .leaf))))
theorem InwardFinite257to384Pass588 : InwardFinite257to384Tree588.checkFold InwardFinite257to384Box588=true := by decide +kernel
theorem InwardFinite257to384Cert588 : InwardFinite257to384Box588.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree588 InwardFinite257to384Pass588

def InwardFinite257to384Box590 : InwardFiniteBox := ⟨369,376,1720375057655529472,2585066186110664704,1216,1888⟩
def InwardFinite257to384Tree590 : InwardFiniteTree := (.splitA 1536 (.splitQ 2152720621883097088 (.splitA 1376 (.splitQ 1936547839769313280 .leaf .leaf) (.splitQ 1936547839769313280 .leaf .leaf)) (.splitA 1376 (.splitN 372 (.splitQ 2368893403996880896 .leaf .leaf) (.splitQ 2368893403996880896 .leaf .leaf)) (.splitQ 2368893403996880896 .leaf (.splitN 372 .leaf .leaf)))) (.splitQ 2152720621883097088 (.splitQ 1936547839769313280 .leaf .leaf) (.splitA 1696 (.splitQ 2368893403996880896 .leaf .leaf) (.splitQ 2368893403996880896 .leaf .leaf))))
theorem InwardFinite257to384Pass590 : InwardFinite257to384Tree590.checkFold InwardFinite257to384Box590=true := by decide +kernel
theorem InwardFinite257to384Cert590 : InwardFinite257to384Box590.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree590 InwardFinite257to384Pass590

def InwardFinite257to384Box591 : InwardFiniteBox := ⟨369,376,2585066186110664704,3458764513820540928,1216,1888⟩
def InwardFinite257to384Tree591 : InwardFiniteTree := (.splitA 1536 (.splitN 372 (.splitQ 3017411750338232320 (.splitA 1376 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitA 1376 (.splitN 370 .leaf .leaf) (.splitN 370 .leaf .leaf))) (.splitQ 3017411750338232320 (.splitA 1376 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitA 1376 (.splitN 374 .leaf .leaf) (.splitN 374 .leaf .leaf)))) (.splitQ 3017411750338232320 (.splitN 372 (.splitA 1696 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitA 1696 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf))) (.splitN 372 (.splitA 1696 (.splitN 370 .leaf .leaf) (.splitQ 3233584532452016128 .leaf .leaf)) (.splitA 1696 (.splitQ 3233584532452016128 .leaf .leaf) (.splitQ 3233584532452016128 .leaf .leaf)))))
theorem InwardFinite257to384Pass591 : InwardFinite257to384Tree591.checkFold InwardFinite257to384Box591=true := by decide +kernel
theorem InwardFinite257to384Cert591 : InwardFinite257to384Box591.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree591 InwardFinite257to384Pass591

def InwardFinite257to384Box593 : InwardFiniteBox := ⟨377,384,272678883688448,3458764513820540928,192,336⟩
def InwardFinite257to384Tree593 : InwardFiniteTree := (.splitQ 69805794224242688 (.splitA 244 .leaf .leaf) (.splitQ 2585066186110664704 (.splitN 380 (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf)) .leaf))
theorem InwardFinite257to384Pass593 : InwardFinite257to384Tree593.checkFold InwardFinite257to384Box593=true := by decide +kernel
theorem InwardFinite257to384Cert593 : InwardFinite257to384Box593.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree593 InwardFinite257to384Pass593

def InwardFinite257to384Box595 : InwardFiniteBox := ⟨377,384,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree595 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass595 : InwardFinite257to384Tree595.checkFold InwardFinite257to384Box595=true := by decide +kernel
theorem InwardFinite257to384Cert595 : InwardFinite257to384Box595.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree595 InwardFinite257to384Pass595

end SharpKL
