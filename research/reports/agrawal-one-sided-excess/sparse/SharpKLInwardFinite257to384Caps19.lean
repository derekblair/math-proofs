import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box546 : InwardFiniteBox := ⟨365,368,1504202275541745664,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree546 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1990591035297759232 (.splitA 848 (.splitA 704 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitA 1056 (.splitA 944 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitQ 1747396655419752448 .leaf .leaf))) (.splitA 976 (.splitN 366 (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitA 672 .leaf (.splitQ 2621094983129628672 .leaf .leaf))) (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitA 672 .leaf (.splitQ 2621094983129628672 .leaf .leaf)))) (.splitQ 2720174174931779584 (.splitQ 2350879005487398912 (.splitA 1120 (.splitQ 2170735020392579072 .leaf .leaf) .leaf) (.splitA 1120 (.splitN 366 .leaf .leaf) .leaf)) (.splitN 366 (.splitQ 2900318160026599424 .leaf .leaf) (.splitQ 2900318160026599424 .leaf .leaf))))))
theorem InwardFinite257to384Pass546 : InwardFinite257to384Tree546.checkFold InwardFinite257to384Box546=true := by decide +kernel
theorem InwardFinite257to384Cert546 : InwardFinite257to384Box546.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree546 InwardFinite257to384Pass546

def InwardFinite257to384Box548 : InwardFiniteBox := ⟨361,368,69805794224242688,1720375057655529472,1216,1888⟩
def InwardFinite257to384Tree548 : InwardFiniteTree := (.splitQ 855683929200394240 (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 1536 .leaf .leaf)) (.splitQ 1288029493427961856 (.splitA 1536 (.splitQ 1071856711314178048 .leaf .leaf) .leaf) (.splitA 1536 (.splitA 1376 (.splitQ 1504202275541745664 .leaf .leaf) .leaf) (.splitQ 1504202275541745664 .leaf .leaf))))
theorem InwardFinite257to384Pass548 : InwardFinite257to384Tree548.checkFold InwardFinite257to384Box548=true := by decide +kernel
theorem InwardFinite257to384Cert548 : InwardFinite257to384Box548.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree548 InwardFinite257to384Pass548

def InwardFinite257to384Box550 : InwardFiniteBox := ⟨361,368,1720375057655529472,2585066186110664704,1216,1888⟩
def InwardFinite257to384Tree550 : InwardFiniteTree := (.splitA 1536 (.splitQ 2152720621883097088 (.splitA 1376 (.splitQ 1936547839769313280 .leaf (.splitN 364 .leaf .leaf)) (.splitQ 1936547839769313280 .leaf .leaf)) (.splitN 364 (.splitA 1376 (.splitQ 2368893403996880896 .leaf .leaf) (.splitQ 2368893403996880896 .leaf .leaf)) (.splitA 1376 (.splitQ 2368893403996880896 .leaf .leaf) (.splitQ 2368893403996880896 .leaf .leaf)))) (.splitQ 2152720621883097088 (.splitQ 1936547839769313280 .leaf (.splitA 1696 .leaf .leaf)) (.splitA 1696 (.splitQ 2368893403996880896 .leaf (.splitN 364 .leaf .leaf)) (.splitQ 2368893403996880896 .leaf .leaf))))
theorem InwardFinite257to384Pass550 : InwardFinite257to384Tree550.checkFold InwardFinite257to384Box550=true := by decide +kernel
theorem InwardFinite257to384Cert550 : InwardFinite257to384Box550.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree550 InwardFinite257to384Pass550

def InwardFinite257to384Box552 : InwardFiniteBox := ⟨361,368,2585066186110664704,3458764513820540928,1216,1536⟩
def InwardFinite257to384Tree552 : InwardFiniteTree := (.splitN 364 (.splitQ 3017411750338232320 (.splitA 1376 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitQ 3341670923508908032 (.splitA 1376 (.splitN 362 .leaf .leaf) (.splitN 362 .leaf .leaf)) .skip)) (.splitQ 3017411750338232320 (.splitA 1376 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitQ 3341670923508908032 (.splitA 1376 (.splitN 366 .leaf .leaf) (.splitN 366 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass552 : InwardFinite257to384Tree552.checkFold InwardFinite257to384Box552=true := by decide +kernel
theorem InwardFinite257to384Cert552 : InwardFinite257to384Box552.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree552 InwardFinite257to384Pass552

def InwardFinite257to384Box553 : InwardFiniteBox := ⟨361,368,2585066186110664704,3458764513820540928,1536,1888⟩
def InwardFinite257to384Tree553 : InwardFiniteTree := (.splitQ 3017411750338232320 (.splitN 364 (.splitA 1696 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitA 1696 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf))) (.splitQ 3341670923508908032 (.splitN 364 (.splitA 1696 (.splitN 362 .leaf .leaf) (.splitN 362 .leaf .leaf)) (.splitA 1696 (.splitN 366 .leaf .leaf) (.splitQ 3179541336923570176 .leaf .leaf))) .skip))
theorem InwardFinite257to384Pass553 : InwardFinite257to384Tree553.checkFold InwardFinite257to384Box553=true := by decide +kernel
theorem InwardFinite257to384Cert553 : InwardFinite257to384Box553.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree553 InwardFinite257to384Pass553

def InwardFinite257to384Box555 : InwardFiniteBox := ⟨369,384,16,3458764513820540928,0,31⟩
def InwardFinite257to384Tree555 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass555 : InwardFinite257to384Tree555.checkFold InwardFinite257to384Box555=true := by decide +kernel
theorem InwardFinite257to384Cert555 : InwardFinite257to384Box555.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree555 InwardFinite257to384Pass555

def InwardFinite257to384Box557 : InwardFiniteBox := ⟨369,384,16,3458764513820540928,31,90⟩
def InwardFinite257to384Tree557 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass557 : InwardFinite257to384Tree557.checkFold InwardFinite257to384Box557=true := by decide +kernel
theorem InwardFinite257to384Cert557 : InwardFinite257to384Box557.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree557 InwardFinite257to384Pass557

def InwardFinite257to384Box559 : InwardFiniteBox := ⟨369,384,16,3458764513820540928,90,192⟩
def InwardFinite257to384Tree559 : InwardFiniteTree := (.splitQ 8388608 .leaf (.splitN 376 .leaf .leaf))
theorem InwardFinite257to384Pass559 : InwardFinite257to384Tree559.checkFold InwardFinite257to384Box559=true := by decide +kernel
theorem InwardFinite257to384Cert559 : InwardFinite257to384Box559.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree559 InwardFinite257to384Pass559

def InwardFinite257to384Box561 : InwardFiniteBox := ⟨369,384,16,8388608,192,1888⟩
def InwardFinite257to384Tree561 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass561 : InwardFinite257to384Tree561.checkFold InwardFinite257to384Box561=true := by decide +kernel
theorem InwardFinite257to384Cert561 : InwardFinite257to384Box561.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree561 InwardFinite257to384Pass561

def InwardFinite257to384Box563 : InwardFiniteBox := ⟨369,384,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree563 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass563 : InwardFinite257to384Tree563.checkFold InwardFinite257to384Box563=true := by decide +kernel
theorem InwardFinite257to384Cert563 : InwardFinite257to384Box563.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree563 InwardFinite257to384Pass563

def InwardFinite257to384Box565 : InwardFiniteBox := ⟨369,384,171798691840,272678883688448,192,1888⟩
def InwardFinite257to384Tree565 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass565 : InwardFinite257to384Tree565.checkFold InwardFinite257to384Box565=true := by decide +kernel
theorem InwardFinite257to384Cert565 : InwardFinite257to384Box565.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree565 InwardFinite257to384Pass565

def InwardFinite257to384Box568 : InwardFiniteBox := ⟨369,376,272678883688448,3458764513820540928,192,336⟩
def InwardFinite257to384Tree568 : InwardFiniteTree := (.splitQ 69805794224242688 (.splitA 244 .leaf .leaf) (.splitQ 2585066186110664704 (.splitN 372 (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 1080863910568919040 (.splitQ 261208778387488768 .leaf .leaf) .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf)) .leaf))
theorem InwardFinite257to384Pass568 : InwardFinite257to384Tree568.checkFold InwardFinite257to384Box568=true := by decide +kernel
theorem InwardFinite257to384Cert568 : InwardFinite257to384Box568.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree568 InwardFinite257to384Pass568

def InwardFinite257to384Box570 : InwardFiniteBox := ⟨369,376,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree570 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass570 : InwardFinite257to384Tree570.checkFold InwardFinite257to384Box570=true := by decide +kernel
theorem InwardFinite257to384Cert570 : InwardFinite257to384Box570.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree570 InwardFinite257to384Pass570

def InwardFinite257to384Box573 : InwardFiniteBox := ⟨369,376,69805794224242688,855683929200394240,336,1216⟩
def InwardFinite257to384Tree573 : InwardFiniteTree := (.splitA 640 (.splitA 512 (.splitQ 423338364972826624 (.splitA 424 (.splitQ 207165582859042816 .leaf .leaf) .leaf) (.splitA 424 .leaf (.splitQ 639511147086610432 .leaf .leaf))) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))) (.splitA 880 (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 752 .leaf .leaf)) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass573 : InwardFinite257to384Tree573.checkFold InwardFinite257to384Box573=true := by decide +kernel
theorem InwardFinite257to384Cert573 : InwardFinite257to384Box573.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree573 InwardFinite257to384Pass573

def InwardFinite257to384Box576 : InwardFiniteBox := ⟨369,372,855683929200394240,3458764513820540928,336,456⟩
def InwardFinite257to384Tree576 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass576 : InwardFinite257to384Tree576.checkFold InwardFinite257to384Box576=true := by decide +kernel
theorem InwardFinite257to384Cert576 : InwardFinite257to384Box576.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree576 InwardFinite257to384Pass576

def InwardFinite257to384Box578 : InwardFiniteBox := ⟨369,372,855683929200394240,1504202275541745664,456,1216⟩
def InwardFinite257to384Tree578 : InwardFiniteTree := (.splitA 752 (.splitA 576 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 (.splitA 656 .leaf .leaf) (.splitA 656 .leaf .leaf))) (.splitA 928 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 .leaf (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass578 : InwardFinite257to384Tree578.checkFold InwardFinite257to384Box578=true := by decide +kernel
theorem InwardFinite257to384Cert578 : InwardFinite257to384Box578.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree578 InwardFinite257to384Pass578

end SharpKL
