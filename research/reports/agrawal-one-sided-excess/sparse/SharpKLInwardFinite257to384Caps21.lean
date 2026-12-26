import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box598 : InwardFiniteBox := ⟨377,384,69805794224242688,855683929200394240,336,1216⟩
def InwardFinite257to384Tree598 : InwardFiniteTree := (.splitA 640 (.splitA 512 (.splitQ 423338364972826624 (.splitA 424 (.splitQ 207165582859042816 .leaf .leaf) .leaf) (.splitA 424 .leaf (.splitQ 639511147086610432 .leaf .leaf))) (.splitQ 423338364972826624 .leaf (.splitQ 639511147086610432 .leaf .leaf))) (.splitA 880 (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 752 .leaf .leaf)) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass598 : InwardFinite257to384Tree598.checkFold InwardFinite257to384Box598=true := by decide +kernel
theorem InwardFinite257to384Cert598 : InwardFinite257to384Box598.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree598 InwardFinite257to384Pass598

def InwardFinite257to384Box601 : InwardFiniteBox := ⟨377,380,855683929200394240,3458764513820540928,336,456⟩
def InwardFinite257to384Tree601 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass601 : InwardFinite257to384Tree601.checkFold InwardFinite257to384Box601=true := by decide +kernel
theorem InwardFinite257to384Cert601 : InwardFinite257to384Box601.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree601 InwardFinite257to384Pass601

def InwardFinite257to384Box603 : InwardFiniteBox := ⟨377,380,855683929200394240,1504202275541745664,456,1216⟩
def InwardFinite257to384Tree603 : InwardFiniteTree := (.splitA 752 (.splitA 576 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 (.splitA 656 .leaf .leaf) (.splitA 656 .leaf .leaf))) (.splitA 928 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 .leaf (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass603 : InwardFinite257to384Tree603.checkFold InwardFinite257to384Box603=true := by decide +kernel
theorem InwardFinite257to384Cert603 : InwardFinite257to384Box603.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree603 InwardFinite257to384Pass603

def InwardFinite257to384Box605 : InwardFiniteBox := ⟨377,380,1504202275541745664,3458764513820540928,456,928⟩
def InwardFinite257to384Tree605 : InwardFiniteTree := (.splitA 528 .leaf (.splitQ 1990591035297759232 (.splitA 720 (.splitA 624 .leaf .leaf) (.splitA 816 .leaf (.splitQ 1747396655419752448 .leaf .leaf))) (.splitN 378 (.splitA 624 .leaf (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitQ 2621094983129628672 .leaf .leaf))) (.splitA 624 .leaf (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitQ 2621094983129628672 .leaf .leaf))))))
theorem InwardFinite257to384Pass605 : InwardFinite257to384Tree605.checkFold InwardFinite257to384Box605=true := by decide +kernel
theorem InwardFinite257to384Cert605 : InwardFinite257to384Box605.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree605 InwardFinite257to384Pass605

def InwardFinite257to384Box606 : InwardFiniteBox := ⟨377,380,1504202275541745664,3458764513820540928,928,1216⟩
def InwardFinite257to384Tree606 : InwardFiniteTree := (.splitQ 2476979795053772800 (.splitQ 1990591035297759232 (.splitA 1024 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitA 1024 (.splitQ 2233785415175766016 .leaf .leaf) (.splitQ 2233785415175766016 .leaf (.splitA 1120 .leaf .leaf)))) (.splitQ 2963368554809786368 (.splitA 1120 (.splitN 378 (.splitQ 2720174174931779584 .leaf .leaf) (.splitQ 2720174174931779584 .leaf .leaf)) (.splitQ 2720174174931779584 .leaf .leaf)) (.splitN 378 (.splitA 1120 .leaf .leaf) (.splitA 1120 .leaf .leaf))))
theorem InwardFinite257to384Pass606 : InwardFinite257to384Tree606.checkFold InwardFinite257to384Box606=true := by decide +kernel
theorem InwardFinite257to384Cert606 : InwardFinite257to384Box606.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree606 InwardFinite257to384Pass606

def InwardFinite257to384Box608 : InwardFiniteBox := ⟨381,384,855683929200394240,3458764513820540928,336,456⟩
def InwardFinite257to384Tree608 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass608 : InwardFinite257to384Tree608.checkFold InwardFinite257to384Box608=true := by decide +kernel
theorem InwardFinite257to384Cert608 : InwardFinite257to384Box608.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree608 InwardFinite257to384Pass608

def InwardFinite257to384Box610 : InwardFiniteBox := ⟨381,384,855683929200394240,1504202275541745664,456,1216⟩
def InwardFinite257to384Tree610 : InwardFiniteTree := (.splitA 752 (.splitA 576 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 .leaf (.splitA 656 .leaf .leaf))) (.splitA 928 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 .leaf (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass610 : InwardFinite257to384Tree610.checkFold InwardFinite257to384Box610=true := by decide +kernel
theorem InwardFinite257to384Cert610 : InwardFinite257to384Box610.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree610 InwardFinite257to384Pass610

def InwardFinite257to384Box612 : InwardFiniteBox := ⟨381,384,1504202275541745664,3458764513820540928,456,928⟩
def InwardFinite257to384Tree612 : InwardFiniteTree := (.splitA 528 .leaf (.splitQ 1990591035297759232 (.splitA 720 (.splitA 624 .leaf .leaf) (.splitA 816 .leaf (.splitQ 1747396655419752448 .leaf .leaf))) (.splitN 382 (.splitA 624 .leaf (.splitQ 2350879005487398912 (.splitA 768 .leaf .leaf) (.splitQ 2621094983129628672 .leaf .leaf))) (.splitQ 2350879005487398912 (.splitA 720 .leaf .leaf) (.splitA 624 .leaf (.splitQ 2621094983129628672 .leaf .leaf))))))
theorem InwardFinite257to384Pass612 : InwardFinite257to384Tree612.checkFold InwardFinite257to384Box612=true := by decide +kernel
theorem InwardFinite257to384Cert612 : InwardFinite257to384Box612.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree612 InwardFinite257to384Pass612

def InwardFinite257to384Box613 : InwardFiniteBox := ⟨381,384,1504202275541745664,3458764513820540928,928,1216⟩
def InwardFinite257to384Tree613 : InwardFiniteTree := (.splitQ 2476979795053772800 (.splitQ 1990591035297759232 (.splitA 1024 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitA 1024 (.splitQ 2233785415175766016 .leaf .leaf) (.splitQ 2233785415175766016 .leaf .leaf))) (.splitQ 2963368554809786368 (.splitA 1120 (.splitN 382 (.splitQ 2720174174931779584 .leaf .leaf) (.splitQ 2720174174931779584 .leaf .leaf)) (.splitQ 2720174174931779584 .leaf .leaf)) (.splitN 382 (.splitA 1120 .leaf .leaf) (.splitA 1120 .leaf .leaf))))
theorem InwardFinite257to384Pass613 : InwardFinite257to384Tree613.checkFold InwardFinite257to384Box613=true := by decide +kernel
theorem InwardFinite257to384Cert613 : InwardFinite257to384Box613.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree613 InwardFinite257to384Pass613

def InwardFinite257to384Box615 : InwardFiniteBox := ⟨377,384,69805794224242688,1720375057655529472,1216,1888⟩
def InwardFinite257to384Tree615 : InwardFiniteTree := (.splitQ 855683929200394240 (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 1536 .leaf .leaf)) (.splitQ 1288029493427961856 (.splitA 1536 .leaf .leaf) (.splitA 1536 (.splitA 1376 .leaf .leaf) .leaf)))
theorem InwardFinite257to384Pass615 : InwardFinite257to384Tree615.checkFold InwardFinite257to384Box615=true := by decide +kernel
theorem InwardFinite257to384Cert615 : InwardFinite257to384Box615.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree615 InwardFinite257to384Pass615

def InwardFinite257to384Box617 : InwardFiniteBox := ⟨377,384,1720375057655529472,2585066186110664704,1216,1888⟩
def InwardFinite257to384Tree617 : InwardFiniteTree := (.splitA 1536 (.splitQ 2152720621883097088 (.splitA 1376 (.splitQ 1936547839769313280 .leaf .leaf) (.splitQ 1936547839769313280 .leaf .leaf)) (.splitA 1376 (.splitN 380 (.splitQ 2368893403996880896 .leaf .leaf) (.splitQ 2368893403996880896 .leaf .leaf)) (.splitQ 2368893403996880896 .leaf (.splitN 380 .leaf .leaf)))) (.splitQ 2152720621883097088 (.splitQ 1936547839769313280 .leaf .leaf) (.splitA 1696 (.splitQ 2368893403996880896 .leaf .leaf) (.splitQ 2368893403996880896 .leaf .leaf))))
theorem InwardFinite257to384Pass617 : InwardFinite257to384Tree617.checkFold InwardFinite257to384Box617=true := by decide +kernel
theorem InwardFinite257to384Cert617 : InwardFinite257to384Box617.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree617 InwardFinite257to384Pass617

def InwardFinite257to384Box619 : InwardFiniteBox := ⟨377,384,2585066186110664704,3458764513820540928,1216,1536⟩
def InwardFinite257to384Tree619 : InwardFiniteTree := (.splitN 380 (.splitQ 3017411750338232320 (.splitA 1376 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitA 1376 (.splitN 378 .leaf .leaf) (.splitQ 3233584532452016128 .leaf .leaf))) (.splitQ 3017411750338232320 (.splitA 1376 (.splitQ 2801238968224448512 .leaf .leaf) (.splitQ 2801238968224448512 .leaf .leaf)) (.splitA 1376 (.splitN 382 .leaf .leaf) (.splitQ 3233584532452016128 .leaf (.splitN 382 .leaf .leaf)))))
theorem InwardFinite257to384Pass619 : InwardFinite257to384Tree619.checkFold InwardFinite257to384Box619=true := by decide +kernel
theorem InwardFinite257to384Cert619 : InwardFinite257to384Box619.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree619 InwardFinite257to384Pass619

end SharpKL
