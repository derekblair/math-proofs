import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box720 : InwardFiniteBox := ⟨257,320,2684145377912815616,3458764513820540928,22016,39936⟩
def InwardFinite257to384Tree720 : InwardFiniteTree := (.splitN 288 .skip (.splitN 296 .skip (.splitQ 3071454945866678272 (.splitQ 2972375754064527360 (.splitQ 2900318160026599424 (.splitA 29184 (.splitQ 2792231768969707520 (.splitA 25600 .leaf .leaf) (.splitN 308 .skip .leaf)) (.splitQ 2792231768969707520 (.splitA 35840 .leaf .leaf) (.splitN 308 .skip (.splitA 32768 .leaf .leaf)))) .skip) .skip) .skip)))
theorem InwardFinite257to384Pass720 : InwardFinite257to384Tree720.checkFold InwardFinite257to384Box720=true := by decide +kernel
theorem InwardFinite257to384Cert720 : InwardFinite257to384Box720.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree720 InwardFinite257to384Pass720

def InwardFinite257to384Box723 : InwardFiniteBox := ⟨321,384,16,327680,12032,39936⟩
def InwardFinite257to384Tree723 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass723 : InwardFinite257to384Tree723.checkFold InwardFinite257to384Box723=true := by decide +kernel
theorem InwardFinite257to384Cert723 : InwardFinite257to384Box723.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree723 InwardFinite257to384Pass723

def InwardFinite257to384Box725 : InwardFiniteBox := ⟨321,384,327680,520093696,12032,39936⟩
def InwardFinite257to384Tree725 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass725 : InwardFinite257to384Tree725.checkFold InwardFinite257to384Box725=true := by decide +kernel
theorem InwardFinite257to384Cert725 : InwardFinite257to384Box725.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree725 InwardFinite257to384Pass725

def InwardFinite257to384Box727 : InwardFiniteBox := ⟨321,384,520093696,8725724278030336,12032,39936⟩
def InwardFinite257to384Tree727 : InwardFiniteTree := (.splitA 22016 .leaf .leaf)
theorem InwardFinite257to384Pass727 : InwardFinite257to384Tree727.checkFold InwardFinite257to384Box727=true := by decide +kernel
theorem InwardFinite257to384Cert727 : InwardFinite257to384Box727.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree727 InwardFinite257to384Pass727

def InwardFinite257to384Box729 : InwardFiniteBox := ⟨321,384,8725724278030336,139611588448485376,12032,39936⟩
def InwardFinite257to384Tree729 : InwardFiniteTree := (.splitQ 69805794224242688 (.splitA 22016 (.splitQ 25895697857380352 .leaf (.splitA 15616 .leaf .leaf)) (.splitQ 25895697857380352 (.splitA 29184 .leaf .leaf) (.splitQ 42784196460019712 .leaf (.splitA 29184 .leaf .leaf)))) (.splitA 22016 (.splitA 15616 .leaf (.splitQ 103582791429521408 .leaf .leaf)) (.splitQ 103582791429521408 (.splitA 29184 .leaf .leaf) (.splitA 29184 .leaf .leaf))))
theorem InwardFinite257to384Pass729 : InwardFinite257to384Tree729.checkFold InwardFinite257to384Box729=true := by decide +kernel
theorem InwardFinite257to384Cert729 : InwardFinite257to384Box729.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree729 InwardFinite257to384Pass729

def InwardFinite257to384Box731 : InwardFiniteBox := ⟨321,384,139611588448485376,423338364972826624,12032,39936⟩
def InwardFinite257to384Tree731 : InwardFiniteTree := (.splitQ 279223176896970752 (.splitA 22016 (.splitQ 207165582859042816 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 207165582859042816 (.splitA 29184 .leaf (.splitQ 171136785840078848 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 243194379878006784 .leaf .leaf)))) (.splitA 22016 (.splitQ 351280770934898688 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 351280770934898688 (.splitA 29184 .leaf (.splitQ 315251973915934720 .leaf .leaf)) (.splitA 29184 .leaf .leaf))))
theorem InwardFinite257to384Pass731 : InwardFinite257to384Tree731.checkFold InwardFinite257to384Box731=true := by decide +kernel
theorem InwardFinite257to384Cert731 : InwardFinite257to384Box731.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree731 InwardFinite257to384Pass731

def InwardFinite257to384Box732 : InwardFiniteBox := ⟨321,384,423338364972826624,720575940379279360,12032,39936⟩
def InwardFinite257to384Tree732 : InwardFiniteTree := (.splitA 22016 (.splitQ 567453553048682496 (.splitA 15616 .leaf (.splitQ 495395959010754560 .leaf .leaf)) (.splitA 15616 .leaf (.splitQ 639511147086610432 .leaf .leaf))) (.splitQ 567453553048682496 (.splitQ 495395959010754560 (.splitA 29184 .leaf .leaf) (.splitA 29184 .leaf .leaf)) (.splitA 29184 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass732 : InwardFinite257to384Tree732.checkFold InwardFinite257to384Box732=true := by decide +kernel
theorem InwardFinite257to384Cert732 : InwardFinite257to384Box732.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree732 InwardFinite257to384Pass732

def InwardFinite257to384Box736 : InwardFiniteBox := ⟨321,384,720575940379279360,1062849512059437056,12032,39936⟩
def InwardFinite257to384Tree736 : InwardFiniteTree := (.splitA 22016 (.splitQ 891712726219358208 (.splitA 15616 (.splitQ 801640733671948288 .leaf .leaf) (.splitQ 801640733671948288 .leaf .leaf)) (.splitA 15616 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf))) (.splitQ 891712726219358208 (.splitA 29184 (.splitQ 801640733671948288 .leaf .leaf) (.splitQ 801640733671948288 .leaf (.splitQ 846676729945653248 .leaf .leaf))) (.splitA 29184 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf (.splitQ 1017813515785732096 .leaf .leaf)))))
theorem InwardFinite257to384Pass736 : InwardFinite257to384Tree736.checkFold InwardFinite257to384Box736=true := by decide +kernel
theorem InwardFinite257to384Cert736 : InwardFinite257to384Box736.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree736 InwardFinite257to384Pass736

def InwardFinite257to384Box737 : InwardFiniteBox := ⟨321,384,1062849512059437056,1405123083739594752,12032,39936⟩
def InwardFinite257to384Tree737 : InwardFiniteTree := (.splitA 22016 (.splitQ 1233986297899515904 (.splitA 15616 (.splitQ 1143914305352105984 .leaf .leaf) (.splitQ 1143914305352105984 .leaf .leaf)) (.splitA 15616 (.splitQ 1315051091192184832 .leaf .leaf) (.splitQ 1315051091192184832 .leaf .leaf))) (.splitQ 1233986297899515904 (.splitA 29184 (.splitQ 1143914305352105984 .leaf .leaf) (.splitQ 1143914305352105984 .leaf (.splitQ 1188950301625810944 .leaf .leaf))) (.splitA 29184 (.splitQ 1315051091192184832 .leaf .leaf) (.splitQ 1315051091192184832 .leaf (.splitA 35840 .leaf .leaf)))))
theorem InwardFinite257to384Pass737 : InwardFinite257to384Tree737.checkFold InwardFinite257to384Box737=true := by decide +kernel
theorem InwardFinite257to384Cert737 : InwardFinite257to384Box737.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree737 InwardFinite257to384Pass737

def InwardFinite257to384Box739 : InwardFiniteBox := ⟨321,384,1405123083739594752,2089670227099910144,12032,22016⟩
def InwardFinite257to384Tree739 : InwardFiniteTree := (.splitQ 1747396655419752448 (.splitQ 1576259869579673600 (.splitA 15616 (.splitQ 1486187877032263680 .leaf .leaf) (.splitQ 1486187877032263680 .leaf .leaf)) (.splitA 15616 (.splitQ 1657324662872342528 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 1918533441259831296 (.splitQ 1828461448712421376 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 1918533441259831296 (.splitA 18432 .leaf (.splitQ 1828461448712421376 .leaf .leaf)) (.splitA 18432 .leaf (.splitQ 1999598234552500224 .leaf .leaf)))))
theorem InwardFinite257to384Pass739 : InwardFinite257to384Tree739.checkFold InwardFinite257to384Box739=true := by decide +kernel
theorem InwardFinite257to384Cert739 : InwardFinite257to384Box739.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree739 InwardFinite257to384Pass739

def InwardFinite257to384Box740 : InwardFiniteBox := ⟨321,384,1405123083739594752,2089670227099910144,22016,39936⟩
def InwardFinite257to384Tree740 : InwardFiniteTree := (.splitQ 1747396655419752448 (.splitQ 1576259869579673600 (.splitA 29184 (.splitQ 1486187877032263680 .leaf .leaf) (.splitQ 1486187877032263680 .leaf (.splitA 35840 .leaf .leaf))) (.splitA 29184 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf (.splitA 35840 .leaf .leaf)))) (.splitQ 1918533441259831296 (.splitA 29184 (.splitQ 1828461448712421376 .leaf .leaf) (.splitQ 1828461448712421376 (.splitA 35840 .leaf .leaf) (.splitA 35840 .leaf .leaf))) (.splitA 29184 (.splitQ 1999598234552500224 .leaf .leaf) (.splitQ 1999598234552500224 (.splitA 32768 .leaf .leaf) (.splitA 35840 .leaf .leaf)))))
theorem InwardFinite257to384Pass740 : InwardFinite257to384Tree740.checkFold InwardFinite257to384Box740=true := by decide +kernel
theorem InwardFinite257to384Cert740 : InwardFinite257to384Box740.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree740 InwardFinite257to384Pass740

end SharpKL
