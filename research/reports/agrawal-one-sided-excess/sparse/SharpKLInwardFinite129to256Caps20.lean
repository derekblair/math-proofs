import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box725 : InwardFiniteBox := ⟨221,224,720575940379279360,972777519512027136,816,2048⟩
def InwardFinite129to256Tree725 : InwardFiniteTree := (.splitA 1312 (.splitA 1120 (.splitA 1008 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitA 1664 (.splitA 1472 .leaf .leaf) (.splitA 1856 .leaf .leaf)))
theorem InwardFinite129to256Pass725 : InwardFinite129to256Tree725.checkFold InwardFinite129to256Box725=true := by decide +kernel
theorem InwardFinite129to256Cert725 : InwardFinite129to256Box725.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree725 InwardFinite129to256Pass725

def InwardFinite129to256Box727 : InwardFiniteBox := ⟨221,222,972777519512027136,2305843009213693952,816,2048⟩
def InwardFinite129to256Tree727 : InwardFiniteTree := (.splitA 992 .leaf (.splitQ 1152921504606846976 (.splitA 1504 (.splitA 1216 .leaf .leaf) (.splitA 1760 .leaf .leaf)) (.splitQ 2017612633061982208 (.splitA 1760 (.splitQ 1369094286720630784 (.splitA 1344 .leaf (.splitA 1536 .leaf .leaf)) (.splitA 1536 (.splitN 221 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf))) (.splitQ 1585267068834414592 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf))) .skip)))
theorem InwardFinite129to256Pass727 : InwardFinite129to256Tree727.checkFold InwardFinite129to256Box727=true := by decide +kernel
theorem InwardFinite129to256Cert727 : InwardFinite129to256Box727.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree727 InwardFinite129to256Pass727

def InwardFinite129to256Box728 : InwardFiniteBox := ⟨223,224,972777519512027136,2305843009213693952,816,2048⟩
def InwardFinite129to256Tree728 : InwardFiniteTree := (.splitA 992 .leaf (.splitQ 1152921504606846976 (.splitA 1504 (.splitA 1216 .leaf .leaf) (.splitA 1760 .leaf .leaf)) (.splitA 1216 .leaf (.splitQ 1441151880758558720 (.splitA 1632 (.splitA 1408 .leaf .leaf) (.splitA 1824 .leaf (.splitQ 1297036692682702848 .leaf .leaf))) (.splitQ 2089670227099910144 (.splitA 1824 (.splitQ 1585267068834414592 (.splitA 1504 .leaf .leaf) (.splitA 1664 (.splitN 223 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf))) (.splitQ 1729382256910270464 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf))) .skip)))))
theorem InwardFinite129to256Pass728 : InwardFinite129to256Tree728.checkFold InwardFinite129to256Box728=true := by decide +kernel
theorem InwardFinite129to256Cert728 : InwardFinite129to256Box728.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree728 InwardFinite129to256Pass728

def InwardFinite129to256Box730 : InwardFiniteBox := ⟨221,224,486388759756013568,1044835113549955072,2048,3072⟩
def InwardFinite129to256Tree730 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 2560 .leaf .leaf) (.splitA 2560 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf)))
theorem InwardFinite129to256Pass730 : InwardFinite129to256Tree730.checkFold InwardFinite129to256Box730=true := by decide +kernel
theorem InwardFinite129to256Cert730 : InwardFinite129to256Box730.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree730 InwardFinite129to256Pass730

def InwardFinite129to256Box732 : InwardFiniteBox := ⟨221,224,1044835113549955072,1585267068834414592,2048,3072⟩
def InwardFinite129to256Tree732 : InwardFiniteTree := (.splitA 2560 (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 2304 .leaf .leaf) (.splitA 2304 .leaf .leaf)) (.splitA 2304 (.splitN 222 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf))) (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 .leaf .leaf) (.splitA 2816 (.splitQ 1513209474796486656 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass732 : InwardFinite129to256Tree732.checkFold InwardFinite129to256Box732=true := by decide +kernel
theorem InwardFinite129to256Cert732 : InwardFinite129to256Box732.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree732 InwardFinite129to256Pass732

def InwardFinite129to256Box733 : InwardFiniteBox := ⟨221,224,1585267068834414592,2305843009213693952,2048,3072⟩
def InwardFinite129to256Tree733 : InwardFiniteTree := (.splitQ 2089670227099910144 (.splitA 2560 (.splitQ 1801439850948198400 (.splitA 2304 (.splitN 222 .leaf .leaf) (.splitN 222 .leaf .leaf)) (.splitN 222 (.splitQ 2017612633061982208 (.splitA 2304 .leaf (.splitQ 1873497444986126336 .leaf .leaf)) .skip) (.splitA 2304 (.splitQ 1945555039024054272 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf)))) (.splitQ 1801439850948198400 (.splitA 2816 (.splitN 222 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitN 222 (.splitQ 2017612633061982208 (.splitA 2816 (.splitQ 1945555039024054272 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf)) .skip) (.splitQ 1945555039024054272 (.splitA 2816 .leaf .leaf) (.splitA 2816 .leaf .leaf))))) .skip)
theorem InwardFinite129to256Pass733 : InwardFinite129to256Tree733.checkFold InwardFinite129to256Box733=true := by decide +kernel
theorem InwardFinite129to256Cert733 : InwardFinite129to256Box733.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree733 InwardFinite129to256Pass733

def InwardFinite129to256Box736 : InwardFiniteBox := ⟨209,224,16,327680,3072,6016⟩
def InwardFinite129to256Tree736 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass736 : InwardFinite129to256Tree736.checkFold InwardFinite129to256Box736=true := by decide +kernel
theorem InwardFinite129to256Cert736 : InwardFinite129to256Box736.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree736 InwardFinite129to256Pass736

def InwardFinite129to256Box738 : InwardFiniteBox := ⟨209,224,327680,1477743627730944,3072,6016⟩
def InwardFinite129to256Tree738 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass738 : InwardFinite129to256Tree738.checkFold InwardFinite129to256Box738=true := by decide +kernel
theorem InwardFinite129to256Cert738 : InwardFinite129to256Box738.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree738 InwardFinite129to256Pass738

def InwardFinite129to256Box740 : InwardFiniteBox := ⟨209,224,1477743627730944,378302368699121664,3072,6016⟩
def InwardFinite129to256Tree740 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf)) (.splitQ 261208778387488768 (.splitA 4032 .leaf (.splitQ 153122387330596864 .leaf .leaf)) (.splitA 4032 .leaf .leaf)))
theorem InwardFinite129to256Pass740 : InwardFinite129to256Tree740.checkFold InwardFinite129to256Box740=true := by decide +kernel
theorem InwardFinite129to256Cert740 : InwardFinite129to256Box740.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree740 InwardFinite129to256Pass740

def InwardFinite129to256Box743 : InwardFiniteBox := ⟨209,224,378302368699121664,1044835113549955072,3072,6016⟩
def InwardFinite129to256Tree743 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitA 4032 (.splitQ 648518346341351424 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 3520 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 540431955284459520 (.splitA 4992 .leaf .leaf) .leaf) (.splitA 4992 .leaf .leaf))) (.splitA 4032 (.splitA 3520 (.splitQ 936748722493063168 .leaf .leaf) .leaf) (.splitA 4992 (.splitQ 936748722493063168 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass743 : InwardFinite129to256Tree743.checkFold InwardFinite129to256Box743=true := by decide +kernel
theorem InwardFinite129to256Cert743 : InwardFinite129to256Box743.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree743 InwardFinite129to256Pass743

def InwardFinite129to256Box744 : InwardFiniteBox := ⟨209,224,1044835113549955072,1513209474796486656,3072,6016⟩
def InwardFinite129to256Tree744 : InwardFiniteTree := (.splitA 4032 (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 3520 (.splitN 216 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitN 216 (.splitA 3520 (.splitN 212 .leaf .leaf) .leaf) (.splitA 3520 .leaf .leaf))) (.splitN 216 (.splitA 3520 (.splitN 212 .leaf .leaf) (.splitN 212 .leaf .leaf)) (.splitA 3520 (.splitN 220 .leaf .leaf) .leaf))) (.splitQ 1369094286720630784 (.splitA 4992 (.splitQ 1224979098644774912 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 4992 (.splitN 216 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf)) (.splitA 5504 .leaf .leaf))))
theorem InwardFinite129to256Pass744 : InwardFinite129to256Tree744.checkFold InwardFinite129to256Box744=true := by decide +kernel
theorem InwardFinite129to256Cert744 : InwardFinite129to256Box744.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree744 InwardFinite129to256Pass744

def InwardFinite129to256Box749 : InwardFiniteBox := ⟨209,216,1513209474796486656,1801439850948198400,3072,4032⟩
def InwardFinite129to256Tree749 : InwardFiniteTree := (.splitN 212 (.splitA 3520 (.splitQ 1657324662872342528 (.splitA 3264 .leaf .leaf) (.splitN 210 .leaf .leaf)) (.splitQ 1657324662872342528 .leaf (.splitA 3776 .leaf .leaf))) (.splitA 3520 (.splitQ 1657324662872342528 (.splitA 3264 .leaf .leaf) (.splitN 214 .leaf .leaf)) (.splitQ 1657324662872342528 .leaf (.splitA 3776 .leaf .leaf))))
theorem InwardFinite129to256Pass749 : InwardFinite129to256Tree749.checkFold InwardFinite129to256Box749=true := by decide +kernel
theorem InwardFinite129to256Cert749 : InwardFinite129to256Box749.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree749 InwardFinite129to256Pass749

def InwardFinite129to256Box750 : InwardFiniteBox := ⟨209,216,1801439850948198400,2089670227099910144,3072,4032⟩
def InwardFinite129to256Tree750 : InwardFiniteTree := (.splitQ 2017612633061982208 (.splitN 212 (.splitQ 1945555039024054272 (.splitA 3520 (.splitN 210 (.splitA 3264 .leaf .leaf) (.splitA 3264 .leaf .leaf)) (.splitN 210 (.splitA 3776 .leaf .leaf) (.splitA 3776 .leaf .leaf))) .skip) (.splitA 3520 (.splitN 214 (.splitQ 1945555039024054272 (.splitA 3264 .leaf .leaf) .skip) (.splitQ 1873497444986126336 .leaf (.splitA 3264 .leaf .leaf))) (.splitN 214 (.splitQ 1945555039024054272 .leaf .skip) (.splitQ 1945555039024054272 .leaf .leaf)))) .skip)
theorem InwardFinite129to256Pass750 : InwardFinite129to256Tree750.checkFold InwardFinite129to256Box750=true := by decide +kernel
theorem InwardFinite129to256Cert750 : InwardFinite129to256Box750.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree750 InwardFinite129to256Pass750

def InwardFinite129to256Box752 : InwardFiniteBox := ⟨217,224,1513209474796486656,1801439850948198400,3072,4032⟩
def InwardFinite129to256Tree752 : InwardFiniteTree := (.splitA 3520 (.splitN 220 (.splitQ 1657324662872342528 .leaf (.splitA 3264 .leaf .leaf)) (.splitQ 1657324662872342528 .leaf (.splitA 3264 .leaf .leaf))) (.splitQ 1657324662872342528 (.splitN 220 .leaf .leaf) (.splitN 220 (.splitA 3776 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass752 : InwardFinite129to256Tree752.checkFold InwardFinite129to256Box752=true := by decide +kernel
theorem InwardFinite129to256Cert752 : InwardFinite129to256Box752.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree752 InwardFinite129to256Pass752

def InwardFinite129to256Box753 : InwardFiniteBox := ⟨217,224,1801439850948198400,2089670227099910144,3072,4032⟩
def InwardFinite129to256Tree753 : InwardFiniteTree := (.splitN 220 (.splitQ 2017612633061982208 (.splitA 3520 (.splitN 218 (.splitQ 1945555039024054272 (.splitA 3264 .leaf .leaf) .leaf) (.splitQ 1945555039024054272 .leaf .leaf)) (.splitQ 1945555039024054272 (.splitN 218 .leaf .leaf) (.splitN 218 .leaf .leaf))) .skip) (.splitA 3520 (.splitQ 1945555039024054272 (.splitN 222 .leaf .leaf) (.splitN 222 (.splitQ 2017612633061982208 .leaf .skip) (.splitA 3264 .leaf .leaf))) (.splitQ 1945555039024054272 (.splitA 3776 .leaf .leaf) (.splitN 222 .leaf .leaf))))
theorem InwardFinite129to256Pass753 : InwardFinite129to256Tree753.checkFold InwardFinite129to256Box753=true := by decide +kernel
theorem InwardFinite129to256Cert753 : InwardFinite129to256Box753.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree753 InwardFinite129to256Pass753

def InwardFinite129to256Box755 : InwardFiniteBox := ⟨209,216,1513209474796486656,2089670227099910144,4032,6016⟩
def InwardFinite129to256Tree755 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitA 4992 (.splitQ 1657324662872342528 (.splitA 4480 (.splitN 212 .leaf .leaf) .leaf) (.splitA 4480 (.splitN 212 .leaf .leaf) (.splitN 212 .leaf .leaf))) (.splitQ 1657324662872342528 (.splitA 5504 .leaf .leaf) (.splitA 5504 .leaf .leaf))) (.splitQ 2017612633061982208 (.splitA 4992 (.splitN 212 (.splitQ 1945555039024054272 (.splitA 4480 (.splitN 210 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf)) .skip) (.splitA 4480 (.splitQ 1945555039024054272 (.splitQ 1873497444986126336 .leaf .leaf) .leaf) (.splitQ 1945555039024054272 .leaf .leaf))) (.splitN 212 (.splitQ 1945555039024054272 (.splitA 5504 .leaf .leaf) .skip) (.splitQ 1945555039024054272 (.splitA 5504 .leaf .leaf) .leaf))) .skip))
theorem InwardFinite129to256Pass755 : InwardFinite129to256Tree755.checkFold InwardFinite129to256Box755=true := by decide +kernel
theorem InwardFinite129to256Cert755 : InwardFinite129to256Box755.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree755 InwardFinite129to256Pass755

def InwardFinite129to256Box756 : InwardFiniteBox := ⟨217,224,1513209474796486656,2089670227099910144,4032,6016⟩
def InwardFinite129to256Tree756 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitA 4992 (.splitQ 1657324662872342528 (.splitA 4480 .leaf .leaf) (.splitA 4480 (.splitN 220 .leaf .leaf) .leaf)) (.splitQ 1657324662872342528 .leaf (.splitA 5504 .leaf .leaf))) (.splitA 4992 (.splitN 220 (.splitQ 2017612633061982208 (.splitA 4480 (.splitQ 1945555039024054272 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf)) .skip) (.splitQ 1945555039024054272 (.splitA 4480 .leaf .leaf) (.splitA 4480 (.splitQ 2017612633061982208 .leaf .leaf) .leaf))) (.splitQ 1945555039024054272 (.splitA 5504 (.splitN 220 .leaf .leaf) .leaf) (.splitN 220 (.splitQ 2017612633061982208 .leaf .skip) (.splitA 5504 .leaf .leaf)))))
theorem InwardFinite129to256Pass756 : InwardFinite129to256Tree756.checkFold InwardFinite129to256Box756=true := by decide +kernel
theorem InwardFinite129to256Cert756 : InwardFinite129to256Box756.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree756 InwardFinite129to256Pass756

def InwardFinite129to256Box757 : InwardFiniteBox := ⟨209,224,2089670227099910144,2305843009213693952,3072,6016⟩
def InwardFinite129to256Tree757 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass757 : InwardFinite129to256Tree757.checkFold InwardFinite129to256Box757=true := by decide +kernel
theorem InwardFinite129to256Cert757 : InwardFinite129to256Box757.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree757 InwardFinite129to256Pass757

end SharpKL
