import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box617 : InwardFiniteBox := ⟨193,208,1044835113549955072,1513209474796486656,4032,7040⟩
def InwardFinite129to256Tree617 : InwardFiniteTree := (.splitA 5504 (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 4736 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 4736 (.splitN 200 (.splitA 4352 .leaf .leaf) .leaf) (.splitN 200 .leaf .leaf))) (.splitN 200 (.splitA 4736 (.splitN 196 (.splitA 4352 .leaf .leaf) .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitA 4736 (.splitA 4352 .leaf .leaf) .leaf))) (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitQ 1152921504606846976 .leaf .leaf) (.splitA 6272 .leaf .leaf)) (.splitA 6272 (.splitN 200 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf))))
theorem InwardFinite129to256Pass617 : InwardFinite129to256Tree617.checkFold InwardFinite129to256Box617=true := by decide +kernel
theorem InwardFinite129to256Cert617 : InwardFinite129to256Box617.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree617 InwardFinite129to256Pass617

def InwardFinite129to256Box622 : InwardFiniteBox := ⟨193,200,1513209474796486656,1945555039024054272,4032,5504⟩
def InwardFinite129to256Tree622 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitA 4736 (.splitN 196 (.splitQ 1657324662872342528 (.splitA 4352 .leaf .leaf) (.splitA 4352 (.splitN 194 .leaf .leaf) (.splitN 194 .leaf .leaf))) (.splitQ 1657324662872342528 (.splitA 4352 .leaf .leaf) (.splitA 4352 (.splitN 198 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)))) (.splitQ 1657324662872342528 (.splitN 196 (.splitQ 1585267068834414592 .leaf .leaf) .leaf) (.splitN 196 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)))) (.splitN 198 .skip (.splitQ 1873497444986126336 (.splitN 199 .skip (.splitA 4736 .leaf .leaf)) .skip)))
theorem InwardFinite129to256Pass622 : InwardFinite129to256Tree622.checkFold InwardFinite129to256Box622=true := by decide +kernel
theorem InwardFinite129to256Cert622 : InwardFinite129to256Box622.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree622 InwardFinite129to256Pass622

def InwardFinite129to256Box623 : InwardFiniteBox := ⟨193,200,1513209474796486656,1945555039024054272,5504,7040⟩
def InwardFinite129to256Tree623 : InwardFiniteTree := (.splitQ 1729382256910270464 (.splitA 6272 (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 .leaf .leaf) .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitQ 1873497444986126336 (.splitA 6272 (.splitN 196 (.splitQ 1801439850948198400 .leaf .skip) (.splitQ 1801439850948198400 .leaf .leaf)) (.splitN 196 .leaf .leaf)) .skip))
theorem InwardFinite129to256Pass623 : InwardFinite129to256Tree623.checkFold InwardFinite129to256Box623=true := by decide +kernel
theorem InwardFinite129to256Cert623 : InwardFinite129to256Box623.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree623 InwardFinite129to256Pass623

def InwardFinite129to256Box625 : InwardFiniteBox := ⟨201,208,1513209474796486656,1945555039024054272,4032,5504⟩
def InwardFinite129to256Tree625 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitA 4736 (.splitQ 1657324662872342528 (.splitN 204 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitN 204 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf))) (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 .leaf .leaf) (.splitN 204 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)))) (.splitN 204 (.splitQ 1873497444986126336 (.splitA 4736 (.splitA 4352 .leaf .leaf) .leaf) .skip) (.splitA 4736 (.splitA 4352 (.splitN 206 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf)) (.splitA 5120 .leaf .leaf))))
theorem InwardFinite129to256Pass625 : InwardFinite129to256Tree625.checkFold InwardFinite129to256Box625=true := by decide +kernel
theorem InwardFinite129to256Cert625 : InwardFinite129to256Box625.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree625 InwardFinite129to256Pass625

def InwardFinite129to256Box626 : InwardFiniteBox := ⟨201,208,1513209474796486656,1945555039024054272,5504,7040⟩
def InwardFinite129to256Tree626 : InwardFiniteTree := (.splitQ 1729382256910270464 (.splitA 6272 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitA 6272 (.splitQ 1873497444986126336 (.splitN 204 .leaf .leaf) (.splitN 206 .skip .leaf)) (.splitQ 1873497444986126336 (.splitQ 1801439850948198400 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass626 : InwardFinite129to256Tree626.checkFold InwardFinite129to256Box626=true := by decide +kernel
theorem InwardFinite129to256Cert626 : InwardFinite129to256Box626.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree626 InwardFinite129to256Pass626

def InwardFinite129to256Box627 : InwardFiniteBox := ⟨193,208,1945555039024054272,2089670227099910144,4032,7040⟩
def InwardFinite129to256Tree627 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass627 : InwardFinite129to256Tree627.checkFold InwardFinite129to256Box627=true := by decide +kernel
theorem InwardFinite129to256Cert627 : InwardFinite129to256Box627.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree627 InwardFinite129to256Pass627

def InwardFinite129to256Box628 : InwardFiniteBox := ⟨193,208,2089670227099910144,2305843009213693952,4032,7040⟩
def InwardFinite129to256Tree628 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass628 : InwardFinite129to256Tree628.checkFold InwardFinite129to256Box628=true := by decide +kernel
theorem InwardFinite129to256Cert628 : InwardFinite129to256Box628.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree628 InwardFinite129to256Pass628

def InwardFinite129to256Box630 : InwardFiniteBox := ⟨193,208,16,327680,7040,12032⟩
def InwardFinite129to256Tree630 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass630 : InwardFinite129to256Tree630.checkFold InwardFinite129to256Box630=true := by decide +kernel
theorem InwardFinite129to256Cert630 : InwardFinite129to256Box630.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree630 InwardFinite129to256Pass630

def InwardFinite129to256Box632 : InwardFiniteBox := ⟨193,208,327680,1477743627730944,7040,12032⟩
def InwardFinite129to256Tree632 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass632 : InwardFinite129to256Tree632.checkFold InwardFinite129to256Box632=true := by decide +kernel
theorem InwardFinite129to256Cert632 : InwardFinite129to256Box632.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree632 InwardFinite129to256Pass632

def InwardFinite129to256Box634 : InwardFiniteBox := ⟨193,208,1477743627730944,378302368699121664,7040,12032⟩
def InwardFinite129to256Tree634 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitQ 15199648742375424 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 189151184349560832 (.splitA 8960 .leaf .leaf) (.splitQ 261208778387488768 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf))))
theorem InwardFinite129to256Pass634 : InwardFinite129to256Tree634.checkFold InwardFinite129to256Box634=true := by decide +kernel
theorem InwardFinite129to256Cert634 : InwardFinite129to256Box634.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree634 InwardFinite129to256Pass634

def InwardFinite129to256Box636 : InwardFiniteBox := ⟨193,208,378302368699121664,1513209474796486656,7040,12032⟩
def InwardFinite129to256Tree636 : InwardFiniteTree := (.splitQ 1044835113549955072 (.splitQ 612489549322387456 (.splitQ 486388759756013568 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 828662331436171264 (.splitA 8960 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 8960 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)))) (.splitQ 1224979098644774912 (.splitA 8960 (.splitQ 1152921504606846976 .leaf .leaf) (.splitA 10496 .leaf .leaf)) (.splitA 8960 (.splitQ 1369094286720630784 (.splitA 7808 .leaf .leaf) (.splitA 7808 .leaf .leaf)) (.splitQ 1369094286720630784 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf)))))
theorem InwardFinite129to256Pass636 : InwardFinite129to256Tree636.checkFold InwardFinite129to256Box636=true := by decide +kernel
theorem InwardFinite129to256Cert636 : InwardFinite129to256Box636.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree636 InwardFinite129to256Pass636

def InwardFinite129to256Box637 : InwardFiniteBox := ⟨193,208,1513209474796486656,2305843009213693952,7040,12032⟩
def InwardFinite129to256Tree637 : InwardFiniteTree := (.splitQ 2089670227099910144 (.splitQ 1945555039024054272 (.splitA 8960 (.splitQ 1801439850948198400 (.splitQ 1657324662872342528 (.splitA 7808 (.splitN 200 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitA 7808 (.splitN 200 .leaf .leaf) (.splitN 200 (.splitQ 1729382256910270464 .leaf .leaf) .leaf))) (.splitN 196 .skip (.splitN 199 .skip (.splitA 7808 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf))))) (.splitQ 1729382256910270464 (.splitA 10496 (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 .leaf .leaf) .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitQ 1873497444986126336 (.splitA 10496 (.splitN 200 (.splitQ 1801439850948198400 .leaf .leaf) .leaf) (.splitQ 1801439850948198400 .leaf .leaf)) (.splitN 204 .skip .leaf)))) .skip) .skip)
theorem InwardFinite129to256Pass637 : InwardFinite129to256Tree637.checkFold InwardFinite129to256Box637=true := by decide +kernel
theorem InwardFinite129to256Cert637 : InwardFinite129to256Box637.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree637 InwardFinite129to256Pass637

def InwardFinite129to256Box639 : InwardFiniteBox := ⟨209,224,16,2305843009213693952,0,51⟩
def InwardFinite129to256Tree639 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass639 : InwardFinite129to256Tree639.checkFold InwardFinite129to256Box639=true := by decide +kernel
theorem InwardFinite129to256Cert639 : InwardFinite129to256Box639.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree639 InwardFinite129to256Pass639

def InwardFinite129to256Box642 : InwardFiniteBox := ⟨209,224,16,2305843009213693952,51,136⟩
def InwardFinite129to256Tree642 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass642 : InwardFinite129to256Tree642.checkFold InwardFinite129to256Box642=true := by decide +kernel
theorem InwardFinite129to256Cert642 : InwardFinite129to256Box642.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree642 InwardFinite129to256Pass642

def InwardFinite129to256Box645 : InwardFiniteBox := ⟨209,216,16,2305843009213693952,136,296⟩
def InwardFinite129to256Tree645 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass645 : InwardFinite129to256Tree645.checkFold InwardFinite129to256Box645=true := by decide +kernel
theorem InwardFinite129to256Cert645 : InwardFinite129to256Box645.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree645 InwardFinite129to256Pass645

def InwardFinite129to256Box647 : InwardFiniteBox := ⟨209,216,16,327680,296,3072⟩
def InwardFinite129to256Tree647 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass647 : InwardFinite129to256Tree647.checkFold InwardFinite129to256Box647=true := by decide +kernel
theorem InwardFinite129to256Cert647 : InwardFinite129to256Box647.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree647 InwardFinite129to256Pass647

def InwardFinite129to256Box649 : InwardFiniteBox := ⟨209,216,327680,520093696,296,3072⟩
def InwardFinite129to256Tree649 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass649 : InwardFinite129to256Tree649.checkFold InwardFinite129to256Box649=true := by decide +kernel
theorem InwardFinite129to256Cert649 : InwardFinite129to256Box649.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree649 InwardFinite129to256Pass649

def InwardFinite129to256Box651 : InwardFiniteBox := ⟨209,216,520093696,133143986176,296,3072⟩
def InwardFinite129to256Tree651 : InwardFiniteTree := (.splitA 928 .leaf .leaf)
theorem InwardFinite129to256Pass651 : InwardFinite129to256Tree651.checkFold InwardFinite129to256Box651=true := by decide +kernel
theorem InwardFinite129to256Cert651 : InwardFinite129to256Box651.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree651 InwardFinite129to256Pass651

end SharpKL
