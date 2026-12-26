import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box759 : InwardFiniteBox := ⟨209,224,16,327680,6016,12032⟩
def InwardFinite129to256Tree759 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass759 : InwardFinite129to256Tree759.checkFold InwardFinite129to256Box759=true := by decide +kernel
theorem InwardFinite129to256Cert759 : InwardFinite129to256Box759.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree759 InwardFinite129to256Pass759

def InwardFinite129to256Box761 : InwardFiniteBox := ⟨209,224,327680,1477743627730944,6016,12032⟩
def InwardFinite129to256Tree761 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass761 : InwardFinite129to256Tree761.checkFold InwardFinite129to256Box761=true := by decide +kernel
theorem InwardFinite129to256Cert761 : InwardFinite129to256Box761.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree761 InwardFinite129to256Pass761

def InwardFinite129to256Box763 : InwardFiniteBox := ⟨209,224,1477743627730944,378302368699121664,6016,12032⟩
def InwardFinite129to256Tree763 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitQ 15199648742375424 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitQ 189151184349560832 (.splitA 8064 .leaf (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 8064 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf (.splitA 9984 .leaf .leaf)))))
theorem InwardFinite129to256Pass763 : InwardFinite129to256Tree763.checkFold InwardFinite129to256Box763=true := by decide +kernel
theorem InwardFinite129to256Cert763 : InwardFinite129to256Box763.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree763 InwardFinite129to256Pass763

def InwardFinite129to256Box765 : InwardFiniteBox := ⟨209,224,378302368699121664,1513209474796486656,6016,12032⟩
def InwardFinite129to256Tree765 : InwardFiniteTree := (.splitQ 1044835113549955072 (.splitQ 612489549322387456 (.splitA 8064 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 486388759756013568 .leaf (.splitA 9984 .leaf .leaf))) (.splitQ 828662331436171264 (.splitA 8064 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 (.splitA 9984 .leaf .leaf) (.splitA 9984 .leaf .leaf))) (.splitA 8064 (.splitQ 936748722493063168 .leaf .leaf) (.splitA 9984 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))))) (.splitA 8064 (.splitQ 1224979098644774912 (.splitA 7040 .leaf .leaf) (.splitQ 1369094286720630784 (.splitA 7040 .leaf .leaf) (.splitA 7040 .leaf .leaf))) (.splitQ 1224979098644774912 (.splitA 9984 .leaf .leaf) (.splitQ 1369094286720630784 (.splitA 9984 .leaf .leaf) (.splitA 9984 .leaf .leaf)))))
theorem InwardFinite129to256Pass765 : InwardFinite129to256Tree765.checkFold InwardFinite129to256Box765=true := by decide +kernel
theorem InwardFinite129to256Cert765 : InwardFinite129to256Box765.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree765 InwardFinite129to256Pass765

def InwardFinite129to256Box768 : InwardFiniteBox := ⟨209,224,1513209474796486656,2089670227099910144,6016,8064⟩
def InwardFinite129to256Tree768 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitQ 1657324662872342528 (.splitA 7040 (.splitQ 1585267068834414592 .leaf .leaf) .leaf) (.splitA 7040 (.splitN 216 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf))) (.splitN 216 (.splitQ 2017612633061982208 (.splitA 7040 (.splitQ 1945555039024054272 (.splitQ 1873497444986126336 .leaf .leaf) (.splitN 214 .skip .leaf)) (.splitQ 1945555039024054272 .leaf .leaf)) .skip) (.splitQ 1945555039024054272 (.splitA 7040 (.splitQ 1873497444986126336 .leaf .leaf) .leaf) (.splitA 7040 (.splitQ 2017612633061982208 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass768 : InwardFinite129to256Tree768.checkFold InwardFinite129to256Box768=true := by decide +kernel
theorem InwardFinite129to256Cert768 : InwardFinite129to256Box768.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree768 InwardFinite129to256Pass768

def InwardFinite129to256Box769 : InwardFiniteBox := ⟨209,224,1513209474796486656,2089670227099910144,8064,12032⟩
def InwardFinite129to256Tree769 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitA 9984 (.splitQ 1657324662872342528 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 1657324662872342528 .leaf (.splitQ 1729382256910270464 .leaf .leaf))) (.splitA 9984 (.splitQ 1945555039024054272 (.splitA 8960 (.splitQ 1873497444986126336 .leaf .leaf) .leaf) (.splitN 212 .skip (.splitN 215 .skip (.splitA 8960 .leaf .leaf)))) (.splitQ 1945555039024054272 (.splitQ 1873497444986126336 .leaf .leaf) (.splitN 212 .skip (.splitN 215 .skip (.splitQ 2017612633061982208 .leaf .leaf))))))
theorem InwardFinite129to256Pass769 : InwardFinite129to256Tree769.checkFold InwardFinite129to256Box769=true := by decide +kernel
theorem InwardFinite129to256Cert769 : InwardFinite129to256Box769.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree769 InwardFinite129to256Pass769

def InwardFinite129to256Box770 : InwardFiniteBox := ⟨209,224,2089670227099910144,2305843009213693952,6016,12032⟩
def InwardFinite129to256Tree770 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass770 : InwardFinite129to256Tree770.checkFold InwardFinite129to256Box770=true := by decide +kernel
theorem InwardFinite129to256Cert770 : InwardFinite129to256Box770.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree770 InwardFinite129to256Pass770

def InwardFinite129to256Box773 : InwardFiniteBox := ⟨225,240,16,2305843009213693952,0,51⟩
def InwardFinite129to256Tree773 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass773 : InwardFinite129to256Tree773.checkFold InwardFinite129to256Box773=true := by decide +kernel
theorem InwardFinite129to256Cert773 : InwardFinite129to256Box773.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree773 InwardFinite129to256Pass773

def InwardFinite129to256Box776 : InwardFiniteBox := ⟨225,240,16,2305843009213693952,51,136⟩
def InwardFinite129to256Tree776 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass776 : InwardFinite129to256Tree776.checkFold InwardFinite129to256Box776=true := by decide +kernel
theorem InwardFinite129to256Cert776 : InwardFinite129to256Box776.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree776 InwardFinite129to256Pass776

def InwardFinite129to256Box779 : InwardFiniteBox := ⟨225,232,16,2305843009213693952,136,296⟩
def InwardFinite129to256Tree779 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass779 : InwardFinite129to256Tree779.checkFold InwardFinite129to256Box779=true := by decide +kernel
theorem InwardFinite129to256Cert779 : InwardFinite129to256Box779.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree779 InwardFinite129to256Pass779

def InwardFinite129to256Box781 : InwardFiniteBox := ⟨225,232,16,327680,296,3072⟩
def InwardFinite129to256Tree781 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass781 : InwardFinite129to256Tree781.checkFold InwardFinite129to256Box781=true := by decide +kernel
theorem InwardFinite129to256Cert781 : InwardFinite129to256Box781.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree781 InwardFinite129to256Pass781

def InwardFinite129to256Box783 : InwardFiniteBox := ⟨225,232,327680,520093696,296,3072⟩
def InwardFinite129to256Tree783 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass783 : InwardFinite129to256Tree783.checkFold InwardFinite129to256Box783=true := by decide +kernel
theorem InwardFinite129to256Cert783 : InwardFinite129to256Box783.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree783 InwardFinite129to256Pass783

def InwardFinite129to256Box785 : InwardFiniteBox := ⟨225,232,520093696,133143986176,296,3072⟩
def InwardFinite129to256Tree785 : InwardFiniteTree := (.splitA 928 .leaf .leaf)
theorem InwardFinite129to256Pass785 : InwardFinite129to256Tree785.checkFold InwardFinite129to256Box785=true := by decide +kernel
theorem InwardFinite129to256Cert785 : InwardFinite129to256Box785.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree785 InwardFinite129to256Pass785

def InwardFinite129to256Box787 : InwardFiniteBox := ⟨225,232,133143986176,8521215115264,296,3072⟩
def InwardFinite129to256Tree787 : InwardFiniteTree := (.splitA 928 .leaf .leaf)
theorem InwardFinite129to256Pass787 : InwardFinite129to256Tree787.checkFold InwardFinite129to256Box787=true := by decide +kernel
theorem InwardFinite129to256Cert787 : InwardFinite129to256Box787.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree787 InwardFinite129to256Pass787

def InwardFinite129to256Box789 : InwardFiniteBox := ⟨225,232,8521215115264,2305843009213693952,296,504⟩
def InwardFinite129to256Tree789 : InwardFiniteTree := (.splitQ 4362862139015168 .leaf (.splitQ 103582791429521408 (.splitA 400 .leaf .leaf) (.splitN 228 .leaf .leaf)))
theorem InwardFinite129to256Pass789 : InwardFinite129to256Tree789.checkFold InwardFinite129to256Box789=true := by decide +kernel
theorem InwardFinite129to256Cert789 : InwardFinite129to256Box789.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree789 InwardFinite129to256Pass789

def InwardFinite129to256Box791 : InwardFiniteBox := ⟨225,232,8521215115264,103582791429521408,504,3072⟩
def InwardFinite129to256Tree791 : InwardFiniteTree := (.splitA 1248 (.splitA 816 (.splitQ 9570149208162304 .leaf (.splitA 656 .leaf .leaf)) (.splitQ 9570149208162304 .leaf .leaf)) (.splitA 1888 (.splitQ 9570149208162304 .leaf .leaf) (.splitQ 9570149208162304 .leaf .leaf)))
theorem InwardFinite129to256Pass791 : InwardFinite129to256Tree791.checkFold InwardFinite129to256Box791=true := by decide +kernel
theorem InwardFinite129to256Cert791 : InwardFinite129to256Box791.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree791 InwardFinite129to256Pass791

def InwardFinite129to256Box793 : InwardFiniteBox := ⟨225,232,103582791429521408,2305843009213693952,504,816⟩
def InwardFinite129to256Tree793 : InwardFiniteTree := (.splitN 228 (.splitQ 225179981368524800 (.splitA 656 .leaf .leaf) (.splitQ 396316767208603648 (.splitA 656 .leaf .leaf) (.splitQ 1513209474796486656 (.splitN 226 .leaf (.splitQ 522417556774977536 .leaf .leaf)) .leaf))) (.splitQ 225179981368524800 (.splitA 656 .leaf .leaf) (.splitQ 396316767208603648 (.splitA 656 .leaf .leaf) (.splitN 230 (.splitQ 1513209474796486656 (.splitQ 522417556774977536 .leaf .leaf) .leaf) (.splitQ 1513209474796486656 (.splitQ 522417556774977536 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass793 : InwardFinite129to256Tree793.checkFold InwardFinite129to256Box793=true := by decide +kernel
theorem InwardFinite129to256Cert793 : InwardFinite129to256Box793.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree793 InwardFinite129to256Pass793

def InwardFinite129to256Box795 : InwardFiniteBox := ⟨225,232,103582791429521408,486388759756013568,816,3072⟩
def InwardFinite129to256Tree795 : InwardFiniteTree := (.splitA 1568 (.splitA 1088 (.splitQ 324259173170675712 (.splitQ 243194379878006784 .leaf .leaf) (.splitA 928 .leaf .leaf)) (.splitQ 324259173170675712 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf))) (.splitA 2048 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 (.splitQ 180143985094819840 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass795 : InwardFinite129to256Tree795.checkFold InwardFinite129to256Box795=true := by decide +kernel
theorem InwardFinite129to256Cert795 : InwardFinite129to256Box795.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree795 InwardFinite129to256Pass795

end SharpKL
