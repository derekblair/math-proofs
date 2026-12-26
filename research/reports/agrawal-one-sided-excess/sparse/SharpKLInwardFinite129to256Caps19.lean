import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box688 : InwardFiniteBox := ⟨217,224,16,2305843009213693952,136,296⟩
def InwardFinite129to256Tree688 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass688 : InwardFinite129to256Tree688.checkFold InwardFinite129to256Box688=true := by decide +kernel
theorem InwardFinite129to256Cert688 : InwardFinite129to256Box688.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree688 InwardFinite129to256Pass688

def InwardFinite129to256Box690 : InwardFiniteBox := ⟨217,224,16,327680,296,3072⟩
def InwardFinite129to256Tree690 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass690 : InwardFinite129to256Tree690.checkFold InwardFinite129to256Box690=true := by decide +kernel
theorem InwardFinite129to256Cert690 : InwardFinite129to256Box690.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree690 InwardFinite129to256Pass690

def InwardFinite129to256Box692 : InwardFiniteBox := ⟨217,224,327680,520093696,296,3072⟩
def InwardFinite129to256Tree692 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass692 : InwardFinite129to256Tree692.checkFold InwardFinite129to256Box692=true := by decide +kernel
theorem InwardFinite129to256Cert692 : InwardFinite129to256Box692.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree692 InwardFinite129to256Pass692

def InwardFinite129to256Box694 : InwardFiniteBox := ⟨217,224,520093696,133143986176,296,3072⟩
def InwardFinite129to256Tree694 : InwardFiniteTree := (.splitA 928 .leaf .leaf)
theorem InwardFinite129to256Pass694 : InwardFinite129to256Tree694.checkFold InwardFinite129to256Box694=true := by decide +kernel
theorem InwardFinite129to256Cert694 : InwardFinite129to256Box694.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree694 InwardFinite129to256Pass694

def InwardFinite129to256Box696 : InwardFiniteBox := ⟨217,224,133143986176,8521215115264,296,3072⟩
def InwardFinite129to256Tree696 : InwardFiniteTree := (.splitA 928 .leaf .leaf)
theorem InwardFinite129to256Pass696 : InwardFinite129to256Tree696.checkFold InwardFinite129to256Box696=true := by decide +kernel
theorem InwardFinite129to256Cert696 : InwardFinite129to256Box696.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree696 InwardFinite129to256Pass696

def InwardFinite129to256Box698 : InwardFiniteBox := ⟨217,224,8521215115264,2305843009213693952,296,504⟩
def InwardFinite129to256Tree698 : InwardFiniteTree := (.splitQ 4362862139015168 .leaf (.splitN 220 (.splitQ 21392098230009856 .leaf .leaf) (.splitQ 21392098230009856 .leaf .leaf)))
theorem InwardFinite129to256Pass698 : InwardFinite129to256Tree698.checkFold InwardFinite129to256Box698=true := by decide +kernel
theorem InwardFinite129to256Cert698 : InwardFinite129to256Box698.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree698 InwardFinite129to256Pass698

def InwardFinite129to256Box700 : InwardFiniteBox := ⟨217,224,8521215115264,103582791429521408,504,3072⟩
def InwardFinite129to256Tree700 : InwardFiniteTree := (.splitA 1248 (.splitA 816 (.splitQ 9570149208162304 .leaf (.splitA 656 .leaf .leaf)) (.splitQ 9570149208162304 .leaf .leaf)) (.splitA 1888 (.splitQ 9570149208162304 .leaf .leaf) (.splitQ 9570149208162304 .leaf (.splitQ 56294995342131200 .leaf .leaf))))
theorem InwardFinite129to256Pass700 : InwardFinite129to256Tree700.checkFold InwardFinite129to256Box700=true := by decide +kernel
theorem InwardFinite129to256Cert700 : InwardFinite129to256Box700.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree700 InwardFinite129to256Pass700

def InwardFinite129to256Box702 : InwardFiniteBox := ⟨217,224,103582791429521408,2305843009213693952,504,816⟩
def InwardFinite129to256Tree702 : InwardFiniteTree := (.splitN 220 (.splitQ 225179981368524800 (.splitA 656 .leaf .leaf) (.splitQ 396316767208603648 (.splitA 656 .leaf .leaf) (.splitQ 1513209474796486656 (.splitN 218 .leaf .leaf) .leaf))) (.splitQ 225179981368524800 (.splitA 656 .leaf .leaf) (.splitQ 396316767208603648 (.splitA 656 .leaf .leaf) (.splitQ 1513209474796486656 (.splitN 222 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass702 : InwardFinite129to256Tree702.checkFold InwardFinite129to256Box702=true := by decide +kernel
theorem InwardFinite129to256Cert702 : InwardFinite129to256Box702.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree702 InwardFinite129to256Pass702

def InwardFinite129to256Box704 : InwardFiniteBox := ⟨217,224,103582791429521408,486388759756013568,816,3072⟩
def InwardFinite129to256Tree704 : InwardFiniteTree := (.splitA 1568 (.splitA 1088 (.splitQ 324259173170675712 (.splitQ 243194379878006784 .leaf .leaf) (.splitA 928 .leaf .leaf)) (.splitQ 324259173170675712 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf))) (.splitA 2048 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 (.splitQ 180143985094819840 .leaf .leaf) (.splitA 2560 .leaf .leaf))))
theorem InwardFinite129to256Pass704 : InwardFinite129to256Tree704.checkFold InwardFinite129to256Box704=true := by decide +kernel
theorem InwardFinite129to256Cert704 : InwardFinite129to256Box704.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree704 InwardFinite129to256Pass704

def InwardFinite129to256Box707 : InwardFiniteBox := ⟨217,220,486388759756013568,720575940379279360,816,3072⟩
def InwardFinite129to256Tree707 : InwardFiniteTree := (.splitA 1568 (.splitA 1088 (.splitA 928 .leaf .leaf) (.splitA 1312 (.splitQ 612489549322387456 .leaf .leaf) .leaf)) (.splitA 2048 (.splitA 1792 .leaf .leaf) (.splitA 2560 .leaf .leaf)))
theorem InwardFinite129to256Pass707 : InwardFinite129to256Tree707.checkFold InwardFinite129to256Box707=true := by decide +kernel
theorem InwardFinite129to256Cert707 : InwardFinite129to256Box707.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree707 InwardFinite129to256Pass707

def InwardFinite129to256Box710 : InwardFiniteBox := ⟨217,220,720575940379279360,972777519512027136,816,2048⟩
def InwardFinite129to256Tree710 : InwardFiniteTree := (.splitA 1312 (.splitA 1120 (.splitA 1008 .leaf .leaf) (.splitN 218 .leaf .leaf)) (.splitA 1664 (.splitA 1472 .leaf .leaf) (.splitA 1856 .leaf .leaf)))
theorem InwardFinite129to256Pass710 : InwardFinite129to256Tree710.checkFold InwardFinite129to256Box710=true := by decide +kernel
theorem InwardFinite129to256Cert710 : InwardFinite129to256Box710.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree710 InwardFinite129to256Pass710

def InwardFinite129to256Box712 : InwardFiniteBox := ⟨217,218,972777519512027136,2305843009213693952,816,2048⟩
def InwardFinite129to256Tree712 : InwardFiniteTree := (.splitA 992 .leaf (.splitQ 1152921504606846976 (.splitA 1504 (.splitA 1216 .leaf .leaf) (.splitA 1760 .leaf .leaf)) (.splitQ 2017612633061982208 (.splitA 1760 (.splitQ 1369094286720630784 (.splitA 1344 .leaf (.splitA 1536 .leaf .leaf)) (.splitA 1536 (.splitN 217 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf))) (.splitQ 1585267068834414592 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf))) .skip)))
theorem InwardFinite129to256Pass712 : InwardFinite129to256Tree712.checkFold InwardFinite129to256Box712=true := by decide +kernel
theorem InwardFinite129to256Cert712 : InwardFinite129to256Box712.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree712 InwardFinite129to256Pass712

def InwardFinite129to256Box713 : InwardFiniteBox := ⟨219,220,972777519512027136,2305843009213693952,816,2048⟩
def InwardFinite129to256Tree713 : InwardFiniteTree := (.splitA 992 .leaf (.splitQ 1152921504606846976 (.splitA 1504 (.splitA 1216 .leaf .leaf) (.splitA 1760 .leaf .leaf)) (.splitQ 2017612633061982208 (.splitA 1760 (.splitQ 1369094286720630784 (.splitA 1344 .leaf (.splitA 1536 .leaf .leaf)) (.splitA 1536 (.splitN 219 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf))) (.splitQ 1585267068834414592 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf))) .skip)))
theorem InwardFinite129to256Pass713 : InwardFinite129to256Tree713.checkFold InwardFinite129to256Box713=true := by decide +kernel
theorem InwardFinite129to256Cert713 : InwardFinite129to256Box713.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree713 InwardFinite129to256Pass713

def InwardFinite129to256Box715 : InwardFiniteBox := ⟨217,220,720575940379279360,1297036692682702848,2048,3072⟩
def InwardFinite129to256Tree715 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitA 2560 (.splitQ 900719925474099200 .leaf (.splitA 2304 .leaf .leaf)) (.splitQ 900719925474099200 .leaf .leaf)) (.splitA 2560 (.splitA 2304 (.splitQ 1224979098644774912 .leaf .leaf) .leaf) (.splitA 2816 .leaf .leaf)))
theorem InwardFinite129to256Pass715 : InwardFinite129to256Tree715.checkFold InwardFinite129to256Box715=true := by decide +kernel
theorem InwardFinite129to256Cert715 : InwardFinite129to256Box715.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree715 InwardFinite129to256Pass715

def InwardFinite129to256Box718 : InwardFiniteBox := ⟨217,220,1297036692682702848,1657324662872342528,2048,3072⟩
def InwardFinite129to256Tree718 : InwardFiniteTree := (.splitA 2560 (.splitQ 1513209474796486656 (.splitA 2304 (.splitN 218 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitA 2304 (.splitN 218 .leaf .leaf) (.splitN 218 .leaf .leaf))) (.splitQ 1513209474796486656 (.splitA 2816 (.splitQ 1441151880758558720 .leaf .leaf) .leaf) (.splitA 2816 .leaf .leaf)))
theorem InwardFinite129to256Pass718 : InwardFinite129to256Tree718.checkFold InwardFinite129to256Box718=true := by decide +kernel
theorem InwardFinite129to256Cert718 : InwardFinite129to256Box718.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree718 InwardFinite129to256Pass718

def InwardFinite129to256Box719 : InwardFiniteBox := ⟨217,220,1657324662872342528,2017612633061982208,2048,3072⟩
def InwardFinite129to256Tree719 : InwardFiniteTree := (.splitA 2560 (.splitN 218 (.splitQ 1801439850948198400 (.splitA 2304 .leaf .leaf) (.splitA 2304 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitA 2304 .leaf .leaf) (.splitA 2304 .leaf .leaf))) (.splitQ 1873497444986126336 (.splitN 218 (.splitA 2816 (.splitQ 1801439850948198400 .leaf .leaf) .leaf) (.splitA 2816 (.splitQ 1801439850948198400 .leaf .leaf) .leaf)) (.splitN 218 (.splitA 2816 .leaf .leaf) (.splitA 2816 .leaf .leaf))))
theorem InwardFinite129to256Pass719 : InwardFinite129to256Tree719.checkFold InwardFinite129to256Box719=true := by decide +kernel
theorem InwardFinite129to256Cert719 : InwardFinite129to256Box719.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree719 InwardFinite129to256Pass719

def InwardFinite129to256Box720 : InwardFiniteBox := ⟨217,220,2017612633061982208,2305843009213693952,2048,3072⟩
def InwardFinite129to256Tree720 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass720 : InwardFinite129to256Tree720.checkFold InwardFinite129to256Box720=true := by decide +kernel
theorem InwardFinite129to256Cert720 : InwardFinite129to256Box720.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree720 InwardFinite129to256Pass720

def InwardFinite129to256Box723 : InwardFiniteBox := ⟨221,224,486388759756013568,720575940379279360,816,2048⟩
def InwardFinite129to256Tree723 : InwardFiniteTree := (.splitA 1312 (.splitA 992 .leaf (.splitA 1120 .leaf .leaf)) (.splitA 1664 (.splitA 1472 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass723 : InwardFinite129to256Tree723.checkFold InwardFinite129to256Box723=true := by decide +kernel
theorem InwardFinite129to256Cert723 : InwardFinite129to256Box723.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree723 InwardFinite129to256Pass723

end SharpKL
