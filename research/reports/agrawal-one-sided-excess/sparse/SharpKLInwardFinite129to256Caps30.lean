import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1085 : InwardFiniteBox := ⟨161,184,1224979098644774912,1513209474796486656,12032,22016⟩
def InwardFinite129to256Tree1085 : InwardFiniteTree := (.splitA 15616 (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitN 172 (.splitQ 1441151880758558720 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 1441151880758558720 .leaf (.splitA 13824 .leaf .leaf)))) (.splitQ 1369094286720630784 (.splitA 18432 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf)) (.splitA 18432 (.splitQ 1441151880758558720 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf)))))
theorem InwardFinite129to256Pass1085 : InwardFinite129to256Tree1085.checkFold InwardFinite129to256Box1085=true := by decide +kernel
theorem InwardFinite129to256Cert1085 : InwardFinite129to256Box1085.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1085 InwardFinite129to256Pass1085

def InwardFinite129to256Box1086 : InwardFiniteBox := ⟨161,184,1513209474796486656,1657324662872342528,12032,22016⟩
def InwardFinite129to256Tree1086 : InwardFiniteTree := (.splitN 166 .skip (.splitA 15616 (.splitA 13824 (.splitQ 1585267068834414592 (.splitN 175 .leaf .leaf) (.splitN 175 .skip .leaf)) (.splitQ 1585267068834414592 .leaf (.splitN 175 .skip .leaf))) (.splitA 18432 (.splitQ 1585267068834414592 .leaf (.splitN 175 .skip .leaf)) (.splitQ 1585267068834414592 .leaf (.splitN 175 .skip .leaf)))))
theorem InwardFinite129to256Pass1086 : InwardFinite129to256Tree1086.checkFold InwardFinite129to256Box1086=true := by decide +kernel
theorem InwardFinite129to256Cert1086 : InwardFinite129to256Box1086.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1086 InwardFinite129to256Pass1086

def InwardFinite129to256Box1087 : InwardFiniteBox := ⟨161,184,1657324662872342528,2305843009213693952,12032,22016⟩
def InwardFinite129to256Tree1087 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitN 178 .skip (.splitQ 1729382256910270464 (.splitN 182 .skip (.splitN 183 .skip (.splitA 15616 .leaf .leaf))) .skip)) .skip)
theorem InwardFinite129to256Pass1087 : InwardFinite129to256Tree1087.checkFold InwardFinite129to256Box1087=true := by decide +kernel
theorem InwardFinite129to256Cert1087 : InwardFinite129to256Box1087.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1087 InwardFinite129to256Pass1087

def InwardFinite129to256Box1089 : InwardFiniteBox := ⟨161,184,16,327680,22016,39936⟩
def InwardFinite129to256Tree1089 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1089 : InwardFinite129to256Tree1089.checkFold InwardFinite129to256Box1089=true := by decide +kernel
theorem InwardFinite129to256Cert1089 : InwardFinite129to256Box1089.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1089 InwardFinite129to256Pass1089

def InwardFinite129to256Box1091 : InwardFiniteBox := ⟨161,184,327680,520093696,22016,39936⟩
def InwardFinite129to256Tree1091 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1091 : InwardFinite129to256Tree1091.checkFold InwardFinite129to256Box1091=true := by decide +kernel
theorem InwardFinite129to256Cert1091 : InwardFinite129to256Box1091.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1091 InwardFinite129to256Pass1091

def InwardFinite129to256Box1093 : InwardFiniteBox := ⟨161,184,520093696,8725724278030336,22016,39936⟩
def InwardFinite129to256Tree1093 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1093 : InwardFinite129to256Tree1093.checkFold InwardFinite129to256Box1093=true := by decide +kernel
theorem InwardFinite129to256Cert1093 : InwardFinite129to256Box1093.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1093 InwardFinite129to256Pass1093

def InwardFinite129to256Box1095 : InwardFiniteBox := ⟨161,184,8725724278030336,558446353793941504,22016,39936⟩
def InwardFinite129to256Tree1095 : InwardFiniteTree := (.splitQ 207165582859042816 (.splitQ 94575592174780416 (.splitQ 51791395714760704 (.splitQ 21392098230009856 .leaf (.splitA 29184 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 76561193665298432 .leaf .leaf))) (.splitQ 135107988821114880 (.splitA 29184 .leaf .leaf) (.splitA 29184 (.splitQ 162129586585337856 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitQ 261208778387488768 (.splitA 29184 .leaf .leaf) (.splitA 29184 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf))) (.splitQ 450359962737049600 (.splitA 29184 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 29184 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)))))
theorem InwardFinite129to256Pass1095 : InwardFinite129to256Tree1095.checkFold InwardFinite129to256Box1095=true := by decide +kernel
theorem InwardFinite129to256Cert1095 : InwardFinite129to256Box1095.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1095 InwardFinite129to256Pass1095

def InwardFinite129to256Box1099 : InwardFiniteBox := ⟨161,184,558446353793941504,864691128455135232,22016,39936⟩
def InwardFinite129to256Tree1099 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 29184 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf (.splitQ 648518346341351424 .leaf .leaf))) (.splitA 29184 (.splitQ 792633534417207296 (.splitQ 756604737398243328 .leaf .leaf) .leaf) (.splitQ 792633534417207296 (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) .leaf) (.splitQ 828662331436171264 .leaf .leaf))))
theorem InwardFinite129to256Pass1099 : InwardFinite129to256Tree1099.checkFold InwardFinite129to256Box1099=true := by decide +kernel
theorem InwardFinite129to256Cert1099 : InwardFinite129to256Box1099.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1099 InwardFinite129to256Pass1099

def InwardFinite129to256Box1100 : InwardFiniteBox := ⟨161,184,864691128455135232,1224979098644774912,22016,39936⟩
def InwardFinite129to256Tree1100 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitQ 972777519512027136 (.splitA 29184 (.splitA 25600 .leaf .leaf) (.splitQ 936748722493063168 (.splitQ 900719925474099200 .leaf .leaf) .leaf)) (.splitA 29184 (.splitA 25600 .leaf .leaf) (.splitQ 1044835113549955072 (.splitA 35840 .leaf .leaf) .leaf))) (.splitA 29184 (.splitQ 1152921504606846976 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 1152921504606846976 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf))))
theorem InwardFinite129to256Pass1100 : InwardFinite129to256Tree1100.checkFold InwardFinite129to256Box1100=true := by decide +kernel
theorem InwardFinite129to256Cert1100 : InwardFinite129to256Box1100.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1100 InwardFinite129to256Pass1100

def InwardFinite129to256Box1102 : InwardFiniteBox := ⟨161,184,1224979098644774912,1441151880758558720,22016,39936⟩
def InwardFinite129to256Tree1102 : InwardFiniteTree := (.splitA 29184 (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitA 25600 .leaf .leaf)) (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)) (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf))) (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf))))
theorem InwardFinite129to256Pass1102 : InwardFinite129to256Tree1102.checkFold InwardFinite129to256Box1102=true := by decide +kernel
theorem InwardFinite129to256Cert1102 : InwardFinite129to256Box1102.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1102 InwardFinite129to256Pass1102

def InwardFinite129to256Box1103 : InwardFiniteBox := ⟨161,184,1441151880758558720,1657324662872342528,22016,39936⟩
def InwardFinite129to256Tree1103 : InwardFiniteTree := (.splitA 29184 (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 (.splitA 25600 (.splitN 172 .leaf .leaf) .leaf) (.splitN 166 .skip (.splitA 25600 .leaf .leaf))) (.splitN 172 .skip (.splitN 175 .skip (.splitA 25600 .leaf .leaf)))) (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)) (.splitN 166 .skip (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)))) (.splitN 172 .skip (.splitN 175 .skip (.splitA 32768 .leaf .leaf)))))
theorem InwardFinite129to256Pass1103 : InwardFinite129to256Tree1103.checkFold InwardFinite129to256Box1103=true := by decide +kernel
theorem InwardFinite129to256Cert1103 : InwardFinite129to256Box1103.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1103 InwardFinite129to256Pass1103

def InwardFinite129to256Box1104 : InwardFiniteBox := ⟨161,184,1657324662872342528,2305843009213693952,22016,39936⟩
def InwardFinite129to256Tree1104 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitN 178 .skip (.splitQ 1729382256910270464 (.splitN 182 .skip (.splitN 183 .skip (.splitA 29184 .leaf .leaf))) .skip)) .skip)
theorem InwardFinite129to256Pass1104 : InwardFinite129to256Tree1104.checkFold InwardFinite129to256Box1104=true := by decide +kernel
theorem InwardFinite129to256Cert1104 : InwardFinite129to256Box1104.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1104 InwardFinite129to256Pass1104

def InwardFinite129to256Box1108 : InwardFiniteBox := ⟨185,202,16,327680,12032,22016⟩
def InwardFinite129to256Tree1108 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1108 : InwardFinite129to256Tree1108.checkFold InwardFinite129to256Box1108=true := by decide +kernel
theorem InwardFinite129to256Cert1108 : InwardFinite129to256Box1108.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1108 InwardFinite129to256Pass1108

def InwardFinite129to256Box1110 : InwardFiniteBox := ⟨185,202,327680,520093696,12032,22016⟩
def InwardFinite129to256Tree1110 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1110 : InwardFinite129to256Tree1110.checkFold InwardFinite129to256Box1110=true := by decide +kernel
theorem InwardFinite129to256Cert1110 : InwardFinite129to256Box1110.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1110 InwardFinite129to256Pass1110

def InwardFinite129to256Box1112 : InwardFiniteBox := ⟨185,202,520093696,8725724278030336,12032,22016⟩
def InwardFinite129to256Tree1112 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1112 : InwardFinite129to256Tree1112.checkFold InwardFinite129to256Box1112=true := by decide +kernel
theorem InwardFinite129to256Cert1112 : InwardFinite129to256Box1112.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1112 InwardFinite129to256Pass1112

def InwardFinite129to256Box1114 : InwardFiniteBox := ⟨185,202,8725724278030336,558446353793941504,12032,22016⟩
def InwardFinite129to256Tree1114 : InwardFiniteTree := (.splitQ 207165582859042816 (.splitQ 94575592174780416 (.splitQ 51791395714760704 (.splitQ 32651097298436096 (.splitA 15616 .leaf .leaf) .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 135107988821114880 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 15616 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf)) (.splitQ 450359962737049600 (.splitA 15616 .leaf (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 15616 .leaf (.splitQ 504403158265495552 .leaf .leaf)))))
theorem InwardFinite129to256Pass1114 : InwardFinite129to256Tree1114.checkFold InwardFinite129to256Box1114=true := by decide +kernel
theorem InwardFinite129to256Cert1114 : InwardFinite129to256Box1114.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1114 InwardFinite129to256Pass1114

def InwardFinite129to256Box1117 : InwardFiniteBox := ⟨185,202,558446353793941504,1224979098644774912,12032,22016⟩
def InwardFinite129to256Tree1117 : InwardFiniteTree := (.splitQ 864691128455135232 (.splitQ 684547143360315392 (.splitA 15616 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 15616 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 (.splitA 18432 .leaf .leaf) .leaf))) (.splitQ 1080863910568919040 (.splitA 15616 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf (.splitA 18432 .leaf .leaf)))))
theorem InwardFinite129to256Pass1117 : InwardFinite129to256Tree1117.checkFold InwardFinite129to256Box1117=true := by decide +kernel
theorem InwardFinite129to256Cert1117 : InwardFinite129to256Box1117.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1117 InwardFinite129to256Pass1117

def InwardFinite129to256Box1118 : InwardFiniteBox := ⟨185,202,1224979098644774912,1657324662872342528,12032,22016⟩
def InwardFinite129to256Tree1118 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitA 15616 (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 .leaf .leaf) .leaf) (.splitQ 1369094286720630784 (.splitA 18432 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf)) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 .leaf (.splitA 13824 .leaf .leaf)) (.splitA 13824 .leaf .leaf)) (.splitQ 1585267068834414592 (.splitA 18432 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)) (.splitA 18432 .leaf .leaf))))
theorem InwardFinite129to256Pass1118 : InwardFinite129to256Tree1118.checkFold InwardFinite129to256Box1118=true := by decide +kernel
theorem InwardFinite129to256Cert1118 : InwardFinite129to256Box1118.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1118 InwardFinite129to256Pass1118

end SharpKL
