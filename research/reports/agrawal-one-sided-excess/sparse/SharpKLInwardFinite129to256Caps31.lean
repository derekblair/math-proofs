import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1119 : InwardFiniteBox := ⟨185,202,1657324662872342528,2305843009213693952,12032,22016⟩
def InwardFinite129to256Tree1119 : InwardFiniteTree := (.splitQ 1945555039024054272 (.splitQ 1873497444986126336 (.splitA 15616 (.splitQ 1801439850948198400 (.splitA 13824 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitN 197 .skip .leaf)) (.splitQ 1801439850948198400 (.splitA 18432 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitN 197 .skip (.splitN 199 .skip .leaf)))) .skip) .skip)
theorem InwardFinite129to256Pass1119 : InwardFinite129to256Tree1119.checkFold InwardFinite129to256Box1119=true := by decide +kernel
theorem InwardFinite129to256Cert1119 : InwardFinite129to256Box1119.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1119 InwardFinite129to256Pass1119

def InwardFinite129to256Box1121 : InwardFiniteBox := ⟨203,256,16,327680,12032,22016⟩
def InwardFinite129to256Tree1121 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1121 : InwardFinite129to256Tree1121.checkFold InwardFinite129to256Box1121=true := by decide +kernel
theorem InwardFinite129to256Cert1121 : InwardFinite129to256Box1121.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1121 InwardFinite129to256Pass1121

def InwardFinite129to256Box1123 : InwardFiniteBox := ⟨203,256,327680,520093696,12032,22016⟩
def InwardFinite129to256Tree1123 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1123 : InwardFinite129to256Tree1123.checkFold InwardFinite129to256Box1123=true := by decide +kernel
theorem InwardFinite129to256Cert1123 : InwardFinite129to256Box1123.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1123 InwardFinite129to256Pass1123

def InwardFinite129to256Box1125 : InwardFiniteBox := ⟨203,256,520093696,8725724278030336,12032,22016⟩
def InwardFinite129to256Tree1125 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1125 : InwardFinite129to256Tree1125.checkFold InwardFinite129to256Box1125=true := by decide +kernel
theorem InwardFinite129to256Cert1125 : InwardFinite129to256Box1125.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1125 InwardFinite129to256Pass1125

def InwardFinite129to256Box1127 : InwardFiniteBox := ⟨203,256,8725724278030336,558446353793941504,12032,22016⟩
def InwardFinite129to256Tree1127 : InwardFiniteTree := (.splitQ 207165582859042816 (.splitQ 94575592174780416 (.splitQ 51791395714760704 (.splitQ 32651097298436096 (.splitA 15616 .leaf .leaf) .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 135107988821114880 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 15616 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf)) (.splitQ 450359962737049600 (.splitA 15616 .leaf (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 15616 .leaf (.splitQ 504403158265495552 .leaf .leaf)))))
theorem InwardFinite129to256Pass1127 : InwardFinite129to256Tree1127.checkFold InwardFinite129to256Box1127=true := by decide +kernel
theorem InwardFinite129to256Cert1127 : InwardFinite129to256Box1127.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1127 InwardFinite129to256Pass1127

def InwardFinite129to256Box1130 : InwardFiniteBox := ⟨203,256,558446353793941504,1224979098644774912,12032,22016⟩
def InwardFinite129to256Tree1130 : InwardFiniteTree := (.splitQ 864691128455135232 (.splitQ 684547143360315392 (.splitA 15616 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 15616 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 (.splitA 18432 .leaf .leaf) .leaf))) (.splitQ 1080863910568919040 (.splitA 15616 (.splitQ 972777519512027136 .leaf (.splitA 13824 .leaf .leaf)) (.splitQ 972777519512027136 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 1152921504606846976 .leaf .leaf) (.splitA 18432 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)))))
theorem InwardFinite129to256Pass1130 : InwardFinite129to256Tree1130.checkFold InwardFinite129to256Box1130=true := by decide +kernel
theorem InwardFinite129to256Cert1130 : InwardFinite129to256Box1130.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1130 InwardFinite129to256Pass1130

def InwardFinite129to256Box1131 : InwardFiniteBox := ⟨203,256,1224979098644774912,1657324662872342528,12032,22016⟩
def InwardFinite129to256Tree1131 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitA 15616 (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 .leaf (.splitA 13824 .leaf .leaf)) (.splitA 13824 .leaf .leaf)) (.splitQ 1369094286720630784 (.splitA 18432 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf)) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 1585267068834414592 (.splitA 13824 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)) (.splitN 229 (.splitA 13824 .leaf .leaf) .leaf)) (.splitQ 1585267068834414592 (.splitA 18432 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)) (.splitA 18432 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)))))
theorem InwardFinite129to256Pass1131 : InwardFinite129to256Tree1131.checkFold InwardFinite129to256Box1131=true := by decide +kernel
theorem InwardFinite129to256Cert1131 : InwardFinite129to256Box1131.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1131 InwardFinite129to256Pass1131

def InwardFinite129to256Box1134 : InwardFiniteBox := ⟨203,256,1657324662872342528,2089670227099910144,12032,15616⟩
def InwardFinite129to256Tree1134 : InwardFiniteTree := (.splitQ 1945555039024054272 (.splitQ 1801439850948198400 (.splitN 216 (.splitA 13824 .leaf .leaf) (.splitA 13824 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf))) (.splitN 216 (.splitA 13824 (.splitQ 1873497444986126336 .leaf .leaf) .leaf) (.splitA 13824 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf)))) (.splitN 216 (.splitQ 2017612633061982208 (.splitN 212 .skip .leaf) .skip) (.splitN 236 (.splitA 13824 (.splitQ 2017612633061982208 .leaf .leaf) (.splitQ 2017612633061982208 .leaf .leaf)) (.splitA 13824 .leaf .leaf))))
theorem InwardFinite129to256Pass1134 : InwardFinite129to256Tree1134.checkFold InwardFinite129to256Box1134=true := by decide +kernel
theorem InwardFinite129to256Cert1134 : InwardFinite129to256Box1134.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1134 InwardFinite129to256Pass1134

def InwardFinite129to256Box1135 : InwardFiniteBox := ⟨203,256,1657324662872342528,2089670227099910144,15616,22016⟩
def InwardFinite129to256Tree1135 : InwardFiniteTree := (.splitQ 1873497444986126336 (.splitA 18432 (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)) (.splitN 229 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)) (.splitN 229 .leaf .leaf))) (.splitN 216 (.splitQ 2017612633061982208 (.splitN 206 .skip (.splitA 18432 (.splitQ 1945555039024054272 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf))) .skip) (.splitA 18432 (.splitQ 2017612633061982208 (.splitQ 1945555039024054272 .leaf (.splitN 236 .leaf .leaf)) (.splitN 236 .leaf .leaf)) (.splitQ 2017612633061982208 (.splitQ 1945555039024054272 .leaf (.splitN 236 .leaf .leaf)) (.splitN 236 .leaf .leaf)))))
theorem InwardFinite129to256Pass1135 : InwardFinite129to256Tree1135.checkFold InwardFinite129to256Box1135=true := by decide +kernel
theorem InwardFinite129to256Cert1135 : InwardFinite129to256Box1135.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1135 InwardFinite129to256Pass1135

def InwardFinite129to256Box1136 : InwardFiniteBox := ⟨203,256,2089670227099910144,2305843009213693952,12032,22016⟩
def InwardFinite129to256Tree1136 : InwardFiniteTree := (.splitN 229 .skip (.splitA 15616 (.splitQ 2233785415175766016 (.splitA 13824 (.splitQ 2161727821137838080 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)) (.splitN 243 .skip .leaf)) (.splitA 18432 (.splitQ 2233785415175766016 (.splitQ 2161727821137838080 .leaf .leaf) .leaf) (.splitQ 2233785415175766016 (.splitQ 2161727821137838080 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1136 : InwardFinite129to256Tree1136.checkFold InwardFinite129to256Box1136=true := by decide +kernel
theorem InwardFinite129to256Cert1136 : InwardFinite129to256Box1136.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1136 InwardFinite129to256Pass1136

def InwardFinite129to256Box1138 : InwardFiniteBox := ⟨185,256,16,327680,22016,39936⟩
def InwardFinite129to256Tree1138 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1138 : InwardFinite129to256Tree1138.checkFold InwardFinite129to256Box1138=true := by decide +kernel
theorem InwardFinite129to256Cert1138 : InwardFinite129to256Box1138.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1138 InwardFinite129to256Pass1138

def InwardFinite129to256Box1140 : InwardFiniteBox := ⟨185,256,327680,520093696,22016,39936⟩
def InwardFinite129to256Tree1140 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1140 : InwardFinite129to256Tree1140.checkFold InwardFinite129to256Box1140=true := by decide +kernel
theorem InwardFinite129to256Cert1140 : InwardFinite129to256Box1140.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1140 InwardFinite129to256Pass1140

def InwardFinite129to256Box1142 : InwardFiniteBox := ⟨185,256,520093696,8725724278030336,22016,39936⟩
def InwardFinite129to256Tree1142 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1142 : InwardFinite129to256Tree1142.checkFold InwardFinite129to256Box1142=true := by decide +kernel
theorem InwardFinite129to256Cert1142 : InwardFinite129to256Box1142.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1142 InwardFinite129to256Pass1142

def InwardFinite129to256Box1144 : InwardFiniteBox := ⟨185,256,8725724278030336,558446353793941504,22016,39936⟩
def InwardFinite129to256Tree1144 : InwardFiniteTree := (.splitQ 207165582859042816 (.splitQ 94575592174780416 (.splitQ 51791395714760704 (.splitQ 21392098230009856 .leaf (.splitA 29184 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 76561193665298432 .leaf .leaf))) (.splitQ 135107988821114880 (.splitA 29184 .leaf .leaf) (.splitA 29184 (.splitQ 162129586585337856 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitQ 261208778387488768 (.splitA 29184 .leaf .leaf) (.splitA 29184 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf))) (.splitQ 450359962737049600 (.splitA 29184 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 29184 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)))))
theorem InwardFinite129to256Pass1144 : InwardFinite129to256Tree1144.checkFold InwardFinite129to256Box1144=true := by decide +kernel
theorem InwardFinite129to256Cert1144 : InwardFinite129to256Box1144.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1144 InwardFinite129to256Pass1144

def InwardFinite129to256Box1148 : InwardFiniteBox := ⟨185,256,558446353793941504,864691128455135232,22016,39936⟩
def InwardFinite129to256Tree1148 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 29184 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf (.splitQ 648518346341351424 .leaf .leaf))) (.splitA 29184 (.splitQ 792633534417207296 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 792633534417207296 (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) .leaf) (.splitA 35840 .leaf .leaf))))
theorem InwardFinite129to256Pass1148 : InwardFinite129to256Tree1148.checkFold InwardFinite129to256Box1148=true := by decide +kernel
theorem InwardFinite129to256Cert1148 : InwardFinite129to256Box1148.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1148 InwardFinite129to256Pass1148

def InwardFinite129to256Box1149 : InwardFiniteBox := ⟨185,256,864691128455135232,1224979098644774912,22016,39936⟩
def InwardFinite129to256Tree1149 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitQ 972777519512027136 (.splitA 29184 (.splitA 25600 .leaf .leaf) (.splitQ 936748722493063168 (.splitA 35840 .leaf .leaf) .leaf)) (.splitA 29184 (.splitA 25600 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitA 35840 .leaf .leaf) .leaf))) (.splitA 29184 (.splitQ 1152921504606846976 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 1152921504606846976 (.splitA 32768 .leaf (.splitQ 1116892707587883008 .leaf .leaf)) (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)))))
theorem InwardFinite129to256Pass1149 : InwardFinite129to256Tree1149.checkFold InwardFinite129to256Box1149=true := by decide +kernel
theorem InwardFinite129to256Cert1149 : InwardFinite129to256Box1149.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1149 InwardFinite129to256Pass1149

def InwardFinite129to256Box1151 : InwardFiniteBox := ⟨185,256,1224979098644774912,1441151880758558720,22016,39936⟩
def InwardFinite129to256Tree1151 : InwardFiniteTree := (.splitA 29184 (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 (.splitA 25600 .leaf .leaf) (.splitA 25600 (.splitN 202 .leaf .leaf) .leaf)) (.splitA 25600 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf .leaf))) (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 (.splitA 32768 .leaf (.splitN 202 .leaf .leaf)) (.splitA 32768 .leaf (.splitN 202 .leaf .leaf))) (.splitA 32768 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf .leaf))))
theorem InwardFinite129to256Pass1151 : InwardFinite129to256Tree1151.checkFold InwardFinite129to256Box1151=true := by decide +kernel
theorem InwardFinite129to256Cert1151 : InwardFinite129to256Box1151.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1151 InwardFinite129to256Pass1151

def InwardFinite129to256Box1152 : InwardFiniteBox := ⟨185,256,1441151880758558720,1657324662872342528,22016,39936⟩
def InwardFinite129to256Tree1152 : InwardFiniteTree := (.splitA 29184 (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 (.splitA 25600 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf .leaf)) (.splitN 202 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf))) (.splitN 202 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf))) (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 (.splitA 32768 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf (.splitA 35840 .leaf .leaf))) (.splitN 202 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)))) (.splitN 202 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitN 229 .leaf .leaf)))))
theorem InwardFinite129to256Pass1152 : InwardFinite129to256Tree1152.checkFold InwardFinite129to256Box1152=true := by decide +kernel
theorem InwardFinite129to256Cert1152 : InwardFinite129to256Box1152.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1152 InwardFinite129to256Pass1152

end SharpKL
