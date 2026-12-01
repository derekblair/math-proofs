import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1192 : InwardFiniteBox := ⟨129,160,972777519512027136,1152921504606846976,71680,131072⟩
def InwardFinite129to256Tree1192 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitA 100352 (.splitQ 1044835113549955072 (.splitQ 1008806316530991104 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitA 86016 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitQ 1008806316530991104 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 1116892707587883008 (.splitA 86016 (.splitN 144 .leaf .leaf) .leaf) (.splitA 86016 (.splitN 144 .leaf .leaf) (.splitN 144 .leaf .leaf))) (.splitQ 1116892707587883008 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf (.splitN 144 .leaf .leaf)))))
theorem InwardFinite129to256Pass1192 : InwardFinite129to256Tree1192.checkFold InwardFinite129to256Box1192=true := by decide +kernel
theorem InwardFinite129to256Cert1192 : InwardFinite129to256Box1192.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1192 InwardFinite129to256Pass1192

def InwardFinite129to256Box1196 : InwardFiniteBox := ⟨129,160,1152921504606846976,1297036692682702848,39936,54272⟩
def InwardFinite129to256Tree1196 : InwardFiniteTree := (.splitQ 1224979098644774912 (.splitA 47104 (.splitN 144 (.splitA 43008 .leaf .leaf) .leaf) (.splitN 144 (.splitN 136 .leaf .leaf) .leaf)) (.splitA 47104 (.splitN 144 (.splitN 132 .skip (.splitN 135 .skip .leaf)) (.splitA 43008 .leaf .leaf)) (.splitN 144 (.splitN 132 .skip (.splitN 135 .skip .leaf)) .leaf)))
theorem InwardFinite129to256Pass1196 : InwardFinite129to256Tree1196.checkFold InwardFinite129to256Box1196=true := by decide +kernel
theorem InwardFinite129to256Cert1196 : InwardFinite129to256Box1196.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1196 InwardFinite129to256Pass1196

def InwardFinite129to256Box1197 : InwardFiniteBox := ⟨129,160,1152921504606846976,1297036692682702848,54272,71680⟩
def InwardFinite129to256Tree1197 : InwardFiniteTree := (.splitQ 1224979098644774912 (.splitA 61440 (.splitN 144 (.splitN 136 .leaf .leaf) .leaf) (.splitN 144 (.splitN 136 (.splitA 67584 .leaf .leaf) .leaf) (.splitA 67584 .leaf .leaf))) (.splitN 144 (.splitN 132 .skip (.splitN 135 .skip (.splitA 61440 .leaf (.splitA 67584 .leaf .leaf)))) (.splitA 61440 .leaf (.splitA 67584 .leaf .leaf))))
theorem InwardFinite129to256Pass1197 : InwardFinite129to256Tree1197.checkFold InwardFinite129to256Box1197=true := by decide +kernel
theorem InwardFinite129to256Cert1197 : InwardFinite129to256Box1197.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1197 InwardFinite129to256Pass1197

def InwardFinite129to256Box1198 : InwardFiniteBox := ⟨129,160,1297036692682702848,1441151880758558720,39936,71680⟩
def InwardFinite129to256Tree1198 : InwardFiniteTree := (.splitN 136 .skip (.splitN 142 .skip (.splitA 54272 (.splitQ 1369094286720630784 (.splitA 47104 (.splitA 43008 .leaf .leaf) (.splitN 151 .leaf .leaf)) (.splitN 151 .skip (.splitA 47104 .leaf .leaf))) (.splitQ 1369094286720630784 (.splitA 61440 (.splitN 151 .leaf .leaf) (.splitN 151 (.splitA 67584 .leaf .leaf) .leaf)) (.splitN 151 .skip (.splitA 61440 .leaf .leaf))))))
theorem InwardFinite129to256Pass1198 : InwardFinite129to256Tree1198.checkFold InwardFinite129to256Box1198=true := by decide +kernel
theorem InwardFinite129to256Cert1198 : InwardFinite129to256Box1198.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1198 InwardFinite129to256Pass1198

def InwardFinite129to256Box1202 : InwardFiniteBox := ⟨129,160,1152921504606846976,1224979098644774912,71680,100352⟩
def InwardFinite129to256Tree1202 : InwardFiniteTree := (.splitA 86016 (.splitN 144 (.splitA 77824 (.splitN 136 .leaf .leaf) (.splitN 136 (.splitA 81920 .leaf .leaf) .leaf)) (.splitA 77824 .leaf .leaf)) (.splitN 144 (.splitA 92160 (.splitN 136 .leaf .leaf) (.splitN 136 (.splitA 96256 .leaf .leaf) .leaf)) (.splitA 92160 .leaf (.splitN 152 .leaf .leaf))))
theorem InwardFinite129to256Pass1202 : InwardFinite129to256Tree1202.checkFold InwardFinite129to256Box1202=true := by decide +kernel
theorem InwardFinite129to256Cert1202 : InwardFinite129to256Box1202.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1202 InwardFinite129to256Pass1202

def InwardFinite129to256Box1203 : InwardFiniteBox := ⟨129,160,1152921504606846976,1224979098644774912,100352,131072⟩
def InwardFinite129to256Tree1203 : InwardFiniteTree := (.splitA 114688 (.splitN 144 (.splitN 136 (.splitA 106496 (.splitN 132 .leaf .leaf) (.splitA 110592 .leaf (.splitN 132 .leaf .leaf))) (.splitA 106496 .leaf (.splitA 110592 .leaf .leaf))) (.splitA 106496 .leaf (.splitN 152 .leaf .leaf))) (.splitN 144 (.splitA 122880 (.splitN 136 (.splitN 132 (.splitA 118784 .leaf .leaf) (.splitA 118784 .leaf .leaf)) (.splitA 118784 .leaf .leaf)) (.splitN 136 (.splitN 132 (.splitA 126976 .leaf .leaf) (.splitA 126976 .leaf .leaf)) (.splitA 126976 .leaf .leaf))) (.splitA 122880 (.splitN 152 .leaf .leaf) (.splitN 152 (.splitA 126976 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1203 : InwardFinite129to256Tree1203.checkFold InwardFinite129to256Box1203=true := by decide +kernel
theorem InwardFinite129to256Cert1203 : InwardFinite129to256Box1203.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1203 InwardFinite129to256Pass1203

def InwardFinite129to256Box1205 : InwardFiniteBox := ⟨129,160,1224979098644774912,1297036692682702848,71680,100352⟩
def InwardFinite129to256Tree1205 : InwardFiniteTree := (.splitA 86016 (.splitN 144 (.splitN 132 .skip (.splitN 135 .skip (.splitA 77824 .leaf (.splitA 81920 .leaf .leaf)))) (.splitA 77824 .leaf (.splitN 152 .leaf .leaf))) (.splitN 144 (.splitN 132 .skip (.splitN 135 .skip (.splitA 92160 .leaf (.splitA 96256 .leaf .leaf)))) (.splitA 92160 .leaf (.splitN 152 .leaf .leaf))))
theorem InwardFinite129to256Pass1205 : InwardFinite129to256Tree1205.checkFold InwardFinite129to256Box1205=true := by decide +kernel
theorem InwardFinite129to256Cert1205 : InwardFinite129to256Box1205.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1205 InwardFinite129to256Pass1205

def InwardFinite129to256Box1206 : InwardFiniteBox := ⟨129,160,1224979098644774912,1297036692682702848,100352,131072⟩
def InwardFinite129to256Tree1206 : InwardFiniteTree := (.splitA 114688 (.splitN 144 (.splitN 132 .skip (.splitN 135 .skip (.splitA 106496 (.splitN 138 .leaf .leaf) (.splitA 110592 .leaf .leaf)))) (.splitA 106496 (.splitN 152 .leaf .leaf) (.splitN 152 .leaf .leaf))) (.splitN 144 (.splitN 132 .skip (.splitN 135 .skip (.splitA 122880 (.splitN 138 .leaf (.splitA 118784 .leaf .leaf)) (.splitN 138 (.splitA 126976 .leaf .leaf) (.splitA 126976 .leaf .leaf))))) (.splitA 122880 (.splitN 152 (.splitA 118784 .leaf .leaf) .leaf) (.splitN 152 (.splitA 126976 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1206 : InwardFinite129to256Tree1206.checkFold InwardFinite129to256Box1206=true := by decide +kernel
theorem InwardFinite129to256Cert1206 : InwardFinite129to256Box1206.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1206 InwardFinite129to256Pass1206

def InwardFinite129to256Box1208 : InwardFiniteBox := ⟨129,136,1297036692682702848,1441151880758558720,71680,131072⟩
def InwardFinite129to256Tree1208 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass1208 : InwardFinite129to256Tree1208.checkFold InwardFinite129to256Box1208=true := by decide +kernel
theorem InwardFinite129to256Cert1208 : InwardFinite129to256Box1208.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1208 InwardFinite129to256Pass1208

def InwardFinite129to256Box1210 : InwardFiniteBox := ⟨137,142,1297036692682702848,1441151880758558720,71680,131072⟩
def InwardFinite129to256Tree1210 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass1210 : InwardFinite129to256Tree1210.checkFold InwardFinite129to256Box1210=true := by decide +kernel
theorem InwardFinite129to256Cert1210 : InwardFinite129to256Box1210.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1210 InwardFinite129to256Pass1210

def InwardFinite129to256Box1212 : InwardFiniteBox := ⟨143,160,1297036692682702848,1369094286720630784,71680,131072⟩
def InwardFinite129to256Tree1212 : InwardFiniteTree := (.splitA 100352 (.splitA 86016 (.splitA 77824 (.splitN 151 .leaf .leaf) (.splitN 151 .leaf .leaf)) (.splitA 92160 (.splitN 151 .leaf .leaf) (.splitN 151 (.splitA 96256 .leaf .leaf) .leaf))) (.splitA 114688 (.splitN 151 (.splitA 106496 .leaf (.splitA 110592 .leaf .leaf)) (.splitA 106496 .leaf .leaf)) (.splitA 122880 (.splitN 151 (.splitN 145 .leaf .leaf) .leaf) (.splitN 151 (.splitN 145 .leaf (.splitA 126976 .leaf .leaf)) (.splitA 126976 .leaf .leaf)))))
theorem InwardFinite129to256Pass1212 : InwardFinite129to256Tree1212.checkFold InwardFinite129to256Box1212=true := by decide +kernel
theorem InwardFinite129to256Cert1212 : InwardFinite129to256Box1212.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1212 InwardFinite129to256Pass1212

def InwardFinite129to256Box1213 : InwardFiniteBox := ⟨143,160,1369094286720630784,1441151880758558720,71680,131072⟩
def InwardFinite129to256Tree1213 : InwardFiniteTree := (.splitN 151 .skip (.splitA 100352 (.splitA 86016 (.splitA 77824 .leaf .leaf) (.splitA 92160 .leaf .leaf)) (.splitA 114688 (.splitA 106496 .leaf .leaf) (.splitA 122880 (.splitA 118784 .leaf .leaf) (.splitN 154 .leaf .leaf)))))
theorem InwardFinite129to256Pass1213 : InwardFinite129to256Tree1213.checkFold InwardFinite129to256Box1213=true := by decide +kernel
theorem InwardFinite129to256Cert1213 : InwardFinite129to256Box1213.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1213 InwardFinite129to256Pass1213

def InwardFinite129to256Box1214 : InwardFiniteBox := ⟨129,160,1441151880758558720,1801439850948198400,39936,131072⟩
def InwardFinite129to256Tree1214 : InwardFiniteTree := (.splitQ 1513209474796486656 (.splitN 152 .skip (.splitA 71680 (.splitN 158 .skip (.splitN 159 .skip (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitA 61440 .leaf .leaf)))) (.splitN 158 .skip (.splitN 159 .skip (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitA 114688 .leaf (.splitA 122880 .leaf .leaf))))))) .skip)
theorem InwardFinite129to256Pass1214 : InwardFinite129to256Tree1214.checkFold InwardFinite129to256Box1214=true := by decide +kernel
theorem InwardFinite129to256Cert1214 : InwardFinite129to256Box1214.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1214 InwardFinite129to256Pass1214

def InwardFinite129to256Box1215 : InwardFiniteBox := ⟨129,160,1801439850948198400,2305843009213693952,39936,131072⟩
def InwardFinite129to256Tree1215 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass1215 : InwardFinite129to256Tree1215.checkFold InwardFinite129to256Box1215=true := by decide +kernel
theorem InwardFinite129to256Cert1215 : InwardFinite129to256Box1215.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1215 InwardFinite129to256Pass1215

def InwardFinite129to256Box1218 : InwardFiniteBox := ⟨161,256,16,327680,39936,71680⟩
def InwardFinite129to256Tree1218 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1218 : InwardFinite129to256Tree1218.checkFold InwardFinite129to256Box1218=true := by decide +kernel
theorem InwardFinite129to256Cert1218 : InwardFinite129to256Box1218.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1218 InwardFinite129to256Pass1218

def InwardFinite129to256Box1220 : InwardFiniteBox := ⟨161,256,327680,520093696,39936,71680⟩
def InwardFinite129to256Tree1220 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1220 : InwardFinite129to256Tree1220.checkFold InwardFinite129to256Box1220=true := by decide +kernel
theorem InwardFinite129to256Cert1220 : InwardFinite129to256Box1220.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1220 InwardFinite129to256Pass1220

def InwardFinite129to256Box1222 : InwardFiniteBox := ⟨161,256,520093696,8725724278030336,39936,71680⟩
def InwardFinite129to256Tree1222 : InwardFiniteTree := (.splitQ 33285996544 .leaf (.splitQ 790273982464 .leaf (.splitA 54272 .leaf .leaf)))
theorem InwardFinite129to256Pass1222 : InwardFinite129to256Tree1222.checkFold InwardFinite129to256Box1222=true := by decide +kernel
theorem InwardFinite129to256Cert1222 : InwardFinite129to256Box1222.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1222 InwardFinite129to256Pass1222

def InwardFinite129to256Box1225 : InwardFiniteBox := ⟨161,256,8725724278030336,207165582859042816,39936,71680⟩
def InwardFinite129to256Tree1225 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 51791395714760704 (.splitQ 21392098230009856 (.splitA 54272 .leaf .leaf) (.splitQ 32651097298436096 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf))) (.splitA 54272 (.splitQ 76561193665298432 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf))) (.splitQ 135107988821114880 (.splitA 54272 (.splitQ 112589990684262400 .leaf .leaf) (.splitQ 112589990684262400 .leaf .leaf)) (.splitQ 162129586585337856 (.splitA 54272 .leaf .leaf) (.splitA 54272 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf)))))
theorem InwardFinite129to256Pass1225 : InwardFinite129to256Tree1225.checkFold InwardFinite129to256Box1225=true := by decide +kernel
theorem InwardFinite129to256Cert1225 : InwardFinite129to256Box1225.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1225 InwardFinite129to256Pass1225

end SharpKL
