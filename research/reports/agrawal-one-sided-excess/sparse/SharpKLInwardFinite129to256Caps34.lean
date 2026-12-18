import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1226 : InwardFiniteBox := ⟨161,256,207165582859042816,558446353793941504,39936,71680⟩
def InwardFinite129to256Tree1226 : InwardFiniteTree := (.splitQ 342273571680157696 (.splitQ 261208778387488768 (.splitA 54272 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 54272 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 (.splitQ 279223176896970752 .leaf .leaf) .leaf))) (.splitQ 450359962737049600 (.splitQ 396316767208603648 (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 432345564227567616 .leaf .leaf))) (.splitA 54272 (.splitQ 504403158265495552 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf)) (.splitQ 504403158265495552 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)))))
theorem InwardFinite129to256Pass1226 : InwardFinite129to256Tree1226.checkFold InwardFinite129to256Box1226=true := by decide +kernel
theorem InwardFinite129to256Cert1226 : InwardFinite129to256Box1226.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1226 InwardFinite129to256Pass1226

def InwardFinite129to256Box1230 : InwardFiniteBox := ⟨161,256,558446353793941504,864691128455135232,39936,71680⟩
def InwardFinite129to256Tree1230 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 54272 (.splitQ 612489549322387456 (.splitA 47104 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitQ 612489549322387456 (.splitA 61440 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf))) (.splitQ 792633534417207296 (.splitA 54272 (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf (.splitA 47104 .leaf .leaf)) (.splitA 47104 .leaf .leaf)) (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) (.splitA 61440 .leaf .leaf))) (.splitA 54272 (.splitA 47104 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitQ 828662331436171264 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)))))
theorem InwardFinite129to256Pass1230 : InwardFinite129to256Tree1230.checkFold InwardFinite129to256Box1230=true := by decide +kernel
theorem InwardFinite129to256Cert1230 : InwardFinite129to256Box1230.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1230 InwardFinite129to256Pass1230

def InwardFinite129to256Box1232 : InwardFiniteBox := ⟨161,256,864691128455135232,1080863910568919040,39936,71680⟩
def InwardFinite129to256Tree1232 : InwardFiniteTree := (.splitQ 972777519512027136 (.splitA 54272 (.splitQ 936748722493063168 (.splitA 47104 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitA 47104 .leaf .leaf)) (.splitQ 936748722493063168 (.splitQ 900719925474099200 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)) (.splitA 61440 .leaf .leaf))) (.splitA 54272 (.splitQ 1044835113549955072 (.splitA 47104 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitA 47104 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitQ 1008806316530991104 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite129to256Pass1232 : InwardFinite129to256Tree1232.checkFold InwardFinite129to256Box1232=true := by decide +kernel
theorem InwardFinite129to256Cert1232 : InwardFinite129to256Box1232.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1232 InwardFinite129to256Pass1232

def InwardFinite129to256Box1233 : InwardFiniteBox := ⟨161,256,1080863910568919040,1224979098644774912,39936,71680⟩
def InwardFinite129to256Tree1233 : InwardFiniteTree := (.splitA 54272 (.splitQ 1152921504606846976 (.splitA 47104 (.splitN 184 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)) (.splitA 47104 (.splitN 184 .leaf (.splitN 220 .leaf .leaf)) (.splitN 184 .leaf (.splitN 220 .leaf .leaf)))) (.splitQ 1152921504606846976 (.splitQ 1116892707587883008 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)) (.splitN 184 (.splitA 61440 .leaf (.splitA 67584 .leaf .leaf)) (.splitA 61440 (.splitN 220 .leaf .leaf) (.splitN 220 .leaf .leaf)))))
theorem InwardFinite129to256Pass1233 : InwardFinite129to256Tree1233.checkFold InwardFinite129to256Box1233=true := by decide +kernel
theorem InwardFinite129to256Cert1233 : InwardFinite129to256Box1233.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1233 InwardFinite129to256Pass1233

def InwardFinite129to256Box1236 : InwardFiniteBox := ⟨161,256,1224979098644774912,1441151880758558720,39936,54272⟩
def InwardFinite129to256Tree1236 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 (.splitN 184 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitN 220 .leaf .leaf) (.splitN 220 .leaf .leaf))) (.splitN 184 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf .leaf)))) (.splitN 184 (.splitA 47104 (.splitA 43008 .leaf .leaf) (.splitN 172 .leaf .leaf)) (.splitA 47104 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf .leaf))))
theorem InwardFinite129to256Pass1236 : InwardFinite129to256Tree1236.checkFold InwardFinite129to256Box1236=true := by decide +kernel
theorem InwardFinite129to256Cert1236 : InwardFinite129to256Box1236.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1236 InwardFinite129to256Pass1236

def InwardFinite129to256Box1237 : InwardFiniteBox := ⟨161,256,1224979098644774912,1441151880758558720,54272,71680⟩
def InwardFinite129to256Tree1237 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 (.splitN 184 (.splitA 61440 .leaf (.splitA 67584 .leaf .leaf)) (.splitA 61440 (.splitN 220 .leaf .leaf) (.splitN 220 .leaf .leaf))) (.splitN 184 (.splitA 61440 .leaf (.splitA 67584 .leaf .leaf)) (.splitA 61440 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf .leaf)))) (.splitN 184 (.splitA 61440 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf)) (.splitA 61440 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf (.splitN 229 .leaf .leaf)))))
theorem InwardFinite129to256Pass1237 : InwardFinite129to256Tree1237.checkFold InwardFinite129to256Box1237=true := by decide +kernel
theorem InwardFinite129to256Cert1237 : InwardFinite129to256Box1237.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1237 InwardFinite129to256Pass1237

def InwardFinite129to256Box1239 : InwardFiniteBox := ⟨161,256,1441151880758558720,1657324662872342528,39936,54272⟩
def InwardFinite129to256Tree1239 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitN 184 (.splitQ 1513209474796486656 (.splitA 47104 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf)) (.splitN 166 .skip (.splitA 47104 .leaf .leaf))) (.splitQ 1513209474796486656 (.splitA 47104 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf .leaf)) (.splitA 47104 (.splitN 202 .leaf (.splitN 229 .leaf .leaf)) (.splitN 202 .leaf .leaf)))) (.splitN 184 (.splitN 172 .skip (.splitN 175 .skip (.splitA 47104 .leaf .leaf))) (.splitA 47104 (.splitN 202 .leaf (.splitN 229 .leaf .leaf)) (.splitN 202 .leaf (.splitN 229 .leaf .leaf)))))
theorem InwardFinite129to256Pass1239 : InwardFinite129to256Tree1239.checkFold InwardFinite129to256Box1239=true := by decide +kernel
theorem InwardFinite129to256Cert1239 : InwardFinite129to256Box1239.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1239 InwardFinite129to256Pass1239

def InwardFinite129to256Box1240 : InwardFiniteBox := ⟨161,256,1441151880758558720,1657324662872342528,54272,71680⟩
def InwardFinite129to256Tree1240 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 (.splitN 184 (.splitA 61440 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf)) (.splitA 61440 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf (.splitN 229 .leaf .leaf)))) (.splitN 184 (.splitN 166 .skip (.splitA 61440 .leaf (.splitA 67584 .leaf .leaf))) (.splitA 61440 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf (.splitN 229 .leaf .leaf))))) (.splitN 184 (.splitN 172 .skip (.splitN 175 .skip (.splitA 61440 .leaf .leaf))) (.splitN 202 (.splitA 61440 .leaf .leaf) (.splitA 61440 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)))))
theorem InwardFinite129to256Pass1240 : InwardFinite129to256Tree1240.checkFold InwardFinite129to256Box1240=true := by decide +kernel
theorem InwardFinite129to256Cert1240 : InwardFinite129to256Box1240.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1240 InwardFinite129to256Pass1240

def InwardFinite129to256Box1242 : InwardFiniteBox := ⟨161,184,1657324662872342528,2305843009213693952,39936,71680⟩
def InwardFinite129to256Tree1242 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 (.splitN 178 .skip (.splitN 182 .skip (.splitN 183 .skip (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitA 61440 .leaf .leaf))))) .skip) .skip)
theorem InwardFinite129to256Pass1242 : InwardFinite129to256Tree1242.checkFold InwardFinite129to256Box1242=true := by decide +kernel
theorem InwardFinite129to256Cert1242 : InwardFinite129to256Box1242.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1242 InwardFinite129to256Pass1242

def InwardFinite129to256Box1246 : InwardFiniteBox := ⟨185,256,1657324662872342528,1873497444986126336,39936,54272⟩
def InwardFinite129to256Tree1246 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 (.splitN 202 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf))) (.splitN 202 (.splitN 189 .skip (.splitA 47104 .leaf .leaf)) (.splitA 47104 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)))) (.splitN 202 (.splitN 197 .skip (.splitN 199 .skip (.splitA 47104 .leaf .leaf))) (.splitA 47104 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf))))
theorem InwardFinite129to256Pass1246 : InwardFinite129to256Tree1246.checkFold InwardFinite129to256Box1246=true := by decide +kernel
theorem InwardFinite129to256Cert1246 : InwardFinite129to256Box1246.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1246 InwardFinite129to256Pass1246

def InwardFinite129to256Box1247 : InwardFiniteBox := ⟨185,256,1657324662872342528,1873497444986126336,54272,71680⟩
def InwardFinite129to256Tree1247 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 (.splitN 202 (.splitA 61440 .leaf .leaf) (.splitA 61440 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf))) (.splitN 202 (.splitN 189 .skip (.splitA 61440 .leaf .leaf)) (.splitA 61440 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)))) (.splitN 202 (.splitN 197 .skip (.splitN 199 .skip (.splitA 61440 .leaf .leaf))) (.splitA 61440 (.splitN 229 .leaf .leaf) (.splitN 229 (.splitA 67584 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1247 : InwardFinite129to256Tree1247.checkFold InwardFinite129to256Box1247=true := by decide +kernel
theorem InwardFinite129to256Cert1247 : InwardFinite129to256Box1247.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1247 InwardFinite129to256Pass1247

def InwardFinite129to256Box1248 : InwardFiniteBox := ⟨185,256,1873497444986126336,2089670227099910144,39936,71680⟩
def InwardFinite129to256Tree1248 : InwardFiniteTree := (.splitN 202 .skip (.splitA 54272 (.splitQ 2017612633061982208 (.splitQ 1945555039024054272 (.splitA 47104 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)) (.splitA 47104 (.splitN 229 (.splitN 209 .skip .leaf) .leaf) (.splitN 229 .leaf .leaf))) (.splitN 216 .skip (.splitA 47104 (.splitN 236 .leaf .leaf) (.splitN 236 .leaf .leaf)))) (.splitQ 2017612633061982208 (.splitQ 1945555039024054272 (.splitA 61440 (.splitN 229 .leaf .leaf) (.splitN 229 (.splitN 216 .leaf .leaf) .leaf)) (.splitA 61440 (.splitN 229 .leaf .leaf) (.splitN 229 (.splitN 209 .skip .leaf) .leaf))) (.splitN 216 .skip (.splitA 61440 (.splitN 236 .leaf .leaf) (.splitN 236 .leaf .leaf))))))
theorem InwardFinite129to256Pass1248 : InwardFinite129to256Tree1248.checkFold InwardFinite129to256Box1248=true := by decide +kernel
theorem InwardFinite129to256Cert1248 : InwardFinite129to256Box1248.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1248 InwardFinite129to256Pass1248

def InwardFinite129to256Box1249 : InwardFiniteBox := ⟨185,256,2089670227099910144,2305843009213693952,39936,71680⟩
def InwardFinite129to256Tree1249 : InwardFiniteTree := (.splitN 220 .skip (.splitN 229 .skip (.splitA 54272 (.splitQ 2233785415175766016 (.splitQ 2161727821137838080 (.splitA 47104 .leaf .leaf) (.splitN 236 .skip (.splitA 47104 .leaf .leaf))) (.splitN 243 .skip (.splitN 247 .skip (.splitA 47104 .leaf .leaf)))) (.splitQ 2233785415175766016 (.splitQ 2161727821137838080 (.splitA 61440 .leaf .leaf) (.splitN 236 .skip (.splitA 61440 .leaf .leaf))) (.splitN 243 .skip (.splitN 247 .skip (.splitA 61440 .leaf .leaf)))))))
theorem InwardFinite129to256Pass1249 : InwardFinite129to256Tree1249.checkFold InwardFinite129to256Box1249=true := by decide +kernel
theorem InwardFinite129to256Cert1249 : InwardFinite129to256Box1249.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1249 InwardFinite129to256Pass1249

def InwardFinite129to256Box1251 : InwardFiniteBox := ⟨161,256,16,327680,71680,131072⟩
def InwardFinite129to256Tree1251 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1251 : InwardFinite129to256Tree1251.checkFold InwardFinite129to256Box1251=true := by decide +kernel
theorem InwardFinite129to256Cert1251 : InwardFinite129to256Box1251.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1251 InwardFinite129to256Pass1251

def InwardFinite129to256Box1253 : InwardFiniteBox := ⟨161,256,327680,520093696,71680,131072⟩
def InwardFinite129to256Tree1253 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1253 : InwardFinite129to256Tree1253.checkFold InwardFinite129to256Box1253=true := by decide +kernel
theorem InwardFinite129to256Cert1253 : InwardFinite129to256Box1253.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1253 InwardFinite129to256Pass1253

def InwardFinite129to256Box1255 : InwardFiniteBox := ⟨161,256,520093696,8725724278030336,71680,131072⟩
def InwardFinite129to256Tree1255 : InwardFiniteTree := (.splitQ 33285996544 .leaf (.splitQ 790273982464 .leaf (.splitQ 7971459301376 .leaf (.splitQ 46179488366592 .leaf (.splitA 100352 .leaf .leaf)))))
theorem InwardFinite129to256Pass1255 : InwardFinite129to256Tree1255.checkFold InwardFinite129to256Box1255=true := by decide +kernel
theorem InwardFinite129to256Cert1255 : InwardFinite129to256Box1255.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1255 InwardFinite129to256Pass1255

def InwardFinite129to256Box1258 : InwardFiniteBox := ⟨161,256,8725724278030336,207165582859042816,71680,131072⟩
def InwardFinite129to256Tree1258 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 51791395714760704 (.splitQ 21392098230009856 (.splitQ 14073748835532800 (.splitA 100352 .leaf .leaf) (.splitA 100352 .leaf .leaf)) (.splitQ 32651097298436096 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 40532396646334464 .leaf .leaf) (.splitQ 40532396646334464 .leaf .leaf)))) (.splitQ 67553994410557440 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 76561193665298432 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf)))) (.splitQ 135107988821114880 (.splitA 100352 (.splitQ 112589990684262400 .leaf .leaf) (.splitQ 112589990684262400 .leaf .leaf)) (.splitQ 162129586585337856 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf)))))
theorem InwardFinite129to256Pass1258 : InwardFinite129to256Tree1258.checkFold InwardFinite129to256Box1258=true := by decide +kernel
theorem InwardFinite129to256Cert1258 : InwardFinite129to256Box1258.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1258 InwardFinite129to256Pass1258

def InwardFinite129to256Box1260 : InwardFiniteBox := ⟨161,256,207165582859042816,342273571680157696,71680,131072⟩
def InwardFinite129to256Tree1260 : InwardFiniteTree := (.splitQ 261208778387488768 (.splitA 100352 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitQ 306244774661193728 (.splitA 100352 (.splitQ 279223176896970752 .leaf .leaf) (.splitQ 279223176896970752 .leaf .leaf)) (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf))))
theorem InwardFinite129to256Pass1260 : InwardFinite129to256Tree1260.checkFold InwardFinite129to256Box1260=true := by decide +kernel
theorem InwardFinite129to256Cert1260 : InwardFinite129to256Box1260.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1260 InwardFinite129to256Pass1260

end SharpKL
