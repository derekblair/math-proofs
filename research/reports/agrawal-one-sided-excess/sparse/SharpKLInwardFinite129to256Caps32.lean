import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1156 : InwardFiniteBox := ⟨185,256,1657324662872342528,1945555039024054272,22016,29184⟩
def InwardFinite129to256Tree1156 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitN 202 (.splitQ 1729382256910270464 (.splitA 25600 .leaf .leaf) (.splitN 189 .skip (.splitA 25600 .leaf .leaf))) (.splitQ 1729382256910270464 (.splitA 25600 (.splitN 229 .leaf .leaf) .leaf) (.splitA 25600 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)))) (.splitN 202 (.splitQ 1873497444986126336 (.splitN 197 .skip .leaf) .skip) (.splitQ 1873497444986126336 (.splitA 25600 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)) (.splitN 229 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)))))
theorem InwardFinite129to256Pass1156 : InwardFinite129to256Tree1156.checkFold InwardFinite129to256Box1156=true := by decide +kernel
theorem InwardFinite129to256Cert1156 : InwardFinite129to256Box1156.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1156 InwardFinite129to256Pass1156

def InwardFinite129to256Box1157 : InwardFiniteBox := ⟨185,256,1657324662872342528,1945555039024054272,29184,39936⟩
def InwardFinite129to256Tree1157 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 (.splitN 202 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitN 229 .leaf .leaf))) (.splitN 202 (.splitN 189 .skip (.splitA 32768 .leaf .leaf)) (.splitA 32768 .leaf (.splitN 229 .leaf .leaf)))) (.splitN 202 (.splitQ 1873497444986126336 (.splitN 197 .skip (.splitN 199 .skip .leaf)) .skip) (.splitQ 1873497444986126336 (.splitA 32768 (.splitN 229 .leaf .leaf) (.splitN 229 (.splitA 35840 .leaf .leaf) .leaf)) (.splitA 32768 (.splitN 229 .leaf .leaf) (.splitN 229 (.splitA 35840 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass1157 : InwardFinite129to256Tree1157.checkFold InwardFinite129to256Box1157=true := by decide +kernel
theorem InwardFinite129to256Cert1157 : InwardFinite129to256Box1157.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1157 InwardFinite129to256Pass1157

def InwardFinite129to256Box1158 : InwardFiniteBox := ⟨185,256,1945555039024054272,2089670227099910144,22016,39936⟩
def InwardFinite129to256Tree1158 : InwardFiniteTree := (.splitN 202 .skip (.splitA 29184 (.splitN 216 (.splitQ 2017612633061982208 (.splitN 212 .skip .leaf) .skip) (.splitQ 2017612633061982208 (.splitA 25600 .leaf .leaf) (.splitA 25600 (.splitN 236 .leaf .leaf) .leaf))) (.splitQ 2017612633061982208 (.splitN 229 (.splitN 209 .skip (.splitN 214 .skip (.splitA 32768 .leaf .leaf))) (.splitA 32768 .leaf .leaf)) (.splitN 216 .skip (.splitA 32768 .leaf (.splitN 236 .leaf .leaf))))))
theorem InwardFinite129to256Pass1158 : InwardFinite129to256Tree1158.checkFold InwardFinite129to256Box1158=true := by decide +kernel
theorem InwardFinite129to256Cert1158 : InwardFinite129to256Box1158.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1158 InwardFinite129to256Pass1158

def InwardFinite129to256Box1159 : InwardFiniteBox := ⟨185,256,2089670227099910144,2305843009213693952,22016,39936⟩
def InwardFinite129to256Tree1159 : InwardFiniteTree := (.splitN 220 .skip (.splitN 229 .skip (.splitA 29184 (.splitQ 2233785415175766016 (.splitQ 2161727821137838080 (.splitA 25600 .leaf .leaf) (.splitN 236 .skip (.splitA 25600 .leaf .leaf))) (.splitN 243 .skip .leaf)) (.splitQ 2233785415175766016 (.splitQ 2161727821137838080 (.splitA 32768 .leaf .leaf) (.splitN 236 .skip (.splitA 32768 .leaf .leaf))) (.splitN 243 .skip (.splitN 247 .skip .leaf))))))
theorem InwardFinite129to256Pass1159 : InwardFinite129to256Tree1159.checkFold InwardFinite129to256Box1159=true := by decide +kernel
theorem InwardFinite129to256Cert1159 : InwardFinite129to256Box1159.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1159 InwardFinite129to256Pass1159

def InwardFinite129to256Box1162 : InwardFiniteBox := ⟨129,160,16,327680,39936,131072⟩
def InwardFinite129to256Tree1162 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1162 : InwardFinite129to256Tree1162.checkFold InwardFinite129to256Box1162=true := by decide +kernel
theorem InwardFinite129to256Cert1162 : InwardFinite129to256Box1162.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1162 InwardFinite129to256Pass1162

def InwardFinite129to256Box1164 : InwardFiniteBox := ⟨129,160,327680,520093696,39936,131072⟩
def InwardFinite129to256Tree1164 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1164 : InwardFinite129to256Tree1164.checkFold InwardFinite129to256Box1164=true := by decide +kernel
theorem InwardFinite129to256Cert1164 : InwardFinite129to256Box1164.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1164 InwardFinite129to256Pass1164

def InwardFinite129to256Box1166 : InwardFiniteBox := ⟨129,160,520093696,133143986176,39936,131072⟩
def InwardFinite129to256Tree1166 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1166 : InwardFinite129to256Tree1166.checkFold InwardFinite129to256Box1166=true := by decide +kernel
theorem InwardFinite129to256Cert1166 : InwardFinite129to256Box1166.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1166 InwardFinite129to256Pass1166

def InwardFinite129to256Box1168 : InwardFiniteBox := ⟨129,160,133143986176,34902897112121344,39936,131072⟩
def InwardFinite129to256Tree1168 : InwardFiniteTree := (.splitA 71680 (.splitQ 3161095929856 .leaf (.splitQ 31885837205504 .leaf (.splitQ 6192449487634432 .leaf (.splitQ 14636698788954112 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf))))) (.splitQ 3161095929856 .leaf (.splitQ 31885837205504 .leaf (.splitQ 184717953466368 .leaf (.splitQ 9007199254740992 (.splitA 100352 .leaf .leaf) (.splitQ 17451448556060672 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 25895697857380352 .leaf .leaf) (.splitQ 25895697857380352 .leaf .leaf))))))))
theorem InwardFinite129to256Pass1168 : InwardFinite129to256Tree1168.checkFold InwardFinite129to256Box1168=true := by decide +kernel
theorem InwardFinite129to256Cert1168 : InwardFinite129to256Box1168.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1168 InwardFinite129to256Pass1168

def InwardFinite129to256Box1173 : InwardFiniteBox := ⟨129,160,34902897112121344,85568392920039424,39936,131072⟩
def InwardFinite129to256Tree1173 : InwardFiniteTree := (.splitA 71680 (.splitQ 56294995342131200 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf)) (.splitQ 56294995342131200 (.splitA 100352 (.splitQ 45035996273704960 .leaf .leaf) (.splitQ 45035996273704960 .leaf .leaf)) (.splitA 100352 (.splitQ 72057594037927936 .leaf .leaf) (.splitQ 72057594037927936 .leaf .leaf))))
theorem InwardFinite129to256Pass1173 : InwardFinite129to256Tree1173.checkFold InwardFinite129to256Box1173=true := by decide +kernel
theorem InwardFinite129to256Cert1173 : InwardFinite129to256Box1173.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1173 InwardFinite129to256Pass1173

def InwardFinite129to256Box1174 : InwardFiniteBox := ⟨129,160,85568392920039424,207165582859042816,39936,131072⟩
def InwardFinite129to256Tree1174 : InwardFiniteTree := (.splitQ 130604389193744384 (.splitA 71680 (.splitA 54272 (.splitQ 108086391056891904 .leaf .leaf) (.splitQ 108086391056891904 .leaf .leaf)) (.splitQ 108086391056891904 (.splitA 100352 .leaf .leaf) (.splitA 100352 .leaf .leaf))) (.splitA 71680 (.splitQ 162129586585337856 (.splitA 54272 .leaf .leaf) (.splitA 54272 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf))) (.splitQ 162129586585337856 (.splitA 100352 (.splitQ 144115188075855872 .leaf .leaf) (.splitQ 144115188075855872 .leaf .leaf)) (.splitA 100352 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf)))))
theorem InwardFinite129to256Pass1174 : InwardFinite129to256Tree1174.checkFold InwardFinite129to256Box1174=true := by decide +kernel
theorem InwardFinite129to256Cert1174 : InwardFinite129to256Box1174.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1174 InwardFinite129to256Pass1174

def InwardFinite129to256Box1175 : InwardFiniteBox := ⟨129,160,207165582859042816,378302368699121664,39936,131072⟩
def InwardFinite129to256Tree1175 : InwardFiniteTree := (.splitA 71680 (.splitQ 306244774661193728 (.splitQ 252201579132747776 (.splitA 54272 .leaf (.splitQ 225179981368524800 .leaf .leaf)) (.splitA 54272 (.splitQ 279223176896970752 .leaf .leaf) (.splitQ 279223176896970752 .leaf .leaf))) (.splitA 54272 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 342273571680157696 .leaf .leaf))) (.splitQ 306244774661193728 (.splitQ 252201579132747776 (.splitA 100352 (.splitQ 225179981368524800 .leaf .leaf) (.splitQ 225179981368524800 .leaf .leaf)) (.splitA 100352 (.splitQ 279223176896970752 .leaf .leaf) (.splitQ 279223176896970752 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)))))
theorem InwardFinite129to256Pass1175 : InwardFinite129to256Tree1175.checkFold InwardFinite129to256Box1175=true := by decide +kernel
theorem InwardFinite129to256Cert1175 : InwardFinite129to256Box1175.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1175 InwardFinite129to256Pass1175

def InwardFinite129to256Box1178 : InwardFiniteBox := ⟨129,160,378302368699121664,486388759756013568,39936,131072⟩
def InwardFinite129to256Tree1178 : InwardFiniteTree := (.splitA 71680 (.splitQ 432345564227567616 (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf))) (.splitQ 432345564227567616 (.splitA 100352 (.splitA 86016 .leaf (.splitQ 396316767208603648 .leaf .leaf)) (.splitQ 396316767208603648 .leaf (.splitQ 414331165718085632 .leaf .leaf))) (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitQ 450359962737049600 .leaf (.splitQ 468374361246531584 .leaf .leaf)))))
theorem InwardFinite129to256Pass1178 : InwardFinite129to256Tree1178.checkFold InwardFinite129to256Box1178=true := by decide +kernel
theorem InwardFinite129to256Cert1178 : InwardFinite129to256Box1178.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1178 InwardFinite129to256Pass1178

def InwardFinite129to256Box1179 : InwardFiniteBox := ⟨129,160,486388759756013568,648518346341351424,39936,131072⟩
def InwardFinite129to256Tree1179 : InwardFiniteTree := (.splitA 71680 (.splitQ 576460752303423488 (.splitA 54272 (.splitQ 540431955284459520 (.splitA 47104 .leaf .leaf) .leaf) (.splitQ 540431955284459520 (.splitQ 522417556774977536 .leaf .leaf) .leaf)) (.splitA 54272 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitQ 576460752303423488 (.splitA 100352 (.splitQ 522417556774977536 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 522417556774977536 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 558446353793941504 (.splitQ 540431955284459520 .leaf .leaf) .leaf))) (.splitA 100352 (.splitQ 612489549322387456 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 612489549322387456 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite129to256Pass1179 : InwardFinite129to256Tree1179.checkFold InwardFinite129to256Box1179=true := by decide +kernel
theorem InwardFinite129to256Cert1179 : InwardFinite129to256Box1179.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1179 InwardFinite129to256Pass1179

def InwardFinite129to256Box1181 : InwardFiniteBox := ⟨129,160,648518346341351424,828662331436171264,39936,71680⟩
def InwardFinite129to256Tree1181 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitA 54272 (.splitQ 720575940379279360 (.splitQ 684547143360315392 .leaf .leaf) .leaf) (.splitQ 720575940379279360 (.splitQ 684547143360315392 .leaf .leaf) .leaf)) (.splitA 54272 (.splitQ 792633534417207296 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf)) (.splitQ 792633534417207296 .leaf (.splitA 61440 .leaf .leaf))))
theorem InwardFinite129to256Pass1181 : InwardFinite129to256Tree1181.checkFold InwardFinite129to256Box1181=true := by decide +kernel
theorem InwardFinite129to256Cert1181 : InwardFinite129to256Box1181.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1181 InwardFinite129to256Pass1181

def InwardFinite129to256Box1182 : InwardFiniteBox := ⟨129,160,648518346341351424,828662331436171264,71680,131072⟩
def InwardFinite129to256Tree1182 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitA 100352 (.splitQ 720575940379279360 (.splitQ 684547143360315392 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitA 86016 .leaf .leaf)) (.splitQ 684547143360315392 (.splitA 114688 .leaf .leaf) (.splitQ 720575940379279360 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))) (.splitA 100352 (.splitQ 792633534417207296 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite129to256Pass1182 : InwardFinite129to256Tree1182.checkFold InwardFinite129to256Box1182=true := by decide +kernel
theorem InwardFinite129to256Cert1182 : InwardFinite129to256Box1182.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1182 InwardFinite129to256Pass1182

def InwardFinite129to256Box1188 : InwardFiniteBox := ⟨129,160,828662331436171264,972777519512027136,39936,71680⟩
def InwardFinite129to256Tree1188 : InwardFiniteTree := (.splitQ 900719925474099200 (.splitA 54272 (.splitA 47104 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf)) (.splitQ 864691128455135232 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))) (.splitA 54272 (.splitA 47104 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite129to256Pass1188 : InwardFinite129to256Tree1188.checkFold InwardFinite129to256Box1188=true := by decide +kernel
theorem InwardFinite129to256Cert1188 : InwardFinite129to256Box1188.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1188 InwardFinite129to256Pass1188

def InwardFinite129to256Box1189 : InwardFiniteBox := ⟨129,160,828662331436171264,972777519512027136,71680,131072⟩
def InwardFinite129to256Tree1189 : InwardFiniteTree := (.splitQ 900719925474099200 (.splitA 100352 (.splitQ 864691128455135232 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 864691128455135232 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 936748722493063168 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite129to256Pass1189 : InwardFinite129to256Tree1189.checkFold InwardFinite129to256Box1189=true := by decide +kernel
theorem InwardFinite129to256Cert1189 : InwardFinite129to256Box1189.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1189 InwardFinite129to256Pass1189

def InwardFinite129to256Box1191 : InwardFiniteBox := ⟨129,160,972777519512027136,1152921504606846976,39936,71680⟩
def InwardFinite129to256Tree1191 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitA 54272 (.splitQ 1044835113549955072 (.splitA 47104 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitA 47104 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitQ 1008806316530991104 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)) (.splitA 61440 .leaf .leaf))) (.splitA 54272 (.splitA 47104 (.splitQ 1116892707587883008 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)) (.splitQ 1116892707587883008 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite129to256Pass1191 : InwardFinite129to256Tree1191.checkFold InwardFinite129to256Box1191=true := by decide +kernel
theorem InwardFinite129to256Cert1191 : InwardFinite129to256Box1191.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1191 InwardFinite129to256Pass1191

end SharpKL
