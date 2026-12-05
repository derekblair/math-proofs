import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1299 : InwardFiniteBox := ⟨161,256,1657324662872342528,1801439850948198400,100352,131072⟩
def InwardFinite129to256Tree1299 : InwardFiniteTree := (.splitQ 1729382256910270464 (.splitN 184 (.splitN 178 .skip (.splitN 182 .skip (.splitN 183 .skip (.splitA 114688 .leaf .leaf)))) (.splitN 202 (.splitA 114688 (.splitA 106496 .leaf .leaf) (.splitA 122880 .leaf (.splitN 193 .leaf .leaf))) (.splitA 114688 (.splitN 229 (.splitA 106496 .leaf .leaf) .leaf) (.splitN 229 (.splitA 122880 .leaf .leaf) (.splitA 122880 .leaf .leaf))))) (.splitN 184 .skip (.splitN 202 (.splitN 189 .skip (.splitA 114688 (.splitA 106496 .leaf .leaf) (.splitA 122880 .leaf .leaf))) (.splitA 114688 (.splitN 229 (.splitA 106496 .leaf .leaf) .leaf) (.splitN 229 (.splitA 122880 .leaf .leaf) (.splitA 122880 .leaf .leaf))))))
theorem InwardFinite129to256Pass1299 : InwardFinite129to256Tree1299.checkFold InwardFinite129to256Box1299=true := by decide +kernel
theorem InwardFinite129to256Cert1299 : InwardFinite129to256Box1299.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1299 InwardFinite129to256Pass1299

def InwardFinite129to256Box1300 : InwardFiniteBox := ⟨161,256,1801439850948198400,1873497444986126336,71680,131072⟩
def InwardFinite129to256Tree1300 : InwardFiniteTree := (.splitN 184 .skip (.splitA 100352 (.splitA 86016 (.splitN 202 (.splitN 197 .skip .leaf) (.splitN 229 (.splitA 77824 .leaf .leaf) .leaf)) (.splitN 202 (.splitN 197 .skip .leaf) (.splitN 229 (.splitA 92160 .leaf .leaf) .leaf))) (.splitN 202 (.splitN 197 .skip (.splitN 199 .skip (.splitA 114688 .leaf .leaf))) (.splitA 114688 (.splitN 229 (.splitN 216 .leaf .leaf) .leaf) (.splitN 229 (.splitA 122880 (.splitN 216 .leaf .leaf) (.splitN 216 .leaf .leaf)) (.splitA 122880 .leaf .leaf))))))
theorem InwardFinite129to256Pass1300 : InwardFinite129to256Tree1300.checkFold InwardFinite129to256Box1300=true := by decide +kernel
theorem InwardFinite129to256Cert1300 : InwardFinite129to256Box1300.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1300 InwardFinite129to256Pass1300

def InwardFinite129to256Box1302 : InwardFiniteBox := ⟨161,184,1873497444986126336,2089670227099910144,71680,131072⟩
def InwardFinite129to256Tree1302 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass1302 : InwardFinite129to256Tree1302.checkFold InwardFinite129to256Box1302=true := by decide +kernel
theorem InwardFinite129to256Cert1302 : InwardFinite129to256Box1302.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1302 InwardFinite129to256Pass1302

def InwardFinite129to256Box1304 : InwardFiniteBox := ⟨185,202,1873497444986126336,2089670227099910144,71680,131072⟩
def InwardFinite129to256Tree1304 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass1304 : InwardFinite129to256Tree1304.checkFold InwardFinite129to256Box1304=true := by decide +kernel
theorem InwardFinite129to256Cert1304 : InwardFinite129to256Box1304.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1304 InwardFinite129to256Pass1304

def InwardFinite129to256Box1307 : InwardFiniteBox := ⟨203,256,1873497444986126336,2017612633061982208,71680,100352⟩
def InwardFinite129to256Tree1307 : InwardFiniteTree := (.splitQ 1945555039024054272 (.splitA 86016 (.splitN 229 (.splitA 77824 .leaf .leaf) .leaf) (.splitN 229 (.splitA 92160 .leaf .leaf) .leaf)) (.splitA 86016 (.splitN 229 (.splitN 209 .skip (.splitN 214 .skip .leaf)) (.splitA 77824 .leaf .leaf)) (.splitN 229 (.splitN 209 .skip (.splitN 214 .skip .leaf)) (.splitA 92160 .leaf .leaf))))
theorem InwardFinite129to256Pass1307 : InwardFinite129to256Tree1307.checkFold InwardFinite129to256Box1307=true := by decide +kernel
theorem InwardFinite129to256Cert1307 : InwardFinite129to256Box1307.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1307 InwardFinite129to256Pass1307

def InwardFinite129to256Box1308 : InwardFiniteBox := ⟨203,256,1873497444986126336,2017612633061982208,100352,131072⟩
def InwardFinite129to256Tree1308 : InwardFiniteTree := (.splitQ 1945555039024054272 (.splitA 114688 (.splitN 229 (.splitN 216 (.splitN 206 .skip .leaf) .leaf) .leaf) (.splitN 229 (.splitA 122880 (.splitN 216 .leaf .leaf) (.splitN 216 .leaf .leaf)) (.splitA 122880 .leaf .leaf))) (.splitA 114688 (.splitN 229 (.splitN 209 .skip (.splitN 214 .skip .leaf)) (.splitA 106496 .leaf .leaf)) (.splitN 229 (.splitN 209 .skip (.splitN 214 .skip (.splitA 122880 .leaf .leaf))) (.splitA 122880 .leaf .leaf))))
theorem InwardFinite129to256Pass1308 : InwardFinite129to256Tree1308.checkFold InwardFinite129to256Box1308=true := by decide +kernel
theorem InwardFinite129to256Cert1308 : InwardFinite129to256Box1308.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1308 InwardFinite129to256Pass1308

def InwardFinite129to256Box1309 : InwardFiniteBox := ⟨203,256,2017612633061982208,2089670227099910144,71680,131072⟩
def InwardFinite129to256Tree1309 : InwardFiniteTree := (.splitN 216 .skip (.splitA 100352 (.splitA 86016 (.splitN 236 (.splitN 221 .skip .leaf) .leaf) (.splitN 236 (.splitN 221 .skip .leaf) .leaf)) (.splitA 114688 (.splitN 236 (.splitN 221 .skip .leaf) .leaf) (.splitN 236 (.splitN 221 .skip (.splitA 122880 .leaf .leaf)) .leaf))))
theorem InwardFinite129to256Pass1309 : InwardFinite129to256Tree1309.checkFold InwardFinite129to256Box1309=true := by decide +kernel
theorem InwardFinite129to256Cert1309 : InwardFinite129to256Box1309.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1309 InwardFinite129to256Pass1309

def InwardFinite129to256Box1310 : InwardFiniteBox := ⟨161,256,2089670227099910144,2305843009213693952,71680,131072⟩
def InwardFinite129to256Tree1310 : InwardFiniteTree := (.splitN 208 .skip (.splitN 220 .skip (.splitN 229 .skip (.splitQ 2233785415175766016 (.splitA 100352 (.splitQ 2161727821137838080 (.splitA 86016 (.splitA 77824 .leaf .leaf) (.splitA 92160 .leaf .leaf)) (.splitN 236 .skip (.splitA 86016 .leaf .leaf))) (.splitQ 2161727821137838080 (.splitA 114688 (.splitA 106496 .leaf .leaf) (.splitA 122880 .leaf .leaf)) (.splitN 236 .skip (.splitA 114688 .leaf (.splitA 122880 .leaf .leaf))))) (.splitN 243 .skip (.splitN 247 .skip (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitA 114688 .leaf .leaf))))))))
theorem InwardFinite129to256Pass1310 : InwardFinite129to256Tree1310.checkFold InwardFinite129to256Box1310=true := by decide +kernel
theorem InwardFinite129to256Cert1310 : InwardFinite129to256Box1310.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1310 InwardFinite129to256Pass1310

end SharpKL
