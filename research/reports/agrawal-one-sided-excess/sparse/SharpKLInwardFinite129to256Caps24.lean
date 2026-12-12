import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box868 : InwardFiniteBox := ⟨233,240,1044835113549955072,1585267068834414592,1888,3072⟩
def InwardFinite129to256Tree868 : InwardFiniteTree := (.splitA 2368 (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) (.splitA 2048 (.splitN 236 .leaf .leaf) (.splitN 236 .leaf .leaf))) (.splitN 236 (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf)))) (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 2688 .leaf .leaf) (.splitA 2688 .leaf .leaf)) (.splitA 2688 (.splitN 236 (.splitQ 1513209474796486656 .leaf .leaf) .leaf) (.splitQ 1513209474796486656 .leaf .leaf))))
theorem InwardFinite129to256Pass868 : InwardFinite129to256Tree868.checkFold InwardFinite129to256Box868=true := by decide +kernel
theorem InwardFinite129to256Cert868 : InwardFinite129to256Box868.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree868 InwardFinite129to256Pass868

def InwardFinite129to256Box870 : InwardFiniteBox := ⟨233,236,1585267068834414592,2305843009213693952,1888,3072⟩
def InwardFinite129to256Tree870 : InwardFiniteTree := (.splitQ 1945555039024054272 (.splitA 2368 (.splitQ 1801439850948198400 (.splitA 2176 (.splitN 234 .leaf .leaf) (.splitN 234 .leaf .leaf)) (.splitN 234 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf))) (.splitA 2688 (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 .leaf .leaf) (.splitN 234 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 .leaf .leaf) (.splitN 234 .leaf .leaf)))) (.splitQ 2161727821137838080 (.splitA 2368 (.splitN 234 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf)) (.splitA 2688 (.splitN 234 (.splitQ 2017612633061982208 .leaf .leaf) (.splitQ 2017612633061982208 .leaf .leaf)) (.splitN 234 (.splitA 2880 .leaf .leaf) (.splitA 2880 .leaf .leaf)))) .skip))
theorem InwardFinite129to256Pass870 : InwardFinite129to256Tree870.checkFold InwardFinite129to256Box870=true := by decide +kernel
theorem InwardFinite129to256Cert870 : InwardFinite129to256Box870.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree870 InwardFinite129to256Pass870

def InwardFinite129to256Box872 : InwardFiniteBox := ⟨237,240,1585267068834414592,1945555039024054272,1888,3072⟩
def InwardFinite129to256Tree872 : InwardFiniteTree := (.splitA 2368 (.splitQ 1801439850948198400 (.splitA 2176 (.splitN 238 .leaf .leaf) (.splitN 238 .leaf .leaf)) (.splitN 238 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf))) (.splitA 2688 (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 .leaf .leaf) (.splitN 238 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitQ 1729382256910270464 .leaf .leaf) (.splitN 238 .leaf .leaf))))
theorem InwardFinite129to256Pass872 : InwardFinite129to256Tree872.checkFold InwardFinite129to256Box872=true := by decide +kernel
theorem InwardFinite129to256Cert872 : InwardFinite129to256Box872.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree872 InwardFinite129to256Pass872

def InwardFinite129to256Box873 : InwardFiniteBox := ⟨237,240,1945555039024054272,2305843009213693952,1888,3072⟩
def InwardFinite129to256Tree873 : InwardFiniteTree := (.splitA 2368 (.splitN 238 (.splitQ 2161727821137838080 (.splitA 2176 .leaf .leaf) .skip) (.splitQ 2089670227099910144 (.splitA 2176 .leaf .leaf) (.splitQ 2233785415175766016 (.splitA 2176 .leaf .leaf) .skip))) (.splitA 2688 (.splitN 238 (.splitQ 2161727821137838080 (.splitQ 2017612633061982208 .leaf .leaf) .skip) (.splitQ 2089670227099910144 .leaf (.splitQ 2233785415175766016 .leaf .skip))) (.splitQ 2161727821137838080 (.splitN 238 (.splitA 2880 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf)) (.splitN 239 .skip .leaf))))
theorem InwardFinite129to256Pass873 : InwardFinite129to256Tree873.checkFold InwardFinite129to256Box873=true := by decide +kernel
theorem InwardFinite129to256Cert873 : InwardFinite129to256Box873.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree873 InwardFinite129to256Pass873

def InwardFinite129to256Box876 : InwardFiniteBox := ⟨225,240,16,327680,3072,6016⟩
def InwardFinite129to256Tree876 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass876 : InwardFinite129to256Tree876.checkFold InwardFinite129to256Box876=true := by decide +kernel
theorem InwardFinite129to256Cert876 : InwardFinite129to256Box876.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree876 InwardFinite129to256Pass876

def InwardFinite129to256Box878 : InwardFiniteBox := ⟨225,240,327680,1477743627730944,3072,6016⟩
def InwardFinite129to256Tree878 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass878 : InwardFinite129to256Tree878.checkFold InwardFinite129to256Box878=true := by decide +kernel
theorem InwardFinite129to256Cert878 : InwardFinite129to256Box878.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree878 InwardFinite129to256Pass878

def InwardFinite129to256Box880 : InwardFiniteBox := ⟨225,240,1477743627730944,378302368699121664,3072,6016⟩
def InwardFinite129to256Tree880 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf)) (.splitQ 189151184349560832 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitQ 261208778387488768 .leaf .leaf))))
theorem InwardFinite129to256Pass880 : InwardFinite129to256Tree880.checkFold InwardFinite129to256Box880=true := by decide +kernel
theorem InwardFinite129to256Cert880 : InwardFinite129to256Box880.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree880 InwardFinite129to256Pass880

def InwardFinite129to256Box882 : InwardFiniteBox := ⟨225,240,378302368699121664,1513209474796486656,3072,6016⟩
def InwardFinite129to256Tree882 : InwardFiniteTree := (.splitQ 1044835113549955072 (.splitQ 612489549322387456 (.splitA 4032 .leaf (.splitA 4992 .leaf .leaf)) (.splitA 4032 (.splitQ 828662331436171264 .leaf (.splitA 3520 .leaf .leaf)) (.splitQ 828662331436171264 (.splitA 4992 .leaf .leaf) (.splitA 4992 .leaf .leaf)))) (.splitA 4032 (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 3520 .leaf .leaf) (.splitA 3520 (.splitN 232 .leaf .leaf) .leaf)) (.splitA 3520 (.splitN 232 .leaf .leaf) (.splitN 232 .leaf .leaf))) (.splitQ 1369094286720630784 (.splitA 4992 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 4992 (.splitA 4480 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass882 : InwardFinite129to256Tree882.checkFold InwardFinite129to256Box882=true := by decide +kernel
theorem InwardFinite129to256Cert882 : InwardFinite129to256Box882.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree882 InwardFinite129to256Pass882

def InwardFinite129to256Box885 : InwardFiniteBox := ⟨225,232,1513209474796486656,2305843009213693952,3072,4032⟩
def InwardFinite129to256Tree885 : InwardFiniteTree := (.splitQ 1873497444986126336 (.splitQ 1729382256910270464 (.splitA 3520 (.splitN 228 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitA 3520 (.splitN 228 (.splitA 3264 .leaf .leaf) (.splitA 3264 .leaf .leaf)) (.splitN 228 .leaf .leaf))) (.splitQ 2161727821137838080 (.splitN 228 (.splitQ 2089670227099910144 (.splitA 3520 (.splitN 226 (.splitQ 2017612633061982208 .leaf .leaf) (.splitQ 2017612633061982208 .leaf .leaf)) (.splitQ 2017612633061982208 (.splitA 3776 .leaf .leaf) (.splitN 226 .leaf .leaf))) .skip) (.splitA 3520 (.splitQ 2017612633061982208 (.splitA 3264 .leaf .leaf) (.splitN 230 .leaf .leaf)) (.splitQ 2017612633061982208 (.splitA 3776 .leaf .leaf) (.splitN 230 .leaf .leaf)))) .skip))
theorem InwardFinite129to256Pass885 : InwardFinite129to256Tree885.checkFold InwardFinite129to256Box885=true := by decide +kernel
theorem InwardFinite129to256Cert885 : InwardFinite129to256Box885.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree885 InwardFinite129to256Pass885

def InwardFinite129to256Box886 : InwardFiniteBox := ⟨233,240,1513209474796486656,2305843009213693952,3072,4032⟩
def InwardFinite129to256Tree886 : InwardFiniteTree := (.splitQ 1873497444986126336 (.splitQ 1729382256910270464 (.splitA 3520 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitA 3520 (.splitN 236 .leaf .leaf) (.splitN 236 .leaf .leaf))) (.splitN 236 (.splitQ 2161727821137838080 (.splitA 3520 (.splitQ 2017612633061982208 (.splitA 3264 .leaf .leaf) (.splitN 234 .leaf .leaf)) (.splitQ 2017612633061982208 (.splitA 3776 .leaf .leaf) (.splitA 3776 .leaf .leaf))) .skip) (.splitQ 2089670227099910144 (.splitA 3520 (.splitQ 2017612633061982208 (.splitA 3264 .leaf .leaf) .leaf) (.splitQ 2017612633061982208 .leaf .leaf)) (.splitQ 2233785415175766016 (.splitA 3520 (.splitN 238 .leaf .leaf) (.splitA 3776 .leaf .leaf)) .skip))))
theorem InwardFinite129to256Pass886 : InwardFinite129to256Tree886.checkFold InwardFinite129to256Box886=true := by decide +kernel
theorem InwardFinite129to256Cert886 : InwardFinite129to256Box886.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree886 InwardFinite129to256Pass886

def InwardFinite129to256Box889 : InwardFiniteBox := ⟨225,240,1513209474796486656,1801439850948198400,4032,6016⟩
def InwardFinite129to256Tree889 : InwardFiniteTree := (.splitA 4992 (.splitQ 1657324662872342528 (.splitA 4480 (.splitN 232 .leaf .leaf) .leaf) (.splitN 232 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf))) (.splitQ 1657324662872342528 (.splitA 5504 .leaf .leaf) (.splitA 5504 .leaf .leaf)))
theorem InwardFinite129to256Pass889 : InwardFinite129to256Tree889.checkFold InwardFinite129to256Box889=true := by decide +kernel
theorem InwardFinite129to256Cert889 : InwardFinite129to256Box889.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree889 InwardFinite129to256Pass889

def InwardFinite129to256Box890 : InwardFiniteBox := ⟨225,240,1801439850948198400,2089670227099910144,4032,6016⟩
def InwardFinite129to256Tree890 : InwardFiniteTree := (.splitA 4992 (.splitN 232 (.splitQ 1945555039024054272 (.splitA 4480 (.splitN 228 .leaf .leaf) .leaf) (.splitN 228 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf))) (.splitQ 1945555039024054272 (.splitA 4480 .leaf .leaf) (.splitA 4480 (.splitN 236 .leaf .leaf) (.splitN 236 .leaf .leaf)))) (.splitN 232 (.splitQ 1945555039024054272 (.splitA 5504 .leaf .leaf) (.splitA 5504 (.splitN 228 .leaf .leaf) .leaf)) (.splitQ 1945555039024054272 .leaf (.splitA 5504 .leaf .leaf))))
theorem InwardFinite129to256Pass890 : InwardFinite129to256Tree890.checkFold InwardFinite129to256Box890=true := by decide +kernel
theorem InwardFinite129to256Cert890 : InwardFinite129to256Box890.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree890 InwardFinite129to256Pass890

def InwardFinite129to256Box891 : InwardFiniteBox := ⟨225,240,2089670227099910144,2305843009213693952,4032,6016⟩
def InwardFinite129to256Tree891 : InwardFiniteTree := (.splitN 228 .skip (.splitN 231 .skip (.splitQ 2233785415175766016 (.splitA 4992 (.splitN 236 (.splitQ 2161727821137838080 (.splitA 4480 .leaf .leaf) .skip) (.splitA 4480 .leaf .leaf)) (.splitA 5504 (.splitN 236 .leaf .leaf) .leaf)) .skip)))
theorem InwardFinite129to256Pass891 : InwardFinite129to256Tree891.checkFold InwardFinite129to256Box891=true := by decide +kernel
theorem InwardFinite129to256Cert891 : InwardFinite129to256Box891.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree891 InwardFinite129to256Pass891

def InwardFinite129to256Box893 : InwardFiniteBox := ⟨225,240,16,327680,6016,12032⟩
def InwardFinite129to256Tree893 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass893 : InwardFinite129to256Tree893.checkFold InwardFinite129to256Box893=true := by decide +kernel
theorem InwardFinite129to256Cert893 : InwardFinite129to256Box893.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree893 InwardFinite129to256Pass893

def InwardFinite129to256Box895 : InwardFiniteBox := ⟨225,240,327680,1477743627730944,6016,12032⟩
def InwardFinite129to256Tree895 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass895 : InwardFinite129to256Tree895.checkFold InwardFinite129to256Box895=true := by decide +kernel
theorem InwardFinite129to256Cert895 : InwardFinite129to256Box895.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree895 InwardFinite129to256Pass895

def InwardFinite129to256Box897 : InwardFiniteBox := ⟨225,240,1477743627730944,378302368699121664,6016,12032⟩
def InwardFinite129to256Tree897 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitQ 15199648742375424 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitQ 189151184349560832 (.splitA 8064 .leaf (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 8064 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf (.splitA 9984 .leaf .leaf)))))
theorem InwardFinite129to256Pass897 : InwardFinite129to256Tree897.checkFold InwardFinite129to256Box897=true := by decide +kernel
theorem InwardFinite129to256Cert897 : InwardFinite129to256Box897.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree897 InwardFinite129to256Pass897

def InwardFinite129to256Box899 : InwardFiniteBox := ⟨225,240,378302368699121664,1513209474796486656,6016,12032⟩
def InwardFinite129to256Tree899 : InwardFiniteTree := (.splitQ 1044835113549955072 (.splitQ 612489549322387456 (.splitA 8064 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 486388759756013568 .leaf (.splitA 9984 .leaf .leaf))) (.splitQ 828662331436171264 (.splitA 8064 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 8064 (.splitQ 936748722493063168 .leaf .leaf) (.splitA 9984 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))))) (.splitA 8064 (.splitQ 1224979098644774912 (.splitA 7040 .leaf .leaf) (.splitQ 1369094286720630784 (.splitA 7040 .leaf .leaf) (.splitA 7040 .leaf .leaf))) (.splitQ 1224979098644774912 (.splitA 9984 .leaf .leaf) (.splitQ 1369094286720630784 (.splitA 9984 .leaf .leaf) (.splitA 9984 .leaf .leaf)))))
theorem InwardFinite129to256Pass899 : InwardFinite129to256Tree899.checkFold InwardFinite129to256Box899=true := by decide +kernel
theorem InwardFinite129to256Cert899 : InwardFinite129to256Box899.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree899 InwardFinite129to256Pass899

def InwardFinite129to256Box901 : InwardFiniteBox := ⟨225,240,1513209474796486656,2305843009213693952,6016,8064⟩
def InwardFinite129to256Tree901 : InwardFiniteTree := (.splitQ 1873497444986126336 (.splitQ 1729382256910270464 (.splitA 7040 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitA 7040 (.splitQ 1801439850948198400 .leaf .leaf) .leaf)) (.splitQ 2161727821137838080 (.splitQ 2017612633061982208 (.splitA 7040 (.splitN 232 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf)) (.splitA 7040 (.splitN 232 (.splitQ 2089670227099910144 .leaf .leaf) .leaf) (.splitN 232 .leaf .leaf))) (.splitN 236 .skip (.splitQ 2233785415175766016 .leaf .skip))))
theorem InwardFinite129to256Pass901 : InwardFinite129to256Tree901.checkFold InwardFinite129to256Box901=true := by decide +kernel
theorem InwardFinite129to256Cert901 : InwardFinite129to256Box901.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree901 InwardFinite129to256Pass901

end SharpKL
