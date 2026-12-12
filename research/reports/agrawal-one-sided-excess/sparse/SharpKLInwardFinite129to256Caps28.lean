import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1011 : InwardFiniteBox := ⟨241,248,2017612633061982208,2305843009213693952,3072,4736⟩
def InwardFinite129to256Tree1011 : InwardFiniteTree := (.splitA 3712 (.splitN 244 (.splitQ 2233785415175766016 (.splitA 3392 (.splitN 242 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)) .skip) (.splitQ 2161727821137838080 (.splitA 3392 .leaf .leaf) (.splitA 3392 (.splitN 246 .leaf .leaf) .leaf))) (.splitN 244 (.splitQ 2233785415175766016 (.splitA 4032 (.splitQ 2161727821137838080 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)) .skip) (.splitQ 2161727821137838080 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitA 4352 .leaf .leaf)))))
theorem InwardFinite129to256Pass1011 : InwardFinite129to256Tree1011.checkFold InwardFinite129to256Box1011=true := by decide +kernel
theorem InwardFinite129to256Cert1011 : InwardFinite129to256Box1011.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1011 InwardFinite129to256Pass1011

def InwardFinite129to256Box1012 : InwardFiniteBox := ⟨249,256,2017612633061982208,2305843009213693952,3072,4736⟩
def InwardFinite129to256Tree1012 : InwardFiniteTree := (.splitA 3712 (.splitN 252 (.splitQ 2161727821137838080 (.splitA 3392 .leaf .leaf) (.splitA 3392 (.splitN 250 .leaf .leaf) .leaf)) (.splitQ 2161727821137838080 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf))) (.splitA 4032 (.splitQ 2161727821137838080 .leaf (.splitN 252 .leaf .leaf)) (.splitQ 2161727821137838080 (.splitA 4352 .leaf .leaf) (.splitN 252 (.splitA 4352 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1012 : InwardFinite129to256Tree1012.checkFold InwardFinite129to256Box1012=true := by decide +kernel
theorem InwardFinite129to256Cert1012 : InwardFinite129to256Box1012.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1012 InwardFinite129to256Pass1012

def InwardFinite129to256Box1014 : InwardFiniteBox := ⟨241,256,16,327680,4736,12032⟩
def InwardFinite129to256Tree1014 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1014 : InwardFinite129to256Tree1014.checkFold InwardFinite129to256Box1014=true := by decide +kernel
theorem InwardFinite129to256Cert1014 : InwardFinite129to256Box1014.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1014 InwardFinite129to256Pass1014

def InwardFinite129to256Box1016 : InwardFiniteBox := ⟨241,256,327680,1477743627730944,4736,12032⟩
def InwardFinite129to256Tree1016 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1016 : InwardFinite129to256Tree1016.checkFold InwardFinite129to256Box1016=true := by decide +kernel
theorem InwardFinite129to256Cert1016 : InwardFinite129to256Box1016.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1016 InwardFinite129to256Pass1016

def InwardFinite129to256Box1018 : InwardFiniteBox := ⟨241,256,1477743627730944,378302368699121664,4736,12032⟩
def InwardFinite129to256Tree1018 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitA 7424 .leaf (.splitQ 15199648742375424 .leaf .leaf)) (.splitA 7424 .leaf (.splitQ 56294995342131200 .leaf .leaf))) (.splitA 7424 (.splitQ 189151184349560832 .leaf (.splitQ 261208778387488768 .leaf .leaf)) (.splitQ 189151184349560832 (.splitA 9216 .leaf .leaf) (.splitQ 261208778387488768 .leaf (.splitA 9216 .leaf .leaf)))))
theorem InwardFinite129to256Pass1018 : InwardFinite129to256Tree1018.checkFold InwardFinite129to256Box1018=true := by decide +kernel
theorem InwardFinite129to256Cert1018 : InwardFinite129to256Box1018.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1018 InwardFinite129to256Pass1018

def InwardFinite129to256Box1020 : InwardFiniteBox := ⟨241,256,378302368699121664,1513209474796486656,4736,12032⟩
def InwardFinite129to256Tree1020 : InwardFiniteTree := (.splitQ 1044835113549955072 (.splitQ 612489549322387456 (.splitA 7424 (.splitA 6016 .leaf .leaf) (.splitQ 486388759756013568 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf))) (.splitA 7424 (.splitQ 828662331436171264 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 828662331436171264 (.splitA 9216 .leaf (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 9216 .leaf (.splitQ 936748722493063168 .leaf .leaf))))) (.splitA 7424 (.splitA 6016 (.splitQ 1224979098644774912 .leaf (.splitQ 1369094286720630784 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitQ 1369094286720630784 .leaf .leaf))) (.splitQ 1224979098644774912 (.splitA 9216 .leaf (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 9216 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)))))
theorem InwardFinite129to256Pass1020 : InwardFinite129to256Tree1020.checkFold InwardFinite129to256Box1020=true := by decide +kernel
theorem InwardFinite129to256Cert1020 : InwardFinite129to256Box1020.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1020 InwardFinite129to256Pass1020

def InwardFinite129to256Box1022 : InwardFiniteBox := ⟨241,256,1513209474796486656,2305843009213693952,4736,7424⟩
def InwardFinite129to256Tree1022 : InwardFiniteTree := (.splitQ 1873497444986126336 (.splitA 6016 (.splitQ 1729382256910270464 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf)) (.splitQ 1729382256910270464 (.splitQ 1657324662872342528 .leaf .leaf) .leaf)) (.splitA 6016 (.splitQ 2161727821137838080 (.splitQ 2017612633061982208 (.splitA 5376 (.splitN 248 .leaf .leaf) .leaf) (.splitN 248 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf))) (.splitN 248 (.splitA 5376 (.splitN 244 .leaf .leaf) .leaf) (.splitA 5376 .leaf .leaf))) (.splitQ 2089670227099910144 (.splitA 6656 (.splitQ 2017612633061982208 .leaf .leaf) (.splitQ 2017612633061982208 .leaf .leaf)) (.splitA 6656 (.splitQ 2233785415175766016 (.splitN 248 .leaf .leaf) .leaf) (.splitQ 2233785415175766016 .leaf .leaf)))))
theorem InwardFinite129to256Pass1022 : InwardFinite129to256Tree1022.checkFold InwardFinite129to256Box1022=true := by decide +kernel
theorem InwardFinite129to256Cert1022 : InwardFinite129to256Box1022.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1022 InwardFinite129to256Pass1022

def InwardFinite129to256Box1023 : InwardFiniteBox := ⟨241,256,1513209474796486656,2305843009213693952,7424,12032⟩
def InwardFinite129to256Tree1023 : InwardFiniteTree := (.splitQ 1873497444986126336 (.splitA 9216 (.splitQ 1729382256910270464 (.splitQ 1657324662872342528 .leaf .leaf) .leaf) (.splitQ 1729382256910270464 (.splitQ 1657324662872342528 .leaf .leaf) (.splitA 10496 .leaf .leaf))) (.splitQ 2089670227099910144 (.splitA 9216 (.splitQ 2017612633061982208 (.splitA 8064 .leaf .leaf) .leaf) (.splitA 10496 (.splitQ 2017612633061982208 .leaf .leaf) (.splitQ 2017612633061982208 .leaf .leaf))) (.splitA 9216 (.splitQ 2233785415175766016 (.splitA 8064 .leaf .leaf) (.splitN 244 .skip .leaf)) (.splitA 10496 (.splitQ 2233785415175766016 .leaf .leaf) (.splitQ 2233785415175766016 .leaf .leaf)))))
theorem InwardFinite129to256Pass1023 : InwardFinite129to256Tree1023.checkFold InwardFinite129to256Box1023=true := by decide +kernel
theorem InwardFinite129to256Cert1023 : InwardFinite129to256Box1023.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1023 InwardFinite129to256Pass1023

def InwardFinite129to256Box1028 : InwardFiniteBox := ⟨129,144,16,327680,12032,39936⟩
def InwardFinite129to256Tree1028 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1028 : InwardFinite129to256Tree1028.checkFold InwardFinite129to256Box1028=true := by decide +kernel
theorem InwardFinite129to256Cert1028 : InwardFinite129to256Box1028.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1028 InwardFinite129to256Pass1028

def InwardFinite129to256Box1030 : InwardFiniteBox := ⟨129,144,327680,520093696,12032,39936⟩
def InwardFinite129to256Tree1030 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1030 : InwardFinite129to256Tree1030.checkFold InwardFinite129to256Box1030=true := by decide +kernel
theorem InwardFinite129to256Cert1030 : InwardFinite129to256Box1030.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1030 InwardFinite129to256Pass1030

def InwardFinite129to256Box1032 : InwardFiniteBox := ⟨129,144,520093696,8725724278030336,12032,39936⟩
def InwardFinite129to256Tree1032 : InwardFiniteTree := (.splitA 22016 .leaf .leaf)
theorem InwardFinite129to256Pass1032 : InwardFinite129to256Tree1032.checkFold InwardFinite129to256Box1032=true := by decide +kernel
theorem InwardFinite129to256Cert1032 : InwardFinite129to256Box1032.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1032 InwardFinite129to256Pass1032

def InwardFinite129to256Box1035 : InwardFiniteBox := ⟨129,144,8725724278030336,207165582859042816,12032,39936⟩
def InwardFinite129to256Tree1035 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitA 22016 (.splitQ 51791395714760704 (.splitQ 32651097298436096 (.splitA 15616 .leaf .leaf) .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 51791395714760704 (.splitQ 21392098230009856 .leaf (.splitA 29184 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 76561193665298432 .leaf .leaf)))) (.splitA 22016 (.splitQ 135107988821114880 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf (.splitQ 162129586585337856 .leaf .leaf))) (.splitQ 135107988821114880 (.splitA 29184 .leaf .leaf) (.splitA 29184 (.splitQ 162129586585337856 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)))))
theorem InwardFinite129to256Pass1035 : InwardFinite129to256Tree1035.checkFold InwardFinite129to256Box1035=true := by decide +kernel
theorem InwardFinite129to256Cert1035 : InwardFinite129to256Box1035.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1035 InwardFinite129to256Pass1035

def InwardFinite129to256Box1036 : InwardFiniteBox := ⟨129,144,207165582859042816,558446353793941504,12032,39936⟩
def InwardFinite129to256Tree1036 : InwardFiniteTree := (.splitA 22016 (.splitQ 342273571680157696 (.splitA 15616 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf (.splitQ 306244774661193728 .leaf .leaf))) (.splitQ 450359962737049600 (.splitA 15616 .leaf (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 15616 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitQ 261208778387488768 (.splitA 29184 .leaf .leaf) (.splitA 29184 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf))) (.splitQ 450359962737049600 (.splitA 29184 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 29184 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)))))
theorem InwardFinite129to256Pass1036 : InwardFinite129to256Tree1036.checkFold InwardFinite129to256Box1036=true := by decide +kernel
theorem InwardFinite129to256Cert1036 : InwardFinite129to256Box1036.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1036 InwardFinite129to256Pass1036

def InwardFinite129to256Box1040 : InwardFiniteBox := ⟨129,144,558446353793941504,864691128455135232,12032,39936⟩
def InwardFinite129to256Tree1040 : InwardFiniteTree := (.splitA 22016 (.splitQ 684547143360315392 (.splitA 15616 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 792633534417207296 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 18432 .leaf (.splitQ 756604737398243328 .leaf .leaf)) (.splitA 18432 .leaf .leaf)))) (.splitQ 684547143360315392 (.splitA 29184 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf (.splitQ 648518346341351424 .leaf .leaf))) (.splitA 29184 (.splitQ 792633534417207296 (.splitQ 756604737398243328 (.splitA 25600 .leaf .leaf) .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 792633534417207296 (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) .leaf) (.splitQ 828662331436171264 .leaf .leaf)))))
theorem InwardFinite129to256Pass1040 : InwardFinite129to256Tree1040.checkFold InwardFinite129to256Box1040=true := by decide +kernel
theorem InwardFinite129to256Cert1040 : InwardFinite129to256Box1040.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1040 InwardFinite129to256Pass1040

def InwardFinite129to256Box1043 : InwardFiniteBox := ⟨129,144,864691128455135232,1080863910568919040,12032,22016⟩
def InwardFinite129to256Tree1043 : InwardFiniteTree := (.splitA 15616 (.splitQ 972777519512027136 (.splitA 13824 (.splitQ 936748722493063168 .leaf .leaf) .leaf) (.splitA 13824 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))) (.splitQ 972777519512027136 (.splitA 18432 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitA 18432 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite129to256Pass1043 : InwardFinite129to256Tree1043.checkFold InwardFinite129to256Box1043=true := by decide +kernel
theorem InwardFinite129to256Cert1043 : InwardFinite129to256Box1043.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1043 InwardFinite129to256Pass1043

def InwardFinite129to256Box1044 : InwardFiniteBox := ⟨129,144,1080863910568919040,1224979098644774912,12032,22016⟩
def InwardFinite129to256Tree1044 : InwardFiniteTree := (.splitA 15616 (.splitN 136 (.splitQ 1152921504606846976 (.splitA 13824 .leaf .leaf) (.splitA 13824 (.splitN 132 .leaf .leaf) .leaf)) (.splitQ 1152921504606846976 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf))) (.splitA 18432 (.splitQ 1152921504606846976 (.splitN 136 .leaf .leaf) (.splitN 136 .leaf .leaf)) (.splitQ 1152921504606846976 (.splitQ 1116892707587883008 .leaf .leaf) (.splitN 136 .leaf .leaf))))
theorem InwardFinite129to256Pass1044 : InwardFinite129to256Tree1044.checkFold InwardFinite129to256Box1044=true := by decide +kernel
theorem InwardFinite129to256Cert1044 : InwardFinite129to256Box1044.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1044 InwardFinite129to256Pass1044

def InwardFinite129to256Box1045 : InwardFiniteBox := ⟨129,144,864691128455135232,1224979098644774912,22016,39936⟩
def InwardFinite129to256Tree1045 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitQ 972777519512027136 (.splitA 29184 (.splitA 25600 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitQ 936748722493063168 (.splitQ 900719925474099200 .leaf .leaf) .leaf)) (.splitA 29184 (.splitA 25600 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitA 32768 .leaf (.splitQ 1008806316530991104 .leaf .leaf)) (.splitA 32768 .leaf .leaf)))) (.splitA 29184 (.splitQ 1152921504606846976 (.splitA 25600 .leaf .leaf) (.splitA 25600 (.splitN 136 .leaf .leaf) (.splitN 136 .leaf .leaf))) (.splitQ 1152921504606846976 (.splitA 32768 .leaf (.splitQ 1116892707587883008 .leaf .leaf)) (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)))))
theorem InwardFinite129to256Pass1045 : InwardFinite129to256Tree1045.checkFold InwardFinite129to256Box1045=true := by decide +kernel
theorem InwardFinite129to256Cert1045 : InwardFinite129to256Box1045.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1045 InwardFinite129to256Pass1045

def InwardFinite129to256Box1046 : InwardFiniteBox := ⟨129,144,1224979098644774912,1657324662872342528,12032,39936⟩
def InwardFinite129to256Tree1046 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitA 22016 (.splitQ 1369094286720630784 (.splitN 132 .skip (.splitN 135 .skip (.splitA 15616 (.splitQ 1297036692682702848 (.splitA 13824 (.splitN 138 .leaf .leaf) .leaf) (.splitN 142 .skip .leaf)) (.splitA 18432 (.splitQ 1297036692682702848 .leaf (.splitN 142 .skip .leaf)) (.splitQ 1297036692682702848 .leaf (.splitN 142 .skip .leaf)))))) .skip) (.splitQ 1369094286720630784 (.splitN 132 .skip (.splitN 135 .skip (.splitA 29184 (.splitQ 1297036692682702848 (.splitA 25600 .leaf .leaf) (.splitN 142 .skip .leaf)) (.splitQ 1297036692682702848 (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)) (.splitN 142 .skip (.splitN 143 .skip (.splitA 32768 .leaf .leaf))))))) .skip)) .skip)
theorem InwardFinite129to256Pass1046 : InwardFinite129to256Tree1046.checkFold InwardFinite129to256Box1046=true := by decide +kernel
theorem InwardFinite129to256Cert1046 : InwardFinite129to256Box1046.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1046 InwardFinite129to256Pass1046

end SharpKL
