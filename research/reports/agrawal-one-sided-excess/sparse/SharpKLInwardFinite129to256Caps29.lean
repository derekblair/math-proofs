import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1047 : InwardFiniteBox := ⟨129,144,1657324662872342528,2305843009213693952,12032,39936⟩
def InwardFinite129to256Tree1047 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass1047 : InwardFinite129to256Tree1047.checkFold InwardFinite129to256Box1047=true := by decide +kernel
theorem InwardFinite129to256Cert1047 : InwardFinite129to256Box1047.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1047 InwardFinite129to256Pass1047

def InwardFinite129to256Box1049 : InwardFiniteBox := ⟨145,160,16,327680,12032,39936⟩
def InwardFinite129to256Tree1049 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1049 : InwardFinite129to256Tree1049.checkFold InwardFinite129to256Box1049=true := by decide +kernel
theorem InwardFinite129to256Cert1049 : InwardFinite129to256Box1049.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1049 InwardFinite129to256Pass1049

def InwardFinite129to256Box1051 : InwardFiniteBox := ⟨145,160,327680,520093696,12032,39936⟩
def InwardFinite129to256Tree1051 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1051 : InwardFinite129to256Tree1051.checkFold InwardFinite129to256Box1051=true := by decide +kernel
theorem InwardFinite129to256Cert1051 : InwardFinite129to256Box1051.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1051 InwardFinite129to256Pass1051

def InwardFinite129to256Box1053 : InwardFiniteBox := ⟨145,160,520093696,8725724278030336,12032,39936⟩
def InwardFinite129to256Tree1053 : InwardFiniteTree := (.splitA 22016 .leaf .leaf)
theorem InwardFinite129to256Pass1053 : InwardFinite129to256Tree1053.checkFold InwardFinite129to256Box1053=true := by decide +kernel
theorem InwardFinite129to256Cert1053 : InwardFinite129to256Box1053.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1053 InwardFinite129to256Pass1053

def InwardFinite129to256Box1056 : InwardFiniteBox := ⟨145,160,8725724278030336,207165582859042816,12032,39936⟩
def InwardFinite129to256Tree1056 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitA 22016 (.splitQ 51791395714760704 (.splitQ 32651097298436096 (.splitA 15616 .leaf .leaf) .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 51791395714760704 (.splitQ 21392098230009856 .leaf (.splitA 29184 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 76561193665298432 .leaf .leaf)))) (.splitA 22016 (.splitQ 135107988821114880 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf (.splitQ 162129586585337856 .leaf .leaf))) (.splitQ 135107988821114880 (.splitA 29184 .leaf .leaf) (.splitA 29184 (.splitQ 162129586585337856 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)))))
theorem InwardFinite129to256Pass1056 : InwardFinite129to256Tree1056.checkFold InwardFinite129to256Box1056=true := by decide +kernel
theorem InwardFinite129to256Cert1056 : InwardFinite129to256Box1056.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1056 InwardFinite129to256Pass1056

def InwardFinite129to256Box1057 : InwardFiniteBox := ⟨145,160,207165582859042816,558446353793941504,12032,39936⟩
def InwardFinite129to256Tree1057 : InwardFiniteTree := (.splitA 22016 (.splitQ 342273571680157696 (.splitA 15616 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf (.splitQ 306244774661193728 .leaf .leaf))) (.splitQ 450359962737049600 (.splitA 15616 .leaf (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 15616 .leaf (.splitQ 504403158265495552 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitQ 261208778387488768 (.splitA 29184 .leaf .leaf) (.splitA 29184 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf))) (.splitQ 450359962737049600 (.splitA 29184 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 29184 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)))))
theorem InwardFinite129to256Pass1057 : InwardFinite129to256Tree1057.checkFold InwardFinite129to256Box1057=true := by decide +kernel
theorem InwardFinite129to256Cert1057 : InwardFinite129to256Box1057.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1057 InwardFinite129to256Pass1057

def InwardFinite129to256Box1061 : InwardFiniteBox := ⟨145,160,558446353793941504,864691128455135232,12032,39936⟩
def InwardFinite129to256Tree1061 : InwardFiniteTree := (.splitA 22016 (.splitQ 684547143360315392 (.splitA 15616 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 15616 (.splitQ 792633534417207296 (.splitA 13824 .leaf .leaf) .leaf) (.splitQ 792633534417207296 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf)))) (.splitQ 684547143360315392 (.splitA 29184 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf (.splitQ 648518346341351424 .leaf .leaf))) (.splitA 29184 (.splitQ 792633534417207296 (.splitQ 756604737398243328 .leaf .leaf) .leaf) (.splitQ 792633534417207296 (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) .leaf) (.splitQ 828662331436171264 .leaf .leaf)))))
theorem InwardFinite129to256Pass1061 : InwardFinite129to256Tree1061.checkFold InwardFinite129to256Box1061=true := by decide +kernel
theorem InwardFinite129to256Cert1061 : InwardFinite129to256Box1061.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1061 InwardFinite129to256Pass1061

def InwardFinite129to256Box1063 : InwardFiniteBox := ⟨145,160,864691128455135232,1224979098644774912,12032,22016⟩
def InwardFinite129to256Tree1063 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitA 15616 (.splitQ 972777519512027136 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 972777519512027136 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf (.splitQ 1044835113549955072 .leaf .leaf)))) (.splitA 15616 (.splitQ 1152921504606846976 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitA 18432 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf))))
theorem InwardFinite129to256Pass1063 : InwardFinite129to256Tree1063.checkFold InwardFinite129to256Box1063=true := by decide +kernel
theorem InwardFinite129to256Cert1063 : InwardFinite129to256Box1063.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1063 InwardFinite129to256Pass1063

def InwardFinite129to256Box1064 : InwardFiniteBox := ⟨145,160,864691128455135232,1224979098644774912,22016,39936⟩
def InwardFinite129to256Tree1064 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitQ 972777519512027136 (.splitA 29184 (.splitA 25600 .leaf .leaf) (.splitQ 936748722493063168 (.splitQ 900719925474099200 .leaf .leaf) .leaf)) (.splitA 29184 (.splitA 25600 .leaf .leaf) (.splitQ 1044835113549955072 (.splitA 35840 .leaf .leaf) .leaf))) (.splitA 29184 (.splitQ 1152921504606846976 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 1152921504606846976 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)))))
theorem InwardFinite129to256Pass1064 : InwardFinite129to256Tree1064.checkFold InwardFinite129to256Box1064=true := by decide +kernel
theorem InwardFinite129to256Cert1064 : InwardFinite129to256Box1064.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1064 InwardFinite129to256Pass1064

def InwardFinite129to256Box1067 : InwardFiniteBox := ⟨145,160,1224979098644774912,1513209474796486656,12032,22016⟩
def InwardFinite129to256Tree1067 : InwardFiniteTree := (.splitA 15616 (.splitQ 1369094286720630784 (.splitQ 1297036692682702848 (.splitA 13824 (.splitN 152 .leaf .leaf) .leaf) (.splitA 13824 (.splitN 152 .leaf .leaf) (.splitN 152 .leaf .leaf))) (.splitN 148 .skip (.splitN 151 .skip (.splitQ 1441151880758558720 (.splitA 13824 .leaf .leaf) (.splitN 158 .skip .leaf))))) (.splitQ 1369094286720630784 (.splitA 18432 (.splitQ 1297036692682702848 .leaf (.splitN 152 .leaf .leaf)) (.splitQ 1297036692682702848 .leaf (.splitA 19968 .leaf .leaf))) (.splitN 148 .skip (.splitN 151 .skip (.splitA 18432 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf))))))
theorem InwardFinite129to256Pass1067 : InwardFinite129to256Tree1067.checkFold InwardFinite129to256Box1067=true := by decide +kernel
theorem InwardFinite129to256Cert1067 : InwardFinite129to256Box1067.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1067 InwardFinite129to256Pass1067

def InwardFinite129to256Box1068 : InwardFiniteBox := ⟨145,160,1224979098644774912,1513209474796486656,22016,39936⟩
def InwardFinite129to256Tree1068 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitA 29184 (.splitQ 1297036692682702848 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)) (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)))) (.splitN 148 .skip (.splitN 151 .skip (.splitA 29184 (.splitQ 1441151880758558720 (.splitA 25600 .leaf .leaf) (.splitN 158 .skip .leaf)) (.splitQ 1441151880758558720 (.splitA 32768 .leaf .leaf) (.splitN 158 .skip (.splitN 159 .skip (.splitA 32768 .leaf .leaf))))))))
theorem InwardFinite129to256Pass1068 : InwardFinite129to256Tree1068.checkFold InwardFinite129to256Box1068=true := by decide +kernel
theorem InwardFinite129to256Cert1068 : InwardFinite129to256Box1068.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1068 InwardFinite129to256Pass1068

def InwardFinite129to256Box1069 : InwardFiniteBox := ⟨145,160,1513209474796486656,1657324662872342528,12032,39936⟩
def InwardFinite129to256Tree1069 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass1069 : InwardFinite129to256Tree1069.checkFold InwardFinite129to256Box1069=true := by decide +kernel
theorem InwardFinite129to256Cert1069 : InwardFinite129to256Box1069.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1069 InwardFinite129to256Pass1069

def InwardFinite129to256Box1070 : InwardFiniteBox := ⟨145,160,1657324662872342528,2305843009213693952,12032,39936⟩
def InwardFinite129to256Tree1070 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass1070 : InwardFinite129to256Tree1070.checkFold InwardFinite129to256Box1070=true := by decide +kernel
theorem InwardFinite129to256Cert1070 : InwardFinite129to256Box1070.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1070 InwardFinite129to256Pass1070

def InwardFinite129to256Box1074 : InwardFiniteBox := ⟨161,184,16,327680,12032,22016⟩
def InwardFinite129to256Tree1074 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1074 : InwardFinite129to256Tree1074.checkFold InwardFinite129to256Box1074=true := by decide +kernel
theorem InwardFinite129to256Cert1074 : InwardFinite129to256Box1074.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1074 InwardFinite129to256Pass1074

def InwardFinite129to256Box1076 : InwardFiniteBox := ⟨161,184,327680,520093696,12032,22016⟩
def InwardFinite129to256Tree1076 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1076 : InwardFinite129to256Tree1076.checkFold InwardFinite129to256Box1076=true := by decide +kernel
theorem InwardFinite129to256Cert1076 : InwardFinite129to256Box1076.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1076 InwardFinite129to256Pass1076

def InwardFinite129to256Box1078 : InwardFiniteBox := ⟨161,184,520093696,8725724278030336,12032,22016⟩
def InwardFinite129to256Tree1078 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1078 : InwardFinite129to256Tree1078.checkFold InwardFinite129to256Box1078=true := by decide +kernel
theorem InwardFinite129to256Cert1078 : InwardFinite129to256Box1078.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1078 InwardFinite129to256Pass1078

def InwardFinite129to256Box1080 : InwardFiniteBox := ⟨161,184,8725724278030336,558446353793941504,12032,22016⟩
def InwardFinite129to256Tree1080 : InwardFiniteTree := (.splitQ 207165582859042816 (.splitQ 94575592174780416 (.splitQ 51791395714760704 (.splitQ 32651097298436096 (.splitA 15616 .leaf .leaf) .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 135107988821114880 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf (.splitQ 162129586585337856 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitA 15616 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf (.splitQ 306244774661193728 .leaf .leaf))) (.splitQ 450359962737049600 (.splitA 15616 .leaf (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 15616 .leaf (.splitQ 504403158265495552 .leaf .leaf)))))
theorem InwardFinite129to256Pass1080 : InwardFinite129to256Tree1080.checkFold InwardFinite129to256Box1080=true := by decide +kernel
theorem InwardFinite129to256Cert1080 : InwardFinite129to256Box1080.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1080 InwardFinite129to256Pass1080

def InwardFinite129to256Box1083 : InwardFiniteBox := ⟨161,184,558446353793941504,1224979098644774912,12032,22016⟩
def InwardFinite129to256Tree1083 : InwardFiniteTree := (.splitQ 864691128455135232 (.splitQ 684547143360315392 (.splitA 15616 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 15616 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf)))) (.splitQ 1080863910568919040 (.splitA 15616 (.splitQ 972777519512027136 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 972777519512027136 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 1152921504606846976 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitA 18432 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)))))
theorem InwardFinite129to256Pass1083 : InwardFinite129to256Tree1083.checkFold InwardFinite129to256Box1083=true := by decide +kernel
theorem InwardFinite129to256Cert1083 : InwardFinite129to256Box1083.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1083 InwardFinite129to256Pass1083

end SharpKL
