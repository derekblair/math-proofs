import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box46 : InwardFiniteBox := ⟨133,134,756604737398243328,1369094286720630784,1632,3328⟩
def InwardFinite129to256Tree46 : InwardFiniteTree := (.splitA 1888 .leaf (.splitQ 864691128455135232 (.splitA 2496 .leaf (.splitA 2880 .leaf .leaf)) (.splitA 2880 (.splitN 133 (.splitQ 936748722493063168 .leaf (.splitA 2016 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 2560 .leaf .leaf) (.splitA 2016 .leaf (.splitQ 1008806316530991104 .leaf .leaf)))) (.splitQ 1044835113549955072 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 1224979098644774912 (.splitN 133 .leaf .leaf) .skip)))))
theorem InwardFinite129to256Pass46 : InwardFinite129to256Tree46.checkFold InwardFinite129to256Box46=true := by decide +kernel
theorem InwardFinite129to256Cert46 : InwardFinite129to256Box46.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree46 InwardFinite129to256Pass46

def InwardFinite129to256Box47 : InwardFiniteBox := ⟨135,136,756604737398243328,1369094286720630784,1632,3328⟩
def InwardFinite129to256Tree47 : InwardFiniteTree := (.splitA 1888 .leaf (.splitQ 864691128455135232 (.splitA 2496 (.splitA 2304 .leaf .leaf) (.splitA 2880 .leaf .leaf)) (.splitA 2880 (.splitN 135 (.splitQ 936748722493063168 (.splitA 2560 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 2560 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)))))
theorem InwardFinite129to256Pass47 : InwardFinite129to256Tree47.checkFold InwardFinite129to256Box47=true := by decide +kernel
theorem InwardFinite129to256Cert47 : InwardFinite129to256Box47.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree47 InwardFinite129to256Pass47

def InwardFinite129to256Box48 : InwardFiniteBox := ⟨133,136,756604737398243328,1369094286720630784,3328,4096⟩
def InwardFinite129to256Tree48 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitQ 864691128455135232 (.splitA 3712 (.splitN 134 .leaf .leaf) (.splitN 134 .leaf .leaf)) (.splitN 134 (.splitA 3712 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitA 3712 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)))) (.splitN 134 (.splitQ 1224979098644774912 (.splitQ 1116892707587883008 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf)) .skip) (.splitQ 1116892707587883008 (.splitA 3712 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 135 (.splitQ 1224979098644774912 .leaf .skip) (.splitA 3712 .leaf .leaf)) .skip))))
theorem InwardFinite129to256Pass48 : InwardFinite129to256Tree48.checkFold InwardFinite129to256Box48=true := by decide +kernel
theorem InwardFinite129to256Cert48 : InwardFinite129to256Box48.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree48 InwardFinite129to256Pass48

def InwardFinite129to256Box51 : InwardFiniteBox := ⟨129,136,279223176896970752,684547143360315392,4096,6656⟩
def InwardFinite129to256Tree51 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 5376 (.splitQ 396316767208603648 .leaf (.splitA 4736 .leaf .leaf)) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 5376 (.splitA 4736 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitQ 612489549322387456 .leaf .leaf)))
theorem InwardFinite129to256Pass51 : InwardFinite129to256Tree51.checkFold InwardFinite129to256Box51=true := by decide +kernel
theorem InwardFinite129to256Cert51 : InwardFinite129to256Box51.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree51 InwardFinite129to256Pass51

def InwardFinite129to256Box52 : InwardFiniteBox := ⟨129,136,684547143360315392,936748722493063168,4096,6656⟩
def InwardFinite129to256Tree52 : InwardFiniteTree := (.splitA 5376 (.splitN 132 (.splitQ 792633534417207296 (.splitA 4736 (.splitA 4352 .leaf .leaf) .leaf) (.splitA 4736 (.splitQ 864691128455135232 (.splitN 130 .leaf .leaf) (.splitN 130 .leaf .leaf)) (.splitQ 864691128455135232 .leaf .leaf))) (.splitQ 792633534417207296 (.splitA 4736 .leaf .leaf) (.splitA 4736 (.splitQ 864691128455135232 .leaf (.splitN 134 .leaf .leaf)) (.splitQ 864691128455135232 .leaf .leaf)))) (.splitQ 792633534417207296 (.splitA 6016 .leaf .leaf) (.splitN 132 (.splitQ 864691128455135232 .leaf (.splitA 6016 .leaf .leaf)) (.splitQ 864691128455135232 .leaf (.splitA 6016 .leaf .leaf)))))
theorem InwardFinite129to256Pass52 : InwardFinite129to256Tree52.checkFold InwardFinite129to256Box52=true := by decide +kernel
theorem InwardFinite129to256Cert52 : InwardFinite129to256Box52.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree52 InwardFinite129to256Pass52

def InwardFinite129to256Box55 : InwardFiniteBox := ⟨129,132,936748722493063168,1369094286720630784,4096,5376⟩
def InwardFinite129to256Tree55 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 4736 (.splitN 130 (.splitQ 1044835113549955072 (.splitA 4352 .leaf .leaf) (.splitN 129 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitA 4352 .leaf .leaf) (.splitN 131 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitN 130 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitN 130 (.splitN 129 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)))) (.splitQ 1224979098644774912 (.splitN 130 (.splitA 4736 (.splitN 129 .leaf .leaf) (.splitN 129 .leaf .leaf)) (.splitA 4736 (.splitN 131 .leaf .leaf) (.splitN 131 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass55 : InwardFinite129to256Tree55.checkFold InwardFinite129to256Box55=true := by decide +kernel
theorem InwardFinite129to256Cert55 : InwardFinite129to256Box55.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree55 InwardFinite129to256Pass55

def InwardFinite129to256Box56 : InwardFiniteBox := ⟨129,132,936748722493063168,1369094286720630784,5376,6656⟩
def InwardFinite129to256Tree56 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitQ 1044835113549955072 (.splitA 6016 (.splitN 130 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitN 130 (.splitA 6016 (.splitQ 1116892707587883008 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)) (.splitA 6016 (.splitQ 1116892707587883008 .leaf .leaf) .leaf))) (.splitQ 1224979098644774912 (.splitN 130 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) .skip))
theorem InwardFinite129to256Pass56 : InwardFinite129to256Tree56.checkFold InwardFinite129to256Box56=true := by decide +kernel
theorem InwardFinite129to256Cert56 : InwardFinite129to256Box56.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree56 InwardFinite129to256Pass56

def InwardFinite129to256Box58 : InwardFiniteBox := ⟨133,136,936748722493063168,1369094286720630784,4096,5376⟩
def InwardFinite129to256Tree58 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 4736 (.splitQ 1044835113549955072 (.splitN 134 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitN 134 (.splitN 133 .leaf .leaf) (.splitA 4352 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitN 134 .leaf .leaf) (.splitN 134 (.splitQ 1116892707587883008 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)))) (.splitQ 1297036692682702848 (.splitN 134 (.splitQ 1224979098644774912 (.splitA 4736 (.splitN 133 .leaf .leaf) (.splitN 133 .leaf .leaf)) .skip) (.splitA 4736 (.splitN 135 (.splitQ 1224979098644774912 .leaf .skip) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass58 : InwardFinite129to256Tree58.checkFold InwardFinite129to256Box58=true := by decide +kernel
theorem InwardFinite129to256Cert58 : InwardFinite129to256Box58.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree58 InwardFinite129to256Pass58

def InwardFinite129to256Box59 : InwardFiniteBox := ⟨133,136,936748722493063168,1369094286720630784,5376,6656⟩
def InwardFinite129to256Tree59 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitQ 1044835113549955072 (.splitA 6016 (.splitQ 1008806316530991104 .leaf .leaf) .leaf) (.splitA 6016 (.splitN 134 (.splitQ 1116892707587883008 .leaf .leaf) .leaf) (.splitN 134 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitN 134 (.splitQ 1224979098644774912 (.splitA 6016 .leaf .leaf) .skip) (.splitA 6016 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass59 : InwardFinite129to256Tree59.checkFold InwardFinite129to256Box59=true := by decide +kernel
theorem InwardFinite129to256Cert59 : InwardFinite129to256Box59.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree59 InwardFinite129to256Pass59

def InwardFinite129to256Box61 : InwardFiniteBox := ⟨129,136,279223176896970752,936748722493063168,6656,12032⟩
def InwardFinite129to256Tree61 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitQ 450359962737049600 (.splitA 8448 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 8448 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 (.splitA 10240 .leaf .leaf) (.splitA 10240 .leaf .leaf)))) (.splitA 8448 (.splitQ 792633534417207296 (.splitA 7424 .leaf .leaf) (.splitA 7424 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf))) (.splitQ 792633534417207296 (.splitA 10240 .leaf .leaf) (.splitA 10240 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf)))))
theorem InwardFinite129to256Pass61 : InwardFinite129to256Tree61.checkFold InwardFinite129to256Box61=true := by decide +kernel
theorem InwardFinite129to256Cert61 : InwardFinite129to256Box61.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree61 InwardFinite129to256Pass61

def InwardFinite129to256Box63 : InwardFiniteBox := ⟨129,136,936748722493063168,1369094286720630784,6656,8448⟩
def InwardFinite129to256Tree63 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitQ 1080863910568919040 (.splitA 7424 (.splitN 132 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitQ 1008806316530991104 .leaf (.splitN 132 .leaf .leaf))) (.splitN 132 (.splitA 7424 (.splitN 130 .leaf .leaf) (.splitN 130 .leaf .leaf)) (.splitA 7424 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitN 132 (.splitQ 1224979098644774912 (.splitA 7424 (.splitN 130 .leaf .leaf) (.splitN 130 .leaf .leaf)) .skip) (.splitA 7424 (.splitQ 1224979098644774912 (.splitN 134 .leaf .leaf) (.splitN 135 .skip .leaf)) (.splitQ 1224979098644774912 (.splitN 134 .leaf .leaf) (.splitN 135 .skip .leaf)))) .skip))
theorem InwardFinite129to256Pass63 : InwardFinite129to256Tree63.checkFold InwardFinite129to256Box63=true := by decide +kernel
theorem InwardFinite129to256Cert63 : InwardFinite129to256Box63.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree63 InwardFinite129to256Pass63

def InwardFinite129to256Box64 : InwardFiniteBox := ⟨129,136,936748722493063168,1369094286720630784,8448,12032⟩
def InwardFinite129to256Tree64 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitQ 1044835113549955072 (.splitA 10240 (.splitA 9216 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitA 10240 (.splitN 132 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf)) (.splitQ 1116892707587883008 (.splitA 11008 .leaf .leaf) .leaf))) (.splitQ 1297036692682702848 (.splitA 10240 (.splitN 132 (.splitQ 1224979098644774912 (.splitA 9216 .leaf .leaf) .skip) (.splitQ 1224979098644774912 (.splitA 9216 .leaf .leaf) (.splitN 135 .skip .leaf))) (.splitQ 1224979098644774912 (.splitN 132 .leaf .leaf) (.splitN 134 .skip .leaf))) .skip))
theorem InwardFinite129to256Pass64 : InwardFinite129to256Tree64.checkFold InwardFinite129to256Box64=true := by decide +kernel
theorem InwardFinite129to256Cert64 : InwardFinite129to256Box64.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree64 InwardFinite129to256Pass64

def InwardFinite129to256Box65 : InwardFiniteBox := ⟨129,136,1369094286720630784,2305843009213693952,1152,12032⟩
def InwardFinite129to256Tree65 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass65 : InwardFinite129to256Tree65.checkFold InwardFinite129to256Box65=true := by decide +kernel
theorem InwardFinite129to256Cert65 : InwardFinite129to256Box65.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree65 InwardFinite129to256Pass65

def InwardFinite129to256Box67 : InwardFiniteBox := ⟨137,144,16,2305843009213693952,200,528⟩
def InwardFinite129to256Tree67 : InwardFiniteTree := (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitN 140 .leaf .leaf)))
theorem InwardFinite129to256Pass67 : InwardFinite129to256Tree67.checkFold InwardFinite129to256Box67=true := by decide +kernel
theorem InwardFinite129to256Cert67 : InwardFinite129to256Box67.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree67 InwardFinite129to256Pass67

def InwardFinite129to256Box69 : InwardFiniteBox := ⟨137,144,16,327680,528,12032⟩
def InwardFinite129to256Tree69 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass69 : InwardFinite129to256Tree69.checkFold InwardFinite129to256Box69=true := by decide +kernel
theorem InwardFinite129to256Cert69 : InwardFinite129to256Box69.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree69 InwardFinite129to256Pass69

def InwardFinite129to256Box71 : InwardFiniteBox := ⟨137,144,327680,520093696,528,12032⟩
def InwardFinite129to256Tree71 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass71 : InwardFinite129to256Tree71.checkFold InwardFinite129to256Box71=true := by decide +kernel
theorem InwardFinite129to256Cert71 : InwardFinite129to256Box71.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree71 InwardFinite129to256Pass71

def InwardFinite129to256Box73 : InwardFiniteBox := ⟨137,144,520093696,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree73 : InwardFiniteTree := (.splitQ 8725724278030336 (.splitA 800 .leaf .leaf) (.splitN 140 (.splitQ 34902897112121344 (.splitA 800 .leaf .leaf) (.splitQ 828662331436171264 (.splitQ 76561193665298432 (.splitA 800 .leaf .leaf) (.splitN 138 (.splitA 656 .leaf (.splitQ 135107988821114880 .leaf (.splitQ 216172782113783808 .leaf .leaf))) (.splitA 656 .leaf (.splitQ 135107988821114880 .leaf (.splitQ 216172782113783808 .leaf .leaf))))) .leaf)) (.splitQ 34902897112121344 (.splitA 800 .leaf .leaf) (.splitQ 828662331436171264 (.splitQ 76561193665298432 (.splitA 800 .leaf .leaf) (.splitN 142 (.splitA 656 .leaf (.splitQ 135107988821114880 .leaf (.splitQ 216172782113783808 .leaf .leaf))) (.splitA 656 .leaf (.splitQ 135107988821114880 .leaf (.splitQ 216172782113783808 .leaf .leaf))))) .leaf))))
theorem InwardFinite129to256Pass73 : InwardFinite129to256Tree73.checkFold InwardFinite129to256Box73=true := by decide +kernel
theorem InwardFinite129to256Cert73 : InwardFinite129to256Box73.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree73 InwardFinite129to256Pass73

def InwardFinite129to256Box75 : InwardFiniteBox := ⟨137,144,520093696,133143986176,1152,12032⟩
def InwardFinite129to256Tree75 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite129to256Pass75 : InwardFinite129to256Tree75.checkFold InwardFinite129to256Box75=true := by decide +kernel
theorem InwardFinite129to256Cert75 : InwardFinite129to256Box75.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree75 InwardFinite129to256Pass75

end SharpKL
