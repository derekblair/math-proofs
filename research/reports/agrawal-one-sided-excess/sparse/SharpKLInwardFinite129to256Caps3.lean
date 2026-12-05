import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box115 : InwardFiniteBox := ⟨137,144,279223176896970752,936748722493063168,4096,6656⟩
def InwardFinite129to256Tree115 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitQ 540431955284459520 (.splitA 5376 (.splitQ 396316767208603648 .leaf (.splitA 4736 .leaf .leaf)) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 5376 (.splitA 4736 (.splitQ 612489549322387456 .leaf .leaf) .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitA 5376 (.splitQ 864691128455135232 (.splitA 4736 (.splitQ 792633534417207296 (.splitN 140 .leaf .leaf) (.splitN 140 .leaf .leaf)) (.splitQ 792633534417207296 .leaf .leaf)) (.splitN 140 (.splitA 4736 .leaf .leaf) (.splitA 4736 .leaf .leaf))) (.splitQ 792633534417207296 (.splitA 6016 .leaf .leaf) (.splitA 6016 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf)))))
theorem InwardFinite129to256Pass115 : InwardFinite129to256Tree115.checkFold InwardFinite129to256Box115=true := by decide +kernel
theorem InwardFinite129to256Cert115 : InwardFinite129to256Box115.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree115 InwardFinite129to256Pass115

def InwardFinite129to256Box118 : InwardFiniteBox := ⟨137,140,936748722493063168,1369094286720630784,4096,5376⟩
def InwardFinite129to256Tree118 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 4736 (.splitQ 1044835113549955072 (.splitN 138 (.splitA 4352 .leaf .leaf) .leaf) (.splitN 138 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitN 138 .leaf .leaf) (.splitN 138 (.splitQ 1116892707587883008 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)))) (.splitQ 1297036692682702848 (.splitN 138 (.splitA 4736 (.splitQ 1224979098644774912 (.splitN 137 .leaf .leaf) (.splitN 137 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 4736 (.splitQ 1224979098644774912 (.splitA 4352 .leaf .leaf) (.splitN 139 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass118 : InwardFinite129to256Tree118.checkFold InwardFinite129to256Box118=true := by decide +kernel
theorem InwardFinite129to256Cert118 : InwardFinite129to256Box118.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree118 InwardFinite129to256Pass118

def InwardFinite129to256Box119 : InwardFiniteBox := ⟨137,140,936748722493063168,1369094286720630784,5376,6656⟩
def InwardFinite129to256Tree119 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitQ 1044835113549955072 (.splitA 6016 .leaf .leaf) (.splitA 6016 (.splitN 138 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitN 138 (.splitA 6016 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 6016 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass119 : InwardFinite129to256Tree119.checkFold InwardFinite129to256Box119=true := by decide +kernel
theorem InwardFinite129to256Cert119 : InwardFinite129to256Box119.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree119 InwardFinite129to256Pass119

def InwardFinite129to256Box121 : InwardFiniteBox := ⟨141,144,936748722493063168,1369094286720630784,4096,5376⟩
def InwardFinite129to256Tree121 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 4736 (.splitQ 1044835113549955072 (.splitN 142 .leaf .leaf) (.splitN 142 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitQ 1008806316530991104 .leaf .leaf) (.splitN 142 .leaf .leaf))) (.splitN 142 (.splitQ 1297036692682702848 (.splitA 4736 (.splitQ 1224979098644774912 (.splitA 4352 .leaf .leaf) (.splitN 141 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf)) .skip) (.splitA 4736 (.splitQ 1224979098644774912 .leaf (.splitQ 1297036692682702848 (.splitA 4352 .leaf .leaf) (.splitN 143 .skip .leaf))) (.splitQ 1224979098644774912 .leaf (.splitQ 1297036692682702848 .leaf .leaf)))))
theorem InwardFinite129to256Pass121 : InwardFinite129to256Tree121.checkFold InwardFinite129to256Box121=true := by decide +kernel
theorem InwardFinite129to256Cert121 : InwardFinite129to256Box121.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree121 InwardFinite129to256Pass121

def InwardFinite129to256Box122 : InwardFiniteBox := ⟨141,144,936748722493063168,1369094286720630784,5376,6656⟩
def InwardFinite129to256Tree122 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitQ 1044835113549955072 (.splitA 6016 .leaf .leaf) (.splitA 6016 (.splitN 142 .leaf .leaf) .leaf)) (.splitQ 1297036692682702848 (.splitA 6016 (.splitN 142 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitN 142 .leaf .leaf))) (.splitN 143 .skip (.splitA 6016 .leaf .leaf))))
theorem InwardFinite129to256Pass122 : InwardFinite129to256Tree122.checkFold InwardFinite129to256Box122=true := by decide +kernel
theorem InwardFinite129to256Cert122 : InwardFinite129to256Box122.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree122 InwardFinite129to256Pass122

def InwardFinite129to256Box124 : InwardFiniteBox := ⟨137,144,279223176896970752,936748722493063168,6656,12032⟩
def InwardFinite129to256Tree124 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitQ 450359962737049600 (.splitA 8448 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 8448 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 (.splitA 10240 .leaf .leaf) (.splitA 10240 .leaf .leaf)))) (.splitA 8448 (.splitQ 792633534417207296 .leaf (.splitA 7424 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 10240 .leaf .leaf) (.splitA 10240 (.splitQ 864691128455135232 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass124 : InwardFinite129to256Tree124.checkFold InwardFinite129to256Box124=true := by decide +kernel
theorem InwardFinite129to256Cert124 : InwardFinite129to256Box124.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree124 InwardFinite129to256Pass124

def InwardFinite129to256Box126 : InwardFiniteBox := ⟨137,144,936748722493063168,1369094286720630784,6656,8448⟩
def InwardFinite129to256Tree126 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitQ 1080863910568919040 (.splitA 7424 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitA 7424 (.splitN 140 .leaf .leaf) (.splitN 140 .leaf .leaf))) (.splitN 140 (.splitQ 1297036692682702848 (.splitA 7424 (.splitQ 1224979098644774912 .leaf (.splitN 138 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitN 138 .leaf .leaf))) .skip) (.splitQ 1297036692682702848 (.splitA 7424 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitN 143 .skip (.splitA 7424 .leaf .leaf)))))
theorem InwardFinite129to256Pass126 : InwardFinite129to256Tree126.checkFold InwardFinite129to256Box126=true := by decide +kernel
theorem InwardFinite129to256Cert126 : InwardFinite129to256Box126.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree126 InwardFinite129to256Pass126

def InwardFinite129to256Box127 : InwardFiniteBox := ⟨137,144,936748722493063168,1369094286720630784,8448,12032⟩
def InwardFinite129to256Tree127 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitQ 1044835113549955072 (.splitA 10240 (.splitA 9216 .leaf .leaf) .leaf) (.splitA 10240 (.splitA 9216 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf))) (.splitA 10240 (.splitQ 1297036692682702848 (.splitN 140 (.splitQ 1224979098644774912 .leaf (.splitA 9216 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitA 9216 .leaf .leaf))) (.splitN 142 .skip .leaf)) (.splitQ 1297036692682702848 (.splitQ 1224979098644774912 .leaf (.splitN 140 .leaf .leaf)) (.splitN 142 .skip .leaf))))
theorem InwardFinite129to256Pass127 : InwardFinite129to256Tree127.checkFold InwardFinite129to256Box127=true := by decide +kernel
theorem InwardFinite129to256Cert127 : InwardFinite129to256Box127.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree127 InwardFinite129to256Pass127

def InwardFinite129to256Box128 : InwardFiniteBox := ⟨137,144,1369094286720630784,2305843009213693952,1152,12032⟩
def InwardFinite129to256Tree128 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass128 : InwardFinite129to256Tree128.checkFold InwardFinite129to256Box128=true := by decide +kernel
theorem InwardFinite129to256Cert128 : InwardFinite129to256Box128.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree128 InwardFinite129to256Pass128

def InwardFinite129to256Box130 : InwardFiniteBox := ⟨145,160,16,2305843009213693952,0,51⟩
def InwardFinite129to256Tree130 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass130 : InwardFinite129to256Tree130.checkFold InwardFinite129to256Box130=true := by decide +kernel
theorem InwardFinite129to256Cert130 : InwardFinite129to256Box130.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree130 InwardFinite129to256Pass130

def InwardFinite129to256Box132 : InwardFiniteBox := ⟨145,160,16,2305843009213693952,51,200⟩
def InwardFinite129to256Tree132 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass132 : InwardFinite129to256Tree132.checkFold InwardFinite129to256Box132=true := by decide +kernel
theorem InwardFinite129to256Cert132 : InwardFinite129to256Box132.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree132 InwardFinite129to256Pass132

def InwardFinite129to256Box135 : InwardFiniteBox := ⟨145,152,16,2305843009213693952,200,528⟩
def InwardFinite129to256Tree135 : InwardFiniteTree := (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitN 148 .leaf .leaf)))
theorem InwardFinite129to256Pass135 : InwardFinite129to256Tree135.checkFold InwardFinite129to256Box135=true := by decide +kernel
theorem InwardFinite129to256Cert135 : InwardFinite129to256Box135.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree135 InwardFinite129to256Pass135

def InwardFinite129to256Box137 : InwardFiniteBox := ⟨145,152,16,327680,528,12032⟩
def InwardFinite129to256Tree137 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass137 : InwardFinite129to256Tree137.checkFold InwardFinite129to256Box137=true := by decide +kernel
theorem InwardFinite129to256Cert137 : InwardFinite129to256Box137.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree137 InwardFinite129to256Pass137

def InwardFinite129to256Box139 : InwardFiniteBox := ⟨145,152,327680,520093696,528,12032⟩
def InwardFinite129to256Tree139 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass139 : InwardFinite129to256Tree139.checkFold InwardFinite129to256Box139=true := by decide +kernel
theorem InwardFinite129to256Cert139 : InwardFinite129to256Box139.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree139 InwardFinite129to256Pass139

def InwardFinite129to256Box142 : InwardFiniteBox := ⟨145,152,520093696,8725724278030336,528,1152⟩
def InwardFinite129to256Tree142 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite129to256Pass142 : InwardFinite129to256Tree142.checkFold InwardFinite129to256Box142=true := by decide +kernel
theorem InwardFinite129to256Cert142 : InwardFinite129to256Box142.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree142 InwardFinite129to256Pass142

def InwardFinite129to256Box143 : InwardFiniteBox := ⟨145,152,8725724278030336,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree143 : InwardFiniteTree := (.splitN 148 (.splitQ 34902897112121344 (.splitA 800 .leaf .leaf) (.splitQ 103582791429521408 (.splitA 800 .leaf .leaf) (.splitQ 1044835113549955072 (.splitN 146 (.splitA 656 .leaf (.splitQ 180143985094819840 .leaf (.splitQ 648518346341351424 (.splitQ 243194379878006784 .leaf .leaf) .leaf))) (.splitA 656 .leaf (.splitQ 180143985094819840 .leaf (.splitQ 270215977642229760 .leaf .leaf)))) .leaf))) (.splitQ 34902897112121344 (.splitA 800 .leaf .leaf) (.splitQ 103582791429521408 (.splitA 800 .leaf .leaf) (.splitQ 1044835113549955072 (.splitN 150 (.splitA 656 .leaf (.splitQ 180143985094819840 (.splitA 864 .leaf .leaf) (.splitQ 270215977642229760 .leaf .leaf))) (.splitA 656 .leaf (.splitQ 180143985094819840 (.splitA 864 .leaf .leaf) (.splitQ 270215977642229760 .leaf .leaf)))) .leaf))))
theorem InwardFinite129to256Pass143 : InwardFinite129to256Tree143.checkFold InwardFinite129to256Box143=true := by decide +kernel
theorem InwardFinite129to256Cert143 : InwardFinite129to256Box143.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree143 InwardFinite129to256Pass143

def InwardFinite129to256Box145 : InwardFiniteBox := ⟨145,152,520093696,133143986176,1152,12032⟩
def InwardFinite129to256Tree145 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite129to256Pass145 : InwardFinite129to256Tree145.checkFold InwardFinite129to256Box145=true := by decide +kernel
theorem InwardFinite129to256Cert145 : InwardFinite129to256Box145.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree145 InwardFinite129to256Pass145

def InwardFinite129to256Box147 : InwardFiniteBox := ⟨145,152,133143986176,34902897112121344,1152,12032⟩
def InwardFinite129to256Tree147 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitQ 1618481116086272 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitA 6656 (.splitQ 1618481116086272 .leaf (.splitA 4864 .leaf .leaf)) (.splitQ 1618481116086272 .leaf (.splitQ 16325548649218048 .leaf .leaf))))
theorem InwardFinite129to256Pass147 : InwardFinite129to256Tree147.checkFold InwardFinite129to256Box147=true := by decide +kernel
theorem InwardFinite129to256Cert147 : InwardFinite129to256Box147.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree147 InwardFinite129to256Pass147

end SharpKL
