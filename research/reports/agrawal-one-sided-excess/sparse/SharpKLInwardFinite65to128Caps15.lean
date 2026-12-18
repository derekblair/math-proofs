import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box544 : InwardFiniteBox := ⟨117,120,540431955284459520,828662331436171264,3840,5504⟩
def InwardFinite65to128Tree544 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 4480 (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 118 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 4992 .leaf .leaf) (.splitA 4992 .leaf .leaf))) (.splitA 4480 (.splitN 118 (.splitA 4224 .leaf .leaf) (.splitA 4224 .leaf .leaf)) (.splitA 4992 (.splitN 118 .leaf .leaf) (.splitN 118 .leaf .leaf))))
theorem InwardFinite65to128Pass544 : InwardFinite65to128Tree544.checkFold InwardFinite65to128Box544=true := by decide +kernel
theorem InwardFinite65to128Cert544 : InwardFinite65to128Box544.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree544 InwardFinite65to128Pass544

def InwardFinite65to128Box546 : InwardFiniteBox := ⟨117,120,828662331436171264,972777519512027136,3840,5504⟩
def InwardFinite65to128Tree546 : InwardFiniteTree := (.splitA 4480 (.splitN 118 (.splitQ 900719925474099200 (.splitN 117 .leaf .leaf) (.splitN 117 .leaf .leaf)) (.splitQ 900719925474099200 (.splitA 4224 .leaf .leaf) (.splitN 119 .leaf .leaf))) (.splitN 118 (.splitA 4992 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitA 4992 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf))))
theorem InwardFinite65to128Pass546 : InwardFinite65to128Tree546.checkFold InwardFinite65to128Box546=true := by decide +kernel
theorem InwardFinite65to128Cert546 : InwardFinite65to128Box546.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree546 InwardFinite65to128Pass546

def InwardFinite65to128Box547 : InwardFiniteBox := ⟨117,120,972777519512027136,1152921504606846976,3840,5504⟩
def InwardFinite65to128Tree547 : InwardFiniteTree := (.splitN 118 (.splitQ 1080863910568919040 (.splitA 4480 (.splitN 117 .leaf .leaf) (.splitA 4992 (.splitN 117 .leaf .leaf) (.splitN 117 .leaf .leaf))) .skip) (.splitA 4480 (.splitQ 1044835113549955072 (.splitN 119 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .skip)) (.splitQ 1044835113549955072 (.splitA 4992 .leaf .leaf) (.splitQ 1116892707587883008 (.splitA 4992 .leaf .leaf) .skip))))
theorem InwardFinite65to128Pass547 : InwardFinite65to128Tree547.checkFold InwardFinite65to128Box547=true := by decide +kernel
theorem InwardFinite65to128Cert547 : InwardFinite65to128Box547.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree547 InwardFinite65to128Pass547

def InwardFinite65to128Box549 : InwardFiniteBox := ⟨113,120,16,262144,5504,12032⟩
def InwardFinite65to128Tree549 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass549 : InwardFinite65to128Tree549.checkFold InwardFinite65to128Box549=true := by decide +kernel
theorem InwardFinite65to128Cert549 : InwardFinite65to128Box549.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree549 InwardFinite65to128Pass549

def InwardFinite65to128Box551 : InwardFiniteBox := ⟨113,120,262144,402653184,5504,12032⟩
def InwardFinite65to128Tree551 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass551 : InwardFinite65to128Tree551.checkFold InwardFinite65to128Box551=true := by decide +kernel
theorem InwardFinite65to128Cert551 : InwardFinite65to128Box551.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree551 InwardFinite65to128Pass551

def InwardFinite65to128Box553 : InwardFiniteBox := ⟨113,120,402653184,5066549580791808,5504,12032⟩
def InwardFinite65to128Tree553 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass553 : InwardFinite65to128Tree553.checkFold InwardFinite65to128Box553=true := by decide +kernel
theorem InwardFinite65to128Cert553 : InwardFinite65to128Box553.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree553 InwardFinite65to128Pass553

def InwardFinite65to128Box555 : InwardFiniteBox := ⟨113,120,5066549580791808,288230376151711744,5504,12032⟩
def InwardFinite65to128Tree555 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitQ 49539595901075456 (.splitA 7808 .leaf (.splitQ 28147497671065600 .leaf .leaf)) (.splitA 7808 .leaf .leaf)) (.splitA 7808 (.splitQ 180143985094819840 .leaf (.splitA 6656 .leaf .leaf)) (.splitQ 180143985094819840 (.splitA 9728 .leaf .leaf) (.splitA 9728 .leaf .leaf))))
theorem InwardFinite65to128Pass555 : InwardFinite65to128Tree555.checkFold InwardFinite65to128Box555=true := by decide +kernel
theorem InwardFinite65to128Cert555 : InwardFinite65to128Box555.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree555 InwardFinite65to128Pass555

def InwardFinite65to128Box558 : InwardFiniteBox := ⟨113,120,288230376151711744,648518346341351424,5504,12032⟩
def InwardFinite65to128Tree558 : InwardFiniteTree := (.splitA 7808 (.splitQ 522417556774977536 (.splitQ 396316767208603648 (.splitA 6656 .leaf .leaf) (.splitA 6656 (.splitQ 450359962737049600 .leaf .leaf) .leaf)) (.splitA 6656 (.splitQ 576460752303423488 .leaf (.splitA 6016 .leaf .leaf)) (.splitQ 576460752303423488 .leaf .leaf))) (.splitQ 450359962737049600 (.splitA 9728 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitQ 558446353793941504 (.splitA 9728 .leaf .leaf) (.splitA 9728 .leaf .leaf))))
theorem InwardFinite65to128Pass558 : InwardFinite65to128Tree558.checkFold InwardFinite65to128Box558=true := by decide +kernel
theorem InwardFinite65to128Cert558 : InwardFinite65to128Box558.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree558 InwardFinite65to128Pass558

def InwardFinite65to128Box560 : InwardFiniteBox := ⟨113,120,648518346341351424,864691128455135232,5504,7808⟩
def InwardFinite65to128Tree560 : InwardFiniteTree := (.splitA 6656 (.splitQ 792633534417207296 (.splitN 116 (.splitQ 720575940379279360 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 720575940379279360 .leaf (.splitA 6016 .leaf .leaf))) (.splitN 116 (.splitA 6016 (.splitN 114 .leaf .leaf) .leaf) (.splitA 6016 .leaf .leaf))) (.splitQ 792633534417207296 (.splitQ 720575940379279360 (.splitA 7168 .leaf .leaf) (.splitN 116 .leaf .leaf)) (.splitN 116 (.splitA 7168 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass560 : InwardFinite65to128Tree560.checkFold InwardFinite65to128Box560=true := by decide +kernel
theorem InwardFinite65to128Cert560 : InwardFinite65to128Box560.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree560 InwardFinite65to128Pass560

def InwardFinite65to128Box561 : InwardFiniteBox := ⟨113,120,648518346341351424,864691128455135232,7808,12032⟩
def InwardFinite65to128Tree561 : InwardFiniteTree := (.splitA 9728 (.splitQ 756604737398243328 (.splitA 8448 .leaf (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 8448 (.splitN 116 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 10752 .leaf .leaf) (.splitA 10752 (.splitQ 828662331436171264 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass561 : InwardFinite65to128Tree561.checkFold InwardFinite65to128Box561=true := by decide +kernel
theorem InwardFinite65to128Cert561 : InwardFinite65to128Box561.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree561 InwardFinite65to128Pass561

def InwardFinite65to128Box564 : InwardFiniteBox := ⟨113,116,864691128455135232,1152921504606846976,5504,7808⟩
def InwardFinite65to128Tree564 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitA 6656 (.splitQ 972777519512027136 (.splitN 114 (.splitA 6016 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitA 6016 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))) (.splitN 114 (.splitQ 1044835113549955072 (.splitA 6016 .leaf .leaf) .skip) (.splitA 6016 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)))) (.splitQ 972777519512027136 (.splitN 114 (.splitA 7168 .leaf .leaf) (.splitA 7168 .leaf .leaf)) (.splitN 114 (.splitQ 1044835113549955072 (.splitA 7168 .leaf .leaf) .skip) (.splitA 7168 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))))) .skip)
theorem InwardFinite65to128Pass564 : InwardFinite65to128Tree564.checkFold InwardFinite65to128Box564=true := by decide +kernel
theorem InwardFinite65to128Cert564 : InwardFinite65to128Box564.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree564 InwardFinite65to128Pass564

def InwardFinite65to128Box565 : InwardFiniteBox := ⟨117,120,864691128455135232,1152921504606846976,5504,7808⟩
def InwardFinite65to128Tree565 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitA 6656 (.splitN 118 (.splitQ 936748722493063168 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 7168 .leaf .leaf) (.splitN 118 (.splitA 7168 .leaf .leaf) .leaf))) (.splitQ 1116892707587883008 (.splitA 6656 (.splitN 118 (.splitQ 1080863910568919040 (.splitA 6016 .leaf .leaf) .skip) (.splitA 6016 (.splitN 119 .leaf .leaf) (.splitQ 1080863910568919040 .leaf .leaf))) (.splitN 118 (.splitQ 1080863910568919040 (.splitA 7168 .leaf .leaf) .skip) (.splitA 7168 .leaf (.splitQ 1080863910568919040 .leaf .leaf)))) .skip))
theorem InwardFinite65to128Pass565 : InwardFinite65to128Tree565.checkFold InwardFinite65to128Box565=true := by decide +kernel
theorem InwardFinite65to128Cert565 : InwardFinite65to128Box565.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree565 InwardFinite65to128Pass565

def InwardFinite65to128Box567 : InwardFiniteBox := ⟨113,120,864691128455135232,1152921504606846976,7808,9728⟩
def InwardFinite65to128Tree567 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitN 116 (.splitQ 936748722493063168 (.splitA 8448 .leaf .leaf) (.splitA 8448 (.splitN 114 .leaf .leaf) (.splitN 114 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf .leaf))) (.splitQ 1116892707587883008 (.splitN 116 (.splitQ 1080863910568919040 (.splitN 114 (.splitQ 1044835113549955072 (.splitA 8448 .leaf .leaf) .skip) (.splitA 8448 .leaf .leaf)) .skip) (.splitA 8448 (.splitN 118 .leaf .leaf) (.splitN 118 (.splitQ 1080863910568919040 .leaf .skip) (.splitQ 1080863910568919040 .leaf .leaf)))) .skip))
theorem InwardFinite65to128Pass567 : InwardFinite65to128Tree567.checkFold InwardFinite65to128Box567=true := by decide +kernel
theorem InwardFinite65to128Cert567 : InwardFinite65to128Box567.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree567 InwardFinite65to128Pass567

def InwardFinite65to128Box568 : InwardFiniteBox := ⟨113,120,864691128455135232,1152921504606846976,9728,12032⟩
def InwardFinite65to128Tree568 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitQ 936748722493063168 (.splitA 10752 .leaf .leaf) (.splitN 116 (.splitA 10752 .leaf .leaf) (.splitA 10752 .leaf .leaf))) (.splitQ 1116892707587883008 (.splitN 116 (.splitQ 1080863910568919040 (.splitA 10752 (.splitN 114 .leaf .leaf) .leaf) .skip) (.splitA 10752 (.splitQ 1080863910568919040 .leaf .leaf) (.splitQ 1080863910568919040 .leaf .leaf))) .skip))
theorem InwardFinite65to128Pass568 : InwardFinite65to128Tree568.checkFold InwardFinite65to128Box568=true := by decide +kernel
theorem InwardFinite65to128Cert568 : InwardFinite65to128Box568.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree568 InwardFinite65to128Pass568

def InwardFinite65to128Box570 : InwardFiniteBox := ⟨121,128,16,1152921504606846976,51,200⟩
def InwardFinite65to128Tree570 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass570 : InwardFinite65to128Tree570.checkFold InwardFinite65to128Box570=true := by decide +kernel
theorem InwardFinite65to128Cert570 : InwardFinite65to128Box570.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree570 InwardFinite65to128Pass570

def InwardFinite65to128Box573 : InwardFiniteBox := ⟨121,128,16,1152921504606846976,200,424⟩
def InwardFinite65to128Tree573 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass573 : InwardFinite65to128Tree573.checkFold InwardFinite65to128Box573=true := by decide +kernel
theorem InwardFinite65to128Cert573 : InwardFinite65to128Box573.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree573 InwardFinite65to128Pass573

def InwardFinite65to128Box575 : InwardFiniteBox := ⟨121,128,16,262144,424,4032⟩
def InwardFinite65to128Tree575 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass575 : InwardFinite65to128Tree575.checkFold InwardFinite65to128Box575=true := by decide +kernel
theorem InwardFinite65to128Cert575 : InwardFinite65to128Box575.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree575 InwardFinite65to128Pass575

def InwardFinite65to128Box577 : InwardFiniteBox := ⟨121,128,262144,402653184,424,4032⟩
def InwardFinite65to128Tree577 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass577 : InwardFinite65to128Tree577.checkFold InwardFinite65to128Box577=true := by decide +kernel
theorem InwardFinite65to128Cert577 : InwardFinite65to128Box577.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree577 InwardFinite65to128Pass577

end SharpKL
