import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box77 : InwardFiniteBox := ⟨137,144,133143986176,34902897112121344,1152,12032⟩
def InwardFinite129to256Tree77 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitQ 1618481116086272 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitA 6656 (.splitQ 1618481116086272 .leaf (.splitA 4864 .leaf .leaf)) (.splitQ 1618481116086272 .leaf (.splitQ 16325548649218048 .leaf .leaf))))
theorem InwardFinite129to256Pass77 : InwardFinite129to256Tree77.checkFold InwardFinite129to256Box77=true := by decide +kernel
theorem InwardFinite129to256Cert77 : InwardFinite129to256Box77.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree77 InwardFinite129to256Pass77

def InwardFinite129to256Box80 : InwardFiniteBox := ⟨137,144,34902897112121344,279223176896970752,1152,3648⟩
def InwardFinite129to256Tree80 : InwardFiniteTree := (.splitA 1984 (.splitA 1568 (.splitQ 171136785840078848 (.splitQ 117093590311632896 (.splitA 1344 .leaf .leaf) (.splitA 1344 .leaf .leaf)) (.splitA 1344 (.splitN 140 .leaf .leaf) (.splitN 140 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 117093590311632896 .leaf .leaf) (.splitA 1760 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 2752 (.splitQ 117093590311632896 .leaf .leaf) (.splitQ 117093590311632896 .leaf .leaf)) (.splitA 2752 (.splitA 2304 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass80 : InwardFinite129to256Tree80.checkFold InwardFinite129to256Box80=true := by decide +kernel
theorem InwardFinite129to256Cert80 : InwardFinite129to256Box80.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree80 InwardFinite129to256Pass80

def InwardFinite129to256Box81 : InwardFiniteBox := ⟨137,144,34902897112121344,279223176896970752,3648,12032⟩
def InwardFinite129to256Tree81 : InwardFiniteTree := (.splitA 6656 (.splitQ 171136785840078848 (.splitA 4864 (.splitQ 76561193665298432 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf)) (.splitA 4864 .leaf .leaf)) (.splitQ 103582791429521408 (.splitA 8448 .leaf .leaf) (.splitQ 171136785840078848 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitQ 225179981368524800 .leaf .leaf)))))
theorem InwardFinite129to256Pass81 : InwardFinite129to256Tree81.checkFold InwardFinite129to256Box81=true := by decide +kernel
theorem InwardFinite129to256Cert81 : InwardFinite129to256Box81.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree81 InwardFinite129to256Pass81

def InwardFinite129to256Box87 : InwardFiniteBox := ⟨137,140,279223176896970752,432345564227567616,1152,4096⟩
def InwardFinite129to256Tree87 : InwardFiniteTree := (.splitA 2176 (.splitA 1632 (.splitA 1376 .leaf .leaf) (.splitA 1856 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 3136 (.splitA 2624 (.splitQ 378302368699121664 .leaf .leaf) .leaf) (.splitA 3584 .leaf .leaf)))
theorem InwardFinite129to256Pass87 : InwardFinite129to256Tree87.checkFold InwardFinite129to256Box87=true := by decide +kernel
theorem InwardFinite129to256Cert87 : InwardFinite129to256Box87.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree87 InwardFinite129to256Pass87

def InwardFinite129to256Box90 : InwardFiniteBox := ⟨137,138,432345564227567616,1369094286720630784,1152,3136⟩
def InwardFinite129to256Tree90 : InwardFiniteTree := (.splitA 1504 .leaf (.splitQ 756604737398243328 (.splitA 2560 (.splitA 2112 (.splitQ 540431955284459520 (.splitA 1792 .leaf .leaf) (.splitA 1920 .leaf .leaf)) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 2304 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 2816 .leaf .leaf))) (.splitA 1760 .leaf (.splitQ 864691128455135232 (.splitA 2304 .leaf (.splitA 2688 .leaf .leaf)) (.splitA 2688 (.splitN 137 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf (.splitA 1888 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)))))))
theorem InwardFinite129to256Pass90 : InwardFinite129to256Tree90.checkFold InwardFinite129to256Box90=true := by decide +kernel
theorem InwardFinite129to256Cert90 : InwardFinite129to256Box90.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree90 InwardFinite129to256Pass90

def InwardFinite129to256Box91 : InwardFiniteBox := ⟨139,140,432345564227567616,1369094286720630784,1152,3136⟩
def InwardFinite129to256Tree91 : InwardFiniteTree := (.splitA 1504 .leaf (.splitQ 756604737398243328 (.splitA 2560 (.splitA 2112 (.splitQ 540431955284459520 (.splitA 1792 .leaf .leaf) (.splitA 1792 .leaf (.splitQ 612489549322387456 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 2304 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 2816 .leaf .leaf))) (.splitA 1760 .leaf (.splitQ 864691128455135232 (.splitA 2304 .leaf (.splitA 2688 .leaf .leaf)) (.splitA 2688 (.splitN 139 (.splitQ 936748722493063168 .leaf (.splitQ 1008806316530991104 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 2368 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)))))))
theorem InwardFinite129to256Pass91 : InwardFinite129to256Tree91.checkFold InwardFinite129to256Box91=true := by decide +kernel
theorem InwardFinite129to256Cert91 : InwardFinite129to256Box91.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree91 InwardFinite129to256Pass91

def InwardFinite129to256Box93 : InwardFiniteBox := ⟨137,140,432345564227567616,756604737398243328,3136,4096⟩
def InwardFinite129to256Tree93 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitQ 540431955284459520 (.splitA 3584 .leaf .leaf) .leaf) (.splitA 3584 (.splitQ 684547143360315392 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf)))
theorem InwardFinite129to256Pass93 : InwardFinite129to256Tree93.checkFold InwardFinite129to256Box93=true := by decide +kernel
theorem InwardFinite129to256Cert93 : InwardFinite129to256Box93.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree93 InwardFinite129to256Pass93

def InwardFinite129to256Box95 : InwardFiniteBox := ⟨137,140,756604737398243328,1008806316530991104,3136,4096⟩
def InwardFinite129to256Tree95 : InwardFiniteTree := (.splitA 3584 (.splitQ 864691128455135232 (.splitN 138 .leaf .leaf) (.splitN 138 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))) (.splitQ 864691128455135232 (.splitN 138 .leaf .leaf) (.splitN 138 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))))
theorem InwardFinite129to256Pass95 : InwardFinite129to256Tree95.checkFold InwardFinite129to256Box95=true := by decide +kernel
theorem InwardFinite129to256Cert95 : InwardFinite129to256Box95.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree95 InwardFinite129to256Pass95

def InwardFinite129to256Box96 : InwardFiniteBox := ⟨137,140,1008806316530991104,1369094286720630784,3136,4096⟩
def InwardFinite129to256Tree96 : InwardFiniteTree := (.splitN 138 (.splitQ 1116892707587883008 (.splitA 3584 .leaf (.splitA 3840 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitA 3584 (.splitN 137 .leaf .leaf) (.splitN 137 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) .skip)) (.splitQ 1116892707587883008 (.splitA 3584 .leaf (.splitA 3840 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitA 3584 (.splitN 139 .leaf .leaf) (.splitQ 1224979098644774912 (.splitN 139 .leaf .leaf) .leaf)) .skip)))
theorem InwardFinite129to256Pass96 : InwardFinite129to256Tree96.checkFold InwardFinite129to256Box96=true := by decide +kernel
theorem InwardFinite129to256Cert96 : InwardFinite129to256Box96.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree96 InwardFinite129to256Pass96

def InwardFinite129to256Box99 : InwardFiniteBox := ⟨141,144,279223176896970752,432345564227567616,1152,3136⟩
def InwardFinite129to256Tree99 : InwardFiniteTree := (.splitA 1856 (.splitA 1504 (.splitA 1312 .leaf .leaf) (.splitA 1664 .leaf .leaf)) (.splitA 2368 (.splitA 2016 .leaf .leaf) (.splitA 2752 .leaf .leaf)))
theorem InwardFinite129to256Pass99 : InwardFinite129to256Tree99.checkFold InwardFinite129to256Box99=true := by decide +kernel
theorem InwardFinite129to256Cert99 : InwardFinite129to256Box99.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree99 InwardFinite129to256Pass99

def InwardFinite129to256Box102 : InwardFiniteBox := ⟨141,142,432345564227567616,1369094286720630784,1152,1504⟩
def InwardFinite129to256Tree102 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass102 : InwardFinite129to256Tree102.checkFold InwardFinite129to256Box102=true := by decide +kernel
theorem InwardFinite129to256Cert102 : InwardFinite129to256Box102.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree102 InwardFinite129to256Pass102

def InwardFinite129to256Box104 : InwardFiniteBox := ⟨141,142,432345564227567616,756604737398243328,1504,3136⟩
def InwardFinite129to256Tree104 : InwardFiniteTree := (.splitA 2560 (.splitA 2112 (.splitQ 540431955284459520 (.splitA 1792 .leaf .leaf) (.splitA 1792 .leaf (.splitQ 612489549322387456 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 2304 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 2816 .leaf .leaf)))
theorem InwardFinite129to256Pass104 : InwardFinite129to256Tree104.checkFold InwardFinite129to256Box104=true := by decide +kernel
theorem InwardFinite129to256Cert104 : InwardFinite129to256Box104.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree104 InwardFinite129to256Pass104

def InwardFinite129to256Box105 : InwardFiniteBox := ⟨141,142,756604737398243328,1369094286720630784,1504,3136⟩
def InwardFinite129to256Tree105 : InwardFiniteTree := (.splitA 2560 (.splitQ 864691128455135232 (.splitA 2112 .leaf .leaf) (.splitN 141 (.splitA 1696 .leaf (.splitQ 936748722493063168 .leaf .leaf)) (.splitA 1696 .leaf (.splitQ 936748722493063168 .leaf (.splitQ 1008806316530991104 .leaf .leaf))))) (.splitQ 1008806316530991104 (.splitQ 864691128455135232 (.splitA 2816 .leaf .leaf) (.splitA 2816 .leaf .leaf)) (.splitQ 1116892707587883008 (.splitA 2816 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 141 .leaf .leaf) .skip))))
theorem InwardFinite129to256Pass105 : InwardFinite129to256Tree105.checkFold InwardFinite129to256Box105=true := by decide +kernel
theorem InwardFinite129to256Cert105 : InwardFinite129to256Box105.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree105 InwardFinite129to256Pass105

def InwardFinite129to256Box107 : InwardFiniteBox := ⟨143,144,432345564227567616,1369094286720630784,1152,1504⟩
def InwardFinite129to256Tree107 : InwardFiniteTree := (.splitQ 540431955284459520 .leaf .leaf)
theorem InwardFinite129to256Pass107 : InwardFinite129to256Tree107.checkFold InwardFinite129to256Box107=true := by decide +kernel
theorem InwardFinite129to256Cert107 : InwardFinite129to256Box107.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree107 InwardFinite129to256Pass107

def InwardFinite129to256Box109 : InwardFiniteBox := ⟨143,144,432345564227567616,756604737398243328,1504,3136⟩
def InwardFinite129to256Tree109 : InwardFiniteTree := (.splitA 2560 (.splitA 2112 (.splitQ 540431955284459520 (.splitA 1792 .leaf .leaf) (.splitA 1792 .leaf (.splitQ 612489549322387456 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 2304 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 2816 .leaf .leaf)))
theorem InwardFinite129to256Pass109 : InwardFinite129to256Tree109.checkFold InwardFinite129to256Box109=true := by decide +kernel
theorem InwardFinite129to256Cert109 : InwardFinite129to256Box109.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree109 InwardFinite129to256Pass109

def InwardFinite129to256Box110 : InwardFiniteBox := ⟨143,144,756604737398243328,1369094286720630784,1504,3136⟩
def InwardFinite129to256Tree110 : InwardFiniteTree := (.splitA 2560 (.splitQ 864691128455135232 (.splitA 2112 .leaf .leaf) (.splitN 143 (.splitA 1696 .leaf (.splitQ 1044835113549955072 (.splitA 2240 .leaf .leaf) .leaf)) (.splitA 1696 .leaf (.splitQ 1044835113549955072 (.splitA 2240 .leaf .leaf) .leaf)))) (.splitQ 1008806316530991104 (.splitQ 864691128455135232 (.splitA 2816 .leaf .leaf) (.splitA 2816 .leaf .leaf)) (.splitQ 1116892707587883008 (.splitA 2816 .leaf .leaf) (.splitN 143 .leaf .leaf))))
theorem InwardFinite129to256Pass110 : InwardFinite129to256Tree110.checkFold InwardFinite129to256Box110=true := by decide +kernel
theorem InwardFinite129to256Cert110 : InwardFinite129to256Box110.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree110 InwardFinite129to256Pass110

def InwardFinite129to256Box112 : InwardFiniteBox := ⟨141,144,279223176896970752,936748722493063168,3136,4096⟩
def InwardFinite129to256Tree112 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitQ 450359962737049600 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 576460752303423488 (.splitA 3584 .leaf .leaf) (.splitA 3584 .leaf .leaf))) (.splitA 3584 (.splitQ 792633534417207296 .leaf (.splitN 142 (.splitQ 864691128455135232 .leaf .leaf) .leaf)) (.splitQ 792633534417207296 .leaf (.splitQ 864691128455135232 .leaf .leaf))))
theorem InwardFinite129to256Pass112 : InwardFinite129to256Tree112.checkFold InwardFinite129to256Box112=true := by decide +kernel
theorem InwardFinite129to256Cert112 : InwardFinite129to256Box112.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree112 InwardFinite129to256Pass112

def InwardFinite129to256Box113 : InwardFiniteBox := ⟨141,144,936748722493063168,1369094286720630784,3136,4096⟩
def InwardFinite129to256Tree113 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 3584 (.splitN 142 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitN 142 .leaf .leaf) (.splitN 142 (.splitA 3840 .leaf .leaf) (.splitA 3840 .leaf .leaf)))) (.splitN 142 (.splitQ 1297036692682702848 (.splitA 3584 (.splitN 141 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) .skip) (.splitA 3584 (.splitN 143 .leaf .leaf) (.splitQ 1224979098644774912 .leaf (.splitN 143 .leaf .leaf)))))
theorem InwardFinite129to256Pass113 : InwardFinite129to256Tree113.checkFold InwardFinite129to256Box113=true := by decide +kernel
theorem InwardFinite129to256Cert113 : InwardFinite129to256Box113.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree113 InwardFinite129to256Pass113

end SharpKL
