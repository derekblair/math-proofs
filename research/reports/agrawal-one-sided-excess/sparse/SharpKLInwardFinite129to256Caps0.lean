import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box5 : InwardFiniteBox := ⟨129,144,16,2305843009213693952,0,51⟩
def InwardFinite129to256Tree5 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass5 : InwardFinite129to256Tree5.checkFold InwardFinite129to256Box5=true := by decide +kernel
theorem InwardFinite129to256Cert5 : InwardFinite129to256Box5.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree5 InwardFinite129to256Pass5

def InwardFinite129to256Box7 : InwardFiniteBox := ⟨129,144,16,2305843009213693952,51,200⟩
def InwardFinite129to256Tree7 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass7 : InwardFinite129to256Tree7.checkFold InwardFinite129to256Box7=true := by decide +kernel
theorem InwardFinite129to256Cert7 : InwardFinite129to256Box7.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree7 InwardFinite129to256Pass7

def InwardFinite129to256Box10 : InwardFiniteBox := ⟨129,136,16,2305843009213693952,200,528⟩
def InwardFinite129to256Tree10 : InwardFiniteTree := (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitN 132 .leaf .leaf)))
theorem InwardFinite129to256Pass10 : InwardFinite129to256Tree10.checkFold InwardFinite129to256Box10=true := by decide +kernel
theorem InwardFinite129to256Cert10 : InwardFinite129to256Box10.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree10 InwardFinite129to256Pass10

def InwardFinite129to256Box12 : InwardFiniteBox := ⟨129,136,16,327680,528,12032⟩
def InwardFinite129to256Tree12 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass12 : InwardFinite129to256Tree12.checkFold InwardFinite129to256Box12=true := by decide +kernel
theorem InwardFinite129to256Cert12 : InwardFinite129to256Box12.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree12 InwardFinite129to256Pass12

def InwardFinite129to256Box14 : InwardFiniteBox := ⟨129,136,327680,520093696,528,12032⟩
def InwardFinite129to256Tree14 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass14 : InwardFinite129to256Tree14.checkFold InwardFinite129to256Box14=true := by decide +kernel
theorem InwardFinite129to256Cert14 : InwardFinite129to256Box14.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree14 InwardFinite129to256Pass14

def InwardFinite129to256Box16 : InwardFiniteBox := ⟨129,136,520093696,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree16 : InwardFiniteTree := (.splitQ 8725724278030336 (.splitA 800 .leaf .leaf) (.splitN 132 (.splitQ 34902897112121344 (.splitA 800 .leaf .leaf) (.splitQ 828662331436171264 (.splitN 130 (.splitQ 76561193665298432 (.splitA 800 .leaf .leaf) (.splitA 656 .leaf (.splitQ 135107988821114880 .leaf .leaf))) (.splitQ 76561193665298432 (.splitA 800 .leaf .leaf) (.splitA 656 .leaf (.splitQ 135107988821114880 .leaf .leaf)))) .leaf)) (.splitQ 34902897112121344 (.splitA 800 .leaf .leaf) (.splitQ 828662331436171264 (.splitN 134 (.splitQ 76561193665298432 (.splitA 800 .leaf .leaf) (.splitA 656 .leaf (.splitQ 135107988821114880 .leaf .leaf))) (.splitQ 76561193665298432 (.splitA 800 .leaf .leaf) (.splitA 656 .leaf (.splitQ 135107988821114880 .leaf .leaf)))) .leaf))))
theorem InwardFinite129to256Pass16 : InwardFinite129to256Tree16.checkFold InwardFinite129to256Box16=true := by decide +kernel
theorem InwardFinite129to256Cert16 : InwardFinite129to256Box16.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree16 InwardFinite129to256Pass16

def InwardFinite129to256Box18 : InwardFiniteBox := ⟨129,136,520093696,133143986176,1152,12032⟩
def InwardFinite129to256Tree18 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite129to256Pass18 : InwardFinite129to256Tree18.checkFold InwardFinite129to256Box18=true := by decide +kernel
theorem InwardFinite129to256Cert18 : InwardFinite129to256Box18.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree18 InwardFinite129to256Pass18

def InwardFinite129to256Box20 : InwardFiniteBox := ⟨129,136,133143986176,34902897112121344,1152,12032⟩
def InwardFinite129to256Tree20 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitQ 1618481116086272 .leaf (.splitA 1568 .leaf .leaf)) (.splitA 2752 .leaf .leaf)) (.splitA 6656 (.splitQ 1618481116086272 .leaf (.splitA 4864 .leaf .leaf)) (.splitQ 1618481116086272 .leaf (.splitQ 16325548649218048 .leaf .leaf))))
theorem InwardFinite129to256Pass20 : InwardFinite129to256Tree20.checkFold InwardFinite129to256Box20=true := by decide +kernel
theorem InwardFinite129to256Cert20 : InwardFinite129to256Box20.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree20 InwardFinite129to256Pass20

def InwardFinite129to256Box23 : InwardFiniteBox := ⟨129,136,34902897112121344,279223176896970752,1152,3648⟩
def InwardFinite129to256Tree23 : InwardFiniteTree := (.splitA 1984 (.splitA 1568 (.splitQ 171136785840078848 (.splitQ 117093590311632896 (.splitA 1344 .leaf .leaf) (.splitA 1344 .leaf .leaf)) (.splitN 132 (.splitA 1344 .leaf .leaf) (.splitA 1344 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 117093590311632896 .leaf .leaf) (.splitN 132 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 2752 (.splitQ 117093590311632896 .leaf .leaf) (.splitQ 117093590311632896 .leaf .leaf)) (.splitA 2752 (.splitA 2304 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass23 : InwardFinite129to256Tree23.checkFold InwardFinite129to256Box23=true := by decide +kernel
theorem InwardFinite129to256Cert23 : InwardFinite129to256Box23.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree23 InwardFinite129to256Pass23

def InwardFinite129to256Box24 : InwardFiniteBox := ⟨129,136,34902897112121344,279223176896970752,3648,12032⟩
def InwardFinite129to256Tree24 : InwardFiniteTree := (.splitA 6656 (.splitQ 171136785840078848 (.splitA 4864 (.splitQ 117093590311632896 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf)) (.splitA 4864 .leaf .leaf)) (.splitQ 103582791429521408 (.splitA 8448 .leaf .leaf) (.splitQ 171136785840078848 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitQ 225179981368524800 .leaf .leaf)))))
theorem InwardFinite129to256Pass24 : InwardFinite129to256Tree24.checkFold InwardFinite129to256Box24=true := by decide +kernel
theorem InwardFinite129to256Cert24 : InwardFinite129to256Box24.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree24 InwardFinite129to256Pass24

def InwardFinite129to256Box30 : InwardFiniteBox := ⟨129,132,279223176896970752,432345564227567616,1152,4096⟩
def InwardFinite129to256Tree30 : InwardFiniteTree := (.splitA 2176 (.splitA 1632 (.splitA 1376 .leaf .leaf) (.splitA 1856 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 3136 (.splitA 2624 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 3584 .leaf .leaf)))
theorem InwardFinite129to256Pass30 : InwardFinite129to256Tree30.checkFold InwardFinite129to256Box30=true := by decide +kernel
theorem InwardFinite129to256Cert30 : InwardFinite129to256Box30.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree30 InwardFinite129to256Pass30

def InwardFinite129to256Box32 : InwardFiniteBox := ⟨129,132,432345564227567616,1369094286720630784,1152,1632⟩
def InwardFinite129to256Tree32 : InwardFiniteTree := (.splitN 130 .leaf .leaf)
theorem InwardFinite129to256Pass32 : InwardFinite129to256Tree32.checkFold InwardFinite129to256Box32=true := by decide +kernel
theorem InwardFinite129to256Cert32 : InwardFinite129to256Box32.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree32 InwardFinite129to256Pass32

def InwardFinite129to256Box34 : InwardFiniteBox := ⟨129,132,432345564227567616,756604737398243328,1632,4096⟩
def InwardFinite129to256Tree34 : InwardFiniteTree := (.splitA 2624 (.splitA 2240 (.splitN 130 (.splitQ 540431955284459520 (.splitA 1888 .leaf .leaf) (.splitA 2016 .leaf .leaf)) (.splitQ 540431955284459520 (.splitA 1888 .leaf .leaf) (.splitA 2016 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 (.splitN 130 .leaf .leaf) .leaf) (.splitN 130 .leaf .leaf))) (.splitA 3328 (.splitQ 612489549322387456 (.splitQ 540431955284459520 (.splitA 2944 .leaf .leaf) (.splitA 2944 .leaf .leaf)) (.splitA 2944 (.splitN 130 .leaf .leaf) (.splitN 130 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 3712 (.splitQ 684547143360315392 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf)))))
theorem InwardFinite129to256Pass34 : InwardFinite129to256Tree34.checkFold InwardFinite129to256Box34=true := by decide +kernel
theorem InwardFinite129to256Cert34 : InwardFinite129to256Box34.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree34 InwardFinite129to256Pass34

def InwardFinite129to256Box36 : InwardFiniteBox := ⟨129,130,756604737398243328,1369094286720630784,1632,4096⟩
def InwardFinite129to256Tree36 : InwardFiniteTree := (.splitA 3328 (.splitA 1888 .leaf (.splitQ 864691128455135232 (.splitA 2496 .leaf (.splitA 2880 .leaf .leaf)) (.splitN 129 (.splitA 2112 .leaf (.splitQ 936748722493063168 (.splitA 2688 .leaf .leaf) (.splitA 3008 .leaf (.splitQ 1080863910568919040 .leaf .leaf)))) (.splitA 2112 .leaf (.splitQ 936748722493063168 (.splitA 2688 .leaf .leaf) (.splitA 3008 .leaf (.splitQ 1080863910568919040 .leaf .leaf))))))) (.splitQ 1008806316530991104 (.splitQ 864691128455135232 (.splitA 3712 .leaf .leaf) (.splitA 3712 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))) (.splitQ 1224979098644774912 (.splitQ 1116892707587883008 (.splitA 3712 .leaf .leaf) (.splitN 129 .leaf .leaf)) .skip)))
theorem InwardFinite129to256Pass36 : InwardFinite129to256Tree36.checkFold InwardFinite129to256Box36=true := by decide +kernel
theorem InwardFinite129to256Cert36 : InwardFinite129to256Box36.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree36 InwardFinite129to256Pass36

def InwardFinite129to256Box37 : InwardFiniteBox := ⟨131,132,756604737398243328,1369094286720630784,1632,4096⟩
def InwardFinite129to256Tree37 : InwardFiniteTree := (.splitA 3328 (.splitA 1888 .leaf (.splitQ 864691128455135232 (.splitA 2496 .leaf (.splitA 2880 .leaf .leaf)) (.splitA 2880 (.splitN 131 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 1224979098644774912 (.splitN 131 .leaf .leaf) .skip))))) (.splitQ 1008806316530991104 (.splitQ 864691128455135232 (.splitA 3712 .leaf .leaf) (.splitA 3712 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))) (.splitQ 1224979098644774912 (.splitQ 1116892707587883008 (.splitA 3712 .leaf .leaf) (.splitN 131 .leaf .leaf)) .skip)))
theorem InwardFinite129to256Pass37 : InwardFinite129to256Tree37.checkFold InwardFinite129to256Box37=true := by decide +kernel
theorem InwardFinite129to256Cert37 : InwardFinite129to256Box37.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree37 InwardFinite129to256Pass37

def InwardFinite129to256Box39 : InwardFiniteBox := ⟨133,136,279223176896970752,432345564227567616,1152,4096⟩
def InwardFinite129to256Tree39 : InwardFiniteTree := (.splitA 2176 (.splitA 1632 (.splitA 1376 .leaf .leaf) (.splitA 1856 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 3136 (.splitA 2624 (.splitQ 378302368699121664 .leaf .leaf) .leaf) (.splitA 3584 .leaf .leaf)))
theorem InwardFinite129to256Pass39 : InwardFinite129to256Tree39.checkFold InwardFinite129to256Box39=true := by decide +kernel
theorem InwardFinite129to256Cert39 : InwardFinite129to256Box39.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree39 InwardFinite129to256Pass39

def InwardFinite129to256Box41 : InwardFiniteBox := ⟨133,136,432345564227567616,1369094286720630784,1152,1632⟩
def InwardFinite129to256Tree41 : InwardFiniteTree := (.splitN 134 .leaf (.splitQ 540431955284459520 .leaf .leaf))
theorem InwardFinite129to256Pass41 : InwardFinite129to256Tree41.checkFold InwardFinite129to256Box41=true := by decide +kernel
theorem InwardFinite129to256Cert41 : InwardFinite129to256Box41.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree41 InwardFinite129to256Pass41

def InwardFinite129to256Box43 : InwardFiniteBox := ⟨133,136,432345564227567616,756604737398243328,1632,4096⟩
def InwardFinite129to256Tree43 : InwardFiniteTree := (.splitA 2624 (.splitA 2240 (.splitN 134 (.splitQ 540431955284459520 (.splitA 1888 .leaf .leaf) (.splitA 2016 .leaf .leaf)) (.splitQ 540431955284459520 (.splitA 1888 .leaf .leaf) (.splitA 2016 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitN 134 .leaf .leaf))) (.splitA 3328 (.splitQ 612489549322387456 (.splitQ 540431955284459520 (.splitA 2944 .leaf .leaf) (.splitA 2944 .leaf .leaf)) (.splitA 2944 (.splitN 134 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitA 3712 (.splitQ 684547143360315392 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass43 : InwardFinite129to256Tree43.checkFold InwardFinite129to256Box43=true := by decide +kernel
theorem InwardFinite129to256Cert43 : InwardFinite129to256Box43.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree43 InwardFinite129to256Pass43

end SharpKL
