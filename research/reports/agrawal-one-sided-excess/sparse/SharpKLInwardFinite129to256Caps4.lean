import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box149 : InwardFiniteBox := ⟨145,152,34902897112121344,279223176896970752,1152,12032⟩
def InwardFinite129to256Tree149 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitA 1568 (.splitQ 171136785840078848 (.splitQ 117093590311632896 .leaf .leaf) (.splitA 1344 (.splitN 148 .leaf .leaf) .leaf)) (.splitQ 171136785840078848 (.splitQ 117093590311632896 .leaf .leaf) (.splitA 1760 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 2752 (.splitQ 117093590311632896 .leaf .leaf) .leaf) (.splitA 2752 (.splitA 2304 .leaf .leaf) .leaf))) (.splitA 6656 (.splitQ 171136785840078848 (.splitA 4864 (.splitQ 76561193665298432 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf)) (.splitA 4864 .leaf .leaf)) (.splitQ 103582791429521408 (.splitA 8448 .leaf .leaf) (.splitQ 171136785840078848 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitQ 225179981368524800 .leaf .leaf))))))
theorem InwardFinite129to256Pass149 : InwardFinite129to256Tree149.checkFold InwardFinite129to256Box149=true := by decide +kernel
theorem InwardFinite129to256Cert149 : InwardFinite129to256Box149.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree149 InwardFinite129to256Pass149

def InwardFinite129to256Box154 : InwardFiniteBox := ⟨145,148,279223176896970752,432345564227567616,1152,3648⟩
def InwardFinite129to256Tree154 : InwardFiniteTree := (.splitA 1984 (.splitA 1568 (.splitA 1344 .leaf .leaf) (.splitA 1760 .leaf .leaf)) (.splitA 2752 (.splitA 2304 .leaf .leaf) (.splitA 3200 .leaf .leaf)))
theorem InwardFinite129to256Pass154 : InwardFinite129to256Tree154.checkFold InwardFinite129to256Box154=true := by decide +kernel
theorem InwardFinite129to256Cert154 : InwardFinite129to256Box154.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree154 InwardFinite129to256Pass154

def InwardFinite129to256Box157 : InwardFiniteBox := ⟨145,146,432345564227567616,1369094286720630784,1152,2752⟩
def InwardFinite129to256Tree157 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 1760 (.splitA 1440 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitA 1440 .leaf (.splitQ 684547143360315392 (.splitA 1920 .leaf (.splitA 2240 .leaf (.splitA 2496 .leaf .leaf))) (.splitQ 828662331436171264 (.splitA 2240 (.splitA 1952 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitA 1664 .leaf (.splitQ 936748722493063168 (.splitA 2368 (.splitA 2048 .leaf .leaf) .leaf) (.splitA 2368 (.splitN 145 .leaf .leaf) (.splitQ 1080863910568919040 .leaf (.splitN 145 .leaf .leaf)))))))))
theorem InwardFinite129to256Pass157 : InwardFinite129to256Tree157.checkFold InwardFinite129to256Box157=true := by decide +kernel
theorem InwardFinite129to256Cert157 : InwardFinite129to256Box157.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree157 InwardFinite129to256Pass157

def InwardFinite129to256Box158 : InwardFiniteBox := ⟨147,148,432345564227567616,1369094286720630784,1152,2752⟩
def InwardFinite129to256Tree158 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 1760 (.splitA 1440 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitA 1440 .leaf (.splitQ 684547143360315392 (.splitA 1920 (.splitA 1664 .leaf .leaf) (.splitA 2240 .leaf (.splitA 2496 .leaf .leaf))) (.splitQ 828662331436171264 (.splitA 2240 (.splitA 1952 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitA 2240 (.splitN 147 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitQ 936748722493063168 (.splitA 2496 .leaf .leaf) .leaf) (.splitQ 1152921504606846976 .leaf .leaf)))))))
theorem InwardFinite129to256Pass158 : InwardFinite129to256Tree158.checkFold InwardFinite129to256Box158=true := by decide +kernel
theorem InwardFinite129to256Cert158 : InwardFinite129to256Box158.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree158 InwardFinite129to256Pass158

def InwardFinite129to256Box160 : InwardFiniteBox := ⟨145,148,432345564227567616,756604737398243328,2752,3648⟩
def InwardFinite129to256Tree160 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 3200 (.splitQ 540431955284459520 .leaf .leaf) .leaf) (.splitA 3200 (.splitQ 684547143360315392 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass160 : InwardFinite129to256Tree160.checkFold InwardFinite129to256Box160=true := by decide +kernel
theorem InwardFinite129to256Cert160 : InwardFinite129to256Box160.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree160 InwardFinite129to256Pass160

def InwardFinite129to256Box161 : InwardFiniteBox := ⟨145,148,756604737398243328,1369094286720630784,2752,3648⟩
def InwardFinite129to256Tree161 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitA 3200 (.splitQ 864691128455135232 (.splitN 146 .leaf .leaf) (.splitN 146 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))) (.splitQ 864691128455135232 .leaf (.splitN 146 (.splitQ 936748722493063168 .leaf .leaf) .leaf))) (.splitN 146 (.splitQ 1116892707587883008 (.splitA 3200 .leaf .leaf) (.splitA 3200 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 (.splitN 145 .leaf .leaf) (.splitN 145 .leaf .leaf)))) (.splitQ 1116892707587883008 (.splitA 3200 .leaf .leaf) (.splitQ 1224979098644774912 (.splitA 3200 .leaf (.splitN 147 .leaf .leaf)) (.splitA 3200 .leaf (.splitN 147 .leaf .leaf))))))
theorem InwardFinite129to256Pass161 : InwardFinite129to256Tree161.checkFold InwardFinite129to256Box161=true := by decide +kernel
theorem InwardFinite129to256Cert161 : InwardFinite129to256Box161.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree161 InwardFinite129to256Pass161

def InwardFinite129to256Box162 : InwardFiniteBox := ⟨145,148,1369094286720630784,2305843009213693952,1152,3648⟩
def InwardFinite129to256Tree162 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass162 : InwardFinite129to256Tree162.checkFold InwardFinite129to256Box162=true := by decide +kernel
theorem InwardFinite129to256Cert162 : InwardFinite129to256Box162.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree162 InwardFinite129to256Pass162

def InwardFinite129to256Box164 : InwardFiniteBox := ⟨149,152,279223176896970752,486388759756013568,1152,3648⟩
def InwardFinite129to256Tree164 : InwardFiniteTree := (.splitA 1984 (.splitA 1568 (.splitA 1344 .leaf (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 378302368699121664 .leaf (.splitA 1760 .leaf .leaf))) (.splitA 2752 (.splitA 2304 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 378302368699121664 .leaf .leaf)))
theorem InwardFinite129to256Pass164 : InwardFinite129to256Tree164.checkFold InwardFinite129to256Box164=true := by decide +kernel
theorem InwardFinite129to256Cert164 : InwardFinite129to256Box164.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree164 InwardFinite129to256Pass164

def InwardFinite129to256Box167 : InwardFiniteBox := ⟨149,152,486388759756013568,1585267068834414592,1152,1568⟩
def InwardFinite129to256Tree167 : InwardFiniteTree := (.splitN 150 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))
theorem InwardFinite129to256Pass167 : InwardFinite129to256Tree167.checkFold InwardFinite129to256Box167=true := by decide +kernel
theorem InwardFinite129to256Cert167 : InwardFinite129to256Box167.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree167 InwardFinite129to256Pass167

def InwardFinite129to256Box169 : InwardFiniteBox := ⟨149,152,486388759756013568,864691128455135232,1568,3648⟩
def InwardFinite129to256Tree169 : InwardFiniteTree := (.splitA 2368 (.splitA 2048 (.splitQ 612489549322387456 (.splitA 1792 .leaf .leaf) (.splitN 150 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf))) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 150 .leaf .leaf))) (.splitA 3008 (.splitQ 720575940379279360 (.splitQ 612489549322387456 (.splitA 2688 .leaf .leaf) (.splitA 2688 .leaf .leaf)) (.splitA 2688 (.splitN 150 .leaf .leaf) (.splitN 150 .leaf .leaf))) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitA 3328 .leaf .leaf))))
theorem InwardFinite129to256Pass169 : InwardFinite129to256Tree169.checkFold InwardFinite129to256Box169=true := by decide +kernel
theorem InwardFinite129to256Cert169 : InwardFinite129to256Box169.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree169 InwardFinite129to256Pass169

def InwardFinite129to256Box171 : InwardFiniteBox := ⟨149,150,864691128455135232,1585267068834414592,1568,3648⟩
def InwardFinite129to256Tree171 : InwardFiniteTree := (.splitA 3008 (.splitQ 972777519512027136 (.splitA 2496 (.splitA 2112 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitQ 1369094286720630784 (.splitA 2496 (.splitN 149 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf (.splitQ 1116892707587883008 .leaf .leaf))) (.splitQ 1116892707587883008 (.splitA 2752 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) .skip)) (.splitQ 1116892707587883008 (.splitQ 972777519512027136 (.splitA 3328 .leaf .leaf) (.splitA 3328 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitQ 1224979098644774912 (.splitA 3328 .leaf .leaf) (.splitQ 1369094286720630784 (.splitA 3328 .leaf (.splitN 149 .leaf .leaf)) .skip)) .skip)))
theorem InwardFinite129to256Pass171 : InwardFinite129to256Tree171.checkFold InwardFinite129to256Box171=true := by decide +kernel
theorem InwardFinite129to256Cert171 : InwardFinite129to256Box171.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree171 InwardFinite129to256Pass171

def InwardFinite129to256Box172 : InwardFiniteBox := ⟨151,152,864691128455135232,1585267068834414592,1568,3648⟩
def InwardFinite129to256Tree172 : InwardFiniteTree := (.splitA 3008 (.splitQ 972777519512027136 (.splitA 2496 (.splitA 2112 .leaf .leaf) .leaf) (.splitA 1792 .leaf (.splitQ 1152921504606846976 (.splitA 2624 (.splitA 2304 .leaf .leaf) (.splitQ 1080863910568919040 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 2624 (.splitN 151 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf)) .skip)))) (.splitQ 1116892707587883008 (.splitQ 972777519512027136 (.splitA 3328 .leaf .leaf) (.splitA 3328 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 3328 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitN 151 .leaf .leaf)) .skip)))
theorem InwardFinite129to256Pass172 : InwardFinite129to256Tree172.checkFold InwardFinite129to256Box172=true := by decide +kernel
theorem InwardFinite129to256Cert172 : InwardFinite129to256Box172.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree172 InwardFinite129to256Pass172

def InwardFinite129to256Box173 : InwardFiniteBox := ⟨149,152,1585267068834414592,2305843009213693952,1152,3648⟩
def InwardFinite129to256Tree173 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass173 : InwardFinite129to256Tree173.checkFold InwardFinite129to256Box173=true := by decide +kernel
theorem InwardFinite129to256Cert173 : InwardFinite129to256Box173.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree173 InwardFinite129to256Pass173

def InwardFinite129to256Box176 : InwardFiniteBox := ⟨145,152,279223176896970752,828662331436171264,3648,6656⟩
def InwardFinite129to256Tree176 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 4864 (.splitQ 432345564227567616 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)) (.splitQ 432345564227567616 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf))) (.splitA 4864 (.splitA 4032 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 720575940379279360 .leaf (.splitA 4352 .leaf .leaf))) (.splitQ 720575940379279360 (.splitA 5760 .leaf .leaf) (.splitA 5760 .leaf .leaf))))
theorem InwardFinite129to256Pass176 : InwardFinite129to256Tree176.checkFold InwardFinite129to256Box176=true := by decide +kernel
theorem InwardFinite129to256Cert176 : InwardFinite129to256Box176.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree176 InwardFinite129to256Pass176

def InwardFinite129to256Box177 : InwardFiniteBox := ⟨145,152,279223176896970752,828662331436171264,6656,12032⟩
def InwardFinite129to256Tree177 : InwardFiniteTree := (.splitQ 486388759756013568 (.splitQ 378302368699121664 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitA 10240 .leaf .leaf))) (.splitQ 612489549322387456 (.splitA 8448 .leaf (.splitA 10240 .leaf .leaf)) (.splitA 8448 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 (.splitA 10240 .leaf .leaf) (.splitA 10240 .leaf .leaf)))))
theorem InwardFinite129to256Pass177 : InwardFinite129to256Tree177.checkFold InwardFinite129to256Box177=true := by decide +kernel
theorem InwardFinite129to256Cert177 : InwardFinite129to256Box177.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree177 InwardFinite129to256Pass177

def InwardFinite129to256Box183 : InwardFiniteBox := ⟨145,152,828662331436171264,1152921504606846976,3648,4864⟩
def InwardFinite129to256Tree183 : InwardFiniteTree := (.splitN 148 (.splitQ 972777519512027136 (.splitA 4032 (.splitQ 900719925474099200 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitA 4352 (.splitQ 1080863910568919040 (.splitN 146 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf)) (.splitN 146 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf))) (.splitQ 1080863910568919040 (.splitN 146 .leaf .leaf) (.splitN 146 .leaf .leaf)))) (.splitQ 1044835113549955072 (.splitA 4032 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf))) (.splitA 4032 (.splitN 150 .leaf .leaf) (.splitA 4352 (.splitN 150 .leaf .leaf) (.splitN 150 .leaf .leaf)))))
theorem InwardFinite129to256Pass183 : InwardFinite129to256Tree183.checkFold InwardFinite129to256Box183=true := by decide +kernel
theorem InwardFinite129to256Cert183 : InwardFinite129to256Box183.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree183 InwardFinite129to256Pass183

def InwardFinite129to256Box185 : InwardFiniteBox := ⟨145,148,1152921504606846976,1441151880758558720,3648,4864⟩
def InwardFinite129to256Tree185 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitN 146 (.splitA 4352 (.splitQ 1224979098644774912 (.splitA 4032 .leaf .leaf) (.splitA 4032 (.splitN 145 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitQ 1224979098644774912 .leaf (.splitQ 1297036692682702848 .leaf .leaf))) (.splitA 4352 (.splitQ 1224979098644774912 (.splitA 4032 .leaf .leaf) (.splitA 4032 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitQ 1224979098644774912 .leaf .leaf) .leaf))) .skip)
theorem InwardFinite129to256Pass185 : InwardFinite129to256Tree185.checkFold InwardFinite129to256Box185=true := by decide +kernel
theorem InwardFinite129to256Cert185 : InwardFinite129to256Box185.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree185 InwardFinite129to256Pass185

def InwardFinite129to256Box186 : InwardFiniteBox := ⟨149,152,1152921504606846976,1441151880758558720,3648,4864⟩
def InwardFinite129to256Tree186 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 4352 (.splitN 150 (.splitA 4032 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 4032 (.splitQ 1224979098644774912 .leaf .leaf) .leaf)) (.splitN 150 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) (.splitN 150 (.splitQ 1369094286720630784 (.splitA 4352 (.splitA 4032 .leaf .leaf) .leaf) .skip) (.splitA 4352 (.splitA 4032 (.splitN 151 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf .leaf))))
theorem InwardFinite129to256Pass186 : InwardFinite129to256Tree186.checkFold InwardFinite129to256Box186=true := by decide +kernel
theorem InwardFinite129to256Cert186 : InwardFinite129to256Box186.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree186 InwardFinite129to256Pass186

end SharpKL
