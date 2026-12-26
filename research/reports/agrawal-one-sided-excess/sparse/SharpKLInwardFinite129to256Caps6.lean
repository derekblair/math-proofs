import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box223 : InwardFiniteBox := ⟨155,156,486388759756013568,1585267068834414592,1152,2752⟩
def InwardFinite129to256Tree223 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 1760 (.splitA 1440 .leaf .leaf) (.splitA 2112 .leaf (.splitA 2432 .leaf .leaf))) (.splitA 1440 .leaf (.splitQ 792633534417207296 (.splitA 1920 (.splitA 1664 .leaf .leaf) (.splitA 2240 .leaf (.splitA 2496 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 2240 (.splitA 1952 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitA 1664 .leaf (.splitQ 1044835113549955072 (.splitA 2368 (.splitA 2048 .leaf .leaf) .leaf) (.splitA 2368 (.splitN 155 .leaf (.splitQ 1116892707587883008 .leaf .leaf)) (.splitQ 1224979098644774912 (.splitQ 1116892707587883008 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .skip)))))))))
theorem InwardFinite129to256Pass223 : InwardFinite129to256Tree223.checkFold InwardFinite129to256Box223=true := by decide +kernel
theorem InwardFinite129to256Cert223 : InwardFinite129to256Box223.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree223 InwardFinite129to256Pass223

def InwardFinite129to256Box225 : InwardFiniteBox := ⟨153,156,486388759756013568,864691128455135232,2752,3648⟩
def InwardFinite129to256Tree225 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitQ 612489549322387456 (.splitA 3200 .leaf .leaf) (.splitA 3200 .leaf .leaf)) (.splitA 3200 (.splitA 2944 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass225 : InwardFinite129to256Tree225.checkFold InwardFinite129to256Box225=true := by decide +kernel
theorem InwardFinite129to256Cert225 : InwardFinite129to256Box225.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree225 InwardFinite129to256Pass225

def InwardFinite129to256Box226 : InwardFiniteBox := ⟨153,156,864691128455135232,1585267068834414592,2752,3648⟩
def InwardFinite129to256Tree226 : InwardFiniteTree := (.splitQ 1116892707587883008 (.splitA 3200 (.splitQ 972777519512027136 (.splitN 154 .leaf .leaf) (.splitN 154 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))) (.splitQ 972777519512027136 (.splitN 154 .leaf .leaf) (.splitN 154 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf)))) (.splitQ 1441151880758558720 (.splitN 154 (.splitQ 1224979098644774912 (.splitA 3200 .leaf .leaf) (.splitA 3200 (.splitN 153 .leaf .leaf) (.splitQ 1297036692682702848 .leaf (.splitN 153 .leaf .leaf)))) (.splitQ 1297036692682702848 (.splitA 3200 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 3200 .leaf (.splitN 155 .leaf .leaf)))) .skip))
theorem InwardFinite129to256Pass226 : InwardFinite129to256Tree226.checkFold InwardFinite129to256Box226=true := by decide +kernel
theorem InwardFinite129to256Cert226 : InwardFinite129to256Box226.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree226 InwardFinite129to256Pass226

def InwardFinite129to256Box227 : InwardFiniteBox := ⟨153,156,1585267068834414592,2305843009213693952,1152,3648⟩
def InwardFinite129to256Tree227 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass227 : InwardFinite129to256Tree227.checkFold InwardFinite129to256Box227=true := by decide +kernel
theorem InwardFinite129to256Cert227 : InwardFinite129to256Box227.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree227 InwardFinite129to256Pass227

def InwardFinite129to256Box229 : InwardFiniteBox := ⟨157,160,279223176896970752,486388759756013568,1152,3648⟩
def InwardFinite129to256Tree229 : InwardFiniteTree := (.splitA 1984 (.splitA 1568 (.splitA 1344 .leaf (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 2752 (.splitA 2304 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)))
theorem InwardFinite129to256Pass229 : InwardFinite129to256Tree229.checkFold InwardFinite129to256Box229=true := by decide +kernel
theorem InwardFinite129to256Cert229 : InwardFinite129to256Box229.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree229 InwardFinite129to256Pass229

def InwardFinite129to256Box233 : InwardFiniteBox := ⟨157,158,486388759756013568,1585267068834414592,1152,2752⟩
def InwardFinite129to256Tree233 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 1760 (.splitA 1440 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitA 1440 .leaf (.splitQ 792633534417207296 (.splitA 1920 (.splitA 1664 .leaf .leaf) (.splitA 2240 .leaf (.splitA 2496 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 2240 (.splitA 1952 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitA 1664 .leaf (.splitQ 1152921504606846976 (.splitA 2368 (.splitA 2048 .leaf (.splitQ 1044835113549955072 .leaf .leaf)) (.splitQ 1044835113549955072 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 2368 (.splitN 157 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf)) .skip)))))))
theorem InwardFinite129to256Pass233 : InwardFinite129to256Tree233.checkFold InwardFinite129to256Box233=true := by decide +kernel
theorem InwardFinite129to256Cert233 : InwardFinite129to256Box233.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree233 InwardFinite129to256Pass233

def InwardFinite129to256Box234 : InwardFiniteBox := ⟨159,160,486388759756013568,1585267068834414592,1152,2752⟩
def InwardFinite129to256Tree234 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 1760 (.splitA 1440 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitA 1440 .leaf (.splitQ 792633534417207296 (.splitA 1920 (.splitA 1664 .leaf .leaf) (.splitA 2240 .leaf (.splitA 2496 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 2240 (.splitA 1952 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitA 2240 (.splitQ 1044835113549955072 (.splitA 1952 .leaf .leaf) (.splitN 159 .leaf .leaf)) (.splitQ 1152921504606846976 (.splitQ 1044835113549955072 (.splitA 2496 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitQ 1369094286720630784 (.splitN 159 .leaf .leaf) .leaf)))))))
theorem InwardFinite129to256Pass234 : InwardFinite129to256Tree234.checkFold InwardFinite129to256Box234=true := by decide +kernel
theorem InwardFinite129to256Cert234 : InwardFinite129to256Box234.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree234 InwardFinite129to256Pass234

def InwardFinite129to256Box236 : InwardFiniteBox := ⟨157,160,486388759756013568,864691128455135232,2752,3648⟩
def InwardFinite129to256Tree236 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitQ 612489549322387456 (.splitA 3200 .leaf .leaf) (.splitA 3200 .leaf .leaf)) (.splitA 3200 (.splitA 2944 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass236 : InwardFinite129to256Tree236.checkFold InwardFinite129to256Box236=true := by decide +kernel
theorem InwardFinite129to256Cert236 : InwardFinite129to256Box236.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree236 InwardFinite129to256Pass236

def InwardFinite129to256Box237 : InwardFiniteBox := ⟨157,160,864691128455135232,1585267068834414592,2752,3648⟩
def InwardFinite129to256Tree237 : InwardFiniteTree := (.splitQ 1116892707587883008 (.splitA 3200 (.splitQ 972777519512027136 (.splitA 2944 .leaf .leaf) (.splitN 158 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))) (.splitQ 972777519512027136 .leaf (.splitN 158 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitA 3200 (.splitN 158 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitN 158 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) (.splitQ 1513209474796486656 (.splitN 158 (.splitQ 1441151880758558720 (.splitA 3200 (.splitN 157 .leaf .leaf) (.splitN 157 .leaf .leaf)) .skip) (.splitA 3200 (.splitN 159 .leaf .leaf) (.splitQ 1369094286720630784 .leaf (.splitN 159 .leaf .leaf)))) .skip)))
theorem InwardFinite129to256Pass237 : InwardFinite129to256Tree237.checkFold InwardFinite129to256Box237=true := by decide +kernel
theorem InwardFinite129to256Cert237 : InwardFinite129to256Box237.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree237 InwardFinite129to256Pass237

def InwardFinite129to256Box238 : InwardFiniteBox := ⟨157,160,1585267068834414592,2305843009213693952,1152,3648⟩
def InwardFinite129to256Tree238 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass238 : InwardFinite129to256Tree238.checkFold InwardFinite129to256Box238=true := by decide +kernel
theorem InwardFinite129to256Cert238 : InwardFinite129to256Box238.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree238 InwardFinite129to256Pass238

def InwardFinite129to256Box240 : InwardFiniteBox := ⟨153,160,279223176896970752,828662331436171264,3648,12032⟩
def InwardFinite129to256Tree240 : InwardFiniteTree := (.splitA 6656 (.splitQ 612489549322387456 (.splitA 4864 (.splitQ 432345564227567616 .leaf (.splitQ 540431955284459520 .leaf .leaf)) (.splitQ 432345564227567616 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf))) (.splitA 4864 (.splitA 4032 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitQ 720575940379279360 (.splitA 5760 .leaf .leaf) (.splitA 5760 .leaf .leaf)))) (.splitQ 486388759756013568 (.splitQ 378302368699121664 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf .leaf)) (.splitQ 612489549322387456 (.splitA 8448 .leaf (.splitA 10240 .leaf .leaf)) (.splitA 8448 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 (.splitA 10240 .leaf .leaf) (.splitA 10240 .leaf .leaf))))))
theorem InwardFinite129to256Pass240 : InwardFinite129to256Tree240.checkFold InwardFinite129to256Box240=true := by decide +kernel
theorem InwardFinite129to256Cert240 : InwardFinite129to256Box240.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree240 InwardFinite129to256Pass240

def InwardFinite129to256Box246 : InwardFiniteBox := ⟨153,160,828662331436171264,1152921504606846976,3648,4864⟩
def InwardFinite129to256Tree246 : InwardFiniteTree := (.splitQ 1044835113549955072 (.splitA 4032 (.splitQ 972777519512027136 (.splitN 156 .leaf .leaf) (.splitN 156 .leaf .leaf)) (.splitQ 972777519512027136 (.splitA 4352 (.splitN 156 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitN 156 .leaf .leaf))) (.splitN 156 (.splitA 4032 (.splitN 154 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitA 4032 (.splitN 158 .leaf .leaf) (.splitA 4352 .leaf .leaf))))
theorem InwardFinite129to256Pass246 : InwardFinite129to256Tree246.checkFold InwardFinite129to256Box246=true := by decide +kernel
theorem InwardFinite129to256Cert246 : InwardFinite129to256Box246.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree246 InwardFinite129to256Pass246

def InwardFinite129to256Box248 : InwardFiniteBox := ⟨153,156,1152921504606846976,1441151880758558720,3648,4864⟩
def InwardFinite129to256Tree248 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 4352 (.splitN 154 (.splitA 4032 (.splitQ 1224979098644774912 .leaf .leaf) .leaf) (.splitA 4032 (.splitQ 1224979098644774912 .leaf .leaf) .leaf)) (.splitN 154 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) (.splitN 154 (.splitA 4352 (.splitA 4032 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitA 4352 (.splitA 4032 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf .leaf))))
theorem InwardFinite129to256Pass248 : InwardFinite129to256Tree248.checkFold InwardFinite129to256Box248=true := by decide +kernel
theorem InwardFinite129to256Cert248 : InwardFinite129to256Box248.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree248 InwardFinite129to256Pass248

def InwardFinite129to256Box249 : InwardFiniteBox := ⟨157,160,1152921504606846976,1441151880758558720,3648,4864⟩
def InwardFinite129to256Tree249 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 4032 (.splitN 158 (.splitQ 1224979098644774912 .leaf .leaf) .leaf) (.splitA 4352 (.splitN 158 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) (.splitA 4352 (.splitN 158 (.splitA 4032 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitA 4032 (.splitQ 1369094286720630784 .leaf .leaf) .leaf)) (.splitN 158 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf))))
theorem InwardFinite129to256Pass249 : InwardFinite129to256Tree249.checkFold InwardFinite129to256Box249=true := by decide +kernel
theorem InwardFinite129to256Cert249 : InwardFinite129to256Box249.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree249 InwardFinite129to256Pass249

def InwardFinite129to256Box251 : InwardFiniteBox := ⟨153,160,828662331436171264,1152921504606846976,4864,6656⟩
def InwardFinite129to256Tree251 : InwardFiniteTree := (.splitQ 1044835113549955072 (.splitA 5760 (.splitQ 936748722493063168 .leaf (.splitA 5248 .leaf .leaf)) (.splitQ 936748722493063168 .leaf .leaf)) (.splitA 5760 (.splitN 156 (.splitA 5248 .leaf .leaf) .leaf) (.splitN 156 .leaf .leaf)))
theorem InwardFinite129to256Pass251 : InwardFinite129to256Tree251.checkFold InwardFinite129to256Box251=true := by decide +kernel
theorem InwardFinite129to256Cert251 : InwardFinite129to256Box251.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree251 InwardFinite129to256Pass251

def InwardFinite129to256Box252 : InwardFiniteBox := ⟨153,160,1152921504606846976,1441151880758558720,4864,6656⟩
def InwardFinite129to256Tree252 : InwardFiniteTree := (.splitN 156 (.splitQ 1297036692682702848 (.splitA 5760 (.splitA 5248 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 5760 (.splitN 154 (.splitQ 1369094286720630784 (.splitA 5248 .leaf .leaf) (.splitA 5248 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf (.splitA 5248 .leaf .leaf))) (.splitQ 1369094286720630784 (.splitA 6144 .leaf .leaf) (.splitN 154 .leaf .leaf)))) (.splitQ 1297036692682702848 (.splitA 5760 (.splitA 5248 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 5760 (.splitA 5248 (.splitN 158 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf (.splitA 6144 .leaf .leaf)))))
theorem InwardFinite129to256Pass252 : InwardFinite129to256Tree252.checkFold InwardFinite129to256Box252=true := by decide +kernel
theorem InwardFinite129to256Cert252 : InwardFinite129to256Box252.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree252 InwardFinite129to256Pass252

def InwardFinite129to256Box253 : InwardFiniteBox := ⟨153,160,1441151880758558720,1801439850948198400,3648,6656⟩
def InwardFinite129to256Tree253 : InwardFiniteTree := (.splitN 158 .skip (.splitQ 1513209474796486656 (.splitN 159 .skip (.splitA 4864 (.splitA 4352 .leaf .leaf) (.splitA 5760 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass253 : InwardFinite129to256Tree253.checkFold InwardFinite129to256Box253=true := by decide +kernel
theorem InwardFinite129to256Cert253 : InwardFinite129to256Box253.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree253 InwardFinite129to256Pass253

def InwardFinite129to256Box256 : InwardFiniteBox := ⟨153,160,828662331436171264,1152921504606846976,6656,12032⟩
def InwardFinite129to256Tree256 : InwardFiniteTree := (.splitA 8448 (.splitQ 972777519512027136 (.splitA 7424 .leaf .leaf) (.splitQ 1080863910568919040 (.splitA 7424 .leaf .leaf) (.splitA 7424 .leaf .leaf))) (.splitQ 972777519512027136 (.splitA 10240 .leaf .leaf) (.splitA 10240 (.splitQ 1080863910568919040 .leaf .leaf) (.splitQ 1080863910568919040 .leaf .leaf))))
theorem InwardFinite129to256Pass256 : InwardFinite129to256Tree256.checkFold InwardFinite129to256Box256=true := by decide +kernel
theorem InwardFinite129to256Cert256 : InwardFinite129to256Box256.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree256 InwardFinite129to256Pass256

end SharpKL
