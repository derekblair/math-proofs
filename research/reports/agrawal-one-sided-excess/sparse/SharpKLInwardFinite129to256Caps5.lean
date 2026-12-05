import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box188 : InwardFiniteBox := ⟨145,152,828662331436171264,1152921504606846976,4864,6656⟩
def InwardFinite129to256Tree188 : InwardFiniteTree := (.splitQ 1044835113549955072 (.splitA 5760 (.splitQ 972777519512027136 (.splitQ 900719925474099200 .leaf (.splitA 5248 .leaf .leaf)) (.splitN 148 .leaf .leaf)) (.splitQ 936748722493063168 .leaf (.splitN 148 .leaf .leaf))) (.splitA 5760 (.splitN 148 (.splitA 5248 .leaf .leaf) (.splitA 5248 .leaf .leaf)) (.splitN 148 (.splitA 6144 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass188 : InwardFinite129to256Tree188.checkFold InwardFinite129to256Box188=true := by decide +kernel
theorem InwardFinite129to256Cert188 : InwardFinite129to256Box188.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree188 InwardFinite129to256Pass188

def InwardFinite129to256Box190 : InwardFiniteBox := ⟨145,148,1152921504606846976,1441151880758558720,4864,6656⟩
def InwardFinite129to256Tree190 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitA 5760 (.splitQ 1297036692682702848 (.splitN 146 (.splitQ 1224979098644774912 .leaf (.splitA 5248 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitA 5248 .leaf .leaf))) (.splitN 146 (.splitA 5248 .leaf .leaf) (.splitA 5248 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitQ 1224979098644774912 .leaf (.splitN 146 .leaf .leaf)) (.splitN 146 .leaf .leaf))) .skip)
theorem InwardFinite129to256Pass190 : InwardFinite129to256Tree190.checkFold InwardFinite129to256Box190=true := by decide +kernel
theorem InwardFinite129to256Cert190 : InwardFinite129to256Box190.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree190 InwardFinite129to256Pass190

def InwardFinite129to256Box191 : InwardFiniteBox := ⟨149,152,1152921504606846976,1441151880758558720,4864,6656⟩
def InwardFinite129to256Tree191 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 5760 (.splitA 5248 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitA 6144 .leaf .leaf))) (.splitA 5760 (.splitN 150 (.splitQ 1369094286720630784 (.splitA 5248 .leaf .leaf) .skip) (.splitQ 1369094286720630784 (.splitA 5248 .leaf .leaf) (.splitN 151 .skip .leaf))) (.splitN 150 (.splitQ 1369094286720630784 .leaf .skip) (.splitQ 1369094286720630784 .leaf .leaf))))
theorem InwardFinite129to256Pass191 : InwardFinite129to256Tree191.checkFold InwardFinite129to256Box191=true := by decide +kernel
theorem InwardFinite129to256Cert191 : InwardFinite129to256Box191.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree191 InwardFinite129to256Pass191

def InwardFinite129to256Box193 : InwardFiniteBox := ⟨145,152,828662331436171264,1152921504606846976,6656,12032⟩
def InwardFinite129to256Tree193 : InwardFiniteTree := (.splitA 8448 (.splitQ 1044835113549955072 (.splitQ 936748722493063168 (.splitA 7424 .leaf .leaf) (.splitA 7424 .leaf .leaf)) (.splitA 7424 (.splitN 148 .leaf .leaf) .leaf)) (.splitQ 972777519512027136 (.splitA 10240 (.splitQ 900719925474099200 .leaf .leaf) .leaf) (.splitA 10240 (.splitQ 1080863910568919040 .leaf .leaf) (.splitQ 1080863910568919040 .leaf .leaf))))
theorem InwardFinite129to256Pass193 : InwardFinite129to256Tree193.checkFold InwardFinite129to256Box193=true := by decide +kernel
theorem InwardFinite129to256Cert193 : InwardFinite129to256Box193.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree193 InwardFinite129to256Pass193

def InwardFinite129to256Box194 : InwardFiniteBox := ⟨145,152,1152921504606846976,1441151880758558720,6656,12032⟩
def InwardFinite129to256Tree194 : InwardFiniteTree := (.splitA 8448 (.splitQ 1297036692682702848 (.splitA 7424 (.splitN 148 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitN 148 .leaf .leaf))) (.splitN 148 (.splitQ 1369094286720630784 (.splitA 7424 .leaf .leaf) .skip) (.splitA 7424 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)))) (.splitQ 1297036692682702848 (.splitA 10240 (.splitQ 1224979098644774912 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 10240 (.splitN 148 (.splitQ 1369094286720630784 (.splitA 9216 .leaf .leaf) .skip) (.splitQ 1369094286720630784 .leaf (.splitN 151 .skip .leaf))) (.splitQ 1369094286720630784 (.splitA 11008 .leaf .leaf) (.splitN 150 .skip .leaf)))))
theorem InwardFinite129to256Pass194 : InwardFinite129to256Tree194.checkFold InwardFinite129to256Box194=true := by decide +kernel
theorem InwardFinite129to256Cert194 : InwardFinite129to256Box194.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree194 InwardFinite129to256Pass194

def InwardFinite129to256Box195 : InwardFiniteBox := ⟨145,152,1441151880758558720,1801439850948198400,3648,12032⟩
def InwardFinite129to256Tree195 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass195 : InwardFinite129to256Tree195.checkFold InwardFinite129to256Box195=true := by decide +kernel
theorem InwardFinite129to256Cert195 : InwardFinite129to256Box195.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree195 InwardFinite129to256Pass195

def InwardFinite129to256Box196 : InwardFiniteBox := ⟨145,152,1801439850948198400,2305843009213693952,3648,12032⟩
def InwardFinite129to256Tree196 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass196 : InwardFinite129to256Tree196.checkFold InwardFinite129to256Box196=true := by decide +kernel
theorem InwardFinite129to256Cert196 : InwardFinite129to256Box196.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree196 InwardFinite129to256Pass196

def InwardFinite129to256Box198 : InwardFiniteBox := ⟨153,160,16,2305843009213693952,200,528⟩
def InwardFinite129to256Tree198 : InwardFiniteTree := (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitQ 133143986176 .leaf (.splitN 156 .leaf .leaf))))
theorem InwardFinite129to256Pass198 : InwardFinite129to256Tree198.checkFold InwardFinite129to256Box198=true := by decide +kernel
theorem InwardFinite129to256Cert198 : InwardFinite129to256Box198.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree198 InwardFinite129to256Pass198

def InwardFinite129to256Box200 : InwardFiniteBox := ⟨153,160,16,327680,528,12032⟩
def InwardFinite129to256Tree200 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass200 : InwardFinite129to256Tree200.checkFold InwardFinite129to256Box200=true := by decide +kernel
theorem InwardFinite129to256Cert200 : InwardFinite129to256Box200.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree200 InwardFinite129to256Pass200

def InwardFinite129to256Box202 : InwardFiniteBox := ⟨153,160,327680,520093696,528,12032⟩
def InwardFinite129to256Tree202 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass202 : InwardFinite129to256Tree202.checkFold InwardFinite129to256Box202=true := by decide +kernel
theorem InwardFinite129to256Cert202 : InwardFinite129to256Box202.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree202 InwardFinite129to256Pass202

def InwardFinite129to256Box204 : InwardFiniteBox := ⟨153,160,520093696,133143986176,528,12032⟩
def InwardFinite129to256Tree204 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass204 : InwardFinite129to256Tree204.checkFold InwardFinite129to256Box204=true := by decide +kernel
theorem InwardFinite129to256Cert204 : InwardFinite129to256Box204.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree204 InwardFinite129to256Pass204

def InwardFinite129to256Box207 : InwardFiniteBox := ⟨153,160,133143986176,34902897112121344,528,1152⟩
def InwardFinite129to256Tree207 : InwardFiniteTree := (.splitA 800 (.splitQ 1618481116086272 .leaf .leaf) (.splitQ 1618481116086272 .leaf .leaf))
theorem InwardFinite129to256Pass207 : InwardFinite129to256Tree207.checkFold InwardFinite129to256Box207=true := by decide +kernel
theorem InwardFinite129to256Cert207 : InwardFinite129to256Box207.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree207 InwardFinite129to256Pass207

def InwardFinite129to256Box209 : InwardFiniteBox := ⟨153,156,34902897112121344,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree209 : InwardFiniteTree := (.splitQ 103582791429521408 (.splitA 800 .leaf .leaf) (.splitQ 1044835113549955072 (.splitN 154 (.splitA 656 .leaf (.splitQ 180143985094819840 (.splitA 864 .leaf .leaf) (.splitQ 270215977642229760 .leaf .leaf))) (.splitA 656 .leaf (.splitQ 180143985094819840 (.splitA 864 .leaf .leaf) (.splitQ 270215977642229760 .leaf .leaf)))) .leaf))
theorem InwardFinite129to256Pass209 : InwardFinite129to256Tree209.checkFold InwardFinite129to256Box209=true := by decide +kernel
theorem InwardFinite129to256Cert209 : InwardFinite129to256Box209.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree209 InwardFinite129to256Pass209

def InwardFinite129to256Box210 : InwardFiniteBox := ⟨157,160,34902897112121344,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree210 : InwardFiniteTree := (.splitQ 103582791429521408 (.splitA 800 .leaf .leaf) (.splitQ 1044835113549955072 (.splitN 158 (.splitA 656 .leaf (.splitQ 180143985094819840 (.splitA 864 .leaf .leaf) (.splitQ 270215977642229760 .leaf (.splitA 752 .leaf (.splitQ 378302368699121664 .leaf .leaf))))) (.splitQ 180143985094819840 (.splitA 800 .leaf .leaf) (.splitA 656 .leaf (.splitQ 270215977642229760 (.splitA 976 .leaf .leaf) (.splitA 752 .leaf (.splitQ 378302368699121664 .leaf .leaf)))))) .leaf))
theorem InwardFinite129to256Pass210 : InwardFinite129to256Tree210.checkFold InwardFinite129to256Box210=true := by decide +kernel
theorem InwardFinite129to256Cert210 : InwardFinite129to256Box210.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree210 InwardFinite129to256Pass210

def InwardFinite129to256Box212 : InwardFiniteBox := ⟨153,160,133143986176,34902897112121344,1152,12032⟩
def InwardFinite129to256Tree212 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitQ 1618481116086272 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitA 6656 (.splitQ 1618481116086272 .leaf (.splitA 4864 .leaf .leaf)) (.splitQ 1618481116086272 .leaf (.splitQ 16325548649218048 .leaf .leaf))))
theorem InwardFinite129to256Pass212 : InwardFinite129to256Tree212.checkFold InwardFinite129to256Box212=true := by decide +kernel
theorem InwardFinite129to256Cert212 : InwardFinite129to256Box212.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree212 InwardFinite129to256Pass212

def InwardFinite129to256Box214 : InwardFiniteBox := ⟨153,160,34902897112121344,279223176896970752,1152,12032⟩
def InwardFinite129to256Tree214 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitA 1568 (.splitQ 171136785840078848 (.splitQ 117093590311632896 .leaf .leaf) (.splitA 1344 .leaf .leaf)) (.splitQ 171136785840078848 .leaf .leaf)) (.splitQ 171136785840078848 (.splitA 2752 (.splitQ 117093590311632896 .leaf .leaf) .leaf) (.splitA 2752 .leaf .leaf))) (.splitA 6656 (.splitQ 171136785840078848 (.splitA 4864 (.splitQ 76561193665298432 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf)) (.splitA 4864 .leaf .leaf)) (.splitQ 103582791429521408 (.splitA 8448 .leaf .leaf) (.splitQ 171136785840078848 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitQ 225179981368524800 .leaf .leaf))))))
theorem InwardFinite129to256Pass214 : InwardFinite129to256Tree214.checkFold InwardFinite129to256Box214=true := by decide +kernel
theorem InwardFinite129to256Cert214 : InwardFinite129to256Box214.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree214 InwardFinite129to256Pass214

def InwardFinite129to256Box218 : InwardFiniteBox := ⟨153,156,279223176896970752,486388759756013568,1152,3648⟩
def InwardFinite129to256Tree218 : InwardFiniteTree := (.splitA 1984 (.splitA 1568 (.splitA 1344 .leaf (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 378302368699121664 .leaf (.splitA 1760 .leaf .leaf))) (.splitA 2752 (.splitA 2304 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 378302368699121664 .leaf .leaf)))
theorem InwardFinite129to256Pass218 : InwardFinite129to256Tree218.checkFold InwardFinite129to256Box218=true := by decide +kernel
theorem InwardFinite129to256Cert218 : InwardFinite129to256Box218.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree218 InwardFinite129to256Pass218

def InwardFinite129to256Box222 : InwardFiniteBox := ⟨153,154,486388759756013568,1585267068834414592,1152,2752⟩
def InwardFinite129to256Tree222 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 1760 (.splitA 1440 .leaf .leaf) (.splitA 2112 .leaf (.splitA 2432 .leaf .leaf))) (.splitA 1440 .leaf (.splitQ 792633534417207296 (.splitA 2240 (.splitA 1792 .leaf (.splitA 2048 .leaf .leaf)) (.splitA 2496 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 2240 (.splitA 1952 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitA 1664 .leaf (.splitQ 1044835113549955072 (.splitA 2368 (.splitA 2048 .leaf .leaf) .leaf) (.splitN 153 (.splitA 1824 .leaf (.splitQ 1224979098644774912 (.splitA 2432 .leaf .leaf) .leaf)) (.splitA 1824 .leaf (.splitQ 1224979098644774912 (.splitA 2432 .leaf .leaf) .leaf)))))))))
theorem InwardFinite129to256Pass222 : InwardFinite129to256Tree222.checkFold InwardFinite129to256Box222=true := by decide +kernel
theorem InwardFinite129to256Cert222 : InwardFinite129to256Box222.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree222 InwardFinite129to256Pass222

end SharpKL
