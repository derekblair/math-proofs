import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box257 : InwardFiniteBox := ⟨153,160,1152921504606846976,1441151880758558720,6656,12032⟩
def InwardFinite129to256Tree257 : InwardFiniteTree := (.splitA 8448 (.splitQ 1297036692682702848 (.splitA 7424 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 7424 (.splitN 156 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitN 156 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)))) (.splitQ 1297036692682702848 (.splitA 10240 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 10240 (.splitQ 1369094286720630784 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf .leaf))))
theorem InwardFinite129to256Pass257 : InwardFinite129to256Tree257.checkFold InwardFinite129to256Box257=true := by decide +kernel
theorem InwardFinite129to256Cert257 : InwardFinite129to256Box257.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree257 InwardFinite129to256Pass257

def InwardFinite129to256Box258 : InwardFiniteBox := ⟨153,160,1441151880758558720,1801439850948198400,6656,12032⟩
def InwardFinite129to256Tree258 : InwardFiniteTree := (.splitQ 1513209474796486656 (.splitN 158 .skip (.splitN 159 .skip (.splitA 8448 .leaf (.splitA 10240 .leaf .leaf)))) .skip)
theorem InwardFinite129to256Pass258 : InwardFinite129to256Tree258.checkFold InwardFinite129to256Box258=true := by decide +kernel
theorem InwardFinite129to256Cert258 : InwardFinite129to256Box258.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree258 InwardFinite129to256Pass258

def InwardFinite129to256Box259 : InwardFiniteBox := ⟨153,160,1801439850948198400,2305843009213693952,3648,12032⟩
def InwardFinite129to256Tree259 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass259 : InwardFinite129to256Tree259.checkFold InwardFinite129to256Box259=true := by decide +kernel
theorem InwardFinite129to256Cert259 : InwardFinite129to256Box259.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree259 InwardFinite129to256Pass259

def InwardFinite129to256Box262 : InwardFiniteBox := ⟨161,176,16,2305843009213693952,0,51⟩
def InwardFinite129to256Tree262 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass262 : InwardFinite129to256Tree262.checkFold InwardFinite129to256Box262=true := by decide +kernel
theorem InwardFinite129to256Cert262 : InwardFinite129to256Box262.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree262 InwardFinite129to256Pass262

def InwardFinite129to256Box264 : InwardFiniteBox := ⟨161,176,16,2305843009213693952,51,200⟩
def InwardFinite129to256Tree264 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass264 : InwardFinite129to256Tree264.checkFold InwardFinite129to256Box264=true := by decide +kernel
theorem InwardFinite129to256Cert264 : InwardFinite129to256Box264.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree264 InwardFinite129to256Pass264

def InwardFinite129to256Box266 : InwardFiniteBox := ⟨161,176,16,2305843009213693952,200,528⟩
def InwardFinite129to256Tree266 : InwardFiniteTree := (.splitN 168 (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitQ 133143986176 .leaf (.splitN 164 (.splitQ 545357767376896 .leaf .leaf) (.splitQ 545357767376896 .leaf .leaf))))) (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitQ 133143986176 .leaf (.splitN 172 (.splitQ 545357767376896 .leaf .leaf) (.splitQ 545357767376896 .leaf .leaf))))))
theorem InwardFinite129to256Pass266 : InwardFinite129to256Tree266.checkFold InwardFinite129to256Box266=true := by decide +kernel
theorem InwardFinite129to256Cert266 : InwardFinite129to256Box266.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree266 InwardFinite129to256Pass266

def InwardFinite129to256Box268 : InwardFiniteBox := ⟨161,176,16,327680,528,12032⟩
def InwardFinite129to256Tree268 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass268 : InwardFinite129to256Tree268.checkFold InwardFinite129to256Box268=true := by decide +kernel
theorem InwardFinite129to256Cert268 : InwardFinite129to256Box268.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree268 InwardFinite129to256Pass268

def InwardFinite129to256Box270 : InwardFiniteBox := ⟨161,176,327680,520093696,528,12032⟩
def InwardFinite129to256Tree270 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass270 : InwardFinite129to256Tree270.checkFold InwardFinite129to256Box270=true := by decide +kernel
theorem InwardFinite129to256Cert270 : InwardFinite129to256Box270.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree270 InwardFinite129to256Pass270

def InwardFinite129to256Box273 : InwardFiniteBox := ⟨161,168,520093696,133143986176,528,12032⟩
def InwardFinite129to256Tree273 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass273 : InwardFinite129to256Tree273.checkFold InwardFinite129to256Box273=true := by decide +kernel
theorem InwardFinite129to256Cert273 : InwardFinite129to256Box273.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree273 InwardFinite129to256Pass273

def InwardFinite129to256Box276 : InwardFiniteBox := ⟨161,168,133143986176,34902897112121344,528,1152⟩
def InwardFinite129to256Tree276 : InwardFiniteTree := (.splitA 800 (.splitQ 1618481116086272 .leaf .leaf) .leaf)
theorem InwardFinite129to256Pass276 : InwardFinite129to256Tree276.checkFold InwardFinite129to256Box276=true := by decide +kernel
theorem InwardFinite129to256Cert276 : InwardFinite129to256Box276.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree276 InwardFinite129to256Pass276

def InwardFinite129to256Box278 : InwardFiniteBox := ⟨161,164,34902897112121344,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree278 : InwardFiniteTree := (.splitQ 103582791429521408 (.splitA 800 .leaf .leaf) (.splitQ 1044835113549955072 (.splitQ 180143985094819840 (.splitA 800 .leaf .leaf) (.splitN 162 (.splitA 656 .leaf (.splitQ 270215977642229760 (.splitA 864 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 656 .leaf (.splitQ 270215977642229760 (.splitA 864 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))))) .leaf))
theorem InwardFinite129to256Pass278 : InwardFinite129to256Tree278.checkFold InwardFinite129to256Box278=true := by decide +kernel
theorem InwardFinite129to256Cert278 : InwardFinite129to256Box278.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree278 InwardFinite129to256Pass278

def InwardFinite129to256Box279 : InwardFiniteBox := ⟨165,168,34902897112121344,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree279 : InwardFiniteTree := (.splitQ 103582791429521408 (.splitA 800 .leaf .leaf) (.splitQ 1044835113549955072 (.splitQ 180143985094819840 (.splitA 800 .leaf .leaf) (.splitN 166 (.splitA 656 .leaf (.splitQ 270215977642229760 (.splitA 864 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 656 .leaf (.splitQ 270215977642229760 (.splitA 864 .leaf .leaf) (.splitQ 378302368699121664 (.splitA 976 .leaf .leaf) .leaf))))) .leaf))
theorem InwardFinite129to256Pass279 : InwardFinite129to256Tree279.checkFold InwardFinite129to256Box279=true := by decide +kernel
theorem InwardFinite129to256Cert279 : InwardFinite129to256Box279.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree279 InwardFinite129to256Pass279

def InwardFinite129to256Box281 : InwardFiniteBox := ⟨161,168,133143986176,34902897112121344,1152,12032⟩
def InwardFinite129to256Tree281 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitQ 1618481116086272 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitA 6656 (.splitQ 1618481116086272 .leaf (.splitQ 16325548649218048 .leaf .leaf)) (.splitQ 1618481116086272 .leaf (.splitQ 16325548649218048 .leaf .leaf))))
theorem InwardFinite129to256Pass281 : InwardFinite129to256Tree281.checkFold InwardFinite129to256Box281=true := by decide +kernel
theorem InwardFinite129to256Cert281 : InwardFinite129to256Box281.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree281 InwardFinite129to256Pass281

def InwardFinite129to256Box283 : InwardFiniteBox := ⟨161,168,34902897112121344,279223176896970752,1152,12032⟩
def InwardFinite129to256Tree283 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitA 1568 (.splitQ 171136785840078848 (.splitQ 117093590311632896 .leaf .leaf) (.splitA 1344 .leaf .leaf)) (.splitQ 171136785840078848 .leaf .leaf)) (.splitQ 171136785840078848 (.splitA 2752 (.splitQ 117093590311632896 .leaf .leaf) .leaf) (.splitA 2752 .leaf .leaf))) (.splitA 6656 (.splitQ 171136785840078848 (.splitA 4864 (.splitQ 76561193665298432 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf)) (.splitA 4864 .leaf .leaf)) (.splitQ 103582791429521408 (.splitA 8448 .leaf .leaf) (.splitQ 171136785840078848 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitQ 225179981368524800 .leaf .leaf))))))
theorem InwardFinite129to256Pass283 : InwardFinite129to256Tree283.checkFold InwardFinite129to256Box283=true := by decide +kernel
theorem InwardFinite129to256Cert283 : InwardFinite129to256Box283.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree283 InwardFinite129to256Pass283

def InwardFinite129to256Box287 : InwardFiniteBox := ⟨161,164,279223176896970752,486388759756013568,1152,6656⟩
def InwardFinite129to256Tree287 : InwardFiniteTree := (.splitA 2816 (.splitA 1792 (.splitA 1472 (.splitA 1312 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 2176 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 4096 (.splitA 3456 .leaf .leaf) (.splitA 5376 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))))
theorem InwardFinite129to256Pass287 : InwardFinite129to256Tree287.checkFold InwardFinite129to256Box287=true := by decide +kernel
theorem InwardFinite129to256Cert287 : InwardFinite129to256Box287.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree287 InwardFinite129to256Pass287

def InwardFinite129to256Box293 : InwardFiniteBox := ⟨161,162,486388759756013568,1585267068834414592,1152,2368⟩
def InwardFinite129to256Tree293 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 1664 (.splitA 1408 .leaf .leaf) (.splitA 2048 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 1664 (.splitA 1408 .leaf .leaf) (.splitA 2048 (.splitA 1856 .leaf .leaf) .leaf)) (.splitA 1408 .leaf (.splitQ 936748722493063168 (.splitA 1984 (.splitA 1696 .leaf .leaf) .leaf) (.splitQ 1044835113549955072 (.splitA 1984 .leaf .leaf) (.splitN 161 (.splitA 1600 .leaf (.splitQ 1224979098644774912 (.splitA 2048 .leaf .leaf) .leaf)) (.splitA 1600 .leaf (.splitQ 1224979098644774912 (.splitA 2048 .leaf .leaf) .leaf))))))))
theorem InwardFinite129to256Pass293 : InwardFinite129to256Tree293.checkFold InwardFinite129to256Box293=true := by decide +kernel
theorem InwardFinite129to256Cert293 : InwardFinite129to256Box293.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree293 InwardFinite129to256Pass293

def InwardFinite129to256Box294 : InwardFiniteBox := ⟨163,164,486388759756013568,1585267068834414592,1152,2368⟩
def InwardFinite129to256Tree294 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 1664 (.splitA 1408 .leaf .leaf) (.splitA 1920 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 1664 (.splitA 1408 .leaf .leaf) (.splitA 2048 (.splitA 1856 .leaf .leaf) .leaf)) (.splitA 1408 .leaf (.splitQ 936748722493063168 (.splitA 1984 (.splitA 1696 .leaf .leaf) .leaf) (.splitQ 1044835113549955072 (.splitA 1984 .leaf .leaf) (.splitN 163 (.splitA 1600 .leaf (.splitQ 1224979098644774912 (.splitA 2048 .leaf .leaf) .leaf)) (.splitA 1600 .leaf (.splitQ 1224979098644774912 (.splitA 2048 .leaf .leaf) .leaf))))))))
theorem InwardFinite129to256Pass294 : InwardFinite129to256Tree294.checkFold InwardFinite129to256Box294=true := by decide +kernel
theorem InwardFinite129to256Cert294 : InwardFinite129to256Box294.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree294 InwardFinite129to256Pass294

def InwardFinite129to256Box295 : InwardFiniteBox := ⟨161,164,486388759756013568,1585267068834414592,2368,3136⟩
def InwardFinite129to256Tree295 : InwardFiniteTree := (.splitQ 864691128455135232 (.splitQ 720575940379279360 (.splitQ 612489549322387456 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitA 2752 (.splitA 2560 .leaf .leaf) .leaf)) (.splitQ 1116892707587883008 (.splitA 2752 (.splitN 162 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitQ 972777519512027136 .leaf (.splitN 162 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitA 2752 (.splitN 162 (.splitN 161 .leaf .leaf) (.splitN 163 .leaf .leaf)) (.splitN 162 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) (.splitQ 1513209474796486656 (.splitN 162 (.splitA 2752 .leaf (.splitN 161 .leaf .leaf)) (.splitA 2752 (.splitN 163 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf))) .skip))))
theorem InwardFinite129to256Pass295 : InwardFinite129to256Tree295.checkFold InwardFinite129to256Box295=true := by decide +kernel
theorem InwardFinite129to256Cert295 : InwardFinite129to256Box295.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree295 InwardFinite129to256Pass295

end SharpKL
