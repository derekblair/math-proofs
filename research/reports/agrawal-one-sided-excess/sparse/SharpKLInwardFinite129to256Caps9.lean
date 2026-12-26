import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box328 : InwardFiniteBox := ⟨169,176,520093696,133143986176,528,12032⟩
def InwardFinite129to256Tree328 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite129to256Pass328 : InwardFinite129to256Tree328.checkFold InwardFinite129to256Box328=true := by decide +kernel
theorem InwardFinite129to256Cert328 : InwardFinite129to256Box328.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree328 InwardFinite129to256Pass328

def InwardFinite129to256Box331 : InwardFiniteBox := ⟨169,176,133143986176,34902897112121344,528,1152⟩
def InwardFinite129to256Tree331 : InwardFiniteTree := (.splitA 800 (.splitQ 1618481116086272 .leaf .leaf) .leaf)
theorem InwardFinite129to256Pass331 : InwardFinite129to256Tree331.checkFold InwardFinite129to256Box331=true := by decide +kernel
theorem InwardFinite129to256Cert331 : InwardFinite129to256Box331.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree331 InwardFinite129to256Pass331

def InwardFinite129to256Box333 : InwardFiniteBox := ⟨169,172,34902897112121344,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree333 : InwardFiniteTree := (.splitQ 103582791429521408 (.splitA 800 .leaf .leaf) (.splitQ 1044835113549955072 (.splitQ 180143985094819840 (.splitA 800 .leaf .leaf) (.splitN 170 (.splitA 656 .leaf (.splitQ 270215977642229760 (.splitA 864 .leaf .leaf) (.splitQ 378302368699121664 (.splitA 976 .leaf .leaf) .leaf))) (.splitA 656 .leaf (.splitQ 270215977642229760 (.splitA 864 .leaf .leaf) (.splitQ 378302368699121664 (.splitA 976 .leaf .leaf) (.splitA 752 .leaf (.splitQ 486388759756013568 .leaf .leaf))))))) .leaf))
theorem InwardFinite129to256Pass333 : InwardFinite129to256Tree333.checkFold InwardFinite129to256Box333=true := by decide +kernel
theorem InwardFinite129to256Cert333 : InwardFinite129to256Box333.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree333 InwardFinite129to256Pass333

def InwardFinite129to256Box334 : InwardFiniteBox := ⟨173,176,34902897112121344,2305843009213693952,528,1152⟩
def InwardFinite129to256Tree334 : InwardFiniteTree := (.splitQ 103582791429521408 (.splitA 800 .leaf .leaf) (.splitQ 225179981368524800 (.splitA 800 .leaf (.splitA 944 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitN 174 (.splitA 656 .leaf (.splitQ 342273571680157696 (.splitA 864 .leaf .leaf) (.splitQ 936748722493063168 (.splitQ 432345564227567616 .leaf .leaf) .leaf))) (.splitA 656 .leaf (.splitQ 342273571680157696 (.splitA 864 .leaf .leaf) (.splitQ 468374361246531584 (.splitA 976 .leaf .leaf) .leaf)))) .leaf)))
theorem InwardFinite129to256Pass334 : InwardFinite129to256Tree334.checkFold InwardFinite129to256Box334=true := by decide +kernel
theorem InwardFinite129to256Cert334 : InwardFinite129to256Box334.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree334 InwardFinite129to256Pass334

def InwardFinite129to256Box336 : InwardFiniteBox := ⟨169,176,133143986176,34902897112121344,1152,12032⟩
def InwardFinite129to256Tree336 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitQ 1618481116086272 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitA 6656 (.splitQ 1618481116086272 .leaf (.splitQ 16325548649218048 .leaf .leaf)) (.splitQ 1618481116086272 .leaf (.splitQ 16325548649218048 .leaf .leaf))))
theorem InwardFinite129to256Pass336 : InwardFinite129to256Tree336.checkFold InwardFinite129to256Box336=true := by decide +kernel
theorem InwardFinite129to256Cert336 : InwardFinite129to256Box336.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree336 InwardFinite129to256Pass336

def InwardFinite129to256Box338 : InwardFiniteBox := ⟨169,176,34902897112121344,279223176896970752,1152,12032⟩
def InwardFinite129to256Tree338 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitA 1568 (.splitQ 171136785840078848 (.splitQ 117093590311632896 .leaf .leaf) (.splitA 1344 .leaf .leaf)) (.splitQ 171136785840078848 .leaf .leaf)) (.splitA 2752 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 .leaf .leaf))) (.splitA 6656 (.splitQ 171136785840078848 (.splitA 4864 (.splitQ 76561193665298432 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf)) (.splitA 4864 .leaf .leaf)) (.splitQ 103582791429521408 (.splitA 8448 .leaf .leaf) (.splitQ 171136785840078848 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitQ 225179981368524800 .leaf .leaf))))))
theorem InwardFinite129to256Pass338 : InwardFinite129to256Tree338.checkFold InwardFinite129to256Box338=true := by decide +kernel
theorem InwardFinite129to256Cert338 : InwardFinite129to256Box338.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree338 InwardFinite129to256Pass338

def InwardFinite129to256Box342 : InwardFiniteBox := ⟨169,172,279223176896970752,486388759756013568,1152,6656⟩
def InwardFinite129to256Tree342 : InwardFiniteTree := (.splitA 2816 (.splitA 1792 (.splitA 1472 (.splitA 1312 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 2176 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 4096 (.splitA 3456 .leaf .leaf) (.splitA 5376 (.splitQ 378302368699121664 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass342 : InwardFinite129to256Tree342.checkFold InwardFinite129to256Box342=true := by decide +kernel
theorem InwardFinite129to256Cert342 : InwardFinite129to256Box342.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree342 InwardFinite129to256Pass342

def InwardFinite129to256Box348 : InwardFiniteBox := ⟨169,172,486388759756013568,864691128455135232,1152,2368⟩
def InwardFinite129to256Tree348 : InwardFiniteTree := (.splitA 1664 (.splitA 1408 (.splitQ 612489549322387456 .leaf (.splitN 170 .leaf .leaf)) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) .leaf)) (.splitA 2048 (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf (.splitA 1856 .leaf .leaf)) (.splitA 1856 .leaf .leaf)) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 170 .leaf .leaf))))
theorem InwardFinite129to256Pass348 : InwardFinite129to256Tree348.checkFold InwardFinite129to256Box348=true := by decide +kernel
theorem InwardFinite129to256Cert348 : InwardFinite129to256Box348.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree348 InwardFinite129to256Pass348

def InwardFinite129to256Box349 : InwardFiniteBox := ⟨169,172,864691128455135232,1585267068834414592,1152,2368⟩
def InwardFinite129to256Tree349 : InwardFiniteTree := (.splitN 170 (.splitA 1408 .leaf (.splitQ 1116892707587883008 (.splitA 1984 (.splitA 1696 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitA 1984 .leaf (.splitQ 1297036692682702848 .leaf .leaf)))) (.splitA 1408 .leaf (.splitQ 1116892707587883008 (.splitA 1984 (.splitA 1696 .leaf (.splitQ 972777519512027136 .leaf .leaf)) (.splitQ 972777519512027136 .leaf .leaf)) (.splitA 1984 (.splitN 171 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 171 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass349 : InwardFinite129to256Tree349.checkFold InwardFinite129to256Box349=true := by decide +kernel
theorem InwardFinite129to256Cert349 : InwardFinite129to256Box349.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree349 InwardFinite129to256Pass349

def InwardFinite129to256Box351 : InwardFiniteBox := ⟨169,172,486388759756013568,1116892707587883008,2368,3136⟩
def InwardFinite129to256Tree351 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitQ 648518346341351424 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 2752 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf)) (.splitA 2752 (.splitN 170 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf)) (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite129to256Pass351 : InwardFinite129to256Tree351.checkFold InwardFinite129to256Box351=true := by decide +kernel
theorem InwardFinite129to256Cert351 : InwardFinite129to256Box351.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree351 InwardFinite129to256Pass351

def InwardFinite129to256Box352 : InwardFiniteBox := ⟨169,172,1116892707587883008,1585267068834414592,2368,3136⟩
def InwardFinite129to256Tree352 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 2752 (.splitN 170 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitN 170 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) (.splitN 170 (.splitA 2752 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 (.splitQ 1369094286720630784 .leaf .leaf) .leaf)) (.splitA 2752 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 (.splitQ 1369094286720630784 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass352 : InwardFinite129to256Tree352.checkFold InwardFinite129to256Box352=true := by decide +kernel
theorem InwardFinite129to256Cert352 : InwardFinite129to256Box352.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree352 InwardFinite129to256Pass352

def InwardFinite129to256Box353 : InwardFiniteBox := ⟨169,172,486388759756013568,1585267068834414592,3136,4096⟩
def InwardFinite129to256Tree353 : InwardFiniteTree := (.splitQ 1116892707587883008 (.splitQ 756604737398243328 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 936748722493063168 (.splitA 3584 .leaf .leaf) (.splitA 3584 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf)))) (.splitQ 1297036692682702848 (.splitA 3584 (.splitQ 1224979098644774912 (.splitN 170 .leaf .leaf) (.splitN 170 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 3584 (.splitQ 1441151880758558720 (.splitN 170 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitN 170 (.splitN 169 .leaf .leaf) (.splitN 171 .leaf .leaf))) (.splitQ 1441151880758558720 (.splitN 170 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitN 170 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf))))))
theorem InwardFinite129to256Pass353 : InwardFinite129to256Tree353.checkFold InwardFinite129to256Box353=true := by decide +kernel
theorem InwardFinite129to256Cert353 : InwardFinite129to256Box353.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree353 InwardFinite129to256Pass353

def InwardFinite129to256Box355 : InwardFiniteBox := ⟨169,172,486388759756013568,1116892707587883008,4096,6656⟩
def InwardFinite129to256Tree355 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitA 5376 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 5376 (.splitQ 936748722493063168 (.splitA 4736 .leaf .leaf) (.splitA 4736 (.splitQ 1044835113549955072 .leaf .leaf) .leaf)) (.splitQ 936748722493063168 .leaf (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite129to256Pass355 : InwardFinite129to256Tree355.checkFold InwardFinite129to256Box355=true := by decide +kernel
theorem InwardFinite129to256Cert355 : InwardFinite129to256Box355.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree355 InwardFinite129to256Pass355

def InwardFinite129to256Box356 : InwardFiniteBox := ⟨169,172,1116892707587883008,1585267068834414592,4096,6656⟩
def InwardFinite129to256Tree356 : InwardFiniteTree := (.splitA 5376 (.splitQ 1297036692682702848 (.splitA 4736 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 4736 (.splitN 170 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitA 4736 (.splitN 170 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)) (.splitN 170 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf))))) (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitQ 1224979098644774912 .leaf .leaf) (.splitA 6016 (.splitQ 1369094286720630784 .leaf .leaf) .leaf)) (.splitA 6016 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf))))
theorem InwardFinite129to256Pass356 : InwardFinite129to256Tree356.checkFold InwardFinite129to256Box356=true := by decide +kernel
theorem InwardFinite129to256Cert356 : InwardFinite129to256Box356.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree356 InwardFinite129to256Pass356

def InwardFinite129to256Box357 : InwardFiniteBox := ⟨169,172,1585267068834414592,2305843009213693952,1152,6656⟩
def InwardFinite129to256Tree357 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass357 : InwardFinite129to256Tree357.checkFold InwardFinite129to256Box357=true := by decide +kernel
theorem InwardFinite129to256Cert357 : InwardFinite129to256Box357.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree357 InwardFinite129to256Pass357

def InwardFinite129to256Box359 : InwardFiniteBox := ⟨173,176,279223176896970752,486388759756013568,1152,6656⟩
def InwardFinite129to256Tree359 : InwardFiniteTree := (.splitA 2816 (.splitA 1792 (.splitA 1472 (.splitA 1312 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 2176 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 4096 (.splitA 3456 .leaf .leaf) (.splitA 5376 (.splitQ 378302368699121664 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass359 : InwardFinite129to256Tree359.checkFold InwardFinite129to256Box359=true := by decide +kernel
theorem InwardFinite129to256Cert359 : InwardFinite129to256Box359.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree359 InwardFinite129to256Pass359

def InwardFinite129to256Box362 : InwardFiniteBox := ⟨173,176,486388759756013568,720575940379279360,1152,4096⟩
def InwardFinite129to256Tree362 : InwardFiniteTree := (.splitA 2176 (.splitA 1632 (.splitA 1376 (.splitN 174 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 1856 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitA 3136 (.splitA 2624 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitQ 612489549322387456 .leaf .leaf)))
theorem InwardFinite129to256Pass362 : InwardFinite129to256Tree362.checkFold InwardFinite129to256Box362=true := by decide +kernel
theorem InwardFinite129to256Cert362 : InwardFinite129to256Box362.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree362 InwardFinite129to256Pass362

def InwardFinite129to256Box367 : InwardFiniteBox := ⟨173,176,720575940379279360,900719925474099200,1152,2368⟩
def InwardFinite129to256Tree367 : InwardFiniteTree := (.splitA 1664 (.splitA 1408 .leaf (.splitN 174 .leaf .leaf)) (.splitA 2048 (.splitA 1856 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)))
theorem InwardFinite129to256Pass367 : InwardFinite129to256Tree367.checkFold InwardFinite129to256Box367=true := by decide +kernel
theorem InwardFinite129to256Cert367 : InwardFinite129to256Box367.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree367 InwardFinite129to256Pass367

end SharpKL
