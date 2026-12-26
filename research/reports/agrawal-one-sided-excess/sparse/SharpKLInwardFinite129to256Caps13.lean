import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box472 : InwardFiniteBox := ⟨189,192,1801439850948198400,2305843009213693952,944,3520⟩
def InwardFinite129to256Tree472 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass472 : InwardFinite129to256Tree472.checkFold InwardFinite129to256Box472=true := by decide +kernel
theorem InwardFinite129to256Cert472 : InwardFinite129to256Box472.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree472 InwardFinite129to256Pass472

def InwardFinite129to256Box475 : InwardFiniteBox := ⟨185,192,486388759756013568,1116892707587883008,3520,5504⟩
def InwardFinite129to256Tree475 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitA 4224 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 4224 (.splitQ 936748722493063168 .leaf (.splitQ 1044835113549955072 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 4864 .leaf .leaf) (.splitA 4864 .leaf .leaf))))
theorem InwardFinite129to256Pass475 : InwardFinite129to256Tree475.checkFold InwardFinite129to256Box475=true := by decide +kernel
theorem InwardFinite129to256Cert475 : InwardFinite129to256Box475.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree475 InwardFinite129to256Pass475

def InwardFinite129to256Box476 : InwardFiniteBox := ⟨185,192,1116892707587883008,1585267068834414592,3520,5504⟩
def InwardFinite129to256Tree476 : InwardFiniteTree := (.splitA 4224 (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitQ 1224979098644774912 (.splitA 3840 .leaf .leaf) (.splitN 188 .leaf .leaf)) (.splitN 188 (.splitA 3840 .leaf .leaf) (.splitA 3840 .leaf .leaf))) (.splitN 188 (.splitA 3840 (.splitN 186 .leaf .leaf) (.splitN 186 .leaf .leaf)) (.splitA 3840 (.splitN 190 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)))) (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 4864 (.splitQ 1224979098644774912 .leaf .leaf) .leaf) (.splitA 4864 (.splitN 188 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf))) (.splitA 4864 (.splitN 188 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)) (.splitN 188 (.splitQ 1513209474796486656 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass476 : InwardFinite129to256Tree476.checkFold InwardFinite129to256Box476=true := by decide +kernel
theorem InwardFinite129to256Cert476 : InwardFinite129to256Box476.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree476 InwardFinite129to256Pass476

def InwardFinite129to256Box477 : InwardFiniteBox := ⟨185,192,1585267068834414592,2305843009213693952,3520,5504⟩
def InwardFinite129to256Tree477 : InwardFiniteTree := (.splitQ 1945555039024054272 (.splitQ 1801439850948198400 (.splitA 4224 (.splitN 188 (.splitQ 1729382256910270464 (.splitN 186 (.splitA 3840 .leaf .leaf) (.splitA 3840 .leaf .leaf)) .skip) (.splitN 190 (.splitQ 1729382256910270464 (.splitA 3840 .leaf .leaf) .skip) (.splitA 3840 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)))) (.splitN 188 (.splitQ 1729382256910270464 (.splitA 4864 (.splitN 186 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitQ 1657324662872342528 .leaf .leaf)) .skip) (.splitA 4864 (.splitQ 1729382256910270464 (.splitN 190 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitN 191 .skip .leaf)) (.splitQ 1729382256910270464 (.splitQ 1657324662872342528 .leaf .leaf) .leaf)))) .skip) .skip)
theorem InwardFinite129to256Pass477 : InwardFinite129to256Tree477.checkFold InwardFinite129to256Box477=true := by decide +kernel
theorem InwardFinite129to256Cert477 : InwardFinite129to256Box477.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree477 InwardFinite129to256Pass477

def InwardFinite129to256Box479 : InwardFiniteBox := ⟨177,192,16,327680,5504,12032⟩
def InwardFinite129to256Tree479 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass479 : InwardFinite129to256Tree479.checkFold InwardFinite129to256Box479=true := by decide +kernel
theorem InwardFinite129to256Cert479 : InwardFinite129to256Box479.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree479 InwardFinite129to256Pass479

def InwardFinite129to256Box481 : InwardFiniteBox := ⟨177,192,327680,1477743627730944,5504,12032⟩
def InwardFinite129to256Tree481 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass481 : InwardFinite129to256Tree481.checkFold InwardFinite129to256Box481=true := by decide +kernel
theorem InwardFinite129to256Cert481 : InwardFinite129to256Box481.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree481 InwardFinite129to256Pass481

def InwardFinite129to256Box483 : InwardFiniteBox := ⟨177,192,1477743627730944,378302368699121664,5504,12032⟩
def InwardFinite129to256Tree483 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitA 7808 .leaf .leaf) (.splitA 7808 .leaf (.splitQ 56294995342131200 .leaf .leaf))) (.splitQ 189151184349560832 (.splitA 7808 .leaf (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 7808 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf (.splitA 9728 .leaf .leaf)))))
theorem InwardFinite129to256Pass483 : InwardFinite129to256Tree483.checkFold InwardFinite129to256Box483=true := by decide +kernel
theorem InwardFinite129to256Cert483 : InwardFinite129to256Box483.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree483 InwardFinite129to256Pass483

def InwardFinite129to256Box486 : InwardFiniteBox := ⟨177,192,378302368699121664,1044835113549955072,5504,12032⟩
def InwardFinite129to256Tree486 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 7808 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 486388759756013568 (.splitA 9728 .leaf .leaf) (.splitA 9728 .leaf .leaf))) (.splitA 7808 (.splitQ 828662331436171264 (.splitQ 720575940379279360 .leaf (.splitA 6656 .leaf .leaf)) (.splitA 6656 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))) (.splitQ 828662331436171264 (.splitQ 720575940379279360 (.splitA 9728 .leaf .leaf) (.splitA 9728 .leaf .leaf)) (.splitA 9728 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)))))
theorem InwardFinite129to256Pass486 : InwardFinite129to256Tree486.checkFold InwardFinite129to256Box486=true := by decide +kernel
theorem InwardFinite129to256Cert486 : InwardFinite129to256Box486.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree486 InwardFinite129to256Pass486

def InwardFinite129to256Box488 : InwardFiniteBox := ⟨177,192,1044835113549955072,1513209474796486656,5504,7808⟩
def InwardFinite129to256Tree488 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 6656 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 6656 (.splitN 184 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitA 6656 (.splitN 184 (.splitA 6016 (.splitN 180 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitA 6016 .leaf .leaf)) (.splitN 184 (.splitQ 1441151880758558720 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass488 : InwardFinite129to256Tree488.checkFold InwardFinite129to256Box488=true := by decide +kernel
theorem InwardFinite129to256Cert488 : InwardFinite129to256Box488.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree488 InwardFinite129to256Pass488

def InwardFinite129to256Box489 : InwardFiniteBox := ⟨177,192,1044835113549955072,1513209474796486656,7808,12032⟩
def InwardFinite129to256Tree489 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 9728 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 9728 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitA 9728 (.splitA 8448 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitQ 1441151880758558720 .leaf .leaf)))
theorem InwardFinite129to256Pass489 : InwardFinite129to256Tree489.checkFold InwardFinite129to256Box489=true := by decide +kernel
theorem InwardFinite129to256Cert489 : InwardFinite129to256Box489.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree489 InwardFinite129to256Pass489

def InwardFinite129to256Box493 : InwardFiniteBox := ⟨177,184,1513209474796486656,1873497444986126336,5504,7808⟩
def InwardFinite129to256Tree493 : InwardFiniteTree := (.splitQ 1729382256910270464 (.splitA 6656 (.splitN 180 (.splitQ 1657324662872342528 (.splitA 6016 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)) .skip) (.splitQ 1657324662872342528 (.splitA 6016 .leaf .leaf) (.splitN 183 .skip .leaf))) (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 .leaf (.splitN 180 .leaf .leaf)) (.splitN 182 .skip .leaf))) .skip)
theorem InwardFinite129to256Pass493 : InwardFinite129to256Tree493.checkFold InwardFinite129to256Box493=true := by decide +kernel
theorem InwardFinite129to256Cert493 : InwardFinite129to256Box493.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree493 InwardFinite129to256Pass493

def InwardFinite129to256Box494 : InwardFiniteBox := ⟨185,192,1513209474796486656,1873497444986126336,5504,7808⟩
def InwardFinite129to256Tree494 : InwardFiniteTree := (.splitQ 1729382256910270464 (.splitA 6656 (.splitQ 1657324662872342528 (.splitA 6016 (.splitN 188 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitN 188 (.splitA 6016 .leaf .leaf) .leaf)) (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 .leaf .leaf) (.splitN 188 .leaf .leaf))) (.splitN 190 .skip (.splitQ 1801439850948198400 (.splitN 191 .skip (.splitA 6656 .leaf .leaf)) .skip)))
theorem InwardFinite129to256Pass494 : InwardFinite129to256Tree494.checkFold InwardFinite129to256Box494=true := by decide +kernel
theorem InwardFinite129to256Cert494 : InwardFinite129to256Box494.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree494 InwardFinite129to256Pass494

def InwardFinite129to256Box495 : InwardFiniteBox := ⟨177,192,1513209474796486656,1873497444986126336,7808,12032⟩
def InwardFinite129to256Tree495 : InwardFiniteTree := (.splitQ 1729382256910270464 (.splitA 9728 (.splitN 184 (.splitQ 1657324662872342528 (.splitA 8448 .leaf (.splitQ 1585267068834414592 .leaf .leaf)) (.splitN 182 .skip .leaf)) (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 .leaf .leaf) (.splitA 8448 .leaf .leaf))) (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 (.splitA 10752 .leaf .leaf) (.splitA 10752 .leaf .leaf)) (.splitN 180 .skip (.splitN 183 .skip .leaf)))) (.splitN 188 .skip (.splitQ 1801439850948198400 (.splitN 191 .skip (.splitA 9728 .leaf .leaf)) .skip)))
theorem InwardFinite129to256Pass495 : InwardFinite129to256Tree495.checkFold InwardFinite129to256Box495=true := by decide +kernel
theorem InwardFinite129to256Cert495 : InwardFinite129to256Box495.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree495 InwardFinite129to256Pass495

def InwardFinite129to256Box496 : InwardFiniteBox := ⟨177,192,1873497444986126336,2305843009213693952,5504,12032⟩
def InwardFinite129to256Tree496 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass496 : InwardFinite129to256Tree496.checkFold InwardFinite129to256Box496=true := by decide +kernel
theorem InwardFinite129to256Cert496 : InwardFinite129to256Box496.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree496 InwardFinite129to256Pass496

def InwardFinite129to256Box500 : InwardFiniteBox := ⟨193,208,16,2305843009213693952,0,51⟩
def InwardFinite129to256Tree500 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass500 : InwardFinite129to256Tree500.checkFold InwardFinite129to256Box500=true := by decide +kernel
theorem InwardFinite129to256Cert500 : InwardFinite129to256Box500.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree500 InwardFinite129to256Pass500

def InwardFinite129to256Box502 : InwardFiniteBox := ⟨193,208,16,2305843009213693952,51,200⟩
def InwardFinite129to256Tree502 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass502 : InwardFinite129to256Tree502.checkFold InwardFinite129to256Box502=true := by decide +kernel
theorem InwardFinite129to256Cert502 : InwardFinite129to256Box502.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree502 InwardFinite129to256Pass502

def InwardFinite129to256Box506 : InwardFiniteBox := ⟨193,200,16,2305843009213693952,200,424⟩
def InwardFinite129to256Tree506 : InwardFiniteTree := (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitQ 133143986176 .leaf (.splitQ 8521215115264 .leaf (.splitN 196 .leaf .leaf)))))
theorem InwardFinite129to256Pass506 : InwardFinite129to256Tree506.checkFold InwardFinite129to256Box506=true := by decide +kernel
theorem InwardFinite129to256Cert506 : InwardFinite129to256Box506.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree506 InwardFinite129to256Pass506

def InwardFinite129to256Box508 : InwardFiniteBox := ⟨193,200,16,327680,424,4032⟩
def InwardFinite129to256Tree508 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass508 : InwardFinite129to256Tree508.checkFold InwardFinite129to256Box508=true := by decide +kernel
theorem InwardFinite129to256Cert508 : InwardFinite129to256Box508.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree508 InwardFinite129to256Pass508

end SharpKL
