import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box582 : InwardFiniteBox := ⟨201,204,1441151880758558720,1945555039024054272,2752,4032⟩
def InwardFinite129to256Tree582 : InwardFiniteTree := (.splitA 3392 (.splitQ 1657324662872342528 (.splitA 3072 (.splitN 202 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitQ 1585267068834414592 (.splitN 202 .leaf .leaf) .leaf)) (.splitQ 1873497444986126336 (.splitN 202 (.splitA 3072 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitA 3072 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf))) .skip)) (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 (.splitA 3712 .leaf .leaf) (.splitA 3712 .leaf .leaf)) (.splitQ 1873497444986126336 (.splitN 202 (.splitA 3712 (.splitQ 1801439850948198400 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf)) (.splitA 3712 (.splitQ 1801439850948198400 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf))) .skip)))
theorem InwardFinite129to256Pass582 : InwardFinite129to256Tree582.checkFold InwardFinite129to256Box582=true := by decide +kernel
theorem InwardFinite129to256Cert582 : InwardFinite129to256Box582.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree582 InwardFinite129to256Pass582

def InwardFinite129to256Box583 : InwardFiniteBox := ⟨201,204,1945555039024054272,2305843009213693952,2752,4032⟩
def InwardFinite129to256Tree583 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass583 : InwardFinite129to256Tree583.checkFold InwardFinite129to256Box583=true := by decide +kernel
theorem InwardFinite129to256Cert583 : InwardFinite129to256Box583.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree583 InwardFinite129to256Pass583

def InwardFinite129to256Box586 : InwardFiniteBox := ⟨205,208,486388759756013568,2305843009213693952,752,992⟩
def InwardFinite129to256Tree586 : InwardFiniteTree := (.splitQ 720575940379279360 .leaf .leaf)
theorem InwardFinite129to256Pass586 : InwardFinite129to256Tree586.checkFold InwardFinite129to256Box586=true := by decide +kernel
theorem InwardFinite129to256Cert586 : InwardFinite129to256Box586.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree586 InwardFinite129to256Pass586

def InwardFinite129to256Box588 : InwardFiniteBox := ⟨205,208,486388759756013568,720575940379279360,992,2752⟩
def InwardFinite129to256Tree588 : InwardFiniteTree := (.splitA 1664 (.splitA 1312 (.splitA 1120 .leaf .leaf) (.splitA 1472 .leaf .leaf)) (.splitA 2016 .leaf (.splitA 2368 .leaf .leaf)))
theorem InwardFinite129to256Pass588 : InwardFinite129to256Tree588.checkFold InwardFinite129to256Box588=true := by decide +kernel
theorem InwardFinite129to256Cert588 : InwardFinite129to256Box588.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree588 InwardFinite129to256Pass588

def InwardFinite129to256Box590 : InwardFiniteBox := ⟨205,208,720575940379279360,972777519512027136,992,2752⟩
def InwardFinite129to256Tree590 : InwardFiniteTree := (.splitA 1664 (.splitA 1312 (.splitN 206 .leaf .leaf) (.splitA 1472 .leaf (.splitQ 828662331436171264 .leaf .leaf))) (.splitA 2016 (.splitA 1824 .leaf .leaf) (.splitA 2368 (.splitQ 828662331436171264 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass590 : InwardFinite129to256Tree590.checkFold InwardFinite129to256Box590=true := by decide +kernel
theorem InwardFinite129to256Cert590 : InwardFinite129to256Box590.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree590 InwardFinite129to256Pass590

def InwardFinite129to256Box592 : InwardFiniteBox := ⟨205,208,972777519512027136,2305843009213693952,992,1312⟩
def InwardFinite129to256Tree592 : InwardFiniteTree := (.splitN 206 .leaf (.splitQ 1152921504606846976 .leaf .leaf))
theorem InwardFinite129to256Pass592 : InwardFinite129to256Tree592.checkFold InwardFinite129to256Box592=true := by decide +kernel
theorem InwardFinite129to256Cert592 : InwardFinite129to256Box592.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree592 InwardFinite129to256Pass592

def InwardFinite129to256Box594 : InwardFiniteBox := ⟨205,208,972777519512027136,1152921504606846976,1312,2752⟩
def InwardFinite129to256Tree594 : InwardFiniteTree := (.splitA 1856 (.splitA 1568 (.splitN 206 .leaf .leaf) (.splitN 206 .leaf .leaf)) (.splitA 2176 (.splitA 1984 .leaf .leaf) (.splitA 2432 .leaf .leaf)))
theorem InwardFinite129to256Pass594 : InwardFinite129to256Tree594.checkFold InwardFinite129to256Box594=true := by decide +kernel
theorem InwardFinite129to256Cert594 : InwardFinite129to256Box594.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree594 InwardFinite129to256Pass594

def InwardFinite129to256Box597 : InwardFiniteBox := ⟨205,208,1152921504606846976,2017612633061982208,1312,2176⟩
def InwardFinite129to256Tree597 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitA 1696 (.splitN 206 .leaf (.splitA 1504 .leaf .leaf)) (.splitA 1888 (.splitN 206 .leaf .leaf) (.splitN 206 .leaf .leaf))) (.splitN 206 (.splitA 1888 (.splitQ 1513209474796486656 (.splitA 1600 .leaf .leaf) (.splitQ 1873497444986126336 (.splitA 1728 .leaf .leaf) .skip)) (.splitQ 1657324662872342528 (.splitQ 1513209474796486656 .leaf .leaf) .leaf)) (.splitA 1888 (.splitQ 1513209474796486656 (.splitA 1600 .leaf .leaf) (.splitN 207 .leaf .leaf)) (.splitQ 1657324662872342528 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf)))))
theorem InwardFinite129to256Pass597 : InwardFinite129to256Tree597.checkFold InwardFinite129to256Box597=true := by decide +kernel
theorem InwardFinite129to256Cert597 : InwardFinite129to256Box597.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree597 InwardFinite129to256Pass597

def InwardFinite129to256Box598 : InwardFiniteBox := ⟨205,208,1152921504606846976,2017612633061982208,2176,2752⟩
def InwardFinite129to256Tree598 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitQ 1369094286720630784 (.splitA 2432 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf)) (.splitA 2432 (.splitN 206 .leaf .leaf) (.splitN 206 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)))) (.splitN 206 (.splitQ 1873497444986126336 (.splitQ 1729382256910270464 (.splitA 2432 .leaf .leaf) (.splitA 2432 .leaf .leaf)) .skip) (.splitQ 1801439850948198400 (.splitA 2432 .leaf (.splitQ 1729382256910270464 .leaf .leaf)) (.splitQ 1945555039024054272 (.splitA 2432 .leaf .leaf) .skip))))
theorem InwardFinite129to256Pass598 : InwardFinite129to256Tree598.checkFold InwardFinite129to256Box598=true := by decide +kernel
theorem InwardFinite129to256Cert598 : InwardFinite129to256Box598.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree598 InwardFinite129to256Pass598

def InwardFinite129to256Box599 : InwardFiniteBox := ⟨205,208,2017612633061982208,2305843009213693952,1312,2752⟩
def InwardFinite129to256Tree599 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass599 : InwardFinite129to256Tree599.checkFold InwardFinite129to256Box599=true := by decide +kernel
theorem InwardFinite129to256Cert599 : InwardFinite129to256Box599.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree599 InwardFinite129to256Pass599

def InwardFinite129to256Box601 : InwardFiniteBox := ⟨205,208,486388759756013568,1044835113549955072,2752,4032⟩
def InwardFinite129to256Tree601 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 3392 .leaf .leaf) (.splitA 3392 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf)))
theorem InwardFinite129to256Pass601 : InwardFinite129to256Tree601.checkFold InwardFinite129to256Box601=true := by decide +kernel
theorem InwardFinite129to256Cert601 : InwardFinite129to256Box601.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree601 InwardFinite129to256Pass601

def InwardFinite129to256Box604 : InwardFiniteBox := ⟨205,208,1044835113549955072,1441151880758558720,2752,4032⟩
def InwardFinite129to256Tree604 : InwardFiniteTree := (.splitA 3392 (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf (.splitA 3072 .leaf .leaf)) (.splitA 3072 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass604 : InwardFinite129to256Tree604.checkFold InwardFinite129to256Box604=true := by decide +kernel
theorem InwardFinite129to256Cert604 : InwardFinite129to256Box604.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree604 InwardFinite129to256Pass604

def InwardFinite129to256Box605 : InwardFiniteBox := ⟨205,208,1441151880758558720,1945555039024054272,2752,4032⟩
def InwardFinite129to256Tree605 : InwardFiniteTree := (.splitA 3392 (.splitQ 1657324662872342528 (.splitA 3072 (.splitQ 1585267068834414592 (.splitN 206 .leaf .leaf) .leaf) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitN 206 (.splitQ 1873497444986126336 (.splitA 3072 (.splitQ 1801439850948198400 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf)) .skip) (.splitQ 1801439850948198400 (.splitA 3072 .leaf .leaf) (.splitA 3072 .leaf .leaf)))) (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 (.splitA 3712 .leaf .leaf) .leaf) (.splitQ 1801439850948198400 (.splitA 3712 (.splitN 206 .leaf .leaf) (.splitN 206 .leaf .leaf)) (.splitN 206 (.splitQ 1873497444986126336 .leaf .skip) (.splitA 3712 .leaf .leaf)))))
theorem InwardFinite129to256Pass605 : InwardFinite129to256Tree605.checkFold InwardFinite129to256Box605=true := by decide +kernel
theorem InwardFinite129to256Cert605 : InwardFinite129to256Box605.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree605 InwardFinite129to256Pass605

def InwardFinite129to256Box606 : InwardFiniteBox := ⟨205,208,1945555039024054272,2305843009213693952,2752,4032⟩
def InwardFinite129to256Tree606 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass606 : InwardFinite129to256Tree606.checkFold InwardFinite129to256Box606=true := by decide +kernel
theorem InwardFinite129to256Cert606 : InwardFinite129to256Box606.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree606 InwardFinite129to256Pass606

def InwardFinite129to256Box609 : InwardFiniteBox := ⟨193,208,16,327680,4032,7040⟩
def InwardFinite129to256Tree609 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass609 : InwardFinite129to256Tree609.checkFold InwardFinite129to256Box609=true := by decide +kernel
theorem InwardFinite129to256Cert609 : InwardFinite129to256Box609.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree609 InwardFinite129to256Pass609

def InwardFinite129to256Box611 : InwardFiniteBox := ⟨193,208,327680,1477743627730944,4032,7040⟩
def InwardFinite129to256Tree611 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass611 : InwardFinite129to256Tree611.checkFold InwardFinite129to256Box611=true := by decide +kernel
theorem InwardFinite129to256Cert611 : InwardFinite129to256Box611.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree611 InwardFinite129to256Pass611

def InwardFinite129to256Box613 : InwardFiniteBox := ⟨193,208,1477743627730944,378302368699121664,4032,7040⟩
def InwardFinite129to256Tree613 : InwardFiniteTree := (.splitQ 94575592174780416 (.splitQ 32651097298436096 .leaf .leaf) (.splitQ 189151184349560832 (.splitA 5504 .leaf .leaf) (.splitA 5504 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf))))
theorem InwardFinite129to256Pass613 : InwardFinite129to256Tree613.checkFold InwardFinite129to256Box613=true := by decide +kernel
theorem InwardFinite129to256Cert613 : InwardFinite129to256Box613.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree613 InwardFinite129to256Pass613

def InwardFinite129to256Box616 : InwardFiniteBox := ⟨193,208,378302368699121664,1044835113549955072,4032,7040⟩
def InwardFinite129to256Tree616 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 5504 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 486388759756013568 .leaf .leaf)) (.splitA 5504 (.splitQ 828662331436171264 (.splitA 4736 .leaf .leaf) (.splitA 4736 (.splitQ 936748722493063168 .leaf .leaf) .leaf)) (.splitQ 828662331436171264 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))))
theorem InwardFinite129to256Pass616 : InwardFinite129to256Tree616.checkFold InwardFinite129to256Box616=true := by decide +kernel
theorem InwardFinite129to256Cert616 : InwardFinite129to256Box616.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree616 InwardFinite129to256Pass616

end SharpKL
