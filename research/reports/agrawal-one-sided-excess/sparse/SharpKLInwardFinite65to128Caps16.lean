import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box579 : InwardFiniteBox := ⟨121,128,402653184,94489280512,424,4032⟩
def InwardFinite65to128Tree579 : InwardFiniteTree := (.splitA 1344 .leaf .leaf)
theorem InwardFinite65to128Pass579 : InwardFinite65to128Tree579.checkFold InwardFinite65to128Box579=true := by decide +kernel
theorem InwardFinite65to128Cert579 : InwardFinite65to128Box579.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree579 InwardFinite65to128Pass579

def InwardFinite65to128Box581 : InwardFiniteBox := ⟨121,128,94489280512,1152921504606846976,424,752⟩
def InwardFinite65to128Tree581 : InwardFiniteTree := (.splitQ 5497558138880 .leaf (.splitQ 2533274790395904 .leaf (.splitN 124 .leaf .leaf)))
theorem InwardFinite65to128Pass581 : InwardFinite65to128Tree581.checkFold InwardFinite65to128Box581=true := by decide +kernel
theorem InwardFinite65to128Cert581 : InwardFinite65to128Box581.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree581 InwardFinite65to128Pass581

def InwardFinite65to128Box583 : InwardFiniteBox := ⟨121,128,94489280512,19140298416324608,752,4032⟩
def InwardFinite65to128Tree583 : InwardFiniteTree := (.splitA 1760 (.splitA 1120 (.splitQ 914793674309632 .leaf .leaf) .leaf) (.splitA 2752 .leaf .leaf))
theorem InwardFinite65to128Pass583 : InwardFinite65to128Tree583.checkFold InwardFinite65to128Box583=true := by decide +kernel
theorem InwardFinite65to128Cert583 : InwardFinite65to128Box583.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree583 InwardFinite65to128Pass583

def InwardFinite65to128Box586 : InwardFiniteBox := ⟨121,124,19140298416324608,1152921504606846976,752,1120⟩
def InwardFinite65to128Tree586 : InwardFiniteTree := (.splitQ 144115188075855872 (.splitA 992 .leaf .leaf) .leaf)
theorem InwardFinite65to128Pass586 : InwardFinite65to128Tree586.checkFold InwardFinite65to128Box586=true := by decide +kernel
theorem InwardFinite65to128Cert586 : InwardFinite65to128Box586.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree586 InwardFinite65to128Pass586

def InwardFinite65to128Box588 : InwardFiniteBox := ⟨121,124,19140298416324608,144115188075855872,1120,4032⟩
def InwardFinite65to128Tree588 : InwardFiniteTree := (.splitA 2112 (.splitA 1600 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 .leaf .leaf)) (.splitA 3072 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 .leaf .leaf)))
theorem InwardFinite65to128Pass588 : InwardFinite65to128Tree588.checkFold InwardFinite65to128Box588=true := by decide +kernel
theorem InwardFinite65to128Cert588 : InwardFinite65to128Box588.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree588 InwardFinite65to128Pass588

def InwardFinite65to128Box590 : InwardFiniteBox := ⟨121,124,144115188075855872,252201579132747776,1120,4032⟩
def InwardFinite65to128Tree590 : InwardFiniteTree := (.splitA 2112 (.splitA 1600 (.splitA 1344 .leaf .leaf) (.splitA 1824 .leaf .leaf)) (.splitA 3072 (.splitA 2560 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass590 : InwardFinite65to128Tree590.checkFold InwardFinite65to128Box590=true := by decide +kernel
theorem InwardFinite65to128Cert590 : InwardFinite65to128Box590.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree590 InwardFinite65to128Pass590

def InwardFinite65to128Box592 : InwardFiniteBox := ⟨121,124,252201579132747776,1152921504606846976,1120,1600⟩
def InwardFinite65to128Tree592 : InwardFiniteTree := (.splitN 122 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))
theorem InwardFinite65to128Pass592 : InwardFinite65to128Tree592.checkFold InwardFinite65to128Box592=true := by decide +kernel
theorem InwardFinite65to128Cert592 : InwardFinite65to128Box592.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree592 InwardFinite65to128Pass592

def InwardFinite65to128Box594 : InwardFiniteBox := ⟨121,124,252201579132747776,540431955284459520,1600,4032⟩
def InwardFinite65to128Tree594 : InwardFiniteTree := (.splitA 2560 (.splitA 2176 (.splitQ 378302368699121664 (.splitA 1856 .leaf (.splitQ 324259173170675712 .leaf .leaf)) (.splitN 122 (.splitA 1856 .leaf .leaf) (.splitA 1856 .leaf .leaf))) (.splitQ 378302368699121664 .leaf (.splitN 122 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)))) (.splitA 3264 (.splitQ 378302368699121664 (.splitA 2880 .leaf .leaf) (.splitA 2880 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 486388759756013568 .leaf .leaf))) (.splitQ 378302368699121664 .leaf (.splitQ 486388759756013568 (.splitA 3648 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass594 : InwardFinite65to128Tree594.checkFold InwardFinite65to128Box594=true := by decide +kernel
theorem InwardFinite65to128Cert594 : InwardFinite65to128Box594.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree594 InwardFinite65to128Pass594

def InwardFinite65to128Box597 : InwardFiniteBox := ⟨121,122,540431955284459520,1152921504606846976,1600,3264⟩
def InwardFinite65to128Tree597 : InwardFiniteTree := (.splitQ 648518346341351424 (.splitA 2688 (.splitA 2304 (.splitA 2016 .leaf .leaf) .leaf) (.splitA 2944 .leaf .leaf)) (.splitA 1856 .leaf (.splitQ 756604737398243328 (.splitA 2432 .leaf (.splitA 2816 .leaf .leaf)) (.splitN 121 (.splitA 2048 .leaf (.splitQ 828662331436171264 (.splitA 2624 .leaf .leaf) (.splitA 2944 .leaf .leaf))) (.splitA 2816 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))))))
theorem InwardFinite65to128Pass597 : InwardFinite65to128Tree597.checkFold InwardFinite65to128Box597=true := by decide +kernel
theorem InwardFinite65to128Cert597 : InwardFinite65to128Box597.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree597 InwardFinite65to128Pass597

def InwardFinite65to128Box598 : InwardFiniteBox := ⟨123,124,540431955284459520,1152921504606846976,1600,3264⟩
def InwardFinite65to128Tree598 : InwardFiniteTree := (.splitQ 648518346341351424 (.splitA 2688 (.splitA 2304 (.splitA 2016 .leaf .leaf) .leaf) (.splitA 2944 .leaf .leaf)) (.splitA 1856 .leaf (.splitQ 756604737398243328 (.splitA 2432 .leaf (.splitA 2816 .leaf .leaf)) (.splitA 2816 (.splitN 123 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitQ 936748722493063168 (.splitQ 828662331436171264 .leaf .leaf) (.splitN 123 .leaf .leaf))))))
theorem InwardFinite65to128Pass598 : InwardFinite65to128Tree598.checkFold InwardFinite65to128Box598=true := by decide +kernel
theorem InwardFinite65to128Cert598 : InwardFinite65to128Box598.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree598 InwardFinite65to128Pass598

def InwardFinite65to128Box599 : InwardFiniteBox := ⟨121,124,540431955284459520,1152921504606846976,3264,4032⟩
def InwardFinite65to128Tree599 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitQ 720575940379279360 (.splitQ 648518346341351424 (.splitA 3648 (.splitN 122 .leaf .leaf) .leaf) (.splitA 3648 .leaf .leaf)) (.splitN 122 (.splitA 3648 .leaf .leaf) (.splitA 3648 .leaf .leaf))) (.splitN 122 (.splitQ 972777519512027136 (.splitA 3648 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitN 121 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))) (.splitQ 972777519512027136 (.splitA 3648 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitN 123 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf)))))
theorem InwardFinite65to128Pass599 : InwardFinite65to128Tree599.checkFold InwardFinite65to128Box599=true := by decide +kernel
theorem InwardFinite65to128Cert599 : InwardFinite65to128Box599.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree599 InwardFinite65to128Pass599

def InwardFinite65to128Box601 : InwardFiniteBox := ⟨125,128,19140298416324608,1152921504606846976,752,1120⟩
def InwardFinite65to128Tree601 : InwardFiniteTree := (.splitQ 144115188075855872 (.splitA 912 .leaf .leaf) .leaf)
theorem InwardFinite65to128Pass601 : InwardFinite65to128Tree601.checkFold InwardFinite65to128Box601=true := by decide +kernel
theorem InwardFinite65to128Cert601 : InwardFinite65to128Box601.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree601 InwardFinite65to128Pass601

def InwardFinite65to128Box603 : InwardFiniteBox := ⟨125,128,19140298416324608,144115188075855872,1120,4032⟩
def InwardFinite65to128Tree603 : InwardFiniteTree := (.splitA 2112 (.splitA 1600 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 .leaf .leaf)) (.splitA 3072 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 .leaf .leaf)))
theorem InwardFinite65to128Pass603 : InwardFinite65to128Tree603.checkFold InwardFinite65to128Box603=true := by decide +kernel
theorem InwardFinite65to128Cert603 : InwardFinite65to128Box603.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree603 InwardFinite65to128Pass603

def InwardFinite65to128Box605 : InwardFiniteBox := ⟨125,128,144115188075855872,252201579132747776,1120,4032⟩
def InwardFinite65to128Tree605 : InwardFiniteTree := (.splitA 2112 (.splitA 1600 (.splitA 1344 .leaf .leaf) (.splitA 1824 .leaf .leaf)) (.splitA 3072 (.splitA 2560 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass605 : InwardFinite65to128Tree605.checkFold InwardFinite65to128Box605=true := by decide +kernel
theorem InwardFinite65to128Cert605 : InwardFinite65to128Box605.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree605 InwardFinite65to128Pass605

def InwardFinite65to128Box608 : InwardFiniteBox := ⟨125,128,252201579132747776,378302368699121664,1120,3072⟩
def InwardFinite65to128Tree608 : InwardFiniteTree := (.splitA 1824 (.splitA 1472 .leaf (.splitN 126 .leaf .leaf)) (.splitA 2304 (.splitA 1984 .leaf .leaf) (.splitA 2688 .leaf .leaf)))
theorem InwardFinite65to128Pass608 : InwardFinite65to128Tree608.checkFold InwardFinite65to128Box608=true := by decide +kernel
theorem InwardFinite65to128Cert608 : InwardFinite65to128Box608.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree608 InwardFinite65to128Pass608

def InwardFinite65to128Box610 : InwardFiniteBox := ⟨125,126,378302368699121664,1152921504606846976,1120,3072⟩
def InwardFinite65to128Tree610 : InwardFiniteTree := (.splitA 1472 .leaf (.splitQ 486388759756013568 (.splitA 2016 .leaf (.splitA 2496 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 2496 (.splitA 2048 .leaf .leaf) .leaf) (.splitA 1728 .leaf (.splitQ 720575940379279360 (.splitA 2624 (.splitA 2304 (.splitA 2048 .leaf .leaf) .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 2624 (.splitN 125 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitQ 936748722493063168 (.splitQ 828662331436171264 .leaf .leaf) .leaf)))))))
theorem InwardFinite65to128Pass610 : InwardFinite65to128Tree610.checkFold InwardFinite65to128Box610=true := by decide +kernel
theorem InwardFinite65to128Cert610 : InwardFinite65to128Box610.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree610 InwardFinite65to128Pass610

def InwardFinite65to128Box611 : InwardFiniteBox := ⟨127,128,378302368699121664,1152921504606846976,1120,3072⟩
def InwardFinite65to128Tree611 : InwardFiniteTree := (.splitA 1472 .leaf (.splitQ 486388759756013568 (.splitA 2016 .leaf (.splitA 2496 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 2016 .leaf (.splitA 2496 .leaf .leaf)) (.splitA 1728 .leaf (.splitQ 720575940379279360 (.splitA 2240 .leaf (.splitA 2624 .leaf (.splitQ 648518346341351424 .leaf .leaf))) (.splitA 2624 (.splitQ 828662331436171264 (.splitA 2304 .leaf .leaf) (.splitN 127 .leaf .leaf)) (.splitQ 936748722493063168 (.splitQ 828662331436171264 .leaf .leaf) (.splitN 127 .leaf .leaf))))))))
theorem InwardFinite65to128Pass611 : InwardFinite65to128Tree611.checkFold InwardFinite65to128Box611=true := by decide +kernel
theorem InwardFinite65to128Cert611 : InwardFinite65to128Box611.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree611 InwardFinite65to128Pass611

def InwardFinite65to128Box613 : InwardFiniteBox := ⟨125,128,252201579132747776,540431955284459520,3072,4032⟩
def InwardFinite65to128Tree613 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 3520 .leaf .leaf) (.splitA 3520 (.splitQ 486388759756013568 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass613 : InwardFinite65to128Tree613.checkFold InwardFinite65to128Box613=true := by decide +kernel
theorem InwardFinite65to128Cert613 : InwardFinite65to128Box613.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree613 InwardFinite65to128Pass613

end SharpKL
