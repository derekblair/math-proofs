import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box438 : InwardFiniteBox := ⟨105,106,540431955284459520,972777519512027136,4032,5504⟩
def InwardFinite65to128Tree438 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 4736 (.splitQ 648518346341351424 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) .leaf)) (.splitQ 828662331436171264 (.splitA 4736 (.splitN 105 .leaf .leaf) (.splitA 5120 (.splitQ 792633534417207296 .leaf .leaf) .leaf)) (.splitA 4736 (.splitN 105 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitQ 900719925474099200 (.splitN 105 .leaf .leaf) (.splitN 105 .leaf .leaf)))))
theorem InwardFinite65to128Pass438 : InwardFinite65to128Tree438.checkFold InwardFinite65to128Box438=true := by decide +kernel
theorem InwardFinite65to128Cert438 : InwardFinite65to128Box438.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree438 InwardFinite65to128Pass438

def InwardFinite65to128Box439 : InwardFiniteBox := ⟨105,106,972777519512027136,1152921504606846976,1984,5504⟩
def InwardFinite65to128Tree439 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass439 : InwardFinite65to128Tree439.checkFold InwardFinite65to128Box439=true := by decide +kernel
theorem InwardFinite65to128Cert439 : InwardFinite65to128Box439.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree439 InwardFinite65to128Pass439

def InwardFinite65to128Box441 : InwardFiniteBox := ⟨107,108,540431955284459520,1152921504606846976,1984,4032⟩
def InwardFinite65to128Tree441 : InwardFiniteTree := (.splitQ 648518346341351424 (.splitA 2944 (.splitA 2432 .leaf .leaf) (.splitA 3456 (.splitA 3200 .leaf .leaf) (.splitA 3712 .leaf .leaf))) (.splitQ 1008806316530991104 (.splitA 3456 (.splitN 107 (.splitA 2304 .leaf (.splitQ 720575940379279360 (.splitA 2880 .leaf .leaf) (.splitA 3136 .leaf .leaf))) (.splitA 2304 .leaf (.splitQ 720575940379279360 (.splitA 2880 .leaf .leaf) (.splitA 3136 .leaf .leaf)))) (.splitQ 828662331436171264 (.splitQ 720575940379279360 .leaf (.splitN 107 .leaf .leaf)) (.splitN 107 .leaf .leaf))) .skip))
theorem InwardFinite65to128Pass441 : InwardFinite65to128Tree441.checkFold InwardFinite65to128Box441=true := by decide +kernel
theorem InwardFinite65to128Cert441 : InwardFinite65to128Box441.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree441 InwardFinite65to128Pass441

def InwardFinite65to128Box442 : InwardFiniteBox := ⟨107,108,540431955284459520,1152921504606846976,4032,5504⟩
def InwardFinite65to128Tree442 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitQ 720575940379279360 (.splitA 4736 (.splitQ 648518346341351424 (.splitA 4352 .leaf .leaf) .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 4736 (.splitN 107 .leaf .leaf) (.splitA 5120 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitA 4736 (.splitQ 936748722493063168 (.splitN 107 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .skip)) (.splitQ 936748722493063168 (.splitN 107 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitQ 1008806316530991104 (.splitN 107 .leaf .leaf) .skip))) .skip))
theorem InwardFinite65to128Pass442 : InwardFinite65to128Tree442.checkFold InwardFinite65to128Box442=true := by decide +kernel
theorem InwardFinite65to128Cert442 : InwardFinite65to128Box442.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree442 InwardFinite65to128Pass442

def InwardFinite65to128Box444 : InwardFiniteBox := ⟨109,112,19140298416324608,144115188075855872,944,5504⟩
def InwardFinite65to128Tree444 : InwardFiniteTree := (.splitA 2240 (.splitA 1504 (.splitA 1184 .leaf (.splitQ 90071992547409920 .leaf .leaf)) (.splitQ 90071992547409920 (.splitA 1824 .leaf .leaf) (.splitA 1824 .leaf .leaf))) (.splitA 3520 (.splitQ 90071992547409920 (.splitA 2880 .leaf .leaf) (.splitA 2880 .leaf .leaf)) (.splitQ 90071992547409920 (.splitQ 60798594969501696 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass444 : InwardFinite65to128Tree444.checkFold InwardFinite65to128Box444=true := by decide +kernel
theorem InwardFinite65to128Cert444 : InwardFinite65to128Box444.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree444 InwardFinite65to128Pass444

def InwardFinite65to128Box446 : InwardFiniteBox := ⟨109,112,144115188075855872,1152921504606846976,944,1504⟩
def InwardFinite65to128Tree446 : InwardFiniteTree := (.splitN 110 .leaf (.splitQ 720575940379279360 (.splitQ 225179981368524800 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass446 : InwardFinite65to128Tree446.checkFold InwardFinite65to128Box446=true := by decide +kernel
theorem InwardFinite65to128Cert446 : InwardFinite65to128Box446.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree446 InwardFinite65to128Pass446

def InwardFinite65to128Box448 : InwardFiniteBox := ⟨109,112,144115188075855872,252201579132747776,1504,5504⟩
def InwardFinite65to128Tree448 : InwardFiniteTree := (.splitA 2880 (.splitA 1984 (.splitA 1728 .leaf .leaf) (.splitA 2368 .leaf .leaf)) (.splitA 3840 (.splitA 3328 .leaf .leaf) (.splitA 4480 .leaf .leaf)))
theorem InwardFinite65to128Pass448 : InwardFinite65to128Tree448.checkFold InwardFinite65to128Box448=true := by decide +kernel
theorem InwardFinite65to128Cert448 : InwardFinite65to128Box448.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree448 InwardFinite65to128Pass448

def InwardFinite65to128Box450 : InwardFiniteBox := ⟨109,112,252201579132747776,378302368699121664,1504,5504⟩
def InwardFinite65to128Tree450 : InwardFiniteTree := (.splitA 2880 (.splitA 1984 (.splitN 110 .leaf .leaf) (.splitA 2368 (.splitN 110 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf))) (.splitA 3840 (.splitA 3328 .leaf .leaf) (.splitA 4480 .leaf .leaf)))
theorem InwardFinite65to128Pass450 : InwardFinite65to128Tree450.checkFold InwardFinite65to128Box450=true := by decide +kernel
theorem InwardFinite65to128Cert450 : InwardFinite65to128Box450.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree450 InwardFinite65to128Pass450

def InwardFinite65to128Box452 : InwardFiniteBox := ⟨109,112,378302368699121664,1152921504606846976,1504,1984⟩
def InwardFinite65to128Tree452 : InwardFiniteTree := (.splitN 110 .leaf .leaf)
theorem InwardFinite65to128Pass452 : InwardFinite65to128Tree452.checkFold InwardFinite65to128Box452=true := by decide +kernel
theorem InwardFinite65to128Cert452 : InwardFinite65to128Box452.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree452 InwardFinite65to128Pass452

def InwardFinite65to128Box455 : InwardFiniteBox := ⟨109,110,378302368699121664,1152921504606846976,1984,4032⟩
def InwardFinite65to128Tree455 : InwardFiniteTree := (.splitQ 486388759756013568 (.splitA 2944 (.splitA 2432 .leaf .leaf) (.splitA 3456 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 2944 (.splitA 2432 .leaf .leaf) (.splitA 3456 .leaf .leaf)) (.splitQ 1008806316530991104 (.splitA 3456 (.splitQ 684547143360315392 (.splitA 2688 .leaf (.splitA 3072 .leaf .leaf)) (.splitN 109 (.splitA 3072 .leaf (.splitQ 828662331436171264 .leaf .leaf)) (.splitA 3072 .leaf (.splitQ 828662331436171264 .leaf .leaf)))) (.splitQ 792633534417207296 (.splitQ 684547143360315392 (.splitA 3712 .leaf .leaf) (.splitN 109 .leaf .leaf)) (.splitQ 900719925474099200 (.splitN 109 .leaf .leaf) .leaf))) .skip)))
theorem InwardFinite65to128Pass455 : InwardFinite65to128Tree455.checkFold InwardFinite65to128Box455=true := by decide +kernel
theorem InwardFinite65to128Cert455 : InwardFinite65to128Box455.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree455 InwardFinite65to128Pass455

def InwardFinite65to128Box456 : InwardFiniteBox := ⟨111,112,378302368699121664,1152921504606846976,1984,4032⟩
def InwardFinite65to128Tree456 : InwardFiniteTree := (.splitQ 486388759756013568 (.splitA 2944 (.splitA 2432 .leaf .leaf) (.splitA 3456 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 2944 (.splitA 2432 .leaf .leaf) (.splitA 3456 .leaf .leaf)) (.splitA 3456 (.splitQ 720575940379279360 (.splitA 2688 (.splitA 2496 .leaf .leaf) (.splitA 3072 .leaf (.splitQ 648518346341351424 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitN 111 (.splitA 3072 .leaf (.splitQ 864691128455135232 .leaf .leaf)) (.splitA 3072 .leaf (.splitQ 864691128455135232 .leaf .leaf))) .skip)) (.splitQ 864691128455135232 (.splitQ 720575940379279360 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitQ 1080863910568919040 (.splitN 111 .leaf .leaf) .skip)))))
theorem InwardFinite65to128Pass456 : InwardFinite65to128Tree456.checkFold InwardFinite65to128Box456=true := by decide +kernel
theorem InwardFinite65to128Cert456 : InwardFinite65to128Box456.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree456 InwardFinite65to128Pass456

def InwardFinite65to128Box458 : InwardFiniteBox := ⟨109,112,378302368699121664,648518346341351424,4032,5504⟩
def InwardFinite65to128Tree458 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 4736 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 4736 (.splitN 110 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitQ 612489549322387456 .leaf .leaf)))
theorem InwardFinite65to128Pass458 : InwardFinite65to128Tree458.checkFold InwardFinite65to128Box458=true := by decide +kernel
theorem InwardFinite65to128Cert458 : InwardFinite65to128Box458.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree458 InwardFinite65to128Pass458

def InwardFinite65to128Box460 : InwardFiniteBox := ⟨109,112,648518346341351424,900719925474099200,4032,5504⟩
def InwardFinite65to128Tree460 : InwardFiniteTree := (.splitA 4736 (.splitQ 756604737398243328 (.splitN 110 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitN 110 (.splitQ 828662331436171264 (.splitA 4352 .leaf .leaf) (.splitN 109 .leaf .leaf)) (.splitQ 828662331436171264 (.splitA 4352 .leaf .leaf) (.splitN 111 .leaf .leaf)))) (.splitQ 756604737398243328 (.splitN 110 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 110 (.splitQ 828662331436171264 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitQ 828662331436171264 .leaf (.splitA 5120 .leaf .leaf)))))
theorem InwardFinite65to128Pass460 : InwardFinite65to128Tree460.checkFold InwardFinite65to128Box460=true := by decide +kernel
theorem InwardFinite65to128Cert460 : InwardFinite65to128Box460.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree460 InwardFinite65to128Pass460

def InwardFinite65to128Box461 : InwardFiniteBox := ⟨109,112,900719925474099200,1152921504606846976,4032,5504⟩
def InwardFinite65to128Tree461 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitN 110 (.splitQ 1008806316530991104 (.splitA 4736 (.splitN 109 .leaf .leaf) (.splitN 109 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf))) .skip) (.splitA 4736 (.splitQ 972777519512027136 (.splitN 111 .leaf .leaf) (.splitQ 1044835113549955072 (.splitN 111 .leaf .leaf) .skip)) (.splitQ 972777519512027136 (.splitN 111 .leaf .leaf) (.splitQ 1044835113549955072 (.splitN 111 .leaf .leaf) .skip)))) .skip)
theorem InwardFinite65to128Pass461 : InwardFinite65to128Tree461.checkFold InwardFinite65to128Box461=true := by decide +kernel
theorem InwardFinite65to128Cert461 : InwardFinite65to128Box461.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree461 InwardFinite65to128Pass461

def InwardFinite65to128Box463 : InwardFiniteBox := ⟨105,112,16,262144,5504,12032⟩
def InwardFinite65to128Tree463 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass463 : InwardFinite65to128Tree463.checkFold InwardFinite65to128Box463=true := by decide +kernel
theorem InwardFinite65to128Cert463 : InwardFinite65to128Box463.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree463 InwardFinite65to128Pass463

def InwardFinite65to128Box465 : InwardFiniteBox := ⟨105,112,262144,402653184,5504,12032⟩
def InwardFinite65to128Tree465 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass465 : InwardFinite65to128Tree465.checkFold InwardFinite65to128Box465=true := by decide +kernel
theorem InwardFinite65to128Cert465 : InwardFinite65to128Box465.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree465 InwardFinite65to128Pass465

def InwardFinite65to128Box467 : InwardFiniteBox := ⟨105,112,402653184,5066549580791808,5504,12032⟩
def InwardFinite65to128Tree467 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass467 : InwardFinite65to128Tree467.checkFold InwardFinite65to128Box467=true := by decide +kernel
theorem InwardFinite65to128Cert467 : InwardFinite65to128Box467.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree467 InwardFinite65to128Pass467

def InwardFinite65to128Box469 : InwardFiniteBox := ⟨105,112,5066549580791808,288230376151711744,5504,12032⟩
def InwardFinite65to128Tree469 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitQ 49539595901075456 (.splitA 7808 .leaf (.splitQ 28147497671065600 .leaf .leaf)) (.splitA 7808 .leaf .leaf)) (.splitA 7808 (.splitQ 180143985094819840 .leaf (.splitA 6656 .leaf .leaf)) (.splitQ 180143985094819840 (.splitA 9728 .leaf .leaf) (.splitA 9728 .leaf .leaf))))
theorem InwardFinite65to128Pass469 : InwardFinite65to128Tree469.checkFold InwardFinite65to128Box469=true := by decide +kernel
theorem InwardFinite65to128Cert469 : InwardFinite65to128Box469.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree469 InwardFinite65to128Pass469

end SharpKL
