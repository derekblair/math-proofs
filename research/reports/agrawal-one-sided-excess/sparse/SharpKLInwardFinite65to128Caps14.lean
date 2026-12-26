import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box509 : InwardFiniteBox := ⟨113,116,56294995342131200,1152921504606846976,944,1504⟩
def InwardFinite65to128Tree509 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 1184 .leaf .leaf) (.splitQ 207165582859042816 (.splitA 1184 .leaf .leaf) (.splitN 114 .leaf .leaf)))
theorem InwardFinite65to128Pass509 : InwardFinite65to128Tree509.checkFold InwardFinite65to128Box509=true := by decide +kernel
theorem InwardFinite65to128Cert509 : InwardFinite65to128Box509.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree509 InwardFinite65to128Pass509

def InwardFinite65to128Box511 : InwardFiniteBox := ⟨113,116,56294995342131200,252201579132747776,1504,5504⟩
def InwardFinite65to128Tree511 : InwardFiniteTree := (.splitA 2880 (.splitA 1984 (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 1728 .leaf .leaf)) (.splitQ 171136785840078848 (.splitA 2368 .leaf .leaf) (.splitA 2368 .leaf .leaf))) (.splitA 3840 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass511 : InwardFinite65to128Tree511.checkFold InwardFinite65to128Box511=true := by decide +kernel
theorem InwardFinite65to128Cert511 : InwardFinite65to128Box511.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree511 InwardFinite65to128Pass511

def InwardFinite65to128Box514 : InwardFiniteBox := ⟨113,116,252201579132747776,378302368699121664,1504,3840⟩
def InwardFinite65to128Tree514 : InwardFiniteTree := (.splitA 2368 (.splitA 1856 (.splitN 114 .leaf .leaf) (.splitN 114 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf))) (.splitA 3072 (.splitA 2688 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)))
theorem InwardFinite65to128Pass514 : InwardFinite65to128Tree514.checkFold InwardFinite65to128Box514=true := by decide +kernel
theorem InwardFinite65to128Cert514 : InwardFinite65to128Box514.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree514 InwardFinite65to128Pass514

def InwardFinite65to128Box517 : InwardFiniteBox := ⟨113,114,378302368699121664,486388759756013568,1504,3840⟩
def InwardFinite65to128Tree517 : InwardFiniteTree := (.splitA 2368 (.splitA 2016 .leaf .leaf) (.splitA 3072 (.splitA 2688 .leaf .leaf) (.splitA 3456 .leaf .leaf)))
theorem InwardFinite65to128Pass517 : InwardFinite65to128Tree517.checkFold InwardFinite65to128Box517=true := by decide +kernel
theorem InwardFinite65to128Cert517 : InwardFinite65to128Box517.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree517 InwardFinite65to128Pass517

def InwardFinite65to128Box518 : InwardFiniteBox := ⟨113,114,486388759756013568,1152921504606846976,1504,3840⟩
def InwardFinite65to128Tree518 : InwardFiniteTree := (.splitA 1856 .leaf (.splitQ 576460752303423488 (.splitA 2752 (.splitA 2432 .leaf .leaf) (.splitA 3264 .leaf .leaf)) (.splitA 2176 .leaf (.splitQ 720575940379279360 (.splitA 3008 (.splitA 2560 .leaf (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 3392 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitA 3392 (.splitN 113 (.splitA 3072 .leaf (.splitQ 864691128455135232 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 2752 .leaf .leaf) (.splitA 3072 .leaf .leaf))) (.splitQ 864691128455135232 (.splitQ 792633534417207296 .leaf .leaf) (.splitN 113 .leaf .leaf))) .skip)))))
theorem InwardFinite65to128Pass518 : InwardFinite65to128Tree518.checkFold InwardFinite65to128Box518=true := by decide +kernel
theorem InwardFinite65to128Cert518 : InwardFinite65to128Box518.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree518 InwardFinite65to128Pass518

def InwardFinite65to128Box520 : InwardFiniteBox := ⟨115,116,378302368699121664,486388759756013568,1504,3840⟩
def InwardFinite65to128Tree520 : InwardFiniteTree := (.splitA 2368 (.splitA 2016 .leaf .leaf) (.splitA 3072 (.splitA 2688 .leaf .leaf) (.splitA 3456 .leaf .leaf)))
theorem InwardFinite65to128Pass520 : InwardFinite65to128Tree520.checkFold InwardFinite65to128Box520=true := by decide +kernel
theorem InwardFinite65to128Cert520 : InwardFinite65to128Box520.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree520 InwardFinite65to128Pass520

def InwardFinite65to128Box521 : InwardFiniteBox := ⟨115,116,486388759756013568,1152921504606846976,1504,3840⟩
def InwardFinite65to128Tree521 : InwardFiniteTree := (.splitA 1856 .leaf (.splitQ 576460752303423488 (.splitA 2752 (.splitA 2432 .leaf .leaf) (.splitA 3264 .leaf .leaf)) (.splitA 3264 (.splitQ 720575940379279360 (.splitA 2816 (.splitA 2496 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitN 115 (.splitQ 1044835113549955072 (.splitA 2048 .leaf (.splitA 2944 .leaf (.splitQ 864691128455135232 .leaf .leaf))) .skip) (.splitA 2048 .leaf (.splitQ 828662331436171264 (.splitA 2624 .leaf .leaf) .leaf)))) (.splitQ 864691128455135232 (.splitQ 720575940379279360 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitQ 1080863910568919040 (.splitN 115 .leaf (.splitQ 972777519512027136 .leaf .leaf)) .skip)))))
theorem InwardFinite65to128Pass521 : InwardFinite65to128Tree521.checkFold InwardFinite65to128Box521=true := by decide +kernel
theorem InwardFinite65to128Cert521 : InwardFinite65to128Box521.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree521 InwardFinite65to128Pass521

def InwardFinite65to128Box523 : InwardFiniteBox := ⟨113,116,252201579132747776,540431955284459520,3840,5504⟩
def InwardFinite65to128Tree523 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 4480 .leaf .leaf) (.splitA 4480 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)))
theorem InwardFinite65to128Pass523 : InwardFinite65to128Tree523.checkFold InwardFinite65to128Box523=true := by decide +kernel
theorem InwardFinite65to128Cert523 : InwardFinite65to128Box523.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree523 InwardFinite65to128Pass523

def InwardFinite65to128Box525 : InwardFiniteBox := ⟨113,116,540431955284459520,828662331436171264,3840,5504⟩
def InwardFinite65to128Tree525 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 4480 (.splitQ 648518346341351424 (.splitN 114 .leaf .leaf) (.splitN 114 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 4992 .leaf .leaf) (.splitA 4992 .leaf .leaf))) (.splitA 4480 (.splitN 114 (.splitN 113 .leaf .leaf) (.splitA 4224 .leaf .leaf)) (.splitN 114 (.splitA 4992 (.splitQ 792633534417207296 .leaf .leaf) .leaf) (.splitA 4992 .leaf .leaf))))
theorem InwardFinite65to128Pass525 : InwardFinite65to128Tree525.checkFold InwardFinite65to128Box525=true := by decide +kernel
theorem InwardFinite65to128Cert525 : InwardFinite65to128Box525.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree525 InwardFinite65to128Pass525

def InwardFinite65to128Box526 : InwardFiniteBox := ⟨113,116,828662331436171264,1152921504606846976,3840,5504⟩
def InwardFinite65to128Tree526 : InwardFiniteTree := (.splitN 114 (.splitQ 1044835113549955072 (.splitA 4480 (.splitQ 936748722493063168 (.splitN 113 .leaf .leaf) (.splitN 113 .leaf .leaf)) (.splitQ 936748722493063168 (.splitA 4992 (.splitN 113 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitA 4992 (.splitN 113 .leaf .leaf) (.splitN 113 .leaf .leaf)))) .skip) (.splitQ 972777519512027136 (.splitA 4480 (.splitQ 900719925474099200 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)) (.splitA 4992 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf))) (.splitQ 1080863910568919040 (.splitA 4480 (.splitN 115 .leaf .leaf) (.splitA 4992 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf))) .skip)))
theorem InwardFinite65to128Pass526 : InwardFinite65to128Tree526.checkFold InwardFinite65to128Box526=true := by decide +kernel
theorem InwardFinite65to128Cert526 : InwardFinite65to128Box526.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree526 InwardFinite65to128Pass526

def InwardFinite65to128Box528 : InwardFiniteBox := ⟨117,120,56294995342131200,1152921504606846976,944,1504⟩
def InwardFinite65to128Tree528 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 1184 .leaf .leaf) (.splitQ 207165582859042816 (.splitA 1184 .leaf .leaf) (.splitN 118 .leaf (.splitQ 756604737398243328 (.splitQ 270215977642229760 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass528 : InwardFinite65to128Tree528.checkFold InwardFinite65to128Box528=true := by decide +kernel
theorem InwardFinite65to128Cert528 : InwardFinite65to128Box528.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree528 InwardFinite65to128Pass528

def InwardFinite65to128Box530 : InwardFiniteBox := ⟨117,120,56294995342131200,252201579132747776,1504,5504⟩
def InwardFinite65to128Tree530 : InwardFiniteTree := (.splitA 2880 (.splitA 1984 (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 1728 .leaf .leaf)) (.splitQ 171136785840078848 (.splitA 2368 .leaf .leaf) (.splitA 2368 .leaf .leaf))) (.splitA 3840 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 (.splitQ 99079191802150912 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass530 : InwardFinite65to128Tree530.checkFold InwardFinite65to128Box530=true := by decide +kernel
theorem InwardFinite65to128Cert530 : InwardFinite65to128Box530.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree530 InwardFinite65to128Pass530

def InwardFinite65to128Box533 : InwardFiniteBox := ⟨117,120,252201579132747776,378302368699121664,1504,3840⟩
def InwardFinite65to128Tree533 : InwardFiniteTree := (.splitA 2368 (.splitA 1856 (.splitN 118 .leaf .leaf) (.splitA 2176 (.splitQ 324259173170675712 .leaf .leaf) .leaf)) (.splitA 3072 (.splitA 2688 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)))
theorem InwardFinite65to128Pass533 : InwardFinite65to128Tree533.checkFold InwardFinite65to128Box533=true := by decide +kernel
theorem InwardFinite65to128Cert533 : InwardFinite65to128Box533.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree533 InwardFinite65to128Pass533

def InwardFinite65to128Box536 : InwardFiniteBox := ⟨117,118,378302368699121664,486388759756013568,1504,3840⟩
def InwardFinite65to128Tree536 : InwardFiniteTree := (.splitA 2368 (.splitA 2016 .leaf .leaf) (.splitA 3072 (.splitA 2688 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass536 : InwardFinite65to128Tree536.checkFold InwardFinite65to128Box536=true := by decide +kernel
theorem InwardFinite65to128Cert536 : InwardFinite65to128Box536.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree536 InwardFinite65to128Pass536

def InwardFinite65to128Box537 : InwardFiniteBox := ⟨117,118,486388759756013568,1152921504606846976,1504,3840⟩
def InwardFinite65to128Tree537 : InwardFiniteTree := (.splitA 1856 .leaf (.splitQ 576460752303423488 (.splitA 2752 (.splitA 2432 .leaf .leaf) (.splitA 3264 .leaf .leaf)) (.splitA 3264 (.splitQ 720575940379279360 (.splitA 2432 .leaf (.splitA 2816 .leaf (.splitQ 648518346341351424 .leaf .leaf))) (.splitN 117 (.splitA 2048 .leaf (.splitQ 828662331436171264 (.splitA 2624 .leaf .leaf) (.splitA 2944 .leaf .leaf))) (.splitA 2048 .leaf (.splitQ 828662331436171264 (.splitA 2624 .leaf .leaf) (.splitA 2944 .leaf .leaf))))) (.splitQ 864691128455135232 (.splitQ 720575940379279360 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitQ 1080863910568919040 (.splitQ 972777519512027136 (.splitN 117 .leaf .leaf) .leaf) .skip)))))
theorem InwardFinite65to128Pass537 : InwardFinite65to128Tree537.checkFold InwardFinite65to128Box537=true := by decide +kernel
theorem InwardFinite65to128Cert537 : InwardFinite65to128Box537.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree537 InwardFinite65to128Pass537

def InwardFinite65to128Box539 : InwardFiniteBox := ⟨119,120,378302368699121664,486388759756013568,1504,3840⟩
def InwardFinite65to128Tree539 : InwardFiniteTree := (.splitA 2368 (.splitA 2016 .leaf .leaf) (.splitA 3072 (.splitA 2688 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass539 : InwardFinite65to128Tree539.checkFold InwardFinite65to128Box539=true := by decide +kernel
theorem InwardFinite65to128Cert539 : InwardFinite65to128Box539.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree539 InwardFinite65to128Pass539

def InwardFinite65to128Box540 : InwardFiniteBox := ⟨119,120,486388759756013568,1152921504606846976,1504,3840⟩
def InwardFinite65to128Tree540 : InwardFiniteTree := (.splitA 1856 .leaf (.splitQ 756604737398243328 (.splitA 2752 (.splitA 2432 (.splitQ 576460752303423488 .leaf (.splitA 2240 .leaf .leaf)) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 3264 (.splitQ 648518346341351424 (.splitQ 576460752303423488 .leaf .leaf) (.splitA 3008 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 576460752303423488 .leaf .leaf) (.splitA 3520 .leaf .leaf)))) (.splitA 3264 (.splitN 119 (.splitA 2048 .leaf (.splitQ 828662331436171264 (.splitA 2624 .leaf .leaf) (.splitA 2944 .leaf .leaf))) (.splitA 2048 .leaf (.splitQ 828662331436171264 (.splitA 2624 .leaf .leaf) (.splitA 2944 .leaf .leaf)))) (.splitQ 936748722493063168 (.splitQ 828662331436171264 .leaf (.splitN 119 .leaf .leaf)) (.splitN 119 .leaf .leaf)))))
theorem InwardFinite65to128Pass540 : InwardFinite65to128Tree540.checkFold InwardFinite65to128Box540=true := by decide +kernel
theorem InwardFinite65to128Cert540 : InwardFinite65to128Box540.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree540 InwardFinite65to128Pass540

def InwardFinite65to128Box542 : InwardFiniteBox := ⟨117,120,252201579132747776,540431955284459520,3840,5504⟩
def InwardFinite65to128Tree542 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 4480 .leaf .leaf) (.splitA 4480 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)))
theorem InwardFinite65to128Pass542 : InwardFinite65to128Tree542.checkFold InwardFinite65to128Box542=true := by decide +kernel
theorem InwardFinite65to128Cert542 : InwardFinite65to128Box542.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree542 InwardFinite65to128Pass542

end SharpKL
