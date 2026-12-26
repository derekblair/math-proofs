import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box116 : InwardFiniteBox := ⟨73,74,252201579132747776,324259173170675712,3200,8064⟩
def InwardFinite65to128Tree116 : InwardFiniteTree := (.splitA 5120 (.splitA 3904 .leaf (.splitA 4352 .leaf .leaf)) (.splitA 6528 (.splitA 5760 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass116 : InwardFinite65to128Tree116.checkFold InwardFinite65to128Box116=true := by decide +kernel
theorem InwardFinite65to128Cert116 : InwardFinite65to128Box116.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree116 InwardFinite65to128Pass116

def InwardFinite65to128Box118 : InwardFiniteBox := ⟨73,74,324259173170675712,414331165718085632,3200,8064⟩
def InwardFinite65to128Tree118 : InwardFiniteTree := (.splitA 5120 (.splitA 4352 (.splitA 3712 .leaf (.splitN 73 .leaf .leaf)) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 6528 (.splitA 5760 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 378302368699121664 .leaf .leaf)))
theorem InwardFinite65to128Pass118 : InwardFinite65to128Tree118.checkFold InwardFinite65to128Box118=true := by decide +kernel
theorem InwardFinite65to128Cert118 : InwardFinite65to128Box118.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree118 InwardFinite65to128Pass118

def InwardFinite65to128Box121 : InwardFiniteBox := ⟨73,74,414331165718085632,684547143360315392,3200,6528⟩
def InwardFinite65to128Tree121 : InwardFiniteTree := (.splitA 5376 (.splitN 73 (.splitQ 468374361246531584 (.splitA 4608 .leaf .leaf) (.splitA 4608 .leaf (.splitQ 540431955284459520 .leaf .leaf))) (.splitQ 468374361246531584 (.splitA 4608 .leaf .leaf) (.splitA 4608 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)))) (.splitQ 522417556774977536 (.splitQ 468374361246531584 (.splitA 5888 .leaf .leaf) (.splitA 5888 .leaf .leaf)) (.splitQ 576460752303423488 (.splitN 73 .leaf .leaf) (.splitN 73 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)))))
theorem InwardFinite65to128Pass121 : InwardFinite65to128Tree121.checkFold InwardFinite65to128Box121=true := by decide +kernel
theorem InwardFinite65to128Cert121 : InwardFinite65to128Box121.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree121 InwardFinite65to128Pass121

def InwardFinite65to128Box122 : InwardFiniteBox := ⟨73,74,414331165718085632,684547143360315392,6528,8064⟩
def InwardFinite65to128Tree122 : InwardFiniteTree := (.splitQ 522417556774977536 (.splitQ 468374361246531584 (.splitA 7296 .leaf .leaf) (.splitA 7296 .leaf .leaf)) (.splitQ 612489549322387456 (.splitA 7296 (.splitN 73 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 576460752303423488 (.splitN 73 .leaf .leaf) .leaf)) (.splitN 73 (.splitA 7296 .leaf .leaf) (.splitA 7296 .leaf .leaf))))
theorem InwardFinite65to128Pass122 : InwardFinite65to128Tree122.checkFold InwardFinite65to128Box122=true := by decide +kernel
theorem InwardFinite65to128Cert122 : InwardFinite65to128Box122.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree122 InwardFinite65to128Pass122

def InwardFinite65to128Box123 : InwardFiniteBox := ⟨73,74,684547143360315392,828662331436171264,3200,8064⟩
def InwardFinite65to128Tree123 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass123 : InwardFinite65to128Tree123.checkFold InwardFinite65to128Box123=true := by decide +kernel
theorem InwardFinite65to128Cert123 : InwardFinite65to128Box123.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree123 InwardFinite65to128Pass123

def InwardFinite65to128Box125 : InwardFiniteBox := ⟨75,76,252201579132747776,450359962737049600,3200,8064⟩
def InwardFinite65to128Tree125 : InwardFiniteTree := (.splitA 5120 (.splitA 4352 (.splitQ 324259173170675712 (.splitA 3712 .leaf .leaf) (.splitA 3968 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))) (.splitQ 378302368699121664 (.splitQ 324259173170675712 .leaf .leaf) (.splitN 75 .leaf .leaf))) (.splitA 6528 (.splitQ 378302368699121664 (.splitQ 324259173170675712 (.splitA 5760 .leaf .leaf) (.splitA 5760 .leaf .leaf)) (.splitA 5760 .leaf .leaf)) (.splitQ 378302368699121664 (.splitQ 324259173170675712 .leaf .leaf) (.splitA 7296 .leaf .leaf))))
theorem InwardFinite65to128Pass125 : InwardFinite65to128Tree125.checkFold InwardFinite65to128Box125=true := by decide +kernel
theorem InwardFinite65to128Cert125 : InwardFinite65to128Box125.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree125 InwardFinite65to128Pass125

def InwardFinite65to128Box127 : InwardFiniteBox := ⟨75,76,450359962737049600,828662331436171264,3200,6528⟩
def InwardFinite65to128Tree127 : InwardFiniteTree := (.splitA 5376 (.splitN 75 (.splitQ 684547143360315392 (.splitA 4608 (.splitQ 540431955284459520 (.splitA 4032 .leaf .leaf) .leaf) (.splitQ 540431955284459520 .leaf .leaf)) .skip) (.splitQ 504403158265495552 (.splitA 4608 .leaf .leaf) (.splitQ 720575940379279360 (.splitA 4608 .leaf (.splitQ 576460752303423488 .leaf .leaf)) .skip))) (.splitQ 576460752303423488 (.splitQ 504403158265495552 (.splitA 5888 .leaf .leaf) (.splitN 75 (.splitA 5888 .leaf .leaf) (.splitA 5888 .leaf .leaf))) (.splitQ 756604737398243328 (.splitN 75 (.splitQ 684547143360315392 (.splitQ 612489549322387456 .leaf .leaf) .skip) (.splitQ 648518346341351424 (.splitA 5888 .leaf .leaf) .leaf)) .skip)))
theorem InwardFinite65to128Pass127 : InwardFinite65to128Tree127.checkFold InwardFinite65to128Box127=true := by decide +kernel
theorem InwardFinite65to128Cert127 : InwardFinite65to128Box127.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree127 InwardFinite65to128Pass127

def InwardFinite65to128Box128 : InwardFiniteBox := ⟨75,76,450359962737049600,828662331436171264,6528,8064⟩
def InwardFinite65to128Tree128 : InwardFiniteTree := (.splitQ 576460752303423488 (.splitQ 504403158265495552 (.splitA 7296 .leaf .leaf) (.splitA 7296 (.splitN 75 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf))) (.splitQ 756604737398243328 (.splitQ 648518346341351424 (.splitA 7296 (.splitN 75 .leaf .leaf) (.splitN 75 .leaf .leaf)) (.splitQ 720575940379279360 (.splitN 75 (.splitQ 684547143360315392 .leaf .skip) (.splitA 7296 .leaf .leaf)) .skip)) .skip))
theorem InwardFinite65to128Pass128 : InwardFinite65to128Tree128.checkFold InwardFinite65to128Box128=true := by decide +kernel
theorem InwardFinite65to128Cert128 : InwardFinite65to128Box128.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree128 InwardFinite65to128Pass128

def InwardFinite65to128Box130 : InwardFiniteBox := ⟨73,76,252201579132747776,576460752303423488,8064,12032⟩
def InwardFinite65to128Tree130 : InwardFiniteTree := (.splitQ 396316767208603648 (.splitQ 342273571680157696 (.splitA 9984 (.splitQ 306244774661193728 .leaf .leaf) .leaf) (.splitA 9984 (.splitA 8960 .leaf .leaf) .leaf)) (.splitA 9984 (.splitQ 486388759756013568 (.splitQ 450359962737049600 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitN 74 (.splitA 8960 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)) (.splitQ 540431955284459520 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf)))) (.splitQ 486388759756013568 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 540431955284459520 (.splitA 11008 (.splitN 74 .leaf .leaf) .leaf) (.splitN 74 .leaf .leaf)))))
theorem InwardFinite65to128Pass130 : InwardFinite65to128Tree130.checkFold InwardFinite65to128Box130=true := by decide +kernel
theorem InwardFinite65to128Cert130 : InwardFinite65to128Box130.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree130 InwardFinite65to128Pass130

def InwardFinite65to128Box133 : InwardFiniteBox := ⟨73,74,576460752303423488,756604737398243328,8064,12032⟩
def InwardFinite65to128Tree133 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 9984 (.splitA 8960 (.splitN 73 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitQ 612489549322387456 .leaf (.splitN 73 .leaf .leaf))) (.splitQ 648518346341351424 (.splitA 11008 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 11008 .leaf .leaf))) .skip)
theorem InwardFinite65to128Pass133 : InwardFinite65to128Tree133.checkFold InwardFinite65to128Box133=true := by decide +kernel
theorem InwardFinite65to128Cert133 : InwardFinite65to128Box133.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree133 InwardFinite65to128Pass133

def InwardFinite65to128Box134 : InwardFiniteBox := ⟨75,76,576460752303423488,756604737398243328,8064,12032⟩
def InwardFinite65to128Tree134 : InwardFiniteTree := (.splitA 9984 (.splitQ 648518346341351424 (.splitA 8960 (.splitN 75 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitQ 720575940379279360 (.splitA 8960 (.splitN 75 .leaf .leaf) (.splitN 75 .leaf .leaf)) .skip)) (.splitQ 684547143360315392 (.splitQ 648518346341351424 (.splitA 11008 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 11008 .leaf .leaf)) (.splitN 75 .skip (.splitQ 720575940379279360 .leaf .skip))))
theorem InwardFinite65to128Pass134 : InwardFinite65to128Tree134.checkFold InwardFinite65to128Box134=true := by decide +kernel
theorem InwardFinite65to128Cert134 : InwardFinite65to128Box134.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree134 InwardFinite65to128Pass134

def InwardFinite65to128Box135 : InwardFiniteBox := ⟨73,76,756604737398243328,828662331436171264,8064,12032⟩
def InwardFinite65to128Tree135 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass135 : InwardFinite65to128Tree135.checkFold InwardFinite65to128Box135=true := by decide +kernel
theorem InwardFinite65to128Cert135 : InwardFinite65to128Box135.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree135 InwardFinite65to128Pass135

def InwardFinite65to128Box136 : InwardFiniteBox := ⟨73,76,828662331436171264,1152921504606846976,3200,12032⟩
def InwardFinite65to128Tree136 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass136 : InwardFinite65to128Tree136.checkFold InwardFinite65to128Box136=true := by decide +kernel
theorem InwardFinite65to128Cert136 : InwardFinite65to128Box136.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree136 InwardFinite65to128Pass136

def InwardFinite65to128Box138 : InwardFiniteBox := ⟨77,80,56294995342131200,1152921504606846976,1152,1984⟩
def InwardFinite65to128Tree138 : InwardFiniteTree := (.splitN 78 (.splitQ 540431955284459520 (.splitQ 99079191802150912 .leaf .leaf) .leaf) (.splitQ 540431955284459520 (.splitQ 99079191802150912 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass138 : InwardFinite65to128Tree138.checkFold InwardFinite65to128Box138=true := by decide +kernel
theorem InwardFinite65to128Cert138 : InwardFinite65to128Box138.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree138 InwardFinite65to128Pass138

def InwardFinite65to128Box140 : InwardFiniteBox := ⟨77,80,56294995342131200,252201579132747776,1984,12032⟩
def InwardFinite65to128Tree140 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitA 2560 (.splitQ 117093590311632896 (.splitA 2240 .leaf .leaf) (.splitN 78 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitN 78 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 3840 (.splitQ 126100789566373888 .leaf .leaf) (.splitQ 126100789566373888 .leaf .leaf)) (.splitA 3840 (.splitN 78 .leaf .leaf) (.splitA 4224 .leaf .leaf)))) (.splitA 7424 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 6144 .leaf .leaf) (.splitA 6144 .leaf .leaf)) (.splitA 6144 (.splitA 5504 .leaf .leaf) .leaf)) (.splitQ 171136785840078848 (.splitQ 99079191802150912 .leaf (.splitA 9216 .leaf .leaf)) (.splitA 9216 .leaf .leaf))))
theorem InwardFinite65to128Pass140 : InwardFinite65to128Tree140.checkFold InwardFinite65to128Box140=true := by decide +kernel
theorem InwardFinite65to128Cert140 : InwardFinite65to128Box140.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree140 InwardFinite65to128Pass140

def InwardFinite65to128Box145 : InwardFiniteBox := ⟨77,78,252201579132747776,828662331436171264,1984,2880⟩
def InwardFinite65to128Tree145 : InwardFiniteTree := (.splitQ 324259173170675712 .leaf .leaf)
theorem InwardFinite65to128Pass145 : InwardFinite65to128Tree145.checkFold InwardFinite65to128Box145=true := by decide +kernel
theorem InwardFinite65to128Cert145 : InwardFinite65to128Box145.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree145 InwardFinite65to128Pass145

def InwardFinite65to128Box147 : InwardFiniteBox := ⟨77,78,252201579132747776,450359962737049600,2880,7424⟩
def InwardFinite65to128Tree147 : InwardFiniteTree := (.splitA 4480 (.splitA 3904 (.splitQ 324259173170675712 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitQ 324259173170675712 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 5888 (.splitQ 378302368699121664 (.splitQ 324259173170675712 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitA 5120 .leaf (.splitQ 414331165718085632 .leaf .leaf))) (.splitQ 378302368699121664 (.splitQ 324259173170675712 .leaf .leaf) (.splitA 6656 .leaf .leaf))))
theorem InwardFinite65to128Pass147 : InwardFinite65to128Tree147.checkFold InwardFinite65to128Box147=true := by decide +kernel
theorem InwardFinite65to128Cert147 : InwardFinite65to128Box147.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree147 InwardFinite65to128Pass147

def InwardFinite65to128Box149 : InwardFiniteBox := ⟨77,78,450359962737049600,828662331436171264,2880,5888⟩
def InwardFinite65to128Tree149 : InwardFiniteTree := (.splitA 3392 .leaf (.splitN 77 (.splitQ 504403158265495552 (.splitA 4992 (.splitA 4352 .leaf .leaf) .leaf) (.splitQ 720575940379279360 (.splitA 4992 (.splitQ 576460752303423488 (.splitA 4352 .leaf .leaf) .leaf) (.splitQ 576460752303423488 .leaf (.splitQ 648518346341351424 .leaf .leaf))) .skip)) (.splitQ 504403158265495552 (.splitA 4992 (.splitA 4352 .leaf .leaf) .leaf) (.splitQ 720575940379279360 (.splitA 4992 (.splitQ 576460752303423488 (.splitA 4352 .leaf .leaf) .leaf) (.splitQ 576460752303423488 .leaf (.splitQ 648518346341351424 .leaf .leaf))) .skip))))
theorem InwardFinite65to128Pass149 : InwardFinite65to128Tree149.checkFold InwardFinite65to128Box149=true := by decide +kernel
theorem InwardFinite65to128Cert149 : InwardFinite65to128Box149.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree149 InwardFinite65to128Pass149

end SharpKL
