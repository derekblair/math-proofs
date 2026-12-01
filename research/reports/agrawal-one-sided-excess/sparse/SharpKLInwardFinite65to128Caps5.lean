import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box184 : InwardFiniteBox := ⟨81,88,5497558138880,56294995342131200,1152,12032⟩
def InwardFinite65to128Tree184 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitA 1568 (.splitQ 5348024557502464 .leaf (.splitN 84 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf))) (.splitA 2752 (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf)) (.splitQ 5348024557502464 .leaf .leaf))) (.splitA 6656 (.splitQ 5348024557502464 .leaf (.splitA 4864 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 (.splitA 8448 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass184 : InwardFinite65to128Tree184.checkFold InwardFinite65to128Box184=true := by decide +kernel
theorem InwardFinite65to128Cert184 : InwardFinite65to128Box184.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree184 InwardFinite65to128Pass184

def InwardFinite65to128Box187 : InwardFiniteBox := ⟨81,84,56294995342131200,1152921504606846976,1152,1984⟩
def InwardFinite65to128Tree187 : InwardFiniteTree := (.splitN 82 (.splitQ 540431955284459520 (.splitQ 99079191802150912 .leaf (.splitQ 144115188075855872 .leaf .leaf)) .leaf) (.splitQ 540431955284459520 (.splitQ 99079191802150912 (.splitA 1568 .leaf .leaf) (.splitQ 144115188075855872 .leaf .leaf)) .leaf))
theorem InwardFinite65to128Pass187 : InwardFinite65to128Tree187.checkFold InwardFinite65to128Box187=true := by decide +kernel
theorem InwardFinite65to128Cert187 : InwardFinite65to128Box187.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree187 InwardFinite65to128Pass187

def InwardFinite65to128Box189 : InwardFiniteBox := ⟨81,84,56294995342131200,252201579132747776,1984,12032⟩
def InwardFinite65to128Tree189 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitA 2560 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 2240 .leaf .leaf) .leaf) (.splitN 82 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitN 82 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 3840 (.splitQ 126100789566373888 .leaf .leaf) (.splitQ 126100789566373888 .leaf .leaf)) (.splitA 3840 (.splitQ 225179981368524800 .leaf .leaf) (.splitA 4224 .leaf .leaf)))) (.splitA 7424 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 6144 .leaf .leaf) .leaf) (.splitA 6144 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 99079191802150912 .leaf (.splitA 9216 .leaf .leaf)) (.splitA 9216 .leaf .leaf))))
theorem InwardFinite65to128Pass189 : InwardFinite65to128Tree189.checkFold InwardFinite65to128Box189=true := by decide +kernel
theorem InwardFinite65to128Cert189 : InwardFinite65to128Box189.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree189 InwardFinite65to128Pass189

def InwardFinite65to128Box195 : InwardFiniteBox := ⟨81,82,252201579132747776,828662331436171264,1984,2624⟩
def InwardFinite65to128Tree195 : InwardFiniteTree := (.splitQ 324259173170675712 .leaf .leaf)
theorem InwardFinite65to128Pass195 : InwardFinite65to128Tree195.checkFold InwardFinite65to128Box195=true := by decide +kernel
theorem InwardFinite65to128Cert195 : InwardFinite65to128Box195.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree195 InwardFinite65to128Pass195

def InwardFinite65to128Box197 : InwardFiniteBox := ⟨81,82,252201579132747776,450359962737049600,2624,5504⟩
def InwardFinite65to128Tree197 : InwardFiniteTree := (.splitA 4352 (.splitA 3392 (.splitQ 324259173170675712 (.splitA 3008 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 324259173170675712 (.splitA 3776 .leaf .leaf) (.splitA 3968 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)))) (.splitQ 378302368699121664 (.splitQ 324259173170675712 (.splitA 4864 .leaf .leaf) (.splitA 4864 .leaf .leaf)) (.splitA 4864 .leaf .leaf)))
theorem InwardFinite65to128Pass197 : InwardFinite65to128Tree197.checkFold InwardFinite65to128Box197=true := by decide +kernel
theorem InwardFinite65to128Cert197 : InwardFinite65to128Box197.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree197 InwardFinite65to128Pass197

def InwardFinite65to128Box198 : InwardFiniteBox := ⟨81,82,450359962737049600,828662331436171264,2624,5504⟩
def InwardFinite65to128Tree198 : InwardFiniteTree := (.splitA 3136 .leaf (.splitQ 576460752303423488 (.splitA 4608 (.splitA 4032 (.splitN 81 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)) (.splitQ 504403158265495552 (.splitA 4992 .leaf .leaf) (.splitN 81 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 4608 (.splitN 81 .leaf (.splitA 4032 .leaf .leaf)) (.splitQ 648518346341351424 (.splitN 81 .leaf .leaf) (.splitN 81 .leaf .leaf))) .skip)))
theorem InwardFinite65to128Pass198 : InwardFinite65to128Tree198.checkFold InwardFinite65to128Box198=true := by decide +kernel
theorem InwardFinite65to128Cert198 : InwardFinite65to128Box198.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree198 InwardFinite65to128Pass198

def InwardFinite65to128Box200 : InwardFiniteBox := ⟨83,84,252201579132747776,828662331436171264,1984,2624⟩
def InwardFinite65to128Tree200 : InwardFiniteTree := (.splitQ 324259173170675712 .leaf .leaf)
theorem InwardFinite65to128Pass200 : InwardFinite65to128Tree200.checkFold InwardFinite65to128Box200=true := by decide +kernel
theorem InwardFinite65to128Cert200 : InwardFinite65to128Box200.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree200 InwardFinite65to128Pass200

def InwardFinite65to128Box202 : InwardFiniteBox := ⟨83,84,252201579132747776,450359962737049600,2624,5504⟩
def InwardFinite65to128Tree202 : InwardFiniteTree := (.splitA 4352 (.splitA 3392 (.splitQ 324259173170675712 (.splitA 3008 .leaf .leaf) (.splitA 3008 .leaf .leaf)) (.splitQ 324259173170675712 (.splitA 3776 .leaf .leaf) (.splitA 3968 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)))) (.splitQ 378302368699121664 (.splitQ 324259173170675712 .leaf .leaf) (.splitA 4864 .leaf .leaf)))
theorem InwardFinite65to128Pass202 : InwardFinite65to128Tree202.checkFold InwardFinite65to128Box202=true := by decide +kernel
theorem InwardFinite65to128Cert202 : InwardFinite65to128Box202.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree202 InwardFinite65to128Pass202

def InwardFinite65to128Box203 : InwardFiniteBox := ⟨83,84,450359962737049600,828662331436171264,2624,5504⟩
def InwardFinite65to128Tree203 : InwardFiniteTree := (.splitA 4352 (.splitN 83 (.splitQ 504403158265495552 (.splitA 3776 .leaf .leaf) (.splitA 3008 .leaf (.splitQ 612489549322387456 (.splitA 3904 .leaf .leaf) .leaf))) (.splitQ 504403158265495552 (.splitA 3392 .leaf .leaf) (.splitA 3008 .leaf (.splitQ 612489549322387456 (.splitA 3904 .leaf .leaf) .leaf)))) (.splitQ 576460752303423488 (.splitA 4864 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf (.splitN 83 .leaf .leaf))) (.splitQ 684547143360315392 (.splitN 83 (.splitA 5120 .leaf .leaf) (.splitA 4864 .leaf .leaf)) (.splitQ 792633534417207296 (.splitN 83 .leaf .leaf) .skip))))
theorem InwardFinite65to128Pass203 : InwardFinite65to128Tree203.checkFold InwardFinite65to128Box203=true := by decide +kernel
theorem InwardFinite65to128Cert203 : InwardFinite65to128Box203.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree203 InwardFinite65to128Pass203

def InwardFinite65to128Box205 : InwardFiniteBox := ⟨81,84,252201579132747776,576460752303423488,5504,7424⟩
def InwardFinite65to128Tree205 : InwardFiniteTree := (.splitQ 396316767208603648 (.splitQ 342273571680157696 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf)) (.splitQ 486388759756013568 (.splitA 6400 (.splitN 82 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 6400 (.splitN 82 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)) (.splitN 82 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)))))
theorem InwardFinite65to128Pass205 : InwardFinite65to128Tree205.checkFold InwardFinite65to128Box205=true := by decide +kernel
theorem InwardFinite65to128Cert205 : InwardFinite65to128Box205.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree205 InwardFinite65to128Pass205

def InwardFinite65to128Box207 : InwardFiniteBox := ⟨81,82,576460752303423488,828662331436171264,5504,7424⟩
def InwardFinite65to128Tree207 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitQ 648518346341351424 (.splitA 6400 (.splitN 81 .leaf .leaf) (.splitN 81 .leaf .leaf)) (.splitA 6400 (.splitN 81 (.splitQ 684547143360315392 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf)) (.splitN 81 (.splitQ 684547143360315392 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf)))) .skip)
theorem InwardFinite65to128Pass207 : InwardFinite65to128Tree207.checkFold InwardFinite65to128Box207=true := by decide +kernel
theorem InwardFinite65to128Cert207 : InwardFinite65to128Box207.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree207 InwardFinite65to128Pass207

def InwardFinite65to128Box208 : InwardFiniteBox := ⟨83,84,576460752303423488,828662331436171264,5504,7424⟩
def InwardFinite65to128Tree208 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 6400 (.splitN 83 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 6912 .leaf .leaf) (.splitN 83 .leaf .leaf))) (.splitQ 792633534417207296 (.splitA 6400 (.splitN 83 (.splitQ 756604737398243328 .leaf .skip) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 83 (.splitQ 756604737398243328 (.splitA 6912 .leaf .leaf) .skip) (.splitQ 720575940379279360 .leaf .leaf))) .skip))
theorem InwardFinite65to128Pass208 : InwardFinite65to128Tree208.checkFold InwardFinite65to128Box208=true := by decide +kernel
theorem InwardFinite65to128Cert208 : InwardFinite65to128Box208.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree208 InwardFinite65to128Pass208

def InwardFinite65to128Box210 : InwardFiniteBox := ⟨81,84,252201579132747776,576460752303423488,7424,12032⟩
def InwardFinite65to128Tree210 : InwardFiniteTree := (.splitQ 396316767208603648 (.splitA 9216 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 342273571680157696 (.splitQ 306244774661193728 .leaf .leaf) .leaf)) (.splitA 9216 (.splitQ 486388759756013568 (.splitQ 450359962737049600 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitA 8064 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf))) (.splitQ 486388759756013568 (.splitA 10496 .leaf .leaf) (.splitA 10496 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)))))
theorem InwardFinite65to128Pass210 : InwardFinite65to128Tree210.checkFold InwardFinite65to128Box210=true := by decide +kernel
theorem InwardFinite65to128Cert210 : InwardFinite65to128Box210.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree210 InwardFinite65to128Pass210

def InwardFinite65to128Box212 : InwardFiniteBox := ⟨81,84,576460752303423488,828662331436171264,7424,9216⟩
def InwardFinite65to128Tree212 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitN 82 (.splitQ 648518346341351424 (.splitA 8064 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 8064 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 8064 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 8064 .leaf .leaf))) (.splitQ 792633534417207296 (.splitN 82 (.splitQ 756604737398243328 (.splitA 8448 (.splitN 81 .leaf (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 81 .leaf .leaf)) .skip) (.splitA 8448 (.splitN 83 (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) .skip) (.splitQ 720575940379279360 .leaf .leaf)) (.splitQ 720575940379279360 .leaf (.splitN 83 .leaf .leaf)))) .skip))
theorem InwardFinite65to128Pass212 : InwardFinite65to128Tree212.checkFold InwardFinite65to128Box212=true := by decide +kernel
theorem InwardFinite65to128Cert212 : InwardFinite65to128Box212.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree212 InwardFinite65to128Pass212

def InwardFinite65to128Box213 : InwardFiniteBox := ⟨81,84,576460752303423488,828662331436171264,9216,12032⟩
def InwardFinite65to128Tree213 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 10496 (.splitQ 648518346341351424 (.splitN 82 (.splitQ 612489549322387456 .leaf .leaf) .leaf) (.splitN 82 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 82 .leaf .leaf))) (.splitQ 792633534417207296 (.splitN 82 (.splitQ 756604737398243328 (.splitA 10496 (.splitQ 720575940379279360 .leaf (.splitN 81 .leaf .leaf)) (.splitQ 720575940379279360 .leaf .leaf)) .skip) (.splitA 10496 (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) .leaf) (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) .leaf))) .skip))
theorem InwardFinite65to128Pass213 : InwardFinite65to128Tree213.checkFold InwardFinite65to128Box213=true := by decide +kernel
theorem InwardFinite65to128Cert213 : InwardFinite65to128Box213.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree213 InwardFinite65to128Pass213

def InwardFinite65to128Box214 : InwardFiniteBox := ⟨81,84,828662331436171264,1152921504606846976,1984,12032⟩
def InwardFinite65to128Tree214 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass214 : InwardFinite65to128Tree214.checkFold InwardFinite65to128Box214=true := by decide +kernel
theorem InwardFinite65to128Cert214 : InwardFinite65to128Box214.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree214 InwardFinite65to128Pass214

def InwardFinite65to128Box216 : InwardFiniteBox := ⟨85,88,56294995342131200,1152921504606846976,1152,1984⟩
def InwardFinite65to128Tree216 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 1568 .leaf .leaf) (.splitN 86 (.splitQ 648518346341351424 (.splitQ 432345564227567616 (.splitQ 153122387330596864 .leaf .leaf) .leaf) .leaf) (.splitQ 648518346341351424 (.splitQ 432345564227567616 (.splitQ 153122387330596864 .leaf .leaf) .leaf) .leaf)))
theorem InwardFinite65to128Pass216 : InwardFinite65to128Tree216.checkFold InwardFinite65to128Box216=true := by decide +kernel
theorem InwardFinite65to128Cert216 : InwardFinite65to128Box216.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree216 InwardFinite65to128Pass216

def InwardFinite65to128Box218 : InwardFiniteBox := ⟨85,88,56294995342131200,252201579132747776,1984,12032⟩
def InwardFinite65to128Tree218 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitA 2560 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 2240 .leaf .leaf) .leaf) (.splitN 86 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 2880 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 3840 (.splitQ 126100789566373888 .leaf .leaf) (.splitQ 126100789566373888 .leaf .leaf)) (.splitA 3840 (.splitQ 225179981368524800 .leaf .leaf) (.splitA 4224 .leaf .leaf)))) (.splitA 7424 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 6144 .leaf .leaf) .leaf) (.splitA 6144 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 99079191802150912 .leaf (.splitA 9216 .leaf .leaf)) (.splitA 9216 .leaf .leaf))))
theorem InwardFinite65to128Pass218 : InwardFinite65to128Tree218.checkFold InwardFinite65to128Box218=true := by decide +kernel
theorem InwardFinite65to128Cert218 : InwardFinite65to128Box218.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree218 InwardFinite65to128Pass218

end SharpKL
