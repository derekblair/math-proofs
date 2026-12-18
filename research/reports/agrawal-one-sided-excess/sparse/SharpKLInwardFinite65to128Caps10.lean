import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box366 : InwardFiniteBox := ⟨97,98,900719925474099200,1152921504606846976,1792,6656⟩
def InwardFinite65to128Tree366 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass366 : InwardFinite65to128Tree366.checkFold InwardFinite65to128Box366=true := by decide +kernel
theorem InwardFinite65to128Cert366 : InwardFinite65to128Box366.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree366 InwardFinite65to128Pass366

def InwardFinite65to128Box369 : InwardFiniteBox := ⟨99,100,378302368699121664,1152921504606846976,1792,2240⟩
def InwardFinite65to128Tree369 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass369 : InwardFinite65to128Tree369.checkFold InwardFinite65to128Box369=true := by decide +kernel
theorem InwardFinite65to128Cert369 : InwardFinite65to128Box369.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree369 InwardFinite65to128Pass369

def InwardFinite65to128Box370 : InwardFiniteBox := ⟨99,100,378302368699121664,1152921504606846976,2240,4736⟩
def InwardFinite65to128Tree370 : InwardFiniteTree := (.splitQ 486388759756013568 (.splitA 3328 (.splitA 2752 .leaf (.splitA 3008 .leaf .leaf)) (.splitA 3840 .leaf (.splitQ 432345564227567616 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 3840 (.splitQ 648518346341351424 (.splitA 3008 (.splitN 99 .leaf .leaf) (.splitQ 576460752303423488 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf))) (.splitN 99 (.splitA 3392 .leaf (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 3392 .leaf (.splitQ 792633534417207296 .leaf .leaf)))) (.splitQ 648518346341351424 (.splitQ 576460752303423488 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitQ 792633534417207296 (.splitQ 720575940379279360 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitN 99 .leaf (.splitA 4352 .leaf .leaf))))) .skip))
theorem InwardFinite65to128Pass370 : InwardFinite65to128Tree370.checkFold InwardFinite65to128Box370=true := by decide +kernel
theorem InwardFinite65to128Cert370 : InwardFinite65to128Box370.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree370 InwardFinite65to128Pass370

def InwardFinite65to128Box371 : InwardFiniteBox := ⟨99,100,378302368699121664,1152921504606846976,4736,6656⟩
def InwardFinite65to128Tree371 : InwardFiniteTree := (.splitQ 648518346341351424 (.splitQ 540431955284459520 (.splitA 5632 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 5632 (.splitA 5120 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitQ 1008806316530991104 (.splitQ 828662331436171264 (.splitA 5632 (.splitQ 756604737398243328 (.splitA 5120 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 99 .leaf .leaf)) (.splitQ 756604737398243328 (.splitQ 720575940379279360 (.splitA 6144 .leaf .leaf) .leaf) (.splitA 6144 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 5632 (.splitN 99 (.splitQ 900719925474099200 .leaf .skip) (.splitA 5120 .leaf .leaf)) (.splitN 99 (.splitQ 900719925474099200 (.splitA 6144 .leaf .leaf) .skip) (.splitA 6144 .leaf .leaf))) .skip)) .skip))
theorem InwardFinite65to128Pass371 : InwardFinite65to128Tree371.checkFold InwardFinite65to128Box371=true := by decide +kernel
theorem InwardFinite65to128Cert371 : InwardFinite65to128Box371.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree371 InwardFinite65to128Pass371

def InwardFinite65to128Box373 : InwardFiniteBox := ⟨101,104,56294995342131200,1152921504606846976,1152,1792⟩
def InwardFinite65to128Tree373 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 1472 .leaf .leaf) (.splitQ 207165582859042816 (.splitA 1472 .leaf .leaf) (.splitN 102 .leaf (.splitQ 756604737398243328 (.splitQ 270215977642229760 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass373 : InwardFinite65to128Tree373.checkFold InwardFinite65to128Box373=true := by decide +kernel
theorem InwardFinite65to128Cert373 : InwardFinite65to128Box373.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree373 InwardFinite65to128Pass373

def InwardFinite65to128Box375 : InwardFiniteBox := ⟨101,104,56294995342131200,252201579132747776,1792,6656⟩
def InwardFinite65to128Tree375 : InwardFiniteTree := (.splitA 3456 (.splitA 2496 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 2016 .leaf .leaf) .leaf) (.splitA 2016 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 2944 .leaf .leaf))) (.splitA 4736 (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) .leaf) (.splitQ 171136785840078848 (.splitQ 99079191802150912 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass375 : InwardFinite65to128Tree375.checkFold InwardFinite65to128Box375=true := by decide +kernel
theorem InwardFinite65to128Cert375 : InwardFinite65to128Box375.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree375 InwardFinite65to128Pass375

def InwardFinite65to128Box377 : InwardFiniteBox := ⟨101,104,252201579132747776,378302368699121664,1792,6656⟩
def InwardFinite65to128Tree377 : InwardFiniteTree := (.splitA 3456 (.splitA 2496 (.splitA 2240 (.splitN 102 .leaf .leaf) (.splitN 102 .leaf .leaf)) (.splitA 2944 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf))) (.splitA 4736 (.splitA 3904 .leaf (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 5632 .leaf .leaf)))
theorem InwardFinite65to128Pass377 : InwardFinite65to128Tree377.checkFold InwardFinite65to128Box377=true := by decide +kernel
theorem InwardFinite65to128Cert377 : InwardFinite65to128Box377.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree377 InwardFinite65to128Pass377

def InwardFinite65to128Box381 : InwardFiniteBox := ⟨101,102,378302368699121664,1152921504606846976,1792,2240⟩
def InwardFinite65to128Tree381 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass381 : InwardFinite65to128Tree381.checkFold InwardFinite65to128Box381=true := by decide +kernel
theorem InwardFinite65to128Cert381 : InwardFinite65to128Box381.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree381 InwardFinite65to128Pass381

def InwardFinite65to128Box383 : InwardFiniteBox := ⟨101,102,378302368699121664,486388759756013568,2240,4736⟩
def InwardFinite65to128Tree383 : InwardFiniteTree := (.splitA 3328 (.splitA 2752 .leaf (.splitA 3008 .leaf .leaf)) (.splitA 3840 .leaf (.splitQ 432345564227567616 .leaf .leaf)))
theorem InwardFinite65to128Pass383 : InwardFinite65to128Tree383.checkFold InwardFinite65to128Box383=true := by decide +kernel
theorem InwardFinite65to128Cert383 : InwardFinite65to128Box383.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree383 InwardFinite65to128Pass383

def InwardFinite65to128Box384 : InwardFiniteBox := ⟨101,102,486388759756013568,1152921504606846976,2240,4736⟩
def InwardFinite65to128Tree384 : InwardFiniteTree := (.splitQ 936748722493063168 (.splitA 3840 (.splitQ 648518346341351424 (.splitA 3008 (.splitA 2624 .leaf .leaf) (.splitQ 576460752303423488 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf))) (.splitN 101 (.splitA 3392 .leaf (.splitQ 792633534417207296 .leaf .leaf)) (.splitA 3392 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)))) (.splitQ 648518346341351424 (.splitQ 576460752303423488 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitQ 792633534417207296 (.splitQ 720575940379279360 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitN 101 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf))))) .skip)
theorem InwardFinite65to128Pass384 : InwardFinite65to128Tree384.checkFold InwardFinite65to128Box384=true := by decide +kernel
theorem InwardFinite65to128Cert384 : InwardFinite65to128Box384.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree384 InwardFinite65to128Pass384

def InwardFinite65to128Box386 : InwardFiniteBox := ⟨103,104,378302368699121664,486388759756013568,1792,4736⟩
def InwardFinite65to128Tree386 : InwardFiniteTree := (.splitA 2944 (.splitA 2560 (.splitA 2304 .leaf .leaf) .leaf) (.splitA 3648 (.splitA 3264 .leaf .leaf) (.splitA 4032 .leaf .leaf)))
theorem InwardFinite65to128Pass386 : InwardFinite65to128Tree386.checkFold InwardFinite65to128Box386=true := by decide +kernel
theorem InwardFinite65to128Cert386 : InwardFinite65to128Box386.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree386 InwardFinite65to128Pass386

def InwardFinite65to128Box387 : InwardFiniteBox := ⟨103,104,486388759756013568,1152921504606846976,1792,4736⟩
def InwardFinite65to128Tree387 : InwardFiniteTree := (.splitA 2240 .leaf (.splitQ 576460752303423488 (.splitA 3328 (.splitA 2752 .leaf .leaf) (.splitA 4096 (.splitA 3712 .leaf .leaf) .leaf)) (.splitQ 1008806316530991104 (.splitA 3840 (.splitQ 684547143360315392 (.splitA 3008 (.splitA 2624 .leaf .leaf) (.splitA 3392 .leaf .leaf)) (.splitN 103 (.splitA 3392 .leaf (.splitQ 828662331436171264 .leaf .leaf)) (.splitA 3392 .leaf (.splitQ 828662331436171264 .leaf .leaf)))) (.splitQ 792633534417207296 (.splitQ 684547143360315392 (.splitA 4352 (.splitQ 648518346341351424 .leaf .leaf) .leaf) (.splitA 4352 (.splitN 103 .leaf .leaf) (.splitN 103 .leaf .leaf))) (.splitN 103 (.splitQ 936748722493063168 (.splitA 4352 .leaf .leaf) .skip) (.splitQ 900719925474099200 (.splitA 4352 .leaf .leaf) .leaf)))) .skip)))
theorem InwardFinite65to128Pass387 : InwardFinite65to128Tree387.checkFold InwardFinite65to128Box387=true := by decide +kernel
theorem InwardFinite65to128Cert387 : InwardFinite65to128Box387.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree387 InwardFinite65to128Pass387

def InwardFinite65to128Box389 : InwardFiniteBox := ⟨101,104,378302368699121664,648518346341351424,4736,6656⟩
def InwardFinite65to128Tree389 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 5632 (.splitQ 486388759756013568 (.splitQ 432345564227567616 .leaf .leaf) .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 5632 (.splitN 102 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitQ 612489549322387456 (.splitA 6144 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass389 : InwardFinite65to128Tree389.checkFold InwardFinite65to128Box389=true := by decide +kernel
theorem InwardFinite65to128Cert389 : InwardFinite65to128Box389.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree389 InwardFinite65to128Pass389

def InwardFinite65to128Box392 : InwardFiniteBox := ⟨101,104,648518346341351424,828662331436171264,4736,6656⟩
def InwardFinite65to128Tree392 : InwardFiniteTree := (.splitA 5632 (.splitN 102 (.splitQ 756604737398243328 (.splitA 5120 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 5120 .leaf .leaf)) (.splitQ 756604737398243328 (.splitA 5120 .leaf (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 5120 .leaf .leaf))) (.splitQ 756604737398243328 (.splitN 102 (.splitQ 720575940379279360 (.splitA 6144 .leaf .leaf) .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 102 (.splitA 6144 .leaf .leaf) (.splitA 6144 .leaf .leaf))))
theorem InwardFinite65to128Pass392 : InwardFinite65to128Tree392.checkFold InwardFinite65to128Box392=true := by decide +kernel
theorem InwardFinite65to128Cert392 : InwardFinite65to128Box392.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree392 InwardFinite65to128Pass392

def InwardFinite65to128Box393 : InwardFiniteBox := ⟨101,104,828662331436171264,1008806316530991104,4736,6656⟩
def InwardFinite65to128Tree393 : InwardFiniteTree := (.splitN 102 (.splitQ 936748722493063168 (.splitA 5632 (.splitN 101 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitA 6144 (.splitN 101 .leaf .leaf) (.splitN 101 .leaf .leaf))) .skip) (.splitA 5632 (.splitQ 900719925474099200 (.splitN 103 .leaf .leaf) (.splitQ 972777519512027136 (.splitN 103 .leaf .leaf) .skip)) (.splitQ 900719925474099200 (.splitA 6144 .leaf .leaf) (.splitQ 972777519512027136 (.splitN 103 .leaf .leaf) .skip))))
theorem InwardFinite65to128Pass393 : InwardFinite65to128Tree393.checkFold InwardFinite65to128Box393=true := by decide +kernel
theorem InwardFinite65to128Cert393 : InwardFinite65to128Box393.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree393 InwardFinite65to128Pass393

def InwardFinite65to128Box394 : InwardFiniteBox := ⟨101,104,1008806316530991104,1152921504606846976,4736,6656⟩
def InwardFinite65to128Tree394 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass394 : InwardFinite65to128Tree394.checkFold InwardFinite65to128Box394=true := by decide +kernel
theorem InwardFinite65to128Cert394 : InwardFinite65to128Box394.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree394 InwardFinite65to128Pass394

def InwardFinite65to128Box396 : InwardFiniteBox := ⟨97,104,56294995342131200,540431955284459520,6656,12032⟩
def InwardFinite65to128Tree396 : InwardFiniteTree := (.splitQ 288230376151711744 (.splitQ 126100789566373888 (.splitA 8448 .leaf .leaf) (.splitQ 198158383604301824 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitA 10240 .leaf .leaf)))) (.splitA 8448 (.splitQ 414331165718085632 (.splitQ 342273571680157696 .leaf .leaf) (.splitA 7424 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf))) (.splitQ 414331165718085632 (.splitA 10240 (.splitQ 342273571680157696 .leaf .leaf) .leaf) (.splitA 10240 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)))))
theorem InwardFinite65to128Pass396 : InwardFinite65to128Tree396.checkFold InwardFinite65to128Box396=true := by decide +kernel
theorem InwardFinite65to128Cert396 : InwardFinite65to128Box396.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree396 InwardFinite65to128Pass396

def InwardFinite65to128Box400 : InwardFiniteBox := ⟨97,104,540431955284459520,828662331436171264,6656,8448⟩
def InwardFinite65to128Tree400 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitQ 648518346341351424 (.splitA 7424 (.splitN 100 (.splitQ 612489549322387456 .leaf .leaf) .leaf) (.splitQ 612489549322387456 (.splitN 100 .leaf .leaf) .leaf)) (.splitN 100 (.splitA 7424 (.splitN 98 .leaf .leaf) (.splitN 98 .leaf .leaf)) (.splitA 7424 .leaf .leaf))) (.splitN 100 (.splitA 7424 (.splitN 98 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitN 98 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf))) (.splitA 7424 (.splitN 102 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitQ 792633534417207296 (.splitN 102 .leaf .leaf) (.splitN 102 .leaf .leaf)))))
theorem InwardFinite65to128Pass400 : InwardFinite65to128Tree400.checkFold InwardFinite65to128Box400=true := by decide +kernel
theorem InwardFinite65to128Cert400 : InwardFinite65to128Box400.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree400 InwardFinite65to128Pass400

end SharpKL
