import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box328 : InwardFiniteBox := ⟨93,96,720575940379279360,900719925474099200,9216,12032⟩
def InwardFinite65to128Tree328 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitA 10496 (.splitQ 792633534417207296 (.splitN 94 .leaf .leaf) (.splitN 94 .leaf .leaf)) (.splitQ 792633534417207296 (.splitQ 756604737398243328 .leaf .leaf) .leaf)) (.splitA 10496 (.splitN 94 (.splitQ 864691128455135232 .leaf .skip) (.splitQ 864691128455135232 .leaf .leaf)) (.splitN 94 (.splitQ 864691128455135232 .leaf .skip) (.splitQ 864691128455135232 .leaf .leaf))))
theorem InwardFinite65to128Pass328 : InwardFinite65to128Tree328.checkFold InwardFinite65to128Box328=true := by decide +kernel
theorem InwardFinite65to128Cert328 : InwardFinite65to128Box328.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree328 InwardFinite65to128Pass328

def InwardFinite65to128Box329 : InwardFiniteBox := ⟨93,96,900719925474099200,972777519512027136,7424,12032⟩
def InwardFinite65to128Tree329 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass329 : InwardFinite65to128Tree329.checkFold InwardFinite65to128Box329=true := by decide +kernel
theorem InwardFinite65to128Cert329 : InwardFinite65to128Box329.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree329 InwardFinite65to128Pass329

def InwardFinite65to128Box330 : InwardFiniteBox := ⟨93,96,972777519512027136,1152921504606846976,7424,12032⟩
def InwardFinite65to128Tree330 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass330 : InwardFinite65to128Tree330.checkFold InwardFinite65to128Box330=true := by decide +kernel
theorem InwardFinite65to128Cert330 : InwardFinite65to128Box330.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree330 InwardFinite65to128Pass330

def InwardFinite65to128Box333 : InwardFiniteBox := ⟨97,112,16,1152921504606846976,0,51⟩
def InwardFinite65to128Tree333 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass333 : InwardFinite65to128Tree333.checkFold InwardFinite65to128Box333=true := by decide +kernel
theorem InwardFinite65to128Cert333 : InwardFinite65to128Box333.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree333 InwardFinite65to128Pass333

def InwardFinite65to128Box336 : InwardFiniteBox := ⟨97,104,16,1152921504606846976,51,200⟩
def InwardFinite65to128Tree336 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass336 : InwardFinite65to128Tree336.checkFold InwardFinite65to128Box336=true := by decide +kernel
theorem InwardFinite65to128Cert336 : InwardFinite65to128Box336.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree336 InwardFinite65to128Pass336

def InwardFinite65to128Box338 : InwardFiniteBox := ⟨97,104,16,1152921504606846976,200,528⟩
def InwardFinite65to128Tree338 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass338 : InwardFinite65to128Tree338.checkFold InwardFinite65to128Box338=true := by decide +kernel
theorem InwardFinite65to128Cert338 : InwardFinite65to128Box338.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree338 InwardFinite65to128Pass338

def InwardFinite65to128Box340 : InwardFiniteBox := ⟨97,104,16,262144,528,12032⟩
def InwardFinite65to128Tree340 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite65to128Pass340 : InwardFinite65to128Tree340.checkFold InwardFinite65to128Box340=true := by decide +kernel
theorem InwardFinite65to128Cert340 : InwardFinite65to128Box340.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree340 InwardFinite65to128Pass340

def InwardFinite65to128Box342 : InwardFiniteBox := ⟨97,104,262144,1152921504606846976,528,1152⟩
def InwardFinite65to128Tree342 : InwardFiniteTree := (.splitQ 402653184 .leaf (.splitQ 94489280512 .leaf (.splitQ 5497558138880 .leaf (.splitN 100 (.splitQ 2533274790395904 .leaf (.splitN 98 (.splitQ 11821949021847552 .leaf .leaf) (.splitQ 11821949021847552 .leaf .leaf))) (.splitQ 2533274790395904 .leaf (.splitN 102 (.splitQ 11821949021847552 .leaf .leaf) (.splitQ 11821949021847552 .leaf .leaf)))))))
theorem InwardFinite65to128Pass342 : InwardFinite65to128Tree342.checkFold InwardFinite65to128Box342=true := by decide +kernel
theorem InwardFinite65to128Cert342 : InwardFinite65to128Box342.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree342 InwardFinite65to128Pass342

def InwardFinite65to128Box344 : InwardFiniteBox := ⟨97,104,262144,402653184,1152,12032⟩
def InwardFinite65to128Tree344 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass344 : InwardFinite65to128Tree344.checkFold InwardFinite65to128Box344=true := by decide +kernel
theorem InwardFinite65to128Cert344 : InwardFinite65to128Box344.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree344 InwardFinite65to128Pass344

def InwardFinite65to128Box346 : InwardFiniteBox := ⟨97,104,402653184,94489280512,1152,12032⟩
def InwardFinite65to128Tree346 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass346 : InwardFinite65to128Tree346.checkFold InwardFinite65to128Box346=true := by decide +kernel
theorem InwardFinite65to128Cert346 : InwardFinite65to128Box346.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree346 InwardFinite65to128Pass346

def InwardFinite65to128Box348 : InwardFiniteBox := ⟨97,104,94489280512,5497558138880,1152,12032⟩
def InwardFinite65to128Tree348 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass348 : InwardFinite65to128Tree348.checkFold InwardFinite65to128Box348=true := by decide +kernel
theorem InwardFinite65to128Cert348 : InwardFinite65to128Box348.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree348 InwardFinite65to128Pass348

def InwardFinite65to128Box350 : InwardFiniteBox := ⟨97,104,5497558138880,56294995342131200,1152,12032⟩
def InwardFinite65to128Tree350 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitQ 5348024557502464 .leaf (.splitA 1568 (.splitQ 30399297484750848 .leaf .leaf) .leaf)) (.splitA 2752 (.splitQ 5348024557502464 .leaf .leaf) (.splitQ 5348024557502464 .leaf .leaf))) (.splitA 6656 (.splitQ 5348024557502464 .leaf (.splitA 4864 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf))))
theorem InwardFinite65to128Pass350 : InwardFinite65to128Tree350.checkFold InwardFinite65to128Box350=true := by decide +kernel
theorem InwardFinite65to128Cert350 : InwardFinite65to128Box350.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree350 InwardFinite65to128Pass350

def InwardFinite65to128Box354 : InwardFiniteBox := ⟨97,100,56294995342131200,1152921504606846976,1152,1792⟩
def InwardFinite65to128Tree354 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 1472 .leaf .leaf) (.splitN 98 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)))
theorem InwardFinite65to128Pass354 : InwardFinite65to128Tree354.checkFold InwardFinite65to128Box354=true := by decide +kernel
theorem InwardFinite65to128Cert354 : InwardFinite65to128Box354.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree354 InwardFinite65to128Pass354

def InwardFinite65to128Box356 : InwardFiniteBox := ⟨97,100,56294995342131200,252201579132747776,1792,6656⟩
def InwardFinite65to128Tree356 : InwardFiniteTree := (.splitA 3456 (.splitA 2496 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 2016 .leaf .leaf) (.splitA 2016 .leaf .leaf)) (.splitA 2016 .leaf (.splitA 2240 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 2944 .leaf .leaf))) (.splitA 4736 (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 3904 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass356 : InwardFinite65to128Tree356.checkFold InwardFinite65to128Box356=true := by decide +kernel
theorem InwardFinite65to128Cert356 : InwardFinite65to128Box356.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree356 InwardFinite65to128Pass356

def InwardFinite65to128Box358 : InwardFiniteBox := ⟨97,100,252201579132747776,378302368699121664,1792,6656⟩
def InwardFinite65to128Tree358 : InwardFiniteTree := (.splitA 3456 (.splitA 2496 (.splitN 98 (.splitA 2240 .leaf .leaf) (.splitA 2240 .leaf .leaf)) (.splitA 2944 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf))) (.splitA 4736 (.splitA 3904 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 5632 (.splitQ 324259173170675712 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass358 : InwardFinite65to128Tree358.checkFold InwardFinite65to128Box358=true := by decide +kernel
theorem InwardFinite65to128Cert358 : InwardFinite65to128Box358.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree358 InwardFinite65to128Pass358

def InwardFinite65to128Box363 : InwardFiniteBox := ⟨97,98,378302368699121664,900719925474099200,1792,3648⟩
def InwardFinite65to128Tree363 : InwardFiniteTree := (.splitQ 468374361246531584 (.splitA 2560 .leaf (.splitA 3072 .leaf .leaf)) (.splitA 2048 .leaf (.splitN 97 (.splitQ 522417556774977536 (.splitA 2816 .leaf .leaf) (.splitA 2432 .leaf (.splitQ 684547143360315392 (.splitA 3008 .leaf (.splitQ 612489549322387456 .leaf .leaf)) .leaf))) (.splitQ 612489549322387456 (.splitA 2816 .leaf (.splitA 3200 .leaf .leaf)) (.splitA 2432 .leaf (.splitQ 684547143360315392 .leaf .leaf))))))
theorem InwardFinite65to128Pass363 : InwardFinite65to128Tree363.checkFold InwardFinite65to128Box363=true := by decide +kernel
theorem InwardFinite65to128Cert363 : InwardFinite65to128Box363.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree363 InwardFinite65to128Pass363

def InwardFinite65to128Box364 : InwardFiniteBox := ⟨97,98,378302368699121664,900719925474099200,3648,4736⟩
def InwardFinite65to128Tree364 : InwardFiniteTree := (.splitQ 558446353793941504 (.splitQ 468374361246531584 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitA 4352 .leaf .leaf))) (.splitQ 720575940379279360 (.splitQ 648518346341351424 (.splitA 4032 .leaf (.splitA 4352 .leaf .leaf)) (.splitA 4352 (.splitN 97 .leaf .leaf) .leaf)) (.splitN 97 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf))))
theorem InwardFinite65to128Pass364 : InwardFinite65to128Tree364.checkFold InwardFinite65to128Box364=true := by decide +kernel
theorem InwardFinite65to128Cert364 : InwardFinite65to128Box364.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree364 InwardFinite65to128Pass364

def InwardFinite65to128Box365 : InwardFiniteBox := ⟨97,98,378302368699121664,900719925474099200,4736,6656⟩
def InwardFinite65to128Tree365 : InwardFiniteTree := (.splitQ 558446353793941504 (.splitA 5632 (.splitQ 468374361246531584 .leaf (.splitA 5120 .leaf .leaf)) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 720575940379279360 (.splitA 5632 (.splitQ 648518346341351424 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitA 6144 .leaf .leaf))) (.splitA 5632 (.splitQ 792633534417207296 (.splitN 97 .leaf .leaf) (.splitN 97 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf))) (.splitQ 828662331436171264 (.splitA 6144 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitN 97 .leaf (.splitA 6144 .leaf .leaf))))))
theorem InwardFinite65to128Pass365 : InwardFinite65to128Tree365.checkFold InwardFinite65to128Box365=true := by decide +kernel
theorem InwardFinite65to128Cert365 : InwardFinite65to128Box365.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree365 InwardFinite65to128Pass365

end SharpKL
