import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box293 : InwardFiniteBox := ⟨89,92,540431955284459520,720575940379279360,7424,12032⟩
def InwardFinite65to128Tree293 : InwardFiniteTree := (.splitA 9216 (.splitQ 648518346341351424 (.splitQ 612489549322387456 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitN 90 (.splitA 8064 .leaf (.splitQ 684547143360315392 .leaf .leaf)) (.splitA 8064 .leaf .leaf))) (.splitQ 648518346341351424 (.splitA 10496 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 10496 (.splitN 90 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf))))
theorem InwardFinite65to128Pass293 : InwardFinite65to128Tree293.checkFold InwardFinite65to128Box293=true := by decide +kernel
theorem InwardFinite65to128Cert293 : InwardFinite65to128Box293.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree293 InwardFinite65to128Pass293

def InwardFinite65to128Box296 : InwardFiniteBox := ⟨89,92,720575940379279360,900719925474099200,7424,9216⟩
def InwardFinite65to128Tree296 : InwardFiniteTree := (.splitN 90 (.splitQ 828662331436171264 (.splitA 8448 (.splitQ 792633534417207296 (.splitN 89 .leaf .leaf) (.splitN 89 .leaf .leaf)) (.splitQ 792633534417207296 (.splitQ 756604737398243328 .leaf .leaf) .leaf)) .skip) (.splitQ 792633534417207296 (.splitA 8064 .leaf (.splitQ 756604737398243328 .leaf .leaf)) (.splitQ 864691128455135232 (.splitA 8064 (.splitN 91 .leaf .leaf) (.splitN 91 .leaf .leaf)) .skip)))
theorem InwardFinite65to128Pass296 : InwardFinite65to128Tree296.checkFold InwardFinite65to128Box296=true := by decide +kernel
theorem InwardFinite65to128Cert296 : InwardFinite65to128Box296.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree296 InwardFinite65to128Pass296

def InwardFinite65to128Box297 : InwardFiniteBox := ⟨89,92,720575940379279360,900719925474099200,9216,12032⟩
def InwardFinite65to128Tree297 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitA 10496 (.splitN 90 (.splitQ 792633534417207296 (.splitQ 756604737398243328 .leaf .leaf) .leaf) (.splitQ 792633534417207296 (.splitQ 756604737398243328 .leaf .leaf) .leaf)) (.splitQ 792633534417207296 (.splitN 90 (.splitQ 756604737398243328 .leaf .leaf) .leaf) (.splitN 90 .leaf .leaf))) (.splitN 91 .skip (.splitQ 864691128455135232 (.splitA 10496 .leaf .leaf) .skip)))
theorem InwardFinite65to128Pass297 : InwardFinite65to128Tree297.checkFold InwardFinite65to128Box297=true := by decide +kernel
theorem InwardFinite65to128Cert297 : InwardFinite65to128Box297.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree297 InwardFinite65to128Pass297

def InwardFinite65to128Box298 : InwardFiniteBox := ⟨89,92,900719925474099200,972777519512027136,7424,12032⟩
def InwardFinite65to128Tree298 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass298 : InwardFinite65to128Tree298.checkFold InwardFinite65to128Box298=true := by decide +kernel
theorem InwardFinite65to128Cert298 : InwardFinite65to128Box298.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree298 InwardFinite65to128Pass298

def InwardFinite65to128Box299 : InwardFiniteBox := ⟨89,92,972777519512027136,1152921504606846976,7424,12032⟩
def InwardFinite65to128Tree299 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass299 : InwardFinite65to128Tree299.checkFold InwardFinite65to128Box299=true := by decide +kernel
theorem InwardFinite65to128Cert299 : InwardFinite65to128Box299.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree299 InwardFinite65to128Pass299

def InwardFinite65to128Box301 : InwardFiniteBox := ⟨93,96,56294995342131200,1152921504606846976,1152,1984⟩
def InwardFinite65to128Tree301 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 1568 .leaf .leaf) (.splitN 94 (.splitQ 648518346341351424 (.splitQ 180143985094819840 (.splitA 1568 .leaf .leaf) (.splitN 93 .leaf .leaf)) .leaf) (.splitQ 648518346341351424 (.splitQ 180143985094819840 (.splitA 1568 .leaf .leaf) (.splitN 95 .leaf .leaf)) .leaf)))
theorem InwardFinite65to128Pass301 : InwardFinite65to128Tree301.checkFold InwardFinite65to128Box301=true := by decide +kernel
theorem InwardFinite65to128Cert301 : InwardFinite65to128Box301.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree301 InwardFinite65to128Pass301

def InwardFinite65to128Box303 : InwardFiniteBox := ⟨93,96,56294995342131200,252201579132747776,1984,12032⟩
def InwardFinite65to128Tree303 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitA 2560 (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 2240 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 2880 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 3840 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitA 3840 .leaf .leaf))) (.splitA 7424 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 6144 .leaf .leaf) .leaf) (.splitA 6144 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 99079191802150912 .leaf (.splitA 9216 .leaf .leaf)) (.splitA 9216 .leaf .leaf))))
theorem InwardFinite65to128Pass303 : InwardFinite65to128Tree303.checkFold InwardFinite65to128Box303=true := by decide +kernel
theorem InwardFinite65to128Cert303 : InwardFinite65to128Box303.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree303 InwardFinite65to128Pass303

def InwardFinite65to128Box306 : InwardFiniteBox := ⟨93,96,252201579132747776,378302368699121664,1984,7424⟩
def InwardFinite65to128Tree306 : InwardFiniteTree := (.splitA 3840 (.splitA 2880 (.splitA 2368 (.splitN 94 .leaf .leaf) (.splitN 94 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf))) (.splitA 3328 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf))) (.splitA 5504 (.splitA 4480 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitQ 324259173170675712 .leaf .leaf)))
theorem InwardFinite65to128Pass306 : InwardFinite65to128Tree306.checkFold InwardFinite65to128Box306=true := by decide +kernel
theorem InwardFinite65to128Cert306 : InwardFinite65to128Box306.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree306 InwardFinite65to128Pass306

def InwardFinite65to128Box311 : InwardFiniteBox := ⟨93,94,378302368699121664,900719925474099200,1984,4032⟩
def InwardFinite65to128Tree311 : InwardFiniteTree := (.splitQ 468374361246531584 (.splitA 2944 (.splitA 2432 .leaf .leaf) (.splitA 3456 .leaf .leaf)) (.splitN 93 (.splitA 2432 .leaf (.splitQ 612489549322387456 (.splitA 3200 .leaf (.splitQ 522417556774977536 .leaf .leaf)) (.splitA 3584 .leaf (.splitQ 684547143360315392 .leaf .leaf)))) (.splitA 2432 .leaf (.splitQ 612489549322387456 (.splitA 3200 .leaf (.splitQ 522417556774977536 .leaf .leaf)) (.splitA 3584 .leaf (.splitQ 684547143360315392 .leaf .leaf))))))
theorem InwardFinite65to128Pass311 : InwardFinite65to128Tree311.checkFold InwardFinite65to128Box311=true := by decide +kernel
theorem InwardFinite65to128Cert311 : InwardFinite65to128Box311.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree311 InwardFinite65to128Pass311

def InwardFinite65to128Box312 : InwardFiniteBox := ⟨93,94,378302368699121664,900719925474099200,4032,5504⟩
def InwardFinite65to128Tree312 : InwardFiniteTree := (.splitQ 558446353793941504 (.splitA 4736 (.splitQ 468374361246531584 .leaf (.splitA 4352 .leaf .leaf)) (.splitQ 468374361246531584 .leaf (.splitQ 522417556774977536 .leaf .leaf))) (.splitQ 720575940379279360 (.splitA 4736 (.splitQ 648518346341351424 (.splitN 93 .leaf .leaf) (.splitN 93 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 93 .leaf .leaf))) (.splitN 93 (.splitA 4736 .leaf (.splitQ 792633534417207296 .leaf .leaf)) (.splitA 4736 .leaf (.splitQ 792633534417207296 .leaf .leaf)))))
theorem InwardFinite65to128Pass312 : InwardFinite65to128Tree312.checkFold InwardFinite65to128Box312=true := by decide +kernel
theorem InwardFinite65to128Cert312 : InwardFinite65to128Box312.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree312 InwardFinite65to128Pass312

def InwardFinite65to128Box314 : InwardFiniteBox := ⟨95,96,378302368699121664,900719925474099200,1984,4032⟩
def InwardFinite65to128Tree314 : InwardFiniteTree := (.splitQ 468374361246531584 (.splitA 2944 (.splitA 2432 .leaf .leaf) (.splitA 3456 .leaf .leaf)) (.splitA 2432 .leaf (.splitQ 612489549322387456 (.splitA 3200 (.splitN 95 .leaf .leaf) (.splitA 3584 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 558446353793941504 .leaf .leaf))) (.splitN 95 (.splitA 3584 .leaf (.splitQ 684547143360315392 .leaf .leaf)) (.splitA 3584 .leaf (.splitQ 756604737398243328 .leaf .leaf))))))
theorem InwardFinite65to128Pass314 : InwardFinite65to128Tree314.checkFold InwardFinite65to128Box314=true := by decide +kernel
theorem InwardFinite65to128Cert314 : InwardFinite65to128Box314.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree314 InwardFinite65to128Pass314

def InwardFinite65to128Box315 : InwardFiniteBox := ⟨95,96,378302368699121664,900719925474099200,4032,5504⟩
def InwardFinite65to128Tree315 : InwardFiniteTree := (.splitQ 558446353793941504 (.splitA 4736 (.splitQ 468374361246531584 .leaf (.splitA 4352 .leaf .leaf)) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 720575940379279360 (.splitA 4736 (.splitQ 648518346341351424 (.splitA 4352 .leaf .leaf) (.splitN 95 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 95 .leaf .leaf))) (.splitA 4736 (.splitQ 792633534417207296 (.splitN 95 .leaf .leaf) (.splitN 95 .leaf .leaf)) (.splitQ 792633534417207296 (.splitN 95 .leaf .leaf) (.splitN 95 .leaf .leaf)))))
theorem InwardFinite65to128Pass315 : InwardFinite65to128Tree315.checkFold InwardFinite65to128Box315=true := by decide +kernel
theorem InwardFinite65to128Cert315 : InwardFinite65to128Box315.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree315 InwardFinite65to128Pass315

def InwardFinite65to128Box317 : InwardFiniteBox := ⟨93,96,378302368699121664,720575940379279360,5504,7424⟩
def InwardFinite65to128Tree317 : InwardFiniteTree := (.splitQ 576460752303423488 (.splitQ 468374361246531584 (.splitA 6400 .leaf .leaf) (.splitA 6400 (.splitQ 522417556774977536 .leaf (.splitN 94 .leaf .leaf)) (.splitQ 522417556774977536 .leaf .leaf))) (.splitA 6400 (.splitN 94 (.splitQ 648518346341351424 (.splitA 5888 .leaf .leaf) (.splitA 5888 .leaf .leaf)) (.splitQ 648518346341351424 .leaf (.splitA 5888 .leaf .leaf))) (.splitQ 648518346341351424 (.splitN 94 .leaf .leaf) (.splitN 94 (.splitA 6912 .leaf .leaf) (.splitA 6912 .leaf .leaf)))))
theorem InwardFinite65to128Pass317 : InwardFinite65to128Tree317.checkFold InwardFinite65to128Box317=true := by decide +kernel
theorem InwardFinite65to128Cert317 : InwardFinite65to128Box317.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree317 InwardFinite65to128Pass317

def InwardFinite65to128Box318 : InwardFiniteBox := ⟨93,96,720575940379279360,900719925474099200,5504,7424⟩
def InwardFinite65to128Tree318 : InwardFiniteTree := (.splitN 94 (.splitA 6400 (.splitQ 792633534417207296 (.splitN 93 .leaf .leaf) (.splitQ 864691128455135232 (.splitN 93 .leaf .leaf) .skip)) (.splitQ 792633534417207296 (.splitA 6912 .leaf .leaf) (.splitQ 864691128455135232 (.splitN 93 .leaf .leaf) .skip))) (.splitA 6400 (.splitQ 792633534417207296 (.splitN 95 .leaf .leaf) (.splitN 95 (.splitQ 864691128455135232 .leaf .skip) (.splitQ 828662331436171264 .leaf .leaf))) (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitA 6912 .leaf .leaf) (.splitN 95 .leaf .leaf)) (.splitN 95 .leaf .leaf))))
theorem InwardFinite65to128Pass318 : InwardFinite65to128Tree318.checkFold InwardFinite65to128Box318=true := by decide +kernel
theorem InwardFinite65to128Cert318 : InwardFinite65to128Box318.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree318 InwardFinite65to128Pass318

def InwardFinite65to128Box319 : InwardFiniteBox := ⟨93,96,900719925474099200,1152921504606846976,1984,7424⟩
def InwardFinite65to128Tree319 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass319 : InwardFinite65to128Tree319.checkFold InwardFinite65to128Box319=true := by decide +kernel
theorem InwardFinite65to128Cert319 : InwardFinite65to128Box319.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree319 InwardFinite65to128Pass319

def InwardFinite65to128Box321 : InwardFiniteBox := ⟨93,96,252201579132747776,540431955284459520,7424,12032⟩
def InwardFinite65to128Tree321 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 9216 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 9216 (.splitQ 450359962737049600 .leaf (.splitQ 504403158265495552 .leaf .leaf)) (.splitQ 450359962737049600 .leaf (.splitA 10496 .leaf .leaf))))
theorem InwardFinite65to128Pass321 : InwardFinite65to128Tree321.checkFold InwardFinite65to128Box321=true := by decide +kernel
theorem InwardFinite65to128Cert321 : InwardFinite65to128Box321.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree321 InwardFinite65to128Pass321

def InwardFinite65to128Box324 : InwardFiniteBox := ⟨93,96,540431955284459520,720575940379279360,7424,12032⟩
def InwardFinite65to128Tree324 : InwardFiniteTree := (.splitA 9216 (.splitQ 648518346341351424 (.splitQ 612489549322387456 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitA 8064 (.splitN 94 .leaf .leaf) (.splitN 94 .leaf .leaf))) (.splitQ 648518346341351424 (.splitA 10496 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 10496 (.splitQ 684547143360315392 .leaf .leaf) .leaf)))
theorem InwardFinite65to128Pass324 : InwardFinite65to128Tree324.checkFold InwardFinite65to128Box324=true := by decide +kernel
theorem InwardFinite65to128Cert324 : InwardFinite65to128Box324.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree324 InwardFinite65to128Pass324

def InwardFinite65to128Box327 : InwardFiniteBox := ⟨93,96,720575940379279360,900719925474099200,7424,9216⟩
def InwardFinite65to128Tree327 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitN 94 (.splitA 8064 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 (.splitQ 756604737398243328 .leaf .leaf) .leaf)) (.splitA 8064 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf))) (.splitN 94 (.splitQ 864691128455135232 (.splitA 8064 .leaf .leaf) .skip) (.splitA 8064 (.splitN 95 .leaf .leaf) (.splitN 95 .leaf .leaf))))
theorem InwardFinite65to128Pass327 : InwardFinite65to128Tree327.checkFold InwardFinite65to128Box327=true := by decide +kernel
theorem InwardFinite65to128Cert327 : InwardFinite65to128Box327.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree327 InwardFinite65to128Pass327

end SharpKL
