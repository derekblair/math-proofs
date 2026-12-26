import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box255 : InwardFiniteBox := ⟨89,96,262144,1152921504606846976,528,1152⟩
def InwardFinite65to128Tree255 : InwardFiniteTree := (.splitQ 402653184 .leaf (.splitQ 94489280512 .leaf (.splitN 92 (.splitQ 5497558138880 .leaf (.splitQ 2533274790395904 .leaf (.splitN 90 .leaf .leaf))) (.splitQ 5497558138880 .leaf (.splitQ 2533274790395904 .leaf (.splitN 94 .leaf (.splitQ 11821949021847552 .leaf .leaf)))))))
theorem InwardFinite65to128Pass255 : InwardFinite65to128Tree255.checkFold InwardFinite65to128Box255=true := by decide +kernel
theorem InwardFinite65to128Cert255 : InwardFinite65to128Box255.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree255 InwardFinite65to128Pass255

def InwardFinite65to128Box257 : InwardFiniteBox := ⟨89,96,262144,402653184,1152,12032⟩
def InwardFinite65to128Tree257 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass257 : InwardFinite65to128Tree257.checkFold InwardFinite65to128Box257=true := by decide +kernel
theorem InwardFinite65to128Cert257 : InwardFinite65to128Box257.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree257 InwardFinite65to128Pass257

def InwardFinite65to128Box259 : InwardFiniteBox := ⟨89,96,402653184,94489280512,1152,12032⟩
def InwardFinite65to128Tree259 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass259 : InwardFinite65to128Tree259.checkFold InwardFinite65to128Box259=true := by decide +kernel
theorem InwardFinite65to128Cert259 : InwardFinite65to128Box259.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree259 InwardFinite65to128Pass259

def InwardFinite65to128Box261 : InwardFiniteBox := ⟨89,96,94489280512,5497558138880,1152,12032⟩
def InwardFinite65to128Tree261 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass261 : InwardFinite65to128Tree261.checkFold InwardFinite65to128Box261=true := by decide +kernel
theorem InwardFinite65to128Cert261 : InwardFinite65to128Box261.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree261 InwardFinite65to128Pass261

def InwardFinite65to128Box263 : InwardFiniteBox := ⟨89,96,5497558138880,56294995342131200,1152,12032⟩
def InwardFinite65to128Tree263 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitA 1568 (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf))) (.splitA 2752 (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf)) (.splitQ 5348024557502464 .leaf .leaf))) (.splitA 6656 (.splitQ 5348024557502464 .leaf (.splitA 4864 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 (.splitA 8448 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass263 : InwardFinite65to128Tree263.checkFold InwardFinite65to128Box263=true := by decide +kernel
theorem InwardFinite65to128Cert263 : InwardFinite65to128Box263.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree263 InwardFinite65to128Pass263

def InwardFinite65to128Box266 : InwardFiniteBox := ⟨89,92,56294995342131200,1152921504606846976,1152,1984⟩
def InwardFinite65to128Tree266 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 1568 .leaf .leaf) (.splitN 90 (.splitQ 648518346341351424 (.splitQ 180143985094819840 (.splitA 1568 .leaf .leaf) .leaf) .leaf) (.splitQ 648518346341351424 (.splitQ 180143985094819840 (.splitA 1568 .leaf .leaf) (.splitN 91 .leaf .leaf)) .leaf)))
theorem InwardFinite65to128Pass266 : InwardFinite65to128Tree266.checkFold InwardFinite65to128Box266=true := by decide +kernel
theorem InwardFinite65to128Cert266 : InwardFinite65to128Box266.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree266 InwardFinite65to128Pass266

def InwardFinite65to128Box268 : InwardFiniteBox := ⟨89,92,56294995342131200,252201579132747776,1984,12032⟩
def InwardFinite65to128Tree268 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitA 2560 (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 2240 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 126100789566373888 .leaf .leaf) (.splitA 2880 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 3840 (.splitQ 126100789566373888 .leaf .leaf) (.splitQ 126100789566373888 .leaf .leaf)) (.splitA 3840 .leaf .leaf))) (.splitA 7424 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 6144 .leaf .leaf) .leaf) (.splitA 6144 .leaf .leaf)) (.splitQ 171136785840078848 (.splitQ 99079191802150912 .leaf (.splitA 9216 .leaf .leaf)) (.splitA 9216 .leaf .leaf))))
theorem InwardFinite65to128Pass268 : InwardFinite65to128Tree268.checkFold InwardFinite65to128Box268=true := by decide +kernel
theorem InwardFinite65to128Cert268 : InwardFinite65to128Box268.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree268 InwardFinite65to128Pass268

def InwardFinite65to128Box271 : InwardFiniteBox := ⟨89,92,252201579132747776,378302368699121664,1984,7424⟩
def InwardFinite65to128Tree271 : InwardFiniteTree := (.splitA 3840 (.splitA 2880 (.splitN 90 (.splitA 2368 .leaf (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 2368 .leaf (.splitQ 324259173170675712 .leaf .leaf))) (.splitA 3328 (.splitQ 324259173170675712 (.splitN 90 .leaf .leaf) (.splitN 90 .leaf .leaf)) (.splitQ 324259173170675712 .leaf .leaf))) (.splitA 5504 (.splitA 4480 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitQ 324259173170675712 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf))))
theorem InwardFinite65to128Pass271 : InwardFinite65to128Tree271.checkFold InwardFinite65to128Box271=true := by decide +kernel
theorem InwardFinite65to128Cert271 : InwardFinite65to128Box271.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree271 InwardFinite65to128Pass271

def InwardFinite65to128Box276 : InwardFiniteBox := ⟨89,90,378302368699121664,900719925474099200,1984,2624⟩
def InwardFinite65to128Tree276 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass276 : InwardFinite65to128Tree276.checkFold InwardFinite65to128Box276=true := by decide +kernel
theorem InwardFinite65to128Cert276 : InwardFinite65to128Box276.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree276 InwardFinite65to128Pass276

def InwardFinite65to128Box278 : InwardFiniteBox := ⟨89,90,378302368699121664,468374361246531584,2624,5504⟩
def InwardFinite65to128Tree278 : InwardFiniteTree := (.splitA 3712 (.splitA 3136 .leaf .leaf) (.splitA 4352 (.splitQ 432345564227567616 .leaf .leaf) (.splitA 4864 .leaf .leaf)))
theorem InwardFinite65to128Pass278 : InwardFinite65to128Tree278.checkFold InwardFinite65to128Box278=true := by decide +kernel
theorem InwardFinite65to128Cert278 : InwardFinite65to128Box278.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree278 InwardFinite65to128Pass278

def InwardFinite65to128Box279 : InwardFiniteBox := ⟨89,90,468374361246531584,900719925474099200,2624,5504⟩
def InwardFinite65to128Tree279 : InwardFiniteTree := (.splitA 4352 (.splitQ 612489549322387456 (.splitA 3776 (.splitA 3200 .leaf (.splitQ 522417556774977536 .leaf .leaf)) (.splitQ 558446353793941504 (.splitN 89 .leaf .leaf) .leaf)) (.splitQ 828662331436171264 (.splitN 89 (.splitA 3776 .leaf .leaf) (.splitA 3776 .leaf (.splitQ 720575940379279360 .leaf .leaf))) .skip)) (.splitQ 612489549322387456 (.splitQ 558446353793941504 (.splitA 4864 .leaf (.splitQ 522417556774977536 .leaf .leaf)) (.splitA 4864 .leaf .leaf)) (.splitQ 828662331436171264 (.splitQ 720575940379279360 (.splitA 4864 (.splitN 89 .leaf .leaf) (.splitN 89 .leaf .leaf)) (.splitN 89 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf))) .skip)))
theorem InwardFinite65to128Pass279 : InwardFinite65to128Tree279.checkFold InwardFinite65to128Box279=true := by decide +kernel
theorem InwardFinite65to128Cert279 : InwardFinite65to128Box279.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree279 InwardFinite65to128Pass279

def InwardFinite65to128Box281 : InwardFiniteBox := ⟨91,92,378302368699121664,900719925474099200,1984,4032⟩
def InwardFinite65to128Tree281 : InwardFiniteTree := (.splitQ 468374361246531584 (.splitA 2944 (.splitA 2432 .leaf .leaf) (.splitA 3456 .leaf .leaf)) (.splitN 91 (.splitA 2432 .leaf (.splitQ 522417556774977536 (.splitA 3200 .leaf .leaf) (.splitQ 576460752303423488 (.splitA 3200 .leaf .leaf) (.splitA 2816 .leaf (.splitQ 648518346341351424 .leaf .leaf))))) (.splitA 2432 .leaf (.splitQ 612489549322387456 (.splitA 3200 .leaf (.splitQ 522417556774977536 .leaf .leaf)) (.splitA 2816 .leaf (.splitQ 684547143360315392 .leaf .leaf))))))
theorem InwardFinite65to128Pass281 : InwardFinite65to128Tree281.checkFold InwardFinite65to128Box281=true := by decide +kernel
theorem InwardFinite65to128Cert281 : InwardFinite65to128Box281.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree281 InwardFinite65to128Pass281

def InwardFinite65to128Box282 : InwardFiniteBox := ⟨91,92,378302368699121664,900719925474099200,4032,5504⟩
def InwardFinite65to128Tree282 : InwardFiniteTree := (.splitQ 558446353793941504 (.splitA 4736 (.splitQ 468374361246531584 .leaf (.splitA 4352 .leaf .leaf)) (.splitQ 468374361246531584 .leaf (.splitQ 522417556774977536 .leaf .leaf))) (.splitQ 720575940379279360 (.splitA 4736 (.splitQ 648518346341351424 (.splitN 91 .leaf .leaf) (.splitN 91 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 91 .leaf .leaf))) (.splitN 91 (.splitQ 828662331436171264 (.splitA 4736 .leaf .leaf) .skip) (.splitA 4736 .leaf (.splitQ 792633534417207296 .leaf .leaf)))))
theorem InwardFinite65to128Pass282 : InwardFinite65to128Tree282.checkFold InwardFinite65to128Box282=true := by decide +kernel
theorem InwardFinite65to128Cert282 : InwardFinite65to128Box282.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree282 InwardFinite65to128Pass282

def InwardFinite65to128Box284 : InwardFiniteBox := ⟨89,92,378302368699121664,558446353793941504,5504,7424⟩
def InwardFinite65to128Tree284 : InwardFiniteTree := (.splitQ 468374361246531584 (.splitA 6400 (.splitQ 432345564227567616 .leaf .leaf) .leaf) (.splitA 6400 (.splitN 90 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)) (.splitQ 522417556774977536 .leaf .leaf)))
theorem InwardFinite65to128Pass284 : InwardFinite65to128Tree284.checkFold InwardFinite65to128Box284=true := by decide +kernel
theorem InwardFinite65to128Cert284 : InwardFinite65to128Box284.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree284 InwardFinite65to128Pass284

def InwardFinite65to128Box286 : InwardFiniteBox := ⟨89,92,558446353793941504,720575940379279360,5504,7424⟩
def InwardFinite65to128Tree286 : InwardFiniteTree := (.splitA 6400 (.splitN 90 (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 89 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 91 .leaf .leaf))) (.splitQ 648518346341351424 (.splitN 90 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitN 90 (.splitA 6912 .leaf .leaf) (.splitA 6912 .leaf .leaf))))
theorem InwardFinite65to128Pass286 : InwardFinite65to128Tree286.checkFold InwardFinite65to128Box286=true := by decide +kernel
theorem InwardFinite65to128Cert286 : InwardFinite65to128Box286.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree286 InwardFinite65to128Pass286

def InwardFinite65to128Box287 : InwardFiniteBox := ⟨89,92,720575940379279360,900719925474099200,5504,7424⟩
def InwardFinite65to128Tree287 : InwardFiniteTree := (.splitN 90 (.splitQ 828662331436171264 (.splitA 6400 (.splitN 89 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 .leaf .leaf)) (.splitN 89 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 .leaf (.splitA 6912 .leaf .leaf)))) .skip) (.splitA 6400 (.splitQ 792633534417207296 (.splitN 91 .leaf .leaf) (.splitQ 864691128455135232 (.splitN 91 .leaf .leaf) .skip)) (.splitQ 792633534417207296 (.splitN 91 (.splitA 6912 .leaf .leaf) .leaf) (.splitQ 864691128455135232 (.splitN 91 .leaf .leaf) .skip))))
theorem InwardFinite65to128Pass287 : InwardFinite65to128Tree287.checkFold InwardFinite65to128Box287=true := by decide +kernel
theorem InwardFinite65to128Cert287 : InwardFinite65to128Box287.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree287 InwardFinite65to128Pass287

def InwardFinite65to128Box288 : InwardFiniteBox := ⟨89,92,900719925474099200,1152921504606846976,1984,7424⟩
def InwardFinite65to128Tree288 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass288 : InwardFinite65to128Tree288.checkFold InwardFinite65to128Box288=true := by decide +kernel
theorem InwardFinite65to128Cert288 : InwardFinite65to128Box288.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree288 InwardFinite65to128Pass288

def InwardFinite65to128Box290 : InwardFiniteBox := ⟨89,92,252201579132747776,540431955284459520,7424,12032⟩
def InwardFinite65to128Tree290 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 9216 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 9216 (.splitQ 450359962737049600 .leaf (.splitQ 504403158265495552 .leaf .leaf)) (.splitQ 450359962737049600 .leaf (.splitA 10496 .leaf .leaf))))
theorem InwardFinite65to128Pass290 : InwardFinite65to128Tree290.checkFold InwardFinite65to128Box290=true := by decide +kernel
theorem InwardFinite65to128Cert290 : InwardFinite65to128Box290.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree290 InwardFinite65to128Pass290

end SharpKL
