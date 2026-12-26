import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box362 : InwardFiniteBox := ⟨41,48,10696049115004928,216172782113783808,86016,131072⟩
def InwardFinite33to64Tree362 : InwardFiniteTree := (.splitQ 99079191802150912 (.splitQ 56294995342131200 (.splitQ 34902897112121344 (.splitQ 19140298416324608 .leaf (.splitQ 27021597764222976 .leaf .leaf)) (.splitQ 45035996273704960 .leaf .leaf)) (.splitQ 81064793292668928 (.splitQ 69805794224242688 (.splitA 108544 .leaf .leaf) .leaf) (.splitA 108544 .leaf .leaf))) (.splitQ 139611588448485376 (.splitQ 117093590311632896 (.splitA 108544 .leaf .leaf) (.splitA 108544 .leaf .leaf)) (.splitQ 171136785840078848 (.splitA 108544 (.splitQ 153122387330596864 .leaf .leaf) (.splitQ 153122387330596864 .leaf .leaf)) (.splitQ 198158383604301824 (.splitA 108544 (.splitQ 189151184349560832 .leaf .leaf) (.splitQ 189151184349560832 .leaf .leaf)) (.splitA 108544 .leaf .leaf)))))
theorem InwardFinite33to64Pass362 : InwardFinite33to64Tree362.check InwardFinite33to64Box362=true := by decide +kernel
theorem InwardFinite33to64Cert362 : InwardFinite33to64Box362.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree362 InwardFinite33to64Pass362

def InwardFinite33to64Box365 : InwardFiniteBox := ⟨41,48,216172782113783808,378302368699121664,86016,131072⟩
def InwardFinite33to64Tree365 : InwardFiniteTree := (.splitQ 306244774661193728 (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 108544 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 108544 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf))) (.splitA 108544 (.splitQ 288230376151711744 .leaf (.splitA 96256 .leaf .leaf)) (.splitQ 288230376151711744 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 108544 (.splitQ 324259173170675712 (.splitA 96256 .leaf .leaf) (.splitA 96256 .leaf .leaf)) (.splitQ 324259173170675712 .leaf (.splitA 118784 .leaf .leaf))) (.splitA 108544 (.splitQ 360287970189639680 (.splitA 96256 .leaf .leaf) (.splitA 96256 .leaf .leaf)) (.splitQ 360287970189639680 (.splitN 44 .leaf .leaf) (.splitN 44 .leaf .leaf)))))
theorem InwardFinite33to64Pass365 : InwardFinite33to64Tree365.check InwardFinite33to64Box365=true := by decide +kernel
theorem InwardFinite33to64Cert365 : InwardFinite33to64Box365.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree365 InwardFinite33to64Pass365

def InwardFinite33to64Box366 : InwardFiniteBox := ⟨41,48,378302368699121664,468374361246531584,86016,131072⟩
def InwardFinite33to64Tree366 : InwardFiniteTree := (.splitQ 432345564227567616 (.splitQ 414331165718085632 (.splitA 108544 (.splitQ 396316767208603648 (.splitN 44 (.splitN 41 .skip .leaf) .leaf) (.splitN 42 .skip (.splitA 96256 .leaf .leaf))) (.splitQ 396316767208603648 (.splitN 44 .leaf .leaf) (.splitN 42 .skip (.splitA 118784 .leaf .leaf)))) (.splitN 44 .skip (.splitN 45 .skip (.splitA 108544 .leaf .leaf)))) (.splitN 46 .skip (.splitQ 450359962737049600 (.splitN 47 .skip (.splitA 108544 .leaf .leaf)) .skip)))
theorem InwardFinite33to64Pass366 : InwardFinite33to64Tree366.check InwardFinite33to64Box366=true := by decide +kernel
theorem InwardFinite33to64Cert366 : InwardFinite33to64Box366.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree366 InwardFinite33to64Pass366

def InwardFinite33to64Box367 : InwardFiniteBox := ⟨41,48,468374361246531584,576460752303423488,86016,131072⟩
def InwardFinite33to64Tree367 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass367 : InwardFinite33to64Tree367.check InwardFinite33to64Box367=true := by decide +kernel
theorem InwardFinite33to64Cert367 : InwardFinite33to64Box367.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree367 InwardFinite33to64Pass367

def InwardFinite33to64Box371 : InwardFiniteBox := ⟨49,56,16,576460752303423488,0,51⟩
def InwardFinite33to64Tree371 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass371 : InwardFinite33to64Tree371.check InwardFinite33to64Box371=true := by decide +kernel
theorem InwardFinite33to64Cert371 : InwardFinite33to64Box371.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree371 InwardFinite33to64Pass371

def InwardFinite33to64Box373 : InwardFiniteBox := ⟨49,56,16,576460752303423488,51,200⟩
def InwardFinite33to64Tree373 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass373 : InwardFinite33to64Tree373.check InwardFinite33to64Box373=true := by decide +kernel
theorem InwardFinite33to64Cert373 : InwardFinite33to64Box373.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree373 InwardFinite33to64Pass373

def InwardFinite33to64Box375 : InwardFiniteBox := ⟨49,56,16,576460752303423488,200,528⟩
def InwardFinite33to64Tree375 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass375 : InwardFinite33to64Tree375.check InwardFinite33to64Box375=true := by decide +kernel
theorem InwardFinite33to64Cert375 : InwardFinite33to64Box375.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree375 InwardFinite33to64Pass375

def InwardFinite33to64Box377 : InwardFiniteBox := ⟨49,56,16,576460752303423488,528,1152⟩
def InwardFinite33to64Tree377 : InwardFiniteTree := (.splitN 52 .leaf .leaf)
theorem InwardFinite33to64Pass377 : InwardFinite33to64Tree377.check InwardFinite33to64Box377=true := by decide +kernel
theorem InwardFinite33to64Cert377 : InwardFinite33to64Box377.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree377 InwardFinite33to64Pass377

def InwardFinite33to64Box379 : InwardFiniteBox := ⟨49,56,16,229376,1152,12032⟩
def InwardFinite33to64Tree379 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass379 : InwardFinite33to64Tree379.check InwardFinite33to64Box379=true := by decide +kernel
theorem InwardFinite33to64Cert379 : InwardFinite33to64Box379.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree379 InwardFinite33to64Pass379

def InwardFinite33to64Box381 : InwardFiniteBox := ⟨49,56,229376,285212672,1152,12032⟩
def InwardFinite33to64Tree381 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass381 : InwardFinite33to64Tree381.check InwardFinite33to64Box381=true := by decide +kernel
theorem InwardFinite33to64Cert381 : InwardFinite33to64Box381.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree381 InwardFinite33to64Pass381

def InwardFinite33to64Box384 : InwardFiniteBox := ⟨49,52,285212672,60129542144,1152,12032⟩
def InwardFinite33to64Tree384 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite33to64Pass384 : InwardFinite33to64Tree384.check InwardFinite33to64Box384=true := by decide +kernel
theorem InwardFinite33to64Cert384 : InwardFinite33to64Box384.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree384 InwardFinite33to64Pass384

def InwardFinite33to64Box386 : InwardFiniteBox := ⟨49,52,60129542144,576460752303423488,1152,1984⟩
def InwardFinite33to64Tree386 : InwardFiniteTree := (.splitQ 3435973836800 .leaf (.splitQ 1407374883553280 .leaf (.splitN 50 .leaf .leaf)))
theorem InwardFinite33to64Pass386 : InwardFinite33to64Tree386.check InwardFinite33to64Box386=true := by decide +kernel
theorem InwardFinite33to64Cert386 : InwardFinite33to64Box386.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree386 InwardFinite33to64Pass386

def InwardFinite33to64Box388 : InwardFiniteBox := ⟨49,52,60129542144,3435973836800,1984,12032⟩
def InwardFinite33to64Tree388 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass388 : InwardFinite33to64Tree388.check InwardFinite33to64Box388=true := by decide +kernel
theorem InwardFinite33to64Cert388 : InwardFinite33to64Box388.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree388 InwardFinite33to64Pass388

def InwardFinite33to64Box390 : InwardFiniteBox := ⟨49,52,3435973836800,29273397577908224,1984,12032⟩
def InwardFinite33to64Tree390 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitQ 2955487255461888 .leaf (.splitA 2560 .leaf .leaf)) (.splitQ 2955487255461888 .leaf (.splitA 3840 .leaf .leaf))) (.splitA 7424 (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf)) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))))
theorem InwardFinite33to64Pass390 : InwardFinite33to64Tree390.check InwardFinite33to64Box390=true := by decide +kernel
theorem InwardFinite33to64Cert390 : InwardFinite33to64Box390.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree390 InwardFinite33to64Pass390

def InwardFinite33to64Box392 : InwardFiniteBox := ⟨49,52,29273397577908224,576460752303423488,1984,3200⟩
def InwardFinite33to64Tree392 : InwardFiniteTree := (.splitN 50 (.splitQ 60798594969501696 (.splitA 2560 .leaf .leaf) (.splitQ 324259173170675712 (.splitN 49 .leaf .leaf) .leaf)) (.splitQ 60798594969501696 (.splitA 2560 .leaf .leaf) (.splitQ 324259173170675712 (.splitQ 90071992547409920 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass392 : InwardFinite33to64Tree392.check InwardFinite33to64Box392=true := by decide +kernel
theorem InwardFinite33to64Cert392 : InwardFinite33to64Box392.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree392 InwardFinite33to64Pass392

def InwardFinite33to64Box394 : InwardFiniteBox := ⟨49,52,29273397577908224,130604389193744384,3200,12032⟩
def InwardFinite33to64Tree394 : InwardFiniteTree := (.splitA 6144 (.splitA 4224 (.splitQ 90071992547409920 (.splitQ 65302194596872192 (.splitA 3648 .leaf .leaf) (.splitA 3648 .leaf .leaf)) (.splitN 50 .leaf .leaf)) (.splitQ 90071992547409920 (.splitA 5120 (.splitQ 65302194596872192 .leaf .leaf) (.splitQ 65302194596872192 .leaf .leaf)) (.splitA 5120 (.splitN 50 .leaf .leaf) (.splitN 50 .leaf .leaf)))) (.splitA 8064 (.splitQ 90071992547409920 (.splitQ 65302194596872192 .leaf .leaf) (.splitA 7040 .leaf .leaf)) (.splitQ 90071992547409920 (.splitQ 65302194596872192 .leaf .leaf) (.splitA 9984 .leaf .leaf))))
theorem InwardFinite33to64Pass394 : InwardFinite33to64Tree394.check InwardFinite33to64Box394=true := by decide +kernel
theorem InwardFinite33to64Cert394 : InwardFinite33to64Box394.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree394 InwardFinite33to64Pass394

def InwardFinite33to64Box397 : InwardFiniteBox := ⟨49,50,130604389193744384,576460752303423488,3200,4224⟩
def InwardFinite33to64Tree397 : InwardFiniteTree := (.splitQ 189151184349560832 .leaf .leaf)
theorem InwardFinite33to64Pass397 : InwardFinite33to64Tree397.check InwardFinite33to64Box397=true := by decide +kernel
theorem InwardFinite33to64Cert397 : InwardFinite33to64Box397.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree397 InwardFinite33to64Pass397

def InwardFinite33to64Box399 : InwardFiniteBox := ⟨49,50,130604389193744384,189151184349560832,4224,12032⟩
def InwardFinite33to64Tree399 : InwardFiniteTree := (.splitA 7168 (.splitA 5632 (.splitA 4864 .leaf (.splitN 49 .leaf .leaf)) (.splitA 6400 .leaf .leaf)) (.splitA 8960 (.splitA 7808 .leaf .leaf) (.splitA 10496 .leaf .leaf)))
theorem InwardFinite33to64Pass399 : InwardFinite33to64Tree399.check InwardFinite33to64Box399=true := by decide +kernel
theorem InwardFinite33to64Cert399 : InwardFinite33to64Box399.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree399 InwardFinite33to64Pass399

end SharpKL
