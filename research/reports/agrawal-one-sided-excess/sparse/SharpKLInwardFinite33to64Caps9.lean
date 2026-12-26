import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box330 : InwardFiniteBox := ⟨41,44,378302368699121664,468374361246531584,22016,34816⟩
def InwardFinite33to64Tree330 : InwardFiniteTree := (.splitQ 414331165718085632 (.splitN 41 .skip (.splitA 27648 (.splitN 42 (.splitQ 396316767208603648 .leaf .skip) (.splitA 24576 (.splitN 43 .leaf .leaf) (.splitN 43 .leaf .leaf))) (.splitA 30720 (.splitN 42 .leaf (.splitQ 396316767208603648 .leaf .leaf)) (.splitN 42 .leaf (.splitQ 396316767208603648 .leaf .leaf))))) .skip)
theorem InwardFinite33to64Pass330 : InwardFinite33to64Tree330.check InwardFinite33to64Box330=true := by decide +kernel
theorem InwardFinite33to64Cert330 : InwardFinite33to64Box330.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree330 InwardFinite33to64Pass330

def InwardFinite33to64Box331 : InwardFiniteBox := ⟨45,48,378302368699121664,468374361246531584,22016,34816⟩
def InwardFinite33to64Tree331 : InwardFiniteTree := (.splitA 27648 (.splitQ 432345564227567616 (.splitN 46 (.splitA 24576 (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) .leaf) (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) .leaf)) (.splitA 24576 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf))) (.splitN 47 .skip (.splitQ 450359962737049600 .leaf .skip))) (.splitQ 432345564227567616 (.splitN 46 (.splitQ 414331165718085632 (.splitA 30720 .leaf .leaf) (.splitN 45 .skip .leaf)) (.splitQ 414331165718085632 (.splitA 30720 .leaf .leaf) .leaf)) (.splitN 47 .skip (.splitQ 450359962737049600 .leaf .skip))))
theorem InwardFinite33to64Pass331 : InwardFinite33to64Tree331.check InwardFinite33to64Box331=true := by decide +kernel
theorem InwardFinite33to64Cert331 : InwardFinite33to64Box331.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree331 InwardFinite33to64Pass331

def InwardFinite33to64Box334 : InwardFiniteBox := ⟨41,48,216172782113783808,306244774661193728,34816,59392⟩
def InwardFinite33to64Tree334 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitA 47104 (.splitQ 243194379878006784 (.splitA 40960 .leaf .leaf) (.splitA 40960 .leaf .leaf)) (.splitQ 243194379878006784 (.splitA 53248 .leaf .leaf) (.splitA 53248 .leaf .leaf))) (.splitA 47104 (.splitA 40960 (.splitN 44 (.splitQ 288230376151711744 .leaf .leaf) .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitQ 288230376151711744 .leaf (.splitA 53248 .leaf .leaf))))
theorem InwardFinite33to64Pass334 : InwardFinite33to64Tree334.check InwardFinite33to64Box334=true := by decide +kernel
theorem InwardFinite33to64Cert334 : InwardFinite33to64Box334.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree334 InwardFinite33to64Pass334

def InwardFinite33to64Box335 : InwardFiniteBox := ⟨41,48,306244774661193728,378302368699121664,34816,59392⟩
def InwardFinite33to64Tree335 : InwardFiniteTree := (.splitA 47104 (.splitQ 342273571680157696 (.splitN 44 (.splitA 40960 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 40960 .leaf .leaf)) (.splitN 44 (.splitA 40960 (.splitN 42 (.splitQ 360287970189639680 .leaf .leaf) .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 40960 (.splitQ 360287970189639680 .leaf .leaf) .leaf))) (.splitQ 342273571680157696 (.splitQ 324259173170675712 (.splitA 53248 .leaf .leaf) (.splitN 44 .leaf .leaf)) (.splitN 44 (.splitQ 360287970189639680 (.splitA 53248 .leaf .leaf) (.splitA 53248 .leaf .leaf)) (.splitQ 360287970189639680 .leaf .leaf))))
theorem InwardFinite33to64Pass335 : InwardFinite33to64Tree335.check InwardFinite33to64Box335=true := by decide +kernel
theorem InwardFinite33to64Cert335 : InwardFinite33to64Box335.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree335 InwardFinite33to64Pass335

def InwardFinite33to64Box336 : InwardFiniteBox := ⟨41,48,378302368699121664,468374361246531584,34816,59392⟩
def InwardFinite33to64Tree336 : InwardFiniteTree := (.splitN 44 (.splitQ 414331165718085632 (.splitN 41 .skip (.splitA 47104 (.splitA 40960 (.splitQ 396316767208603648 .leaf (.splitN 43 .skip .leaf)) (.splitQ 396316767208603648 .leaf .leaf)) (.splitQ 396316767208603648 .leaf (.splitN 43 .skip .leaf)))) .skip) (.splitQ 432345564227567616 (.splitA 47104 (.splitA 40960 (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) (.splitN 45 .skip .leaf)) (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) .leaf)) (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) (.splitN 45 .skip .leaf))) (.splitN 47 .skip (.splitQ 450359962737049600 (.splitA 47104 .leaf .leaf) .skip))))
theorem InwardFinite33to64Pass336 : InwardFinite33to64Tree336.check InwardFinite33to64Box336=true := by decide +kernel
theorem InwardFinite33to64Cert336 : InwardFinite33to64Box336.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree336 InwardFinite33to64Pass336

def InwardFinite33to64Box337 : InwardFiniteBox := ⟨41,48,468374361246531584,576460752303423488,22016,59392⟩
def InwardFinite33to64Tree337 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass337 : InwardFinite33to64Tree337.check InwardFinite33to64Box337=true := by decide +kernel
theorem InwardFinite33to64Cert337 : InwardFinite33to64Box337.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree337 InwardFinite33to64Pass337

def InwardFinite33to64Box339 : InwardFiniteBox := ⟨41,48,16,229376,59392,86016⟩
def InwardFinite33to64Tree339 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass339 : InwardFinite33to64Tree339.check InwardFinite33to64Box339=true := by decide +kernel
theorem InwardFinite33to64Cert339 : InwardFinite33to64Box339.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree339 InwardFinite33to64Pass339

def InwardFinite33to64Box341 : InwardFiniteBox := ⟨41,48,229376,285212672,59392,86016⟩
def InwardFinite33to64Tree341 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass341 : InwardFinite33to64Tree341.check InwardFinite33to64Box341=true := by decide +kernel
theorem InwardFinite33to64Cert341 : InwardFinite33to64Box341.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree341 InwardFinite33to64Pass341

def InwardFinite33to64Box343 : InwardFiniteBox := ⟨41,48,285212672,60129542144,59392,86016⟩
def InwardFinite33to64Tree343 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass343 : InwardFinite33to64Tree343.check InwardFinite33to64Box343=true := by decide +kernel
theorem InwardFinite33to64Cert343 : InwardFinite33to64Box343.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree343 InwardFinite33to64Pass343

def InwardFinite33to64Box345 : InwardFiniteBox := ⟨41,48,60129542144,10696049115004928,59392,86016⟩
def InwardFinite33to64Tree345 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass345 : InwardFinite33to64Tree345.check InwardFinite33to64Box345=true := by decide +kernel
theorem InwardFinite33to64Cert345 : InwardFinite33to64Box345.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree345 InwardFinite33to64Pass345

def InwardFinite33to64Box347 : InwardFiniteBox := ⟨41,48,10696049115004928,216172782113783808,59392,86016⟩
def InwardFinite33to64Tree347 : InwardFiniteTree := (.splitQ 99079191802150912 (.splitQ 56294995342131200 (.splitQ 34902897112121344 (.splitQ 19140298416324608 .leaf (.splitQ 27021597764222976 .leaf .leaf)) (.splitQ 45035996273704960 .leaf .leaf)) (.splitQ 81064793292668928 (.splitQ 69805794224242688 .leaf .leaf) .leaf)) (.splitQ 171136785840078848 (.splitQ 139611588448485376 (.splitQ 117093590311632896 .leaf (.splitA 69632 .leaf .leaf)) (.splitQ 153122387330596864 .leaf (.splitA 69632 .leaf .leaf))) (.splitQ 198158383604301824 (.splitA 69632 .leaf .leaf) (.splitA 69632 .leaf .leaf))))
theorem InwardFinite33to64Pass347 : InwardFinite33to64Tree347.check InwardFinite33to64Box347=true := by decide +kernel
theorem InwardFinite33to64Cert347 : InwardFinite33to64Box347.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree347 InwardFinite33to64Pass347

def InwardFinite33to64Box350 : InwardFiniteBox := ⟨41,48,216172782113783808,378302368699121664,59392,86016⟩
def InwardFinite33to64Tree350 : InwardFiniteTree := (.splitQ 306244774661193728 (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 69632 .leaf (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 69632 .leaf (.splitQ 261208778387488768 .leaf .leaf))) (.splitA 69632 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 69632 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 (.splitA 77824 .leaf .leaf) (.splitA 77824 .leaf .leaf))) (.splitA 69632 (.splitQ 360287970189639680 (.splitN 44 .leaf .leaf) (.splitN 44 .leaf .leaf)) (.splitQ 360287970189639680 (.splitN 44 .leaf .leaf) (.splitN 44 .leaf .leaf)))))
theorem InwardFinite33to64Pass350 : InwardFinite33to64Tree350.check InwardFinite33to64Box350=true := by decide +kernel
theorem InwardFinite33to64Cert350 : InwardFinite33to64Box350.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree350 InwardFinite33to64Pass350

def InwardFinite33to64Box351 : InwardFiniteBox := ⟨41,48,378302368699121664,468374361246531584,59392,86016⟩
def InwardFinite33to64Tree351 : InwardFiniteTree := (.splitQ 432345564227567616 (.splitQ 414331165718085632 (.splitA 69632 (.splitN 44 (.splitN 41 .skip (.splitQ 396316767208603648 .leaf .leaf)) (.splitQ 396316767208603648 .leaf .leaf)) (.splitN 44 (.splitN 41 .skip (.splitQ 396316767208603648 .leaf .leaf)) (.splitQ 396316767208603648 .leaf .leaf))) (.splitN 44 .skip (.splitN 45 .skip (.splitA 69632 .leaf .leaf)))) (.splitN 46 .skip (.splitQ 450359962737049600 (.splitN 47 .skip (.splitA 69632 .leaf .leaf)) .skip)))
theorem InwardFinite33to64Pass351 : InwardFinite33to64Tree351.check InwardFinite33to64Box351=true := by decide +kernel
theorem InwardFinite33to64Cert351 : InwardFinite33to64Box351.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree351 InwardFinite33to64Pass351

def InwardFinite33to64Box352 : InwardFiniteBox := ⟨41,48,468374361246531584,576460752303423488,59392,86016⟩
def InwardFinite33to64Tree352 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass352 : InwardFinite33to64Tree352.check InwardFinite33to64Box352=true := by decide +kernel
theorem InwardFinite33to64Cert352 : InwardFinite33to64Box352.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree352 InwardFinite33to64Pass352

def InwardFinite33to64Box354 : InwardFiniteBox := ⟨41,48,16,229376,86016,131072⟩
def InwardFinite33to64Tree354 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass354 : InwardFinite33to64Tree354.check InwardFinite33to64Box354=true := by decide +kernel
theorem InwardFinite33to64Cert354 : InwardFinite33to64Box354.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree354 InwardFinite33to64Pass354

def InwardFinite33to64Box356 : InwardFiniteBox := ⟨41,48,229376,285212672,86016,131072⟩
def InwardFinite33to64Tree356 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass356 : InwardFinite33to64Tree356.check InwardFinite33to64Box356=true := by decide +kernel
theorem InwardFinite33to64Cert356 : InwardFinite33to64Box356.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree356 InwardFinite33to64Pass356

def InwardFinite33to64Box358 : InwardFiniteBox := ⟨41,48,285212672,60129542144,86016,131072⟩
def InwardFinite33to64Tree358 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass358 : InwardFinite33to64Tree358.check InwardFinite33to64Box358=true := by decide +kernel
theorem InwardFinite33to64Cert358 : InwardFinite33to64Box358.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree358 InwardFinite33to64Pass358

def InwardFinite33to64Box360 : InwardFiniteBox := ⟨41,48,60129542144,10696049115004928,86016,131072⟩
def InwardFinite33to64Tree360 : InwardFiniteTree := (.splitQ 1168231104512 .leaf (.splitQ 11544872091648 .leaf (.splitQ 61572651155456 .leaf (.splitQ 219902325555200 .leaf (.splitQ 545357767376896 .leaf (.splitA 108544 .leaf .leaf))))))
theorem InwardFinite33to64Pass360 : InwardFinite33to64Tree360.check InwardFinite33to64Box360=true := by decide +kernel
theorem InwardFinite33to64Cert360 : InwardFinite33to64Box360.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree360 InwardFinite33to64Pass360

end SharpKL
