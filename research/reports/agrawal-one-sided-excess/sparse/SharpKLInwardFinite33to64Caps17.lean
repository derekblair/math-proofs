import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box614 : InwardFiniteBox := ⟨49,56,468374361246531584,576460752303423488,22016,39936⟩
def InwardFinite33to64Tree614 : InwardFiniteTree := (.splitQ 522417556774977536 (.splitN 50 .skip (.splitA 29184 (.splitN 53 (.splitQ 486388759756013568 (.splitN 51 .skip (.splitA 25600 .leaf .leaf)) .skip) (.splitA 25600 (.splitQ 504403158265495552 (.splitA 23552 .leaf .leaf) .leaf) (.splitQ 504403158265495552 .leaf .leaf))) (.splitN 53 (.splitQ 486388759756013568 (.splitN 51 .skip (.splitA 32768 .leaf .leaf)) .skip) (.splitA 32768 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 (.splitQ 486388759756013568 .leaf .leaf) .leaf))))) .skip)
theorem InwardFinite33to64Pass614 : InwardFinite33to64Tree614.check InwardFinite33to64Box614=true := by decide +kernel
theorem InwardFinite33to64Cert614 : InwardFinite33to64Box614.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree614 InwardFinite33to64Pass614

def InwardFinite33to64Box616 : InwardFiniteBox := ⟨57,64,468374361246531584,576460752303423488,22016,29184⟩
def InwardFinite33to64Tree616 : InwardFiniteTree := (.splitN 60 (.splitQ 522417556774977536 (.splitA 25600 (.splitQ 504403158265495552 (.splitN 58 .leaf .leaf) .leaf) (.splitQ 504403158265495552 .leaf .leaf)) (.splitQ 558446353793941504 (.splitN 57 .skip (.splitA 25600 (.splitA 23552 .leaf .leaf) .leaf)) .skip)) (.splitQ 522417556774977536 (.splitA 25600 (.splitQ 504403158265495552 .leaf .leaf) .leaf) (.splitA 25600 (.splitQ 558446353793941504 (.splitN 62 .leaf .leaf) .leaf) (.splitQ 558446353793941504 .leaf .leaf))))
theorem InwardFinite33to64Pass616 : InwardFinite33to64Tree616.check InwardFinite33to64Box616=true := by decide +kernel
theorem InwardFinite33to64Cert616 : InwardFinite33to64Box616.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree616 InwardFinite33to64Pass616

def InwardFinite33to64Box617 : InwardFiniteBox := ⟨57,64,468374361246531584,576460752303423488,29184,39936⟩
def InwardFinite33to64Tree617 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitQ 504403158265495552 (.splitA 32768 (.splitN 60 .leaf .leaf) (.splitN 60 (.splitQ 486388759756013568 .leaf .leaf) .leaf)) (.splitA 32768 (.splitN 60 .leaf .leaf) (.splitN 60 (.splitA 35840 .leaf .leaf) .leaf))) (.splitN 58 .skip (.splitA 32768 (.splitN 61 .leaf .leaf) (.splitN 61 (.splitQ 558446353793941504 .leaf .skip) .leaf))))
theorem InwardFinite33to64Pass617 : InwardFinite33to64Tree617.check InwardFinite33to64Box617=true := by decide +kernel
theorem InwardFinite33to64Cert617 : InwardFinite33to64Box617.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree617 InwardFinite33to64Pass617

def InwardFinite33to64Box620 : InwardFiniteBox := ⟨49,64,16,229376,39936,71680⟩
def InwardFinite33to64Tree620 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass620 : InwardFinite33to64Tree620.check InwardFinite33to64Box620=true := by decide +kernel
theorem InwardFinite33to64Cert620 : InwardFinite33to64Box620.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree620 InwardFinite33to64Pass620

def InwardFinite33to64Box622 : InwardFiniteBox := ⟨49,64,229376,285212672,39936,71680⟩
def InwardFinite33to64Tree622 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass622 : InwardFinite33to64Tree622.check InwardFinite33to64Box622=true := by decide +kernel
theorem InwardFinite33to64Cert622 : InwardFinite33to64Box622.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree622 InwardFinite33to64Pass622

def InwardFinite33to64Box624 : InwardFiniteBox := ⟨49,64,285212672,60129542144,39936,71680⟩
def InwardFinite33to64Tree624 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass624 : InwardFinite33to64Tree624.check InwardFinite33to64Box624=true := by decide +kernel
theorem InwardFinite33to64Cert624 : InwardFinite33to64Box624.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree624 InwardFinite33to64Pass624

def InwardFinite33to64Box626 : InwardFiniteBox := ⟨49,64,60129542144,10696049115004928,39936,71680⟩
def InwardFinite33to64Tree626 : InwardFiniteTree := (.splitQ 1168231104512 .leaf (.splitA 54272 .leaf .leaf))
theorem InwardFinite33to64Pass626 : InwardFinite33to64Tree626.check InwardFinite33to64Box626=true := by decide +kernel
theorem InwardFinite33to64Cert626 : InwardFinite33to64Box626.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree626 InwardFinite33to64Pass626

def InwardFinite33to64Box628 : InwardFiniteBox := ⟨49,64,10696049115004928,216172782113783808,39936,71680⟩
def InwardFinite33to64Tree628 : InwardFiniteTree := (.splitQ 99079191802150912 (.splitQ 56294995342131200 (.splitQ 34902897112121344 (.splitQ 19140298416324608 .leaf (.splitA 54272 .leaf .leaf)) (.splitA 54272 .leaf .leaf)) (.splitA 54272 (.splitQ 81064793292668928 .leaf .leaf) (.splitQ 81064793292668928 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 139611588448485376 (.splitA 54272 (.splitQ 117093590311632896 .leaf .leaf) (.splitQ 117093590311632896 .leaf .leaf)) (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 153122387330596864 .leaf .leaf))) (.splitA 54272 (.splitQ 198158383604301824 (.splitA 47104 .leaf .leaf) .leaf) (.splitQ 198158383604301824 (.splitA 61440 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass628 : InwardFinite33to64Tree628.check InwardFinite33to64Box628=true := by decide +kernel
theorem InwardFinite33to64Cert628 : InwardFinite33to64Box628.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree628 InwardFinite33to64Pass628

def InwardFinite33to64Box632 : InwardFiniteBox := ⟨49,64,216172782113783808,306244774661193728,39936,71680⟩
def InwardFinite33to64Tree632 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitA 54272 (.splitQ 243194379878006784 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf)) (.splitQ 243194379878006784 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))) (.splitA 54272 (.splitA 47104 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitQ 288230376151711744 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite33to64Pass632 : InwardFinite33to64Tree632.check InwardFinite33to64Box632=true := by decide +kernel
theorem InwardFinite33to64Cert632 : InwardFinite33to64Box632.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree632 InwardFinite33to64Pass632

def InwardFinite33to64Box633 : InwardFiniteBox := ⟨49,64,306244774661193728,378302368699121664,39936,71680⟩
def InwardFinite33to64Tree633 : InwardFiniteTree := (.splitA 54272 (.splitQ 342273571680157696 (.splitA 47104 (.splitN 52 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 47104 (.splitN 52 .leaf (.splitQ 360287970189639680 .leaf .leaf)) (.splitN 52 .leaf (.splitQ 360287970189639680 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitQ 324259173170675712 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)) (.splitA 61440 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf))))
theorem InwardFinite33to64Pass633 : InwardFinite33to64Tree633.check InwardFinite33to64Box633=true := by decide +kernel
theorem InwardFinite33to64Cert633 : InwardFinite33to64Box633.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree633 InwardFinite33to64Pass633

def InwardFinite33to64Box635 : InwardFiniteBox := ⟨49,64,378302368699121664,468374361246531584,39936,54272⟩
def InwardFinite33to64Tree635 : InwardFiniteTree := (.splitQ 432345564227567616 (.splitN 52 (.splitA 47104 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitA 47104 (.splitQ 414331165718085632 (.splitN 58 .leaf .leaf) .leaf) (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) .leaf))) (.splitN 52 (.splitA 47104 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 47104 (.splitN 58 (.splitQ 450359962737049600 .leaf .leaf) .leaf) (.splitN 58 (.splitQ 450359962737049600 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass635 : InwardFinite33to64Tree635.check InwardFinite33to64Box635=true := by decide +kernel
theorem InwardFinite33to64Cert635 : InwardFinite33to64Box635.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree635 InwardFinite33to64Pass635

def InwardFinite33to64Box636 : InwardFiniteBox := ⟨49,64,378302368699121664,468374361246531584,54272,71680⟩
def InwardFinite33to64Tree636 : InwardFiniteTree := (.splitQ 432345564227567616 (.splitQ 414331165718085632 (.splitN 52 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))) (.splitN 56 (.splitA 61440 .leaf .leaf) .leaf)) (.splitN 52 (.splitQ 450359962737049600 (.splitA 61440 .leaf .leaf) (.splitN 49 .skip .leaf)) (.splitA 61440 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf))))
theorem InwardFinite33to64Pass636 : InwardFinite33to64Tree636.check InwardFinite33to64Box636=true := by decide +kernel
theorem InwardFinite33to64Cert636 : InwardFinite33to64Box636.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree636 InwardFinite33to64Pass636

def InwardFinite33to64Box638 : InwardFiniteBox := ⟨49,52,468374361246531584,576460752303423488,39936,71680⟩
def InwardFinite33to64Tree638 : InwardFiniteTree := (.splitQ 486388759756013568 (.splitN 51 .skip (.splitA 54272 .leaf .leaf)) .skip)
theorem InwardFinite33to64Pass638 : InwardFinite33to64Tree638.check InwardFinite33to64Box638=true := by decide +kernel
theorem InwardFinite33to64Cert638 : InwardFinite33to64Box638.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree638 InwardFinite33to64Pass638

def InwardFinite33to64Box640 : InwardFiniteBox := ⟨53,64,468374361246531584,576460752303423488,39936,54272⟩
def InwardFinite33to64Tree640 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitN 58 (.splitQ 504403158265495552 (.splitA 47104 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 486388759756013568 .leaf .leaf)) (.splitN 55 .skip (.splitA 47104 .leaf .leaf))) (.splitQ 504403158265495552 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitQ 522417556774977536 .leaf .leaf) .leaf))) (.splitN 58 .skip (.splitA 47104 (.splitQ 558446353793941504 .leaf .leaf) (.splitQ 558446353793941504 .leaf .leaf))))
theorem InwardFinite33to64Pass640 : InwardFinite33to64Tree640.check InwardFinite33to64Box640=true := by decide +kernel
theorem InwardFinite33to64Cert640 : InwardFinite33to64Box640.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree640 InwardFinite33to64Pass640

def InwardFinite33to64Box641 : InwardFiniteBox := ⟨53,64,468374361246531584,576460752303423488,54272,71680⟩
def InwardFinite33to64Tree641 : InwardFiniteTree := (.splitQ 522417556774977536 (.splitN 58 (.splitQ 504403158265495552 (.splitA 61440 (.splitQ 486388759756013568 .leaf .leaf) (.splitQ 486388759756013568 .leaf .leaf)) (.splitN 55 .skip .leaf)) (.splitQ 504403158265495552 (.splitA 61440 .leaf .leaf) .leaf)) (.splitN 55 .skip (.splitQ 558446353793941504 (.splitA 61440 (.splitN 58 .leaf .leaf) (.splitQ 540431955284459520 .leaf (.splitN 58 .skip .leaf))) (.splitN 60 .skip .leaf))))
theorem InwardFinite33to64Pass641 : InwardFinite33to64Tree641.check InwardFinite33to64Box641=true := by decide +kernel
theorem InwardFinite33to64Cert641 : InwardFinite33to64Box641.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree641 InwardFinite33to64Pass641

def InwardFinite33to64Box643 : InwardFiniteBox := ⟨49,64,16,229376,71680,131072⟩
def InwardFinite33to64Tree643 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass643 : InwardFinite33to64Tree643.check InwardFinite33to64Box643=true := by decide +kernel
theorem InwardFinite33to64Cert643 : InwardFinite33to64Box643.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree643 InwardFinite33to64Pass643

def InwardFinite33to64Box645 : InwardFiniteBox := ⟨49,64,229376,285212672,71680,131072⟩
def InwardFinite33to64Tree645 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass645 : InwardFinite33to64Tree645.check InwardFinite33to64Box645=true := by decide +kernel
theorem InwardFinite33to64Cert645 : InwardFinite33to64Box645.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree645 InwardFinite33to64Pass645

def InwardFinite33to64Box647 : InwardFiniteBox := ⟨49,64,285212672,60129542144,71680,131072⟩
def InwardFinite33to64Tree647 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass647 : InwardFinite33to64Tree647.check InwardFinite33to64Box647=true := by decide +kernel
theorem InwardFinite33to64Cert647 : InwardFinite33to64Box647.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree647 InwardFinite33to64Pass647

end SharpKL
