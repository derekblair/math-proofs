import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box649 : InwardFiniteBox := ⟨49,64,60129542144,10696049115004928,71680,131072⟩
def InwardFinite33to64Tree649 : InwardFiniteTree := (.splitQ 1168231104512 .leaf (.splitQ 11544872091648 .leaf (.splitQ 61572651155456 .leaf (.splitA 100352 .leaf .leaf))))
theorem InwardFinite33to64Pass649 : InwardFinite33to64Tree649.check InwardFinite33to64Box649=true := by decide +kernel
theorem InwardFinite33to64Cert649 : InwardFinite33to64Box649.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree649 InwardFinite33to64Pass649

def InwardFinite33to64Box652 : InwardFiniteBox := ⟨49,64,10696049115004928,99079191802150912,71680,131072⟩
def InwardFinite33to64Tree652 : InwardFiniteTree := (.splitQ 56294995342131200 (.splitQ 34902897112121344 (.splitQ 19140298416324608 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 27021597764222976 .leaf .leaf) (.splitQ 27021597764222976 .leaf .leaf))) (.splitA 100352 (.splitQ 45035996273704960 .leaf .leaf) (.splitQ 45035996273704960 .leaf .leaf))) (.splitQ 81064793292668928 (.splitA 100352 (.splitQ 69805794224242688 .leaf .leaf) (.splitQ 69805794224242688 .leaf .leaf)) (.splitA 100352 .leaf .leaf)))
theorem InwardFinite33to64Pass652 : InwardFinite33to64Tree652.check InwardFinite33to64Box652=true := by decide +kernel
theorem InwardFinite33to64Cert652 : InwardFinite33to64Box652.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree652 InwardFinite33to64Pass652

def InwardFinite33to64Box653 : InwardFiniteBox := ⟨49,64,99079191802150912,216172782113783808,71680,131072⟩
def InwardFinite33to64Tree653 : InwardFiniteTree := (.splitQ 139611588448485376 (.splitA 100352 (.splitQ 117093590311632896 .leaf (.splitA 86016 .leaf .leaf)) (.splitQ 117093590311632896 .leaf (.splitQ 126100789566373888 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 100352 (.splitQ 153122387330596864 .leaf .leaf) (.splitQ 153122387330596864 .leaf .leaf)) (.splitA 100352 (.splitQ 198158383604301824 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 198158383604301824 (.splitQ 189151184349560832 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass653 : InwardFinite33to64Tree653.check InwardFinite33to64Box653=true := by decide +kernel
theorem InwardFinite33to64Cert653 : InwardFinite33to64Box653.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree653 InwardFinite33to64Pass653

def InwardFinite33to64Box657 : InwardFiniteBox := ⟨49,64,216172782113783808,306244774661193728,71680,131072⟩
def InwardFinite33to64Tree657 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitA 100352 (.splitQ 243194379878006784 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 243194379878006784 (.splitQ 234187180623265792 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 288230376151711744 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 288230376151711744 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite33to64Pass657 : InwardFinite33to64Tree657.check InwardFinite33to64Box657=true := by decide +kernel
theorem InwardFinite33to64Cert657 : InwardFinite33to64Box657.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree657 InwardFinite33to64Pass657

def InwardFinite33to64Box658 : InwardFiniteBox := ⟨49,64,306244774661193728,378302368699121664,71680,131072⟩
def InwardFinite33to64Tree658 : InwardFiniteTree := (.splitQ 342273571680157696 (.splitA 100352 (.splitA 86016 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitQ 324259173170675712 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitA 86016 (.splitQ 360287970189639680 .leaf (.splitN 56 .leaf .leaf)) (.splitQ 360287970189639680 .leaf .leaf)) (.splitQ 360287970189639680 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite33to64Pass658 : InwardFinite33to64Tree658.check InwardFinite33to64Box658=true := by decide +kernel
theorem InwardFinite33to64Cert658 : InwardFinite33to64Box658.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree658 InwardFinite33to64Pass658

def InwardFinite33to64Box660 : InwardFiniteBox := ⟨49,64,378302368699121664,432345564227567616,71680,131072⟩
def InwardFinite33to64Tree660 : InwardFiniteTree := (.splitA 100352 (.splitQ 414331165718085632 (.splitA 86016 (.splitQ 396316767208603648 (.splitN 56 .leaf .leaf) (.splitN 56 .leaf .leaf)) (.splitQ 396316767208603648 (.splitN 56 .leaf .leaf) (.splitN 56 .leaf .leaf))) (.splitA 86016 (.splitN 56 .leaf .leaf) (.splitN 56 .leaf .leaf))) (.splitQ 414331165718085632 (.splitQ 396316767208603648 (.splitA 114688 .leaf .leaf) (.splitA 114688 (.splitN 56 .leaf .leaf) (.splitN 56 .leaf .leaf))) (.splitA 114688 (.splitN 56 .leaf .leaf) (.splitN 56 .leaf .leaf))))
theorem InwardFinite33to64Pass660 : InwardFinite33to64Tree660.check InwardFinite33to64Box660=true := by decide +kernel
theorem InwardFinite33to64Cert660 : InwardFinite33to64Box660.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree660 InwardFinite33to64Pass660

def InwardFinite33to64Box661 : InwardFiniteBox := ⟨49,64,432345564227567616,468374361246531584,71680,131072⟩
def InwardFinite33to64Tree661 : InwardFiniteTree := (.splitA 100352 (.splitN 52 (.splitA 86016 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 86016 (.splitQ 450359962737049600 .leaf (.splitN 58 .leaf .leaf)) (.splitQ 450359962737049600 .leaf .leaf))) (.splitQ 450359962737049600 (.splitN 56 (.splitA 114688 .leaf .leaf) .leaf) (.splitN 56 (.splitA 114688 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass661 : InwardFinite33to64Tree661.check InwardFinite33to64Box661=true := by decide +kernel
theorem InwardFinite33to64Cert661 : InwardFinite33to64Box661.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree661 InwardFinite33to64Pass661

def InwardFinite33to64Box664 : InwardFiniteBox := ⟨49,64,468374361246531584,540431955284459520,71680,100352⟩
def InwardFinite33to64Tree664 : InwardFiniteTree := (.splitN 52 (.splitQ 486388759756013568 (.splitN 51 .skip .leaf) .skip) (.splitQ 504403158265495552 (.splitA 86016 (.splitQ 486388759756013568 (.splitN 58 .leaf .leaf) (.splitN 58 .leaf .leaf)) (.splitQ 486388759756013568 (.splitN 58 .leaf .leaf) (.splitN 58 .leaf .leaf))) (.splitN 55 .skip (.splitA 86016 (.splitQ 522417556774977536 .leaf (.splitN 58 .leaf .leaf)) (.splitQ 522417556774977536 .leaf .leaf)))))
theorem InwardFinite33to64Pass664 : InwardFinite33to64Tree664.check InwardFinite33to64Box664=true := by decide +kernel
theorem InwardFinite33to64Cert664 : InwardFinite33to64Box664.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree664 InwardFinite33to64Pass664

def InwardFinite33to64Box665 : InwardFiniteBox := ⟨49,64,468374361246531584,540431955284459520,100352,131072⟩
def InwardFinite33to64Tree665 : InwardFiniteTree := (.splitQ 504403158265495552 (.splitN 52 (.splitQ 486388759756013568 (.splitN 51 .skip .leaf) .skip) (.splitQ 486388759756013568 (.splitA 114688 .leaf .leaf) (.splitA 114688 (.splitN 58 .leaf .leaf) (.splitN 58 .leaf .leaf)))) (.splitN 52 .skip (.splitN 55 .skip (.splitQ 522417556774977536 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite33to64Pass665 : InwardFinite33to64Tree665.check InwardFinite33to64Box665=true := by decide +kernel
theorem InwardFinite33to64Cert665 : InwardFinite33to64Box665.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree665 InwardFinite33to64Pass665

def InwardFinite33to64Box666 : InwardFiniteBox := ⟨49,64,540431955284459520,576460752303423488,71680,131072⟩
def InwardFinite33to64Tree666 : InwardFiniteTree := (.splitN 56 .skip (.splitN 58 .skip (.splitA 100352 (.splitA 86016 (.splitQ 558446353793941504 .leaf .leaf) (.splitQ 558446353793941504 .leaf .leaf)) (.splitQ 558446353793941504 (.splitA 114688 .leaf .leaf) (.splitN 61 .skip .leaf)))))
theorem InwardFinite33to64Pass666 : InwardFinite33to64Tree666.check InwardFinite33to64Box666=true := by decide +kernel
theorem InwardFinite33to64Cert666 : InwardFinite33to64Box666.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree666 InwardFinite33to64Pass666

end SharpKL
