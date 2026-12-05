import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box471 : InwardFiniteBox := ⟨57,60,60129542144,10696049115004928,1984,12032⟩
def InwardFinite33to64Tree471 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitQ 510173395288064 .leaf .leaf) .leaf) (.splitA 7424 .leaf .leaf))
theorem InwardFinite33to64Pass471 : InwardFinite33to64Tree471.check InwardFinite33to64Box471=true := by decide +kernel
theorem InwardFinite33to64Cert471 : InwardFinite33to64Box471.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree471 InwardFinite33to64Pass471

def InwardFinite33to64Box473 : InwardFiniteBox := ⟨57,60,10696049115004928,76561193665298432,1984,12032⟩
def InwardFinite33to64Tree473 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitA 2560 (.splitQ 47287796087390208 .leaf .leaf) (.splitQ 47287796087390208 .leaf .leaf)) (.splitQ 47287796087390208 (.splitA 3840 .leaf .leaf) (.splitA 3840 .leaf .leaf))) (.splitA 7424 (.splitQ 47287796087390208 (.splitA 6144 .leaf .leaf) .leaf) (.splitQ 47287796087390208 (.splitA 9216 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass473 : InwardFinite33to64Tree473.check InwardFinite33to64Box473=true := by decide +kernel
theorem InwardFinite33to64Cert473 : InwardFinite33to64Box473.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree473 InwardFinite33to64Pass473

def InwardFinite33to64Box477 : InwardFiniteBox := ⟨57,58,76561193665298432,576460752303423488,1984,2880⟩
def InwardFinite33to64Tree477 : InwardFiniteTree := (.splitQ 126100789566373888 .leaf .leaf)
theorem InwardFinite33to64Pass477 : InwardFinite33to64Tree477.check InwardFinite33to64Box477=true := by decide +kernel
theorem InwardFinite33to64Cert477 : InwardFinite33to64Box477.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree477 InwardFinite33to64Pass477

def InwardFinite33to64Box479 : InwardFiniteBox := ⟨57,58,76561193665298432,126100789566373888,2880,7424⟩
def InwardFinite33to64Tree479 : InwardFiniteTree := (.splitA 4480 (.splitA 3584 .leaf .leaf) (.splitA 5888 .leaf .leaf))
theorem InwardFinite33to64Pass479 : InwardFinite33to64Tree479.check InwardFinite33to64Box479=true := by decide +kernel
theorem InwardFinite33to64Cert479 : InwardFinite33to64Box479.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree479 InwardFinite33to64Pass479

def InwardFinite33to64Box481 : InwardFiniteBox := ⟨57,58,126100789566373888,189151184349560832,2880,7424⟩
def InwardFinite33to64Tree481 : InwardFiniteTree := (.splitA 4480 (.splitA 3584 .leaf (.splitA 4096 .leaf .leaf)) (.splitA 5888 (.splitA 5120 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)))
theorem InwardFinite33to64Pass481 : InwardFinite33to64Tree481.check InwardFinite33to64Box481=true := by decide +kernel
theorem InwardFinite33to64Cert481 : InwardFinite33to64Box481.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree481 InwardFinite33to64Pass481

def InwardFinite33to64Box483 : InwardFiniteBox := ⟨57,58,189151184349560832,576460752303423488,2880,3584⟩
def InwardFinite33to64Tree483 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass483 : InwardFinite33to64Tree483.check InwardFinite33to64Box483=true := by decide +kernel
theorem InwardFinite33to64Cert483 : InwardFinite33to64Box483.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree483 InwardFinite33to64Pass483

def InwardFinite33to64Box485 : InwardFiniteBox := ⟨57,58,189151184349560832,243194379878006784,3584,7424⟩
def InwardFinite33to64Tree485 : InwardFiniteTree := (.splitA 5248 (.splitA 4608 (.splitA 4224 .leaf .leaf) .leaf) (.splitA 6272 (.splitA 5760 .leaf .leaf) .leaf))
theorem InwardFinite33to64Pass485 : InwardFinite33to64Tree485.check InwardFinite33to64Box485=true := by decide +kernel
theorem InwardFinite33to64Cert485 : InwardFinite33to64Box485.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree485 InwardFinite33to64Pass485

def InwardFinite33to64Box487 : InwardFiniteBox := ⟨57,58,243194379878006784,288230376151711744,3584,7424⟩
def InwardFinite33to64Tree487 : InwardFiniteTree := (.splitA 5248 (.splitA 4608 .leaf .leaf) (.splitA 6272 (.splitA 5760 .leaf .leaf) .leaf))
theorem InwardFinite33to64Pass487 : InwardFinite33to64Tree487.check InwardFinite33to64Box487=true := by decide +kernel
theorem InwardFinite33to64Cert487 : InwardFinite33to64Box487.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree487 InwardFinite33to64Pass487

def InwardFinite33to64Box488 : InwardFiniteBox := ⟨57,58,288230376151711744,576460752303423488,3584,7424⟩
def InwardFinite33to64Tree488 : InwardFiniteTree := (.splitN 57 (.splitA 4096 .leaf (.splitQ 360287970189639680 (.splitA 5760 (.splitA 4864 .leaf .leaf) (.splitA 6528 .leaf .leaf)) (.splitQ 522417556774977536 (.splitA 6528 (.splitA 5888 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 432345564227567616 .leaf .leaf)) (.splitQ 432345564227567616 .leaf .leaf)) .skip))) (.splitA 6272 (.splitQ 360287970189639680 (.splitA 5376 (.splitA 4736 .leaf .leaf) .leaf) (.splitA 3968 .leaf (.splitA 4352 .leaf (.splitQ 414331165718085632 (.splitA 5248 .leaf .leaf) .leaf)))) (.splitQ 432345564227567616 (.splitQ 360287970189639680 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)) (.splitQ 540431955284459520 (.splitQ 486388759756013568 .leaf .leaf) .skip))))
theorem InwardFinite33to64Pass488 : InwardFinite33to64Tree488.check InwardFinite33to64Box488=true := by decide +kernel
theorem InwardFinite33to64Cert488 : InwardFinite33to64Box488.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree488 InwardFinite33to64Pass488

def InwardFinite33to64Box490 : InwardFiniteBox := ⟨59,60,76561193665298432,576460752303423488,1984,2880⟩
def InwardFinite33to64Tree490 : InwardFiniteTree := (.splitQ 126100789566373888 .leaf .leaf)
theorem InwardFinite33to64Pass490 : InwardFinite33to64Tree490.check InwardFinite33to64Box490=true := by decide +kernel
theorem InwardFinite33to64Cert490 : InwardFinite33to64Box490.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree490 InwardFinite33to64Pass490

def InwardFinite33to64Box492 : InwardFiniteBox := ⟨59,60,76561193665298432,216172782113783808,2880,7424⟩
def InwardFinite33to64Tree492 : InwardFiniteTree := (.splitA 4480 (.splitA 3584 (.splitQ 126100789566373888 .leaf (.splitQ 162129586585337856 .leaf .leaf)) (.splitQ 126100789566373888 .leaf (.splitQ 162129586585337856 .leaf (.splitA 4096 .leaf .leaf)))) (.splitA 5888 (.splitQ 162129586585337856 (.splitQ 130604389193744384 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitQ 162129586585337856 (.splitQ 130604389193744384 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass492 : InwardFinite33to64Tree492.check InwardFinite33to64Box492=true := by decide +kernel
theorem InwardFinite33to64Cert492 : InwardFinite33to64Box492.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree492 InwardFinite33to64Pass492

def InwardFinite33to64Box494 : InwardFiniteBox := ⟨59,60,216172782113783808,576460752303423488,2880,3584⟩
def InwardFinite33to64Tree494 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass494 : InwardFinite33to64Tree494.check InwardFinite33to64Box494=true := by decide +kernel
theorem InwardFinite33to64Cert494 : InwardFinite33to64Box494.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree494 InwardFinite33to64Pass494

def InwardFinite33to64Box496 : InwardFiniteBox := ⟨59,60,216172782113783808,270215977642229760,3584,7424⟩
def InwardFinite33to64Tree496 : InwardFiniteTree := (.splitA 5248 (.splitA 4608 (.splitA 4224 .leaf .leaf) .leaf) (.splitA 6272 (.splitA 5760 .leaf .leaf) .leaf))
theorem InwardFinite33to64Pass496 : InwardFinite33to64Tree496.check InwardFinite33to64Box496=true := by decide +kernel
theorem InwardFinite33to64Cert496 : InwardFinite33to64Box496.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree496 InwardFinite33to64Pass496

def InwardFinite33to64Box497 : InwardFiniteBox := ⟨59,60,270215977642229760,576460752303423488,3584,7424⟩
def InwardFinite33to64Tree497 : InwardFiniteTree := (.splitQ 324259173170675712 (.splitA 5248 (.splitA 4608 .leaf .leaf) (.splitA 6272 (.splitA 5760 .leaf .leaf) (.splitA 6784 .leaf .leaf))) (.splitA 6272 (.splitN 59 (.splitA 3968 .leaf (.splitQ 378302368699121664 (.splitA 4992 .leaf .leaf) (.splitA 5632 .leaf (.splitQ 468374361246531584 .leaf .leaf)))) (.splitQ 378302368699121664 (.splitA 5376 (.splitA 4736 .leaf .leaf) .leaf) (.splitA 3968 .leaf (.splitQ 414331165718085632 (.splitA 4992 .leaf .leaf) (.splitA 5632 .leaf .leaf))))) (.splitQ 450359962737049600 (.splitQ 378302368699121664 (.splitN 59 .leaf .leaf) (.splitN 59 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf))) (.splitN 59 (.splitQ 540431955284459520 .leaf .skip) (.splitQ 504403158265495552 .leaf .leaf)))))
theorem InwardFinite33to64Pass497 : InwardFinite33to64Tree497.check InwardFinite33to64Box497=true := by decide +kernel
theorem InwardFinite33to64Cert497 : InwardFinite33to64Box497.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree497 InwardFinite33to64Pass497

def InwardFinite33to64Box499 : InwardFiniteBox := ⟨57,60,76561193665298432,360287970189639680,7424,12032⟩
def InwardFinite33to64Tree499 : InwardFiniteTree := (.splitQ 243194379878006784 (.splitQ 180143985094819840 (.splitA 9216 (.splitQ 139611588448485376 .leaf .leaf) (.splitQ 139611588448485376 .leaf .leaf)) (.splitA 9216 (.splitA 8064 .leaf .leaf) (.splitA 10496 .leaf .leaf))) (.splitA 9216 (.splitQ 306244774661193728 (.splitN 58 (.splitQ 279223176896970752 .leaf .leaf) (.splitQ 279223176896970752 .leaf .leaf)) (.splitN 58 (.splitA 8064 .leaf (.splitN 57 .leaf .leaf)) (.splitA 8064 .leaf .leaf))) (.splitQ 306244774661193728 (.splitA 10496 (.splitQ 279223176896970752 .leaf .leaf) (.splitQ 279223176896970752 .leaf .leaf)) (.splitA 10496 (.splitN 58 .leaf .leaf) (.splitN 58 .leaf .leaf)))))
theorem InwardFinite33to64Pass499 : InwardFinite33to64Tree499.check InwardFinite33to64Box499=true := by decide +kernel
theorem InwardFinite33to64Cert499 : InwardFinite33to64Box499.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree499 InwardFinite33to64Pass499

def InwardFinite33to64Box502 : InwardFiniteBox := ⟨57,58,360287970189639680,468374361246531584,7424,12032⟩
def InwardFinite33to64Tree502 : InwardFiniteTree := (.splitA 9216 (.splitQ 414331165718085632 (.splitN 57 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf .leaf)) (.splitN 57 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf .leaf))) (.splitQ 414331165718085632 (.splitA 10496 (.splitN 57 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 10496 (.splitN 57 (.splitQ 450359962737049600 .leaf .leaf) .leaf) (.splitN 57 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)))))
theorem InwardFinite33to64Pass502 : InwardFinite33to64Tree502.check InwardFinite33to64Box502=true := by decide +kernel
theorem InwardFinite33to64Cert502 : InwardFinite33to64Box502.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree502 InwardFinite33to64Pass502

def InwardFinite33to64Box503 : InwardFiniteBox := ⟨57,58,468374361246531584,576460752303423488,7424,12032⟩
def InwardFinite33to64Tree503 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 9216 (.splitN 57 (.splitQ 522417556774977536 (.splitA 8448 .leaf .leaf) .skip) (.splitA 8448 .leaf .leaf)) (.splitA 10496 (.splitN 57 (.splitQ 522417556774977536 (.splitQ 486388759756013568 .leaf .leaf) .skip) (.splitQ 504403158265495552 .leaf .leaf)) (.splitN 57 (.splitQ 522417556774977536 (.splitA 11264 .leaf .leaf) .skip) (.splitQ 504403158265495552 .leaf .leaf)))) .skip)
theorem InwardFinite33to64Pass503 : InwardFinite33to64Tree503.check InwardFinite33to64Box503=true := by decide +kernel
theorem InwardFinite33to64Cert503 : InwardFinite33to64Box503.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree503 InwardFinite33to64Pass503

def InwardFinite33to64Box505 : InwardFiniteBox := ⟨59,60,360287970189639680,468374361246531584,7424,12032⟩
def InwardFinite33to64Tree505 : InwardFiniteTree := (.splitA 9216 (.splitQ 414331165718085632 (.splitA 8448 (.splitN 59 .leaf .leaf) .leaf) (.splitN 59 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf .leaf))) (.splitQ 414331165718085632 (.splitA 10496 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)) (.splitA 10496 (.splitN 59 .leaf .leaf) (.splitN 59 .leaf .leaf))))
theorem InwardFinite33to64Pass505 : InwardFinite33to64Tree505.check InwardFinite33to64Box505=true := by decide +kernel
theorem InwardFinite33to64Cert505 : InwardFinite33to64Box505.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree505 InwardFinite33to64Pass505

end SharpKL
