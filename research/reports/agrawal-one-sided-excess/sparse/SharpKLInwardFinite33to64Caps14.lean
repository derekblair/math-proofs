import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box506 : InwardFiniteBox := ⟨59,60,468374361246531584,576460752303423488,7424,12032⟩
def InwardFinite33to64Tree506 : InwardFiniteTree := (.splitA 9216 (.splitN 59 (.splitQ 540431955284459520 (.splitA 8448 .leaf .leaf) .skip) (.splitA 8448 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf))) (.splitN 59 (.splitQ 540431955284459520 (.splitA 10496 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)) .skip) (.splitQ 522417556774977536 (.splitA 10496 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)) (.splitQ 558446353793941504 (.splitA 10496 .leaf .leaf) .skip))))
theorem InwardFinite33to64Pass506 : InwardFinite33to64Tree506.check InwardFinite33to64Box506=true := by decide +kernel
theorem InwardFinite33to64Cert506 : InwardFinite33to64Box506.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree506 InwardFinite33to64Pass506

def InwardFinite33to64Box508 : InwardFiniteBox := ⟨61,64,60129542144,3435973836800,1152,12032⟩
def InwardFinite33to64Tree508 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite33to64Pass508 : InwardFinite33to64Tree508.check InwardFinite33to64Box508=true := by decide +kernel
theorem InwardFinite33to64Cert508 : InwardFinite33to64Box508.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree508 InwardFinite33to64Pass508

def InwardFinite33to64Box510 : InwardFiniteBox := ⟨61,64,3435973836800,576460752303423488,1152,1984⟩
def InwardFinite33to64Tree510 : InwardFiniteTree := (.splitQ 1407374883553280 .leaf (.splitQ 29273397577908224 (.splitA 1568 .leaf .leaf) (.splitN 62 .leaf .leaf)))
theorem InwardFinite33to64Pass510 : InwardFinite33to64Tree510.check InwardFinite33to64Box510=true := by decide +kernel
theorem InwardFinite33to64Cert510 : InwardFinite33to64Box510.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree510 InwardFinite33to64Pass510

def InwardFinite33to64Box512 : InwardFiniteBox := ⟨61,64,3435973836800,29273397577908224,1984,12032⟩
def InwardFinite33to64Tree512 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitQ 2955487255461888 .leaf (.splitA 2560 .leaf .leaf)) (.splitQ 2955487255461888 .leaf .leaf)) (.splitA 7424 (.splitQ 2955487255461888 .leaf .leaf) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))))
theorem InwardFinite33to64Pass512 : InwardFinite33to64Tree512.check InwardFinite33to64Box512=true := by decide +kernel
theorem InwardFinite33to64Cert512 : InwardFinite33to64Box512.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree512 InwardFinite33to64Pass512

def InwardFinite33to64Box515 : InwardFiniteBox := ⟨61,64,29273397577908224,130604389193744384,1984,7424⟩
def InwardFinite33to64Tree515 : InwardFiniteTree := (.splitA 3840 (.splitA 2880 (.splitQ 60798594969501696 (.splitA 2368 .leaf .leaf) (.splitN 62 (.splitA 2368 .leaf .leaf) (.splitA 2368 .leaf .leaf))) (.splitQ 90071992547409920 (.splitQ 65302194596872192 .leaf .leaf) (.splitA 3328 .leaf .leaf))) (.splitA 5504 (.splitQ 90071992547409920 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf)) (.splitQ 90071992547409920 (.splitQ 65302194596872192 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass515 : InwardFinite33to64Tree515.check InwardFinite33to64Box515=true := by decide +kernel
theorem InwardFinite33to64Cert515 : InwardFinite33to64Box515.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree515 InwardFinite33to64Pass515

def InwardFinite33to64Box518 : InwardFiniteBox := ⟨61,62,130604389193744384,576460752303423488,1984,2880⟩
def InwardFinite33to64Tree518 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass518 : InwardFinite33to64Tree518.check InwardFinite33to64Box518=true := by decide +kernel
theorem InwardFinite33to64Cert518 : InwardFinite33to64Box518.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree518 InwardFinite33to64Pass518

def InwardFinite33to64Box520 : InwardFiniteBox := ⟨61,62,130604389193744384,189151184349560832,2880,7424⟩
def InwardFinite33to64Tree520 : InwardFiniteTree := (.splitA 4480 (.splitA 3584 .leaf (.splitA 4096 .leaf .leaf)) (.splitA 5888 (.splitA 5120 .leaf .leaf) .leaf))
theorem InwardFinite33to64Pass520 : InwardFinite33to64Tree520.check InwardFinite33to64Box520=true := by decide +kernel
theorem InwardFinite33to64Cert520 : InwardFinite33to64Box520.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree520 InwardFinite33to64Pass520

def InwardFinite33to64Box522 : InwardFiniteBox := ⟨61,62,189151184349560832,243194379878006784,2880,7424⟩
def InwardFinite33to64Tree522 : InwardFiniteTree := (.splitA 4480 (.splitA 3584 .leaf (.splitA 4096 .leaf .leaf)) (.splitA 5888 (.splitA 5120 .leaf .leaf) (.splitA 6656 .leaf .leaf)))
theorem InwardFinite33to64Pass522 : InwardFinite33to64Tree522.check InwardFinite33to64Box522=true := by decide +kernel
theorem InwardFinite33to64Cert522 : InwardFinite33to64Box522.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree522 InwardFinite33to64Pass522

def InwardFinite33to64Box524 : InwardFiniteBox := ⟨61,62,243194379878006784,576460752303423488,2880,5888⟩
def InwardFinite33to64Tree524 : InwardFiniteTree := (.splitN 61 (.splitQ 288230376151711744 (.splitA 4736 (.splitA 4032 .leaf .leaf) .leaf) (.splitA 3392 .leaf (.splitQ 360287970189639680 (.splitA 4992 (.splitA 4352 .leaf .leaf) .leaf) (.splitA 3776 .leaf (.splitQ 414331165718085632 (.splitA 5248 .leaf .leaf) (.splitA 5248 .leaf .leaf)))))) (.splitQ 288230376151711744 (.splitA 4736 (.splitA 4032 .leaf .leaf) .leaf) (.splitA 3392 .leaf (.splitQ 360287970189639680 (.splitA 4992 (.splitA 4352 .leaf .leaf) .leaf) (.splitA 3776 .leaf (.splitQ 414331165718085632 (.splitA 5248 .leaf .leaf) (.splitA 5248 .leaf .leaf)))))))
theorem InwardFinite33to64Pass524 : InwardFinite33to64Tree524.check InwardFinite33to64Box524=true := by decide +kernel
theorem InwardFinite33to64Cert524 : InwardFinite33to64Box524.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree524 InwardFinite33to64Pass524

def InwardFinite33to64Box525 : InwardFiniteBox := ⟨61,62,243194379878006784,576460752303423488,5888,7424⟩
def InwardFinite33to64Tree525 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitQ 324259173170675712 (.splitA 6656 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 6656 (.splitN 61 .leaf .leaf) .leaf)) (.splitQ 468374361246531584 (.splitN 61 (.splitA 6656 .leaf (.splitQ 432345564227567616 .leaf .leaf)) (.splitA 6656 .leaf (.splitQ 432345564227567616 .leaf .leaf))) (.splitN 61 (.splitA 6656 .leaf .leaf) (.splitQ 522417556774977536 (.splitA 6656 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass525 : InwardFinite33to64Tree525.check InwardFinite33to64Box525=true := by decide +kernel
theorem InwardFinite33to64Cert525 : InwardFinite33to64Box525.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree525 InwardFinite33to64Pass525

def InwardFinite33to64Box527 : InwardFiniteBox := ⟨63,64,130604389193744384,576460752303423488,1984,2880⟩
def InwardFinite33to64Tree527 : InwardFiniteTree := (.splitQ 189151184349560832 .leaf .leaf)
theorem InwardFinite33to64Pass527 : InwardFinite33to64Tree527.check InwardFinite33to64Box527=true := by decide +kernel
theorem InwardFinite33to64Cert527 : InwardFinite33to64Box527.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree527 InwardFinite33to64Pass527

def InwardFinite33to64Box529 : InwardFiniteBox := ⟨63,64,130604389193744384,270215977642229760,2880,7424⟩
def InwardFinite33to64Tree529 : InwardFiniteTree := (.splitA 4480 (.splitA 3904 (.splitQ 189151184349560832 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf)) (.splitQ 189151184349560832 .leaf .leaf)) (.splitA 5888 (.splitQ 189151184349560832 (.splitA 5120 .leaf .leaf) (.splitA 5120 (.splitQ 225179981368524800 .leaf .leaf) (.splitQ 225179981368524800 .leaf .leaf))) (.splitQ 189151184349560832 .leaf (.splitA 6656 .leaf .leaf))))
theorem InwardFinite33to64Pass529 : InwardFinite33to64Tree529.check InwardFinite33to64Box529=true := by decide +kernel
theorem InwardFinite33to64Cert529 : InwardFinite33to64Box529.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree529 InwardFinite33to64Pass529

def InwardFinite33to64Box531 : InwardFiniteBox := ⟨63,64,270215977642229760,576460752303423488,2880,5888⟩
def InwardFinite33to64Tree531 : InwardFiniteTree := (.splitN 63 (.splitA 3392 .leaf (.splitQ 324259173170675712 (.splitA 4992 (.splitA 4352 .leaf .leaf) .leaf) (.splitQ 378302368699121664 (.splitA 4992 .leaf .leaf) (.splitA 3776 .leaf (.splitQ 414331165718085632 (.splitA 5248 .leaf .leaf) (.splitA 5248 .leaf (.splitQ 486388759756013568 .leaf .leaf))))))) (.splitQ 324259173170675712 (.splitA 4736 (.splitA 4032 .leaf .leaf) .leaf) (.splitA 3392 .leaf (.splitQ 378302368699121664 (.splitA 4992 (.splitA 4352 .leaf .leaf) .leaf) (.splitA 4992 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf))))))
theorem InwardFinite33to64Pass531 : InwardFinite33to64Tree531.check InwardFinite33to64Box531=true := by decide +kernel
theorem InwardFinite33to64Cert531 : InwardFinite33to64Box531.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree531 InwardFinite33to64Pass531

def InwardFinite33to64Box532 : InwardFiniteBox := ⟨63,64,270215977642229760,576460752303423488,5888,7424⟩
def InwardFinite33to64Tree532 : InwardFiniteTree := (.splitQ 414331165718085632 (.splitQ 360287970189639680 (.splitQ 324259173170675712 (.splitA 6656 .leaf .leaf) (.splitA 6656 .leaf .leaf)) (.splitA 6656 (.splitN 63 .leaf .leaf) (.splitN 63 .leaf .leaf))) (.splitQ 486388759756013568 (.splitN 63 (.splitA 6656 .leaf .leaf) (.splitA 6656 .leaf .leaf)) (.splitN 63 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf))))
theorem InwardFinite33to64Pass532 : InwardFinite33to64Tree532.check InwardFinite33to64Box532=true := by decide +kernel
theorem InwardFinite33to64Cert532 : InwardFinite33to64Box532.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree532 InwardFinite33to64Pass532

def InwardFinite33to64Box534 : InwardFiniteBox := ⟨61,64,29273397577908224,270215977642229760,7424,12032⟩
def InwardFinite33to64Tree534 : InwardFiniteTree := (.splitQ 153122387330596864 (.splitQ 103582791429521408 (.splitQ 69805794224242688 (.splitA 9216 .leaf .leaf) .leaf) (.splitA 9216 .leaf .leaf)) (.splitA 9216 (.splitQ 207165582859042816 .leaf (.splitA 8064 .leaf .leaf)) (.splitQ 207165582859042816 .leaf (.splitA 10496 .leaf .leaf))))
theorem InwardFinite33to64Pass534 : InwardFinite33to64Tree534.check InwardFinite33to64Box534=true := by decide +kernel
theorem InwardFinite33to64Cert534 : InwardFinite33to64Box534.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree534 InwardFinite33to64Pass534

def InwardFinite33to64Box536 : InwardFiniteBox := ⟨61,64,270215977642229760,414331165718085632,7424,12032⟩
def InwardFinite33to64Tree536 : InwardFiniteTree := (.splitA 9216 (.splitQ 360287970189639680 (.splitQ 324259173170675712 (.splitA 8064 (.splitN 62 .leaf .leaf) (.splitN 62 .leaf .leaf)) (.splitN 62 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf))) (.splitN 62 (.splitA 8064 .leaf (.splitN 61 .leaf .leaf)) (.splitA 8064 .leaf (.splitQ 396316767208603648 .leaf .leaf)))) (.splitQ 360287970189639680 (.splitQ 324259173170675712 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf)) (.splitA 10496 (.splitN 62 (.splitQ 396316767208603648 .leaf .leaf) .leaf) (.splitN 62 .leaf .leaf))))
theorem InwardFinite33to64Pass536 : InwardFinite33to64Tree536.check InwardFinite33to64Box536=true := by decide +kernel
theorem InwardFinite33to64Cert536 : InwardFinite33to64Box536.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree536 InwardFinite33to64Pass536

def InwardFinite33to64Box538 : InwardFiniteBox := ⟨61,62,414331165718085632,576460752303423488,7424,12032⟩
def InwardFinite33to64Tree538 : InwardFiniteTree := (.splitA 9216 (.splitQ 486388759756013568 (.splitN 61 (.splitA 8448 (.splitQ 450359962737049600 .leaf .leaf) .leaf) (.splitA 8448 (.splitQ 450359962737049600 .leaf .leaf) .leaf)) (.splitN 61 (.splitA 8448 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)) (.splitA 8448 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)))) (.splitQ 486388759756013568 (.splitA 10496 (.splitQ 450359962737049600 .leaf (.splitN 61 .leaf .leaf)) (.splitQ 450359962737049600 .leaf (.splitN 61 .leaf .leaf))) (.splitA 10496 (.splitN 61 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)) (.splitQ 540431955284459520 (.splitN 61 (.splitA 11264 .leaf .leaf) (.splitA 11264 .leaf .leaf)) (.splitN 61 .leaf .leaf)))))
theorem InwardFinite33to64Pass538 : InwardFinite33to64Tree538.check InwardFinite33to64Box538=true := by decide +kernel
theorem InwardFinite33to64Cert538 : InwardFinite33to64Box538.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree538 InwardFinite33to64Pass538

def InwardFinite33to64Box539 : InwardFiniteBox := ⟨63,64,414331165718085632,576460752303423488,7424,12032⟩
def InwardFinite33to64Tree539 : InwardFiniteTree := (.splitA 9216 (.splitQ 486388759756013568 (.splitA 8448 (.splitN 63 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitQ 450359962737049600 .leaf .leaf)) (.splitN 63 (.splitA 8448 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)) (.splitA 8448 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)))) (.splitQ 486388759756013568 (.splitA 10496 (.splitQ 450359962737049600 .leaf (.splitN 63 .leaf .leaf)) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 10496 (.splitQ 540431955284459520 (.splitN 63 .leaf .leaf) (.splitN 63 .leaf .leaf)) (.splitQ 540431955284459520 (.splitN 63 (.splitQ 522417556774977536 .leaf .leaf) .leaf) (.splitN 63 .leaf .leaf)))))
theorem InwardFinite33to64Pass539 : InwardFinite33to64Tree539.check InwardFinite33to64Box539=true := by decide +kernel
theorem InwardFinite33to64Cert539 : InwardFinite33to64Box539.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree539 InwardFinite33to64Pass539

end SharpKL
