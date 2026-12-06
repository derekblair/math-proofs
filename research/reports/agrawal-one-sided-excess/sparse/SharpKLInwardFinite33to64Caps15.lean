import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box544 : InwardFiniteBox := ⟨49,56,16,229376,12032,22016⟩
def InwardFinite33to64Tree544 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass544 : InwardFinite33to64Tree544.check InwardFinite33to64Box544=true := by decide +kernel
theorem InwardFinite33to64Cert544 : InwardFinite33to64Box544.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree544 InwardFinite33to64Pass544

def InwardFinite33to64Box546 : InwardFiniteBox := ⟨49,56,229376,285212672,12032,22016⟩
def InwardFinite33to64Tree546 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass546 : InwardFinite33to64Tree546.check InwardFinite33to64Box546=true := by decide +kernel
theorem InwardFinite33to64Cert546 : InwardFinite33to64Box546.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree546 InwardFinite33to64Pass546

def InwardFinite33to64Box548 : InwardFiniteBox := ⟨49,56,285212672,2814749767106560,12032,22016⟩
def InwardFinite33to64Tree548 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass548 : InwardFinite33to64Tree548.check InwardFinite33to64Box548=true := by decide +kernel
theorem InwardFinite33to64Cert548 : InwardFinite33to64Box548.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree548 InwardFinite33to64Pass548

def InwardFinite33to64Box550 : InwardFiniteBox := ⟨49,56,2814749767106560,153122387330596864,12032,22016⟩
def InwardFinite33to64Tree550 : InwardFiniteTree := (.splitQ 56294995342131200 (.splitQ 25895697857380352 (.splitQ 14636698788954112 .leaf .leaf) (.splitA 15616 .leaf .leaf)) (.splitA 15616 (.splitQ 94575592174780416 .leaf (.splitQ 121597189939003392 .leaf .leaf)) (.splitQ 94575592174780416 .leaf (.splitQ 121597189939003392 .leaf .leaf))))
theorem InwardFinite33to64Pass550 : InwardFinite33to64Tree550.check InwardFinite33to64Box550=true := by decide +kernel
theorem InwardFinite33to64Cert550 : InwardFinite33to64Box550.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree550 InwardFinite33to64Pass550

def InwardFinite33to64Box554 : InwardFiniteBox := ⟨49,56,153122387330596864,324259173170675712,12032,15616⟩
def InwardFinite33to64Tree554 : InwardFiniteTree := (.splitQ 261208778387488768 (.splitQ 207165582859042816 (.splitA 13824 (.splitQ 180143985094819840 .leaf .leaf) .leaf) (.splitN 52 (.splitA 13824 (.splitQ 234187180623265792 .leaf .leaf) .leaf) (.splitA 13824 .leaf .leaf))) (.splitN 52 (.splitA 13824 (.splitN 50 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitQ 288230376151711744 .leaf (.splitN 50 .leaf .leaf))) (.splitA 13824 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))))
theorem InwardFinite33to64Pass554 : InwardFinite33to64Tree554.check InwardFinite33to64Box554=true := by decide +kernel
theorem InwardFinite33to64Cert554 : InwardFinite33to64Box554.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree554 InwardFinite33to64Pass554

def InwardFinite33to64Box555 : InwardFiniteBox := ⟨49,56,153122387330596864,324259173170675712,15616,22016⟩
def InwardFinite33to64Tree555 : InwardFiniteTree := (.splitQ 261208778387488768 (.splitQ 207165582859042816 (.splitA 18432 .leaf .leaf) (.splitA 18432 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf))) (.splitA 18432 (.splitN 52 (.splitQ 288230376151711744 .leaf (.splitN 50 .leaf .leaf)) (.splitQ 288230376151711744 .leaf .leaf)) (.splitQ 288230376151711744 .leaf (.splitN 52 .leaf .leaf))))
theorem InwardFinite33to64Pass555 : InwardFinite33to64Tree555.check InwardFinite33to64Box555=true := by decide +kernel
theorem InwardFinite33to64Cert555 : InwardFinite33to64Box555.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree555 InwardFinite33to64Pass555

def InwardFinite33to64Box558 : InwardFiniteBox := ⟨49,52,324259173170675712,432345564227567616,12032,15616⟩
def InwardFinite33to64Tree558 : InwardFiniteTree := (.splitN 50 (.splitQ 378302368699121664 (.splitA 13824 (.splitN 49 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 13824 (.splitN 49 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitN 49 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)))) (.splitQ 378302368699121664 (.splitA 13824 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 13824 (.splitN 51 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 414331165718085632 (.splitN 51 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass558 : InwardFinite33to64Tree558.check InwardFinite33to64Box558=true := by decide +kernel
theorem InwardFinite33to64Cert558 : InwardFinite33to64Box558.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree558 InwardFinite33to64Pass558

def InwardFinite33to64Box559 : InwardFiniteBox := ⟨53,56,324259173170675712,432345564227567616,12032,15616⟩
def InwardFinite33to64Tree559 : InwardFiniteTree := (.splitQ 396316767208603648 (.splitN 54 (.splitA 13824 (.splitQ 360287970189639680 .leaf (.splitA 12800 .leaf .leaf)) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 13824 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf))) (.splitN 54 (.splitA 13824 (.splitN 53 .leaf .leaf) (.splitN 53 .leaf .leaf)) (.splitA 13824 (.splitN 55 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass559 : InwardFinite33to64Tree559.check InwardFinite33to64Box559=true := by decide +kernel
theorem InwardFinite33to64Cert559 : InwardFinite33to64Box559.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree559 InwardFinite33to64Pass559

def InwardFinite33to64Box561 : InwardFiniteBox := ⟨49,52,324259173170675712,432345564227567616,15616,22016⟩
def InwardFinite33to64Tree561 : InwardFiniteTree := (.splitQ 396316767208603648 (.splitA 18432 (.splitQ 360287970189639680 (.splitN 50 .leaf .leaf) (.splitN 50 (.splitN 49 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))) (.splitQ 360287970189639680 (.splitA 19968 .leaf .leaf) (.splitN 50 (.splitA 19968 .leaf .leaf) .leaf))) (.splitA 18432 (.splitN 50 (.splitN 49 (.splitQ 414331165718085632 .leaf .leaf) .leaf) (.splitN 51 .leaf .leaf)) (.splitN 50 (.splitA 19968 .leaf .leaf) (.splitA 19968 .leaf .leaf))))
theorem InwardFinite33to64Pass561 : InwardFinite33to64Tree561.check InwardFinite33to64Box561=true := by decide +kernel
theorem InwardFinite33to64Cert561 : InwardFinite33to64Box561.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree561 InwardFinite33to64Pass561

def InwardFinite33to64Box562 : InwardFiniteBox := ⟨53,56,324259173170675712,432345564227567616,15616,22016⟩
def InwardFinite33to64Tree562 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 18432 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 18432 (.splitN 54 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 414331165718085632 (.splitA 19968 .leaf .leaf) (.splitN 54 .leaf .leaf))))
theorem InwardFinite33to64Pass562 : InwardFinite33to64Tree562.check InwardFinite33to64Box562=true := by decide +kernel
theorem InwardFinite33to64Cert562 : InwardFinite33to64Box562.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree562 InwardFinite33to64Pass562

def InwardFinite33to64Box567 : InwardFiniteBox := ⟨49,52,432345564227567616,486388759756013568,12032,15616⟩
def InwardFinite33to64Tree567 : InwardFiniteTree := (.splitN 50 (.splitQ 468374361246531584 (.splitN 49 (.splitQ 450359962737049600 (.splitA 13824 .leaf .leaf) .skip) (.splitA 13824 .leaf .leaf)) .skip) (.splitA 13824 (.splitN 51 (.splitQ 468374361246531584 .leaf .skip) (.splitQ 450359962737049600 .leaf .leaf)) (.splitN 51 (.splitQ 468374361246531584 .leaf .skip) (.splitQ 450359962737049600 .leaf .leaf))))
theorem InwardFinite33to64Pass567 : InwardFinite33to64Tree567.check InwardFinite33to64Box567=true := by decide +kernel
theorem InwardFinite33to64Cert567 : InwardFinite33to64Box567.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree567 InwardFinite33to64Pass567

def InwardFinite33to64Box568 : InwardFiniteBox := ⟨49,52,432345564227567616,486388759756013568,15616,22016⟩
def InwardFinite33to64Tree568 : InwardFiniteTree := (.splitN 50 (.splitQ 468374361246531584 (.splitA 18432 (.splitN 49 (.splitQ 450359962737049600 .leaf .skip) (.splitA 17408 .leaf .leaf)) (.splitN 49 (.splitQ 450359962737049600 .leaf .skip) .leaf)) .skip) (.splitA 18432 (.splitN 51 (.splitQ 468374361246531584 (.splitQ 450359962737049600 .leaf .leaf) .skip) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 19968 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf))))
theorem InwardFinite33to64Pass568 : InwardFinite33to64Tree568.check InwardFinite33to64Box568=true := by decide +kernel
theorem InwardFinite33to64Cert568 : InwardFinite33to64Box568.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree568 InwardFinite33to64Pass568

def InwardFinite33to64Box569 : InwardFiniteBox := ⟨49,52,486388759756013568,504403158265495552,12032,22016⟩
def InwardFinite33to64Tree569 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass569 : InwardFinite33to64Tree569.check InwardFinite33to64Box569=true := by decide +kernel
theorem InwardFinite33to64Cert569 : InwardFinite33to64Box569.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree569 InwardFinite33to64Pass569

def InwardFinite33to64Box570 : InwardFiniteBox := ⟨49,52,504403158265495552,576460752303423488,12032,22016⟩
def InwardFinite33to64Tree570 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass570 : InwardFinite33to64Tree570.check InwardFinite33to64Box570=true := by decide +kernel
theorem InwardFinite33to64Cert570 : InwardFinite33to64Box570.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree570 InwardFinite33to64Pass570

def InwardFinite33to64Box573 : InwardFiniteBox := ⟨53,56,432345564227567616,540431955284459520,12032,15616⟩
def InwardFinite33to64Tree573 : InwardFiniteTree := (.splitN 54 (.splitQ 504403158265495552 (.splitA 13824 (.splitN 53 (.splitQ 486388759756013568 (.splitQ 450359962737049600 .leaf .leaf) .skip) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 468374361246531584 (.splitN 53 .leaf .leaf) (.splitN 53 .leaf .leaf))) .skip) (.splitQ 486388759756013568 (.splitA 13824 (.splitN 55 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 468374361246531584 (.splitN 55 .leaf .leaf) .leaf)) (.splitQ 522417556774977536 (.splitA 13824 (.splitN 55 .leaf .leaf) (.splitN 55 .leaf .leaf)) .skip)))
theorem InwardFinite33to64Pass573 : InwardFinite33to64Tree573.check InwardFinite33to64Box573=true := by decide +kernel
theorem InwardFinite33to64Cert573 : InwardFinite33to64Box573.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree573 InwardFinite33to64Pass573

def InwardFinite33to64Box574 : InwardFiniteBox := ⟨53,56,432345564227567616,540431955284459520,15616,22016⟩
def InwardFinite33to64Tree574 : InwardFiniteTree := (.splitN 54 (.splitQ 504403158265495552 (.splitA 18432 (.splitQ 468374361246531584 (.splitN 53 .leaf .leaf) (.splitN 53 .leaf .leaf)) (.splitQ 468374361246531584 (.splitA 19968 .leaf .leaf) (.splitA 19968 .leaf .leaf))) .skip) (.splitQ 486388759756013568 (.splitA 18432 (.splitQ 468374361246531584 (.splitN 55 .leaf .leaf) .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 522417556774977536 (.splitA 18432 (.splitN 55 .leaf .leaf) (.splitA 19968 .leaf .leaf)) .skip)))
theorem InwardFinite33to64Pass574 : InwardFinite33to64Tree574.check InwardFinite33to64Box574=true := by decide +kernel
theorem InwardFinite33to64Cert574 : InwardFinite33to64Box574.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree574 InwardFinite33to64Pass574

def InwardFinite33to64Box575 : InwardFiniteBox := ⟨53,56,540431955284459520,576460752303423488,12032,22016⟩
def InwardFinite33to64Tree575 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass575 : InwardFinite33to64Tree575.check InwardFinite33to64Box575=true := by decide +kernel
theorem InwardFinite33to64Cert575 : InwardFinite33to64Box575.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree575 InwardFinite33to64Pass575

def InwardFinite33to64Box577 : InwardFiniteBox := ⟨57,64,16,229376,12032,22016⟩
def InwardFinite33to64Tree577 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass577 : InwardFinite33to64Tree577.check InwardFinite33to64Box577=true := by decide +kernel
theorem InwardFinite33to64Cert577 : InwardFinite33to64Box577.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree577 InwardFinite33to64Pass577

end SharpKL
