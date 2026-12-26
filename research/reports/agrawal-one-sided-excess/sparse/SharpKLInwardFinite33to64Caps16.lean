import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box579 : InwardFiniteBox := ⟨57,64,229376,285212672,12032,22016⟩
def InwardFinite33to64Tree579 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass579 : InwardFinite33to64Tree579.check InwardFinite33to64Box579=true := by decide +kernel
theorem InwardFinite33to64Cert579 : InwardFinite33to64Box579.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree579 InwardFinite33to64Pass579

def InwardFinite33to64Box581 : InwardFiniteBox := ⟨57,64,285212672,2814749767106560,12032,22016⟩
def InwardFinite33to64Tree581 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass581 : InwardFinite33to64Tree581.check InwardFinite33to64Box581=true := by decide +kernel
theorem InwardFinite33to64Cert581 : InwardFinite33to64Box581.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree581 InwardFinite33to64Pass581

def InwardFinite33to64Box583 : InwardFiniteBox := ⟨57,64,2814749767106560,153122387330596864,12032,22016⟩
def InwardFinite33to64Tree583 : InwardFiniteTree := (.splitQ 56294995342131200 (.splitQ 25895697857380352 (.splitQ 14636698788954112 .leaf .leaf) (.splitA 15616 .leaf .leaf)) (.splitQ 94575592174780416 (.splitA 15616 .leaf .leaf) (.splitA 15616 .leaf (.splitQ 121597189939003392 .leaf .leaf))))
theorem InwardFinite33to64Pass583 : InwardFinite33to64Tree583.check InwardFinite33to64Box583=true := by decide +kernel
theorem InwardFinite33to64Cert583 : InwardFinite33to64Box583.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree583 InwardFinite33to64Pass583

def InwardFinite33to64Box586 : InwardFiniteBox := ⟨57,64,153122387330596864,324259173170675712,12032,22016⟩
def InwardFinite33to64Tree586 : InwardFiniteTree := (.splitQ 261208778387488768 (.splitA 15616 (.splitQ 207165582859042816 (.splitQ 180143985094819840 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 207165582859042816 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitA 13824 (.splitN 60 (.splitQ 288230376151711744 .leaf .leaf) .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 18432 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))))
theorem InwardFinite33to64Pass586 : InwardFinite33to64Tree586.check InwardFinite33to64Box586=true := by decide +kernel
theorem InwardFinite33to64Cert586 : InwardFinite33to64Box586.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree586 InwardFinite33to64Pass586

def InwardFinite33to64Box587 : InwardFiniteBox := ⟨57,64,324259173170675712,432345564227567616,12032,22016⟩
def InwardFinite33to64Tree587 : InwardFiniteTree := (.splitA 15616 (.splitN 60 (.splitQ 396316767208603648 (.splitA 13824 (.splitQ 360287970189639680 .leaf (.splitN 58 .leaf .leaf)) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 13824 (.splitN 58 .leaf .leaf) (.splitN 58 .leaf .leaf))) (.splitQ 378302368699121664 (.splitA 13824 .leaf .leaf) (.splitA 13824 (.splitN 62 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)))) (.splitQ 396316767208603648 (.splitA 18432 (.splitQ 360287970189639680 (.splitN 60 .leaf .leaf) (.splitN 60 .leaf .leaf)) (.splitQ 360287970189639680 .leaf (.splitN 60 .leaf .leaf))) (.splitA 18432 (.splitN 60 (.splitN 58 .leaf .leaf) .leaf) (.splitN 60 .leaf .leaf))))
theorem InwardFinite33to64Pass587 : InwardFinite33to64Tree587.check InwardFinite33to64Box587=true := by decide +kernel
theorem InwardFinite33to64Cert587 : InwardFinite33to64Box587.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree587 InwardFinite33to64Pass587

def InwardFinite33to64Box590 : InwardFiniteBox := ⟨57,60,432345564227567616,576460752303423488,12032,15616⟩
def InwardFinite33to64Tree590 : InwardFiniteTree := (.splitN 58 (.splitQ 540431955284459520 (.splitQ 486388759756013568 (.splitA 13824 (.splitN 57 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 468374361246531584 .leaf .leaf)) (.splitA 13824 (.splitN 57 (.splitQ 522417556774977536 .leaf .skip) (.splitA 12800 .leaf .leaf)) (.splitN 57 (.splitQ 522417556774977536 .leaf .skip) .leaf))) .skip) (.splitQ 504403158265495552 (.splitA 13824 (.splitQ 468374361246531584 .leaf (.splitN 59 .leaf .leaf)) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 558446353793941504 (.splitA 13824 (.splitN 59 (.splitQ 540431955284459520 .leaf .skip) (.splitA 12800 .leaf .leaf)) (.splitN 59 .leaf .leaf)) .skip)))
theorem InwardFinite33to64Pass590 : InwardFinite33to64Tree590.check InwardFinite33to64Box590=true := by decide +kernel
theorem InwardFinite33to64Cert590 : InwardFinite33to64Box590.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree590 InwardFinite33to64Pass590

def InwardFinite33to64Box591 : InwardFiniteBox := ⟨61,64,432345564227567616,576460752303423488,12032,15616⟩
def InwardFinite33to64Tree591 : InwardFiniteTree := (.splitQ 504403158265495552 (.splitN 62 (.splitA 13824 (.splitQ 468374361246531584 .leaf (.splitA 12800 .leaf .leaf)) (.splitQ 468374361246531584 .leaf .leaf)) (.splitA 13824 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf))) (.splitN 62 (.splitA 13824 (.splitQ 540431955284459520 (.splitN 61 .leaf .leaf) (.splitN 61 .leaf .leaf)) (.splitQ 540431955284459520 .leaf (.splitN 61 .leaf .leaf))) (.splitA 13824 (.splitQ 540431955284459520 (.splitA 12800 .leaf .leaf) (.splitN 63 .leaf .leaf)) (.splitQ 540431955284459520 .leaf .leaf))))
theorem InwardFinite33to64Pass591 : InwardFinite33to64Tree591.check InwardFinite33to64Box591=true := by decide +kernel
theorem InwardFinite33to64Cert591 : InwardFinite33to64Box591.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree591 InwardFinite33to64Pass591

def InwardFinite33to64Box593 : InwardFiniteBox := ⟨57,60,432345564227567616,576460752303423488,15616,22016⟩
def InwardFinite33to64Tree593 : InwardFiniteTree := (.splitQ 504403158265495552 (.splitA 18432 (.splitN 58 (.splitQ 468374361246531584 .leaf (.splitN 57 .leaf .leaf)) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 468374361246531584 (.splitA 19968 .leaf .leaf) (.splitN 58 (.splitA 19968 .leaf .leaf) .leaf))) (.splitQ 558446353793941504 (.splitA 18432 (.splitN 58 (.splitQ 540431955284459520 (.splitN 57 .leaf .leaf) .skip) (.splitN 59 (.splitQ 540431955284459520 .leaf .skip) (.splitQ 540431955284459520 .leaf .leaf))) (.splitN 58 (.splitQ 540431955284459520 (.splitA 19968 .leaf .leaf) .skip) (.splitA 19968 .leaf .leaf))) .skip))
theorem InwardFinite33to64Pass593 : InwardFinite33to64Tree593.check InwardFinite33to64Box593=true := by decide +kernel
theorem InwardFinite33to64Cert593 : InwardFinite33to64Box593.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree593 InwardFinite33to64Pass593

def InwardFinite33to64Box594 : InwardFiniteBox := ⟨61,64,432345564227567616,576460752303423488,15616,22016⟩
def InwardFinite33to64Tree594 : InwardFiniteTree := (.splitQ 504403158265495552 (.splitA 18432 (.splitQ 468374361246531584 .leaf (.splitN 62 .leaf .leaf)) (.splitQ 468374361246531584 .leaf (.splitA 19968 .leaf .leaf))) (.splitA 18432 (.splitN 62 (.splitQ 540431955284459520 (.splitA 17408 .leaf .leaf) (.splitN 61 .leaf .leaf)) (.splitQ 540431955284459520 .leaf (.splitA 17408 .leaf .leaf))) (.splitQ 540431955284459520 (.splitN 62 .leaf .leaf) (.splitN 62 (.splitA 19968 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass594 : InwardFinite33to64Tree594.check InwardFinite33to64Box594=true := by decide +kernel
theorem InwardFinite33to64Cert594 : InwardFinite33to64Box594.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree594 InwardFinite33to64Pass594

def InwardFinite33to64Box596 : InwardFiniteBox := ⟨49,64,16,229376,22016,39936⟩
def InwardFinite33to64Tree596 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass596 : InwardFinite33to64Tree596.check InwardFinite33to64Box596=true := by decide +kernel
theorem InwardFinite33to64Cert596 : InwardFinite33to64Box596.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree596 InwardFinite33to64Pass596

def InwardFinite33to64Box598 : InwardFiniteBox := ⟨49,64,229376,285212672,22016,39936⟩
def InwardFinite33to64Tree598 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass598 : InwardFinite33to64Tree598.check InwardFinite33to64Box598=true := by decide +kernel
theorem InwardFinite33to64Cert598 : InwardFinite33to64Box598.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree598 InwardFinite33to64Pass598

def InwardFinite33to64Box600 : InwardFiniteBox := ⟨49,64,285212672,60129542144,22016,39936⟩
def InwardFinite33to64Tree600 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass600 : InwardFinite33to64Tree600.check InwardFinite33to64Box600=true := by decide +kernel
theorem InwardFinite33to64Cert600 : InwardFinite33to64Box600.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree600 InwardFinite33to64Pass600

def InwardFinite33to64Box602 : InwardFiniteBox := ⟨49,64,60129542144,10696049115004928,22016,39936⟩
def InwardFinite33to64Tree602 : InwardFiniteTree := (.splitA 29184 .leaf .leaf)
theorem InwardFinite33to64Pass602 : InwardFinite33to64Tree602.check InwardFinite33to64Box602=true := by decide +kernel
theorem InwardFinite33to64Cert602 : InwardFinite33to64Box602.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree602 InwardFinite33to64Pass602

def InwardFinite33to64Box604 : InwardFiniteBox := ⟨49,64,10696049115004928,216172782113783808,22016,39936⟩
def InwardFinite33to64Tree604 : InwardFiniteTree := (.splitQ 99079191802150912 (.splitQ 56294995342131200 (.splitQ 34902897112121344 (.splitA 29184 .leaf (.splitQ 19140298416324608 .leaf .leaf)) (.splitA 29184 .leaf .leaf)) (.splitA 29184 (.splitQ 81064793292668928 .leaf .leaf) (.splitQ 81064793292668928 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 29184 (.splitQ 139611588448485376 (.splitQ 117093590311632896 .leaf .leaf) .leaf) (.splitQ 139611588448485376 (.splitQ 117093590311632896 .leaf .leaf) (.splitA 32768 .leaf .leaf))) (.splitA 29184 (.splitQ 198158383604301824 .leaf .leaf) (.splitQ 198158383604301824 (.splitA 32768 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass604 : InwardFinite33to64Tree604.check InwardFinite33to64Box604=true := by decide +kernel
theorem InwardFinite33to64Cert604 : InwardFinite33to64Box604.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree604 InwardFinite33to64Pass604

def InwardFinite33to64Box608 : InwardFiniteBox := ⟨49,64,216172782113783808,306244774661193728,22016,39936⟩
def InwardFinite33to64Tree608 : InwardFiniteTree := (.splitA 29184 (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitN 52 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf))) (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf)) (.splitA 32768 (.splitN 52 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))))
theorem InwardFinite33to64Pass608 : InwardFinite33to64Tree608.check InwardFinite33to64Box608=true := by decide +kernel
theorem InwardFinite33to64Cert608 : InwardFinite33to64Box608.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree608 InwardFinite33to64Pass608

def InwardFinite33to64Box609 : InwardFiniteBox := ⟨49,64,306244774661193728,378302368699121664,22016,39936⟩
def InwardFinite33to64Tree609 : InwardFiniteTree := (.splitA 29184 (.splitN 52 (.splitQ 342273571680157696 (.splitA 25600 .leaf .leaf) (.splitA 25600 (.splitQ 360287970189639680 .leaf .leaf) .leaf)) (.splitQ 342273571680157696 (.splitA 25600 (.splitN 58 .leaf .leaf) .leaf) (.splitN 58 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)))) (.splitN 52 (.splitQ 342273571680157696 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf)) (.splitQ 342273571680157696 (.splitA 32768 .leaf (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 32768 (.splitN 58 .leaf .leaf) (.splitN 58 .leaf .leaf)))))
theorem InwardFinite33to64Pass609 : InwardFinite33to64Tree609.check InwardFinite33to64Box609=true := by decide +kernel
theorem InwardFinite33to64Cert609 : InwardFinite33to64Box609.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree609 InwardFinite33to64Pass609

def InwardFinite33to64Box611 : InwardFiniteBox := ⟨49,52,378302368699121664,468374361246531584,22016,39936⟩
def InwardFinite33to64Tree611 : InwardFiniteTree := (.splitA 29184 (.splitQ 432345564227567616 (.splitA 25600 (.splitQ 414331165718085632 (.splitN 50 .leaf .leaf) (.splitN 50 .leaf .leaf)) (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) .leaf)) (.splitN 50 (.splitA 25600 (.splitN 49 .leaf .leaf) .leaf) (.splitA 25600 (.splitQ 450359962737049600 .leaf .leaf) .leaf))) (.splitQ 432345564227567616 (.splitA 32768 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) .leaf)) (.splitA 32768 (.splitN 50 .leaf .leaf) (.splitA 35840 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)))))
theorem InwardFinite33to64Pass611 : InwardFinite33to64Tree611.check InwardFinite33to64Box611=true := by decide +kernel
theorem InwardFinite33to64Cert611 : InwardFinite33to64Box611.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree611 InwardFinite33to64Pass611

def InwardFinite33to64Box612 : InwardFiniteBox := ⟨53,64,378302368699121664,468374361246531584,22016,39936⟩
def InwardFinite33to64Tree612 : InwardFiniteTree := (.splitA 29184 (.splitN 58 (.splitQ 432345564227567616 (.splitA 25600 (.splitN 54 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 414331165718085632 .leaf .leaf)) (.splitN 54 (.splitA 25600 .leaf .leaf) (.splitA 25600 (.splitN 56 .leaf .leaf) .leaf))) (.splitQ 432345564227567616 (.splitA 25600 (.splitQ 414331165718085632 .leaf .leaf) .leaf) (.splitA 25600 .leaf .leaf))) (.splitQ 432345564227567616 (.splitN 58 (.splitA 32768 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 (.splitQ 396316767208603648 .leaf .leaf) .leaf)) (.splitA 32768 .leaf (.splitQ 414331165718085632 .leaf .leaf))) (.splitN 58 (.splitA 32768 (.splitN 55 .leaf .leaf) (.splitA 35840 .leaf .leaf)) (.splitA 32768 .leaf .leaf))))
theorem InwardFinite33to64Pass612 : InwardFinite33to64Tree612.check InwardFinite33to64Box612=true := by decide +kernel
theorem InwardFinite33to64Cert612 : InwardFinite33to64Box612.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree612 InwardFinite33to64Pass612

end SharpKL
