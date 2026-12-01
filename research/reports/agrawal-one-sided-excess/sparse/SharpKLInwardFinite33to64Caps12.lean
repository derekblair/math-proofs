import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box436 : InwardFiniteBox := ⟨53,54,270215977642229760,576460752303423488,3904,8064⟩
def InwardFinite33to64Tree436 : InwardFiniteTree := (.splitN 53 (.splitQ 486388759756013568 (.splitA 6912 (.splitQ 306244774661193728 (.splitA 5248 .leaf .leaf) (.splitA 6016 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 396316767208603648 (.splitQ 342273571680157696 .leaf .leaf) .leaf))) (.splitQ 360287970189639680 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf))) .skip) (.splitA 6912 (.splitQ 324259173170675712 (.splitA 5248 .leaf (.splitA 6016 .leaf .leaf)) (.splitQ 504403158265495552 (.splitA 6016 (.splitA 4224 .leaf (.splitQ 360287970189639680 .leaf .leaf)) (.splitQ 414331165718085632 .leaf .leaf)) .skip)) (.splitQ 414331165718085632 (.splitQ 324259173170675712 .leaf (.splitQ 360287970189639680 .leaf .leaf)) (.splitQ 522417556774977536 (.splitQ 468374361246531584 .leaf .leaf) .skip))))
theorem InwardFinite33to64Pass436 : InwardFinite33to64Tree436.check InwardFinite33to64Box436=true := by decide +kernel
theorem InwardFinite33to64Cert436 : InwardFinite33to64Box436.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree436 InwardFinite33to64Pass436

def InwardFinite33to64Box438 : InwardFiniteBox := ⟨53,54,216172782113783808,360287970189639680,8064,12032⟩
def InwardFinite33to64Tree438 : InwardFiniteTree := (.splitQ 306244774661193728 (.splitA 9984 (.splitQ 270215977642229760 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 270215977642229760 .leaf .leaf)) (.splitA 9984 (.splitA 8960 (.splitN 53 .leaf .leaf) (.splitN 53 .leaf .leaf)) (.splitA 11008 (.splitQ 342273571680157696 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass438 : InwardFinite33to64Tree438.check InwardFinite33to64Box438=true := by decide +kernel
theorem InwardFinite33to64Cert438 : InwardFinite33to64Box438.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree438 InwardFinite33to64Pass438

def InwardFinite33to64Box439 : InwardFiniteBox := ⟨53,54,360287970189639680,576460752303423488,8064,12032⟩
def InwardFinite33to64Tree439 : InwardFiniteTree := (.splitQ 522417556774977536 (.splitQ 432345564227567616 (.splitA 9984 (.splitN 53 (.splitQ 396316767208603648 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 396316767208603648 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf))) (.splitQ 396316767208603648 (.splitA 11008 .leaf .leaf) (.splitN 53 (.splitA 11008 .leaf .leaf) (.splitA 11008 .leaf .leaf)))) (.splitA 9984 (.splitN 53 (.splitQ 486388759756013568 (.splitA 8960 .leaf .leaf) .skip) (.splitQ 468374361246531584 (.splitA 8960 .leaf .leaf) (.splitQ 504403158265495552 .leaf .skip))) (.splitN 53 (.splitQ 486388759756013568 (.splitA 11008 .leaf .leaf) .skip) (.splitQ 468374361246531584 (.splitA 11008 .leaf .leaf) (.splitQ 504403158265495552 (.splitA 11008 .leaf .leaf) .skip))))) .skip)
theorem InwardFinite33to64Pass439 : InwardFinite33to64Tree439.check InwardFinite33to64Box439=true := by decide +kernel
theorem InwardFinite33to64Cert439 : InwardFinite33to64Box439.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree439 InwardFinite33to64Pass439

def InwardFinite33to64Box442 : InwardFiniteBox := ⟨55,56,216172782113783808,576460752303423488,3200,3904⟩
def InwardFinite33to64Tree442 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass442 : InwardFinite33to64Tree442.check InwardFinite33to64Box442=true := by decide +kernel
theorem InwardFinite33to64Cert442 : InwardFinite33to64Box442.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree442 InwardFinite33to64Pass442

def InwardFinite33to64Box444 : InwardFiniteBox := ⟨55,56,216172782113783808,270215977642229760,3904,8064⟩
def InwardFinite33to64Tree444 : InwardFiniteTree := (.splitA 5888 (.splitA 4736 .leaf (.splitA 5248 .leaf .leaf)) (.splitA 6912 (.splitA 6400 .leaf .leaf) .leaf))
theorem InwardFinite33to64Pass444 : InwardFinite33to64Tree444.check InwardFinite33to64Box444=true := by decide +kernel
theorem InwardFinite33to64Cert444 : InwardFinite33to64Box444.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree444 InwardFinite33to64Pass444

def InwardFinite33to64Box445 : InwardFiniteBox := ⟨55,56,270215977642229760,576460752303423488,3904,8064⟩
def InwardFinite33to64Tree445 : InwardFiniteTree := (.splitQ 324259173170675712 (.splitA 5888 (.splitA 5248 (.splitN 55 .leaf .leaf) .leaf) (.splitA 6912 (.splitN 55 .leaf .leaf) (.splitN 55 .leaf .leaf))) (.splitN 55 (.splitQ 504403158265495552 (.splitA 6912 (.splitA 6016 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 414331165718085632 (.splitQ 360287970189639680 .leaf .leaf) .leaf)) (.splitQ 414331165718085632 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf))) .skip) (.splitA 6912 (.splitA 4480 .leaf (.splitQ 378302368699121664 (.splitA 5632 .leaf .leaf) (.splitQ 522417556774977536 (.splitA 6272 .leaf (.splitQ 450359962737049600 .leaf .leaf)) .skip))) (.splitQ 450359962737049600 (.splitQ 378302368699121664 .leaf (.splitQ 414331165718085632 .leaf .leaf)) .leaf))))
theorem InwardFinite33to64Pass445 : InwardFinite33to64Tree445.check InwardFinite33to64Box445=true := by decide +kernel
theorem InwardFinite33to64Cert445 : InwardFinite33to64Box445.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree445 InwardFinite33to64Pass445

def InwardFinite33to64Box447 : InwardFiniteBox := ⟨55,56,216172782113783808,360287970189639680,8064,12032⟩
def InwardFinite33to64Tree447 : InwardFiniteTree := (.splitQ 306244774661193728 (.splitA 9984 (.splitQ 270215977642229760 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 270215977642229760 .leaf .leaf)) (.splitA 9984 (.splitA 8960 (.splitN 55 .leaf .leaf) (.splitQ 342273571680157696 .leaf .leaf)) (.splitA 11008 .leaf .leaf)))
theorem InwardFinite33to64Pass447 : InwardFinite33to64Tree447.check InwardFinite33to64Box447=true := by decide +kernel
theorem InwardFinite33to64Cert447 : InwardFinite33to64Box447.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree447 InwardFinite33to64Pass447

def InwardFinite33to64Box450 : InwardFiniteBox := ⟨55,56,360287970189639680,432345564227567616,8064,12032⟩
def InwardFinite33to64Tree450 : InwardFiniteTree := (.splitA 9984 (.splitN 55 (.splitQ 396316767208603648 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitA 8960 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf))) (.splitQ 396316767208603648 (.splitA 11008 .leaf .leaf) (.splitN 55 (.splitA 11008 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass450 : InwardFinite33to64Tree450.check InwardFinite33to64Box450=true := by decide +kernel
theorem InwardFinite33to64Cert450 : InwardFinite33to64Box450.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree450 InwardFinite33to64Pass450

def InwardFinite33to64Box451 : InwardFiniteBox := ⟨55,56,432345564227567616,522417556774977536,8064,12032⟩
def InwardFinite33to64Tree451 : InwardFiniteTree := (.splitA 9984 (.splitN 55 (.splitQ 468374361246531584 (.splitA 8960 .leaf .leaf) (.splitQ 504403158265495552 (.splitA 8960 .leaf .leaf) .skip)) (.splitQ 468374361246531584 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf .leaf))) (.splitN 55 (.splitQ 468374361246531584 (.splitA 11008 .leaf .leaf) (.splitQ 504403158265495552 (.splitA 11008 .leaf .leaf) .skip)) (.splitQ 468374361246531584 (.splitA 11008 .leaf .leaf) (.splitA 11008 .leaf .leaf))))
theorem InwardFinite33to64Pass451 : InwardFinite33to64Tree451.check InwardFinite33to64Box451=true := by decide +kernel
theorem InwardFinite33to64Cert451 : InwardFinite33to64Box451.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree451 InwardFinite33to64Pass451

def InwardFinite33to64Box452 : InwardFiniteBox := ⟨55,56,522417556774977536,576460752303423488,8064,12032⟩
def InwardFinite33to64Tree452 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass452 : InwardFinite33to64Tree452.check InwardFinite33to64Box452=true := by decide +kernel
theorem InwardFinite33to64Cert452 : InwardFinite33to64Box452.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree452 InwardFinite33to64Pass452

def InwardFinite33to64Box454 : InwardFiniteBox := ⟨57,64,16,576460752303423488,0,51⟩
def InwardFinite33to64Tree454 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass454 : InwardFinite33to64Tree454.check InwardFinite33to64Box454=true := by decide +kernel
theorem InwardFinite33to64Cert454 : InwardFinite33to64Box454.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree454 InwardFinite33to64Pass454

def InwardFinite33to64Box456 : InwardFiniteBox := ⟨57,64,16,576460752303423488,51,200⟩
def InwardFinite33to64Tree456 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass456 : InwardFinite33to64Tree456.check InwardFinite33to64Box456=true := by decide +kernel
theorem InwardFinite33to64Cert456 : InwardFinite33to64Box456.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree456 InwardFinite33to64Pass456

def InwardFinite33to64Box458 : InwardFiniteBox := ⟨57,64,16,576460752303423488,200,528⟩
def InwardFinite33to64Tree458 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass458 : InwardFinite33to64Tree458.check InwardFinite33to64Box458=true := by decide +kernel
theorem InwardFinite33to64Cert458 : InwardFinite33to64Box458.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree458 InwardFinite33to64Pass458

def InwardFinite33to64Box460 : InwardFiniteBox := ⟨57,64,16,576460752303423488,528,1152⟩
def InwardFinite33to64Tree460 : InwardFiniteTree := (.splitQ 229376 .leaf (.splitN 60 .leaf .leaf))
theorem InwardFinite33to64Pass460 : InwardFinite33to64Tree460.check InwardFinite33to64Box460=true := by decide +kernel
theorem InwardFinite33to64Cert460 : InwardFinite33to64Box460.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree460 InwardFinite33to64Pass460

def InwardFinite33to64Box462 : InwardFiniteBox := ⟨57,64,16,229376,1152,12032⟩
def InwardFinite33to64Tree462 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass462 : InwardFinite33to64Tree462.check InwardFinite33to64Box462=true := by decide +kernel
theorem InwardFinite33to64Cert462 : InwardFinite33to64Box462.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree462 InwardFinite33to64Pass462

def InwardFinite33to64Box464 : InwardFiniteBox := ⟨57,64,229376,285212672,1152,12032⟩
def InwardFinite33to64Tree464 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass464 : InwardFinite33to64Tree464.check InwardFinite33to64Box464=true := by decide +kernel
theorem InwardFinite33to64Cert464 : InwardFinite33to64Box464.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree464 InwardFinite33to64Pass464

def InwardFinite33to64Box466 : InwardFiniteBox := ⟨57,64,285212672,60129542144,1152,12032⟩
def InwardFinite33to64Tree466 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite33to64Pass466 : InwardFinite33to64Tree466.check InwardFinite33to64Box466=true := by decide +kernel
theorem InwardFinite33to64Cert466 : InwardFinite33to64Box466.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree466 InwardFinite33to64Pass466

def InwardFinite33to64Box469 : InwardFiniteBox := ⟨57,60,60129542144,576460752303423488,1152,1984⟩
def InwardFinite33to64Tree469 : InwardFiniteTree := (.splitQ 10696049115004928 (.splitA 1568 .leaf .leaf) (.splitN 58 .leaf .leaf))
theorem InwardFinite33to64Pass469 : InwardFinite33to64Tree469.check InwardFinite33to64Box469=true := by decide +kernel
theorem InwardFinite33to64Cert469 : InwardFinite33to64Box469.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree469 InwardFinite33to64Pass469

end SharpKL
