import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box402 : InwardFiniteBox := ⟨49,50,189151184349560832,243194379878006784,4224,8960⟩
def InwardFinite33to64Tree402 : InwardFiniteTree := (.splitA 6400 (.splitA 5248 (.splitN 49 .leaf .leaf) (.splitN 49 .leaf .leaf)) (.splitA 7424 (.splitQ 216172782113783808 .leaf .leaf) (.splitA 8192 .leaf .leaf)))
theorem InwardFinite33to64Pass402 : InwardFinite33to64Tree402.check InwardFinite33to64Box402=true := by decide +kernel
theorem InwardFinite33to64Cert402 : InwardFinite33to64Box402.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree402 InwardFinite33to64Pass402

def InwardFinite33to64Box403 : InwardFiniteBox := ⟨49,50,243194379878006784,576460752303423488,4224,8960⟩
def InwardFinite33to64Tree403 : InwardFiniteTree := (.splitQ 468374361246531584 (.splitA 7424 (.splitN 49 (.splitQ 324259173170675712 (.splitA 5760 .leaf (.splitA 6528 .leaf (.splitQ 288230376151711744 .leaf .leaf))) (.splitA 6528 .leaf (.splitQ 360287970189639680 .leaf .leaf))) (.splitQ 324259173170675712 (.splitA 5760 .leaf (.splitA 6528 .leaf (.splitQ 288230376151711744 .leaf .leaf))) (.splitA 6528 .leaf (.splitQ 360287970189639680 .leaf .leaf)))) (.splitQ 324259173170675712 (.splitQ 288230376151711744 (.splitA 8192 .leaf .leaf) (.splitN 49 .leaf .leaf)) (.splitQ 396316767208603648 (.splitN 49 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitN 49 .leaf .leaf)))) .skip)
theorem InwardFinite33to64Pass403 : InwardFinite33to64Tree403.check InwardFinite33to64Box403=true := by decide +kernel
theorem InwardFinite33to64Cert403 : InwardFinite33to64Box403.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree403 InwardFinite33to64Pass403

def InwardFinite33to64Box405 : InwardFiniteBox := ⟨49,50,189151184349560832,324259173170675712,8960,12032⟩
def InwardFinite33to64Tree405 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitA 10496 (.splitQ 225179981368524800 .leaf (.splitQ 252201579132747776 .leaf .leaf)) (.splitQ 225179981368524800 .leaf .leaf)) (.splitA 10496 (.splitN 49 (.splitA 9728 .leaf .leaf) (.splitA 9728 .leaf .leaf)) (.splitQ 306244774661193728 .leaf .leaf)))
theorem InwardFinite33to64Pass405 : InwardFinite33to64Tree405.check InwardFinite33to64Box405=true := by decide +kernel
theorem InwardFinite33to64Cert405 : InwardFinite33to64Box405.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree405 InwardFinite33to64Pass405

def InwardFinite33to64Box406 : InwardFiniteBox := ⟨49,50,324259173170675712,576460752303423488,8960,12032⟩
def InwardFinite33to64Tree406 : InwardFiniteTree := (.splitQ 504403158265495552 (.splitQ 414331165718085632 (.splitA 10496 (.splitN 49 (.splitQ 360287970189639680 .leaf (.splitA 9728 .leaf .leaf)) (.splitQ 378302368699121664 (.splitA 9728 .leaf .leaf) .leaf)) (.splitQ 378302368699121664 (.splitN 49 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitN 49 .leaf .leaf))) (.splitQ 468374361246531584 (.splitN 49 (.splitQ 450359962737049600 (.splitA 10496 .leaf .leaf) .skip) (.splitA 10496 (.splitA 9728 .leaf .leaf) (.splitQ 432345564227567616 .leaf .leaf))) .skip)) .skip)
theorem InwardFinite33to64Pass406 : InwardFinite33to64Tree406.check InwardFinite33to64Box406=true := by decide +kernel
theorem InwardFinite33to64Cert406 : InwardFinite33to64Box406.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree406 InwardFinite33to64Pass406

def InwardFinite33to64Box408 : InwardFiniteBox := ⟨51,52,130604389193744384,576460752303423488,3200,4224⟩
def InwardFinite33to64Tree408 : InwardFiniteTree := (.splitQ 189151184349560832 (.splitN 51 .leaf .leaf) (.splitN 51 .leaf .leaf))
theorem InwardFinite33to64Pass408 : InwardFinite33to64Tree408.check InwardFinite33to64Box408=true := by decide +kernel
theorem InwardFinite33to64Cert408 : InwardFinite33to64Box408.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree408 InwardFinite33to64Pass408

def InwardFinite33to64Box410 : InwardFiniteBox := ⟨51,52,130604389193744384,270215977642229760,4224,12032⟩
def InwardFinite33to64Tree410 : InwardFiniteTree := (.splitA 7168 (.splitA 5632 (.splitQ 189151184349560832 (.splitA 4864 .leaf .leaf) (.splitN 51 (.splitA 4864 .leaf .leaf) (.splitA 4864 .leaf .leaf))) (.splitQ 189151184349560832 (.splitA 6400 .leaf .leaf) (.splitA 6400 (.splitQ 225179981368524800 .leaf .leaf) (.splitQ 225179981368524800 .leaf .leaf)))) (.splitA 8960 (.splitQ 189151184349560832 (.splitA 7808 .leaf .leaf) (.splitQ 225179981368524800 (.splitA 7808 .leaf .leaf) (.splitA 7808 .leaf .leaf))) (.splitQ 189151184349560832 (.splitA 10496 .leaf .leaf) (.splitA 10496 (.splitQ 225179981368524800 .leaf .leaf) (.splitQ 225179981368524800 .leaf .leaf)))))
theorem InwardFinite33to64Pass410 : InwardFinite33to64Tree410.check InwardFinite33to64Box410=true := by decide +kernel
theorem InwardFinite33to64Cert410 : InwardFinite33to64Box410.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree410 InwardFinite33to64Pass410

def InwardFinite33to64Box413 : InwardFiniteBox := ⟨51,52,270215977642229760,486388759756013568,4224,8960⟩
def InwardFinite33to64Tree413 : InwardFiniteTree := (.splitA 7424 (.splitN 51 (.splitQ 306244774661193728 (.splitA 5760 .leaf .leaf) (.splitA 6528 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 396316767208603648 (.splitQ 342273571680157696 .leaf .leaf) .leaf))) (.splitQ 306244774661193728 (.splitA 5760 .leaf .leaf) (.splitA 6528 (.splitQ 342273571680157696 (.splitA 5376 .leaf .leaf) (.splitA 4736 .leaf .leaf)) (.splitQ 396316767208603648 (.splitQ 342273571680157696 .leaf .leaf) .leaf)))) (.splitQ 360287970189639680 (.splitQ 324259173170675712 (.splitN 51 (.splitA 8192 .leaf .leaf) (.splitA 8192 .leaf .leaf)) (.splitN 51 .leaf .leaf)) (.splitN 51 (.splitQ 414331165718085632 (.splitA 8192 .leaf .leaf) .leaf) (.splitQ 414331165718085632 (.splitA 8192 .leaf .leaf) (.splitA 8192 .leaf .leaf)))))
theorem InwardFinite33to64Pass413 : InwardFinite33to64Tree413.check InwardFinite33to64Box413=true := by decide +kernel
theorem InwardFinite33to64Cert413 : InwardFinite33to64Box413.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree413 InwardFinite33to64Pass413

def InwardFinite33to64Box414 : InwardFiniteBox := ⟨51,52,270215977642229760,486388759756013568,8960,12032⟩
def InwardFinite33to64Tree414 : InwardFiniteTree := (.splitQ 360287970189639680 (.splitA 10496 (.splitQ 324259173170675712 (.splitQ 306244774661193728 (.splitA 9728 .leaf .leaf) .leaf) (.splitN 51 .leaf .leaf)) (.splitQ 324259173170675712 (.splitQ 306244774661193728 .leaf .leaf) (.splitN 51 .leaf .leaf))) (.splitQ 414331165718085632 (.splitA 10496 (.splitN 51 (.splitA 9728 .leaf .leaf) (.splitA 9728 .leaf .leaf)) (.splitN 51 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf))) (.splitN 51 (.splitQ 468374361246531584 (.splitA 10496 (.splitA 9728 .leaf .leaf) (.splitQ 432345564227567616 .leaf .leaf)) .skip) (.splitA 10496 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)))))
theorem InwardFinite33to64Pass414 : InwardFinite33to64Tree414.check InwardFinite33to64Box414=true := by decide +kernel
theorem InwardFinite33to64Cert414 : InwardFinite33to64Box414.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree414 InwardFinite33to64Pass414

def InwardFinite33to64Box415 : InwardFiniteBox := ⟨51,52,486388759756013568,576460752303423488,4224,12032⟩
def InwardFinite33to64Tree415 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass415 : InwardFinite33to64Tree415.check InwardFinite33to64Box415=true := by decide +kernel
theorem InwardFinite33to64Cert415 : InwardFinite33to64Box415.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree415 InwardFinite33to64Pass415

def InwardFinite33to64Box417 : InwardFiniteBox := ⟨53,56,285212672,60129542144,1152,12032⟩
def InwardFinite33to64Tree417 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite33to64Pass417 : InwardFinite33to64Tree417.check InwardFinite33to64Box417=true := by decide +kernel
theorem InwardFinite33to64Cert417 : InwardFinite33to64Box417.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree417 InwardFinite33to64Pass417

def InwardFinite33to64Box419 : InwardFiniteBox := ⟨53,56,60129542144,576460752303423488,1152,1984⟩
def InwardFinite33to64Tree419 : InwardFiniteTree := (.splitQ 10696049115004928 (.splitA 1568 .leaf .leaf) (.splitN 54 .leaf .leaf))
theorem InwardFinite33to64Pass419 : InwardFinite33to64Tree419.check InwardFinite33to64Box419=true := by decide +kernel
theorem InwardFinite33to64Cert419 : InwardFinite33to64Box419.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree419 InwardFinite33to64Pass419

def InwardFinite33to64Box421 : InwardFiniteBox := ⟨53,56,60129542144,10696049115004928,1984,12032⟩
def InwardFinite33to64Tree421 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitQ 510173395288064 .leaf .leaf) .leaf) (.splitA 7424 .leaf .leaf))
theorem InwardFinite33to64Pass421 : InwardFinite33to64Tree421.check InwardFinite33to64Box421=true := by decide +kernel
theorem InwardFinite33to64Cert421 : InwardFinite33to64Box421.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree421 InwardFinite33to64Pass421

def InwardFinite33to64Box423 : InwardFiniteBox := ⟨53,56,10696049115004928,76561193665298432,1984,12032⟩
def InwardFinite33to64Tree423 : InwardFiniteTree := (.splitA 4864 (.splitA 3200 (.splitA 2560 (.splitQ 47287796087390208 .leaf .leaf) (.splitQ 47287796087390208 .leaf .leaf)) (.splitQ 47287796087390208 (.splitA 3840 .leaf .leaf) (.splitA 3840 .leaf .leaf))) (.splitA 7424 (.splitQ 47287796087390208 (.splitA 6144 .leaf .leaf) (.splitA 6144 .leaf .leaf)) (.splitQ 47287796087390208 (.splitA 9216 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass423 : InwardFinite33to64Tree423.check InwardFinite33to64Box423=true := by decide +kernel
theorem InwardFinite33to64Cert423 : InwardFinite33to64Box423.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree423 InwardFinite33to64Pass423

def InwardFinite33to64Box425 : InwardFiniteBox := ⟨53,56,76561193665298432,576460752303423488,1984,3200⟩
def InwardFinite33to64Tree425 : InwardFiniteTree := (.splitN 54 (.splitQ 360287970189639680 (.splitQ 112589990684262400 .leaf .leaf) .leaf) (.splitQ 360287970189639680 (.splitQ 112589990684262400 (.splitA 2560 .leaf .leaf) (.splitN 55 .leaf .leaf)) .leaf))
theorem InwardFinite33to64Pass425 : InwardFinite33to64Tree425.check InwardFinite33to64Box425=true := by decide +kernel
theorem InwardFinite33to64Cert425 : InwardFinite33to64Box425.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree425 InwardFinite33to64Pass425

def InwardFinite33to64Box428 : InwardFiniteBox := ⟨53,56,76561193665298432,216172782113783808,3200,6144⟩
def InwardFinite33to64Tree428 : InwardFiniteTree := (.splitA 4224 (.splitN 54 (.splitQ 126100789566373888 (.splitA 3648 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)) (.splitQ 126100789566373888 (.splitA 3648 .leaf .leaf) (.splitQ 162129586585337856 .leaf (.splitA 3648 .leaf .leaf)))) (.splitQ 162129586585337856 (.splitA 5120 (.splitQ 130604389193744384 (.splitN 54 .leaf .leaf) (.splitN 54 .leaf .leaf)) (.splitQ 130604389193744384 (.splitQ 103582791429521408 .leaf .leaf) .leaf)) (.splitA 5120 (.splitN 54 (.splitN 53 .leaf .leaf) (.splitA 4608 .leaf .leaf)) (.splitN 54 (.splitA 5632 .leaf .leaf) (.splitA 5632 .leaf .leaf)))))
theorem InwardFinite33to64Pass428 : InwardFinite33to64Tree428.check InwardFinite33to64Box428=true := by decide +kernel
theorem InwardFinite33to64Cert428 : InwardFinite33to64Box428.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree428 InwardFinite33to64Pass428

def InwardFinite33to64Box429 : InwardFiniteBox := ⟨53,56,76561193665298432,216172782113783808,6144,12032⟩
def InwardFinite33to64Tree429 : InwardFiniteTree := (.splitA 8064 (.splitQ 162129586585337856 (.splitQ 130604389193744384 (.splitA 7040 .leaf .leaf) (.splitA 7040 .leaf .leaf)) (.splitA 7040 (.splitN 54 .leaf .leaf) (.splitQ 198158383604301824 .leaf .leaf))) (.splitQ 162129586585337856 (.splitQ 130604389193744384 (.splitA 9984 .leaf .leaf) (.splitA 9984 .leaf .leaf)) (.splitA 9984 (.splitA 8960 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass429 : InwardFinite33to64Tree429.check InwardFinite33to64Box429=true := by decide +kernel
theorem InwardFinite33to64Cert429 : InwardFinite33to64Box429.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree429 InwardFinite33to64Pass429

def InwardFinite33to64Box433 : InwardFiniteBox := ⟨53,54,216172782113783808,576460752303423488,3200,3904⟩
def InwardFinite33to64Tree433 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass433 : InwardFinite33to64Tree433.check InwardFinite33to64Box433=true := by decide +kernel
theorem InwardFinite33to64Cert433 : InwardFinite33to64Box433.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree433 InwardFinite33to64Pass433

def InwardFinite33to64Box435 : InwardFiniteBox := ⟨53,54,216172782113783808,270215977642229760,3904,8064⟩
def InwardFinite33to64Tree435 : InwardFiniteTree := (.splitA 5888 (.splitA 4736 .leaf (.splitN 53 .leaf .leaf)) (.splitA 6912 (.splitN 53 .leaf .leaf) (.splitQ 243194379878006784 .leaf .leaf)))
theorem InwardFinite33to64Pass435 : InwardFinite33to64Tree435.check InwardFinite33to64Box435=true := by decide +kernel
theorem InwardFinite33to64Cert435 : InwardFinite33to64Box435.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree435 InwardFinite33to64Pass435

end SharpKL
