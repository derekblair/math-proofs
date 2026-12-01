import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box291 : InwardFiniteBox := ⟨47,48,450359962737049600,576460752303423488,4480,12288⟩
def InwardFinite33to64Tree291 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass291 : InwardFinite33to64Tree291.check InwardFinite33to64Box291=true := by decide +kernel
theorem InwardFinite33to64Cert291 : InwardFinite33to64Box291.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree291 InwardFinite33to64Pass291

def InwardFinite33to64Box293 : InwardFiniteBox := ⟨45,48,29273397577908224,270215977642229760,12288,22016⟩
def InwardFinite33to64Tree293 : InwardFiniteTree := (.splitQ 153122387330596864 (.splitQ 103582791429521408 (.splitQ 69805794224242688 (.splitA 15616 .leaf (.splitQ 45035996273704960 .leaf .leaf)) (.splitA 15616 .leaf .leaf)) (.splitA 15616 (.splitQ 135107988821114880 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 207165582859042816 (.splitQ 180143985094819840 .leaf .leaf) (.splitA 13824 (.splitQ 234187180623265792 .leaf (.splitN 46 .leaf .leaf)) (.splitQ 234187180623265792 .leaf (.splitN 46 .leaf .leaf)))) (.splitQ 207165582859042816 (.splitA 18432 .leaf .leaf) (.splitA 18432 (.splitQ 234187180623265792 .leaf (.splitN 46 .leaf .leaf)) (.splitQ 234187180623265792 .leaf .leaf)))))
theorem InwardFinite33to64Pass293 : InwardFinite33to64Tree293.check InwardFinite33to64Box293=true := by decide +kernel
theorem InwardFinite33to64Cert293 : InwardFinite33to64Box293.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree293 InwardFinite33to64Pass293

def InwardFinite33to64Box297 : InwardFiniteBox := ⟨45,48,270215977642229760,360287970189639680,12288,15616⟩
def InwardFinite33to64Tree297 : InwardFiniteTree := (.splitN 46 (.splitQ 324259173170675712 (.splitA 13824 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)) (.splitA 13824 (.splitN 45 .leaf .leaf) (.splitN 45 .leaf .leaf))) (.splitQ 324259173170675712 (.splitA 13824 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)) (.splitA 13824 (.splitN 47 .leaf .leaf) (.splitN 47 .leaf .leaf))))
theorem InwardFinite33to64Pass297 : InwardFinite33to64Tree297.check InwardFinite33to64Box297=true := by decide +kernel
theorem InwardFinite33to64Cert297 : InwardFinite33to64Box297.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree297 InwardFinite33to64Pass297

def InwardFinite33to64Box298 : InwardFiniteBox := ⟨45,48,270215977642229760,360287970189639680,15616,22016⟩
def InwardFinite33to64Tree298 : InwardFiniteTree := (.splitQ 324259173170675712 (.splitA 18432 (.splitN 46 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)) (.splitQ 306244774661193728 (.splitA 19968 .leaf .leaf) (.splitN 46 .leaf .leaf))) (.splitA 18432 (.splitN 46 (.splitN 45 .leaf .leaf) (.splitQ 342273571680157696 .leaf .leaf)) (.splitN 46 (.splitA 19968 .leaf .leaf) (.splitA 19968 .leaf .leaf))))
theorem InwardFinite33to64Pass298 : InwardFinite33to64Tree298.check InwardFinite33to64Box298=true := by decide +kernel
theorem InwardFinite33to64Cert298 : InwardFinite33to64Box298.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree298 InwardFinite33to64Pass298

def InwardFinite33to64Box301 : InwardFiniteBox := ⟨45,48,360287970189639680,450359962737049600,12288,15616⟩
def InwardFinite33to64Tree301 : InwardFiniteTree := (.splitN 46 (.splitN 45 (.splitQ 414331165718085632 (.splitA 13824 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) .skip) (.splitQ 396316767208603648 (.splitA 13824 .leaf .leaf) (.splitQ 432345564227567616 (.splitA 13824 .leaf .leaf) .skip))) (.splitN 47 (.splitQ 396316767208603648 (.splitA 13824 .leaf .leaf) (.splitQ 432345564227567616 (.splitA 13824 .leaf .leaf) .skip)) (.splitQ 396316767208603648 (.splitA 13824 .leaf .leaf) (.splitA 13824 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)))))
theorem InwardFinite33to64Pass301 : InwardFinite33to64Tree301.check InwardFinite33to64Box301=true := by decide +kernel
theorem InwardFinite33to64Cert301 : InwardFinite33to64Box301.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree301 InwardFinite33to64Pass301

def InwardFinite33to64Box303 : InwardFiniteBox := ⟨45,46,360287970189639680,450359962737049600,15616,22016⟩
def InwardFinite33to64Tree303 : InwardFiniteTree := (.splitA 18432 (.splitQ 396316767208603648 (.splitN 45 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitQ 432345564227567616 (.splitN 45 (.splitQ 414331165718085632 .leaf .skip) (.splitA 17408 .leaf .leaf)) .skip)) (.splitQ 414331165718085632 (.splitQ 396316767208603648 (.splitA 19968 (.splitN 45 .leaf .leaf) (.splitN 45 .leaf .leaf)) (.splitN 45 .leaf .leaf)) (.splitN 45 .skip (.splitQ 432345564227567616 .leaf .skip))))
theorem InwardFinite33to64Pass303 : InwardFinite33to64Tree303.check InwardFinite33to64Box303=true := by decide +kernel
theorem InwardFinite33to64Cert303 : InwardFinite33to64Box303.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree303 InwardFinite33to64Pass303

def InwardFinite33to64Box304 : InwardFiniteBox := ⟨47,48,360287970189639680,450359962737049600,15616,22016⟩
def InwardFinite33to64Tree304 : InwardFiniteTree := (.splitA 18432 (.splitQ 414331165718085632 (.splitQ 396316767208603648 (.splitN 47 .leaf .leaf) (.splitN 47 .leaf .leaf)) (.splitN 47 (.splitQ 432345564227567616 .leaf .skip) (.splitA 17408 .leaf .leaf))) (.splitQ 414331165718085632 (.splitQ 396316767208603648 (.splitA 19968 .leaf .leaf) (.splitA 19968 .leaf .leaf)) (.splitN 47 (.splitQ 432345564227567616 .leaf .skip) (.splitA 19968 .leaf .leaf))))
theorem InwardFinite33to64Pass304 : InwardFinite33to64Tree304.check InwardFinite33to64Box304=true := by decide +kernel
theorem InwardFinite33to64Cert304 : InwardFinite33to64Box304.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree304 InwardFinite33to64Pass304

def InwardFinite33to64Box305 : InwardFiniteBox := ⟨45,48,450359962737049600,486388759756013568,12288,22016⟩
def InwardFinite33to64Tree305 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass305 : InwardFinite33to64Tree305.check InwardFinite33to64Box305=true := by decide +kernel
theorem InwardFinite33to64Cert305 : InwardFinite33to64Box305.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree305 InwardFinite33to64Pass305

def InwardFinite33to64Box306 : InwardFiniteBox := ⟨45,48,486388759756013568,576460752303423488,12288,22016⟩
def InwardFinite33to64Tree306 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass306 : InwardFinite33to64Tree306.check InwardFinite33to64Box306=true := by decide +kernel
theorem InwardFinite33to64Cert306 : InwardFinite33to64Box306.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree306 InwardFinite33to64Pass306

def InwardFinite33to64Box310 : InwardFiniteBox := ⟨41,48,16,229376,22016,59392⟩
def InwardFinite33to64Tree310 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass310 : InwardFinite33to64Tree310.check InwardFinite33to64Box310=true := by decide +kernel
theorem InwardFinite33to64Cert310 : InwardFinite33to64Box310.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree310 InwardFinite33to64Pass310

def InwardFinite33to64Box312 : InwardFiniteBox := ⟨41,48,229376,285212672,22016,59392⟩
def InwardFinite33to64Tree312 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass312 : InwardFinite33to64Tree312.check InwardFinite33to64Box312=true := by decide +kernel
theorem InwardFinite33to64Cert312 : InwardFinite33to64Box312.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree312 InwardFinite33to64Pass312

def InwardFinite33to64Box314 : InwardFiniteBox := ⟨41,48,285212672,60129542144,22016,59392⟩
def InwardFinite33to64Tree314 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass314 : InwardFinite33to64Tree314.check InwardFinite33to64Box314=true := by decide +kernel
theorem InwardFinite33to64Cert314 : InwardFinite33to64Box314.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree314 InwardFinite33to64Pass314

def InwardFinite33to64Box316 : InwardFiniteBox := ⟨41,48,60129542144,10696049115004928,22016,59392⟩
def InwardFinite33to64Tree316 : InwardFiniteTree := (.splitA 34816 .leaf (.splitQ 1168231104512 .leaf (.splitQ 11544872091648 .leaf (.splitA 47104 .leaf .leaf))))
theorem InwardFinite33to64Pass316 : InwardFinite33to64Tree316.check InwardFinite33to64Box316=true := by decide +kernel
theorem InwardFinite33to64Cert316 : InwardFinite33to64Box316.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree316 InwardFinite33to64Pass316

def InwardFinite33to64Box319 : InwardFiniteBox := ⟨41,48,10696049115004928,99079191802150912,22016,59392⟩
def InwardFinite33to64Tree319 : InwardFiniteTree := (.splitQ 56294995342131200 (.splitA 34816 (.splitQ 34902897112121344 (.splitQ 19140298416324608 .leaf .leaf) (.splitA 27648 .leaf .leaf)) (.splitQ 34902897112121344 (.splitQ 19140298416324608 .leaf (.splitA 47104 .leaf .leaf)) (.splitA 47104 .leaf .leaf))) (.splitA 34816 (.splitA 27648 .leaf (.splitQ 81064793292668928 .leaf .leaf)) (.splitA 47104 (.splitQ 81064793292668928 .leaf .leaf) (.splitQ 81064793292668928 .leaf .leaf))))
theorem InwardFinite33to64Pass319 : InwardFinite33to64Tree319.check InwardFinite33to64Box319=true := by decide +kernel
theorem InwardFinite33to64Cert319 : InwardFinite33to64Box319.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree319 InwardFinite33to64Pass319

def InwardFinite33to64Box320 : InwardFiniteBox := ⟨41,48,99079191802150912,216172782113783808,22016,59392⟩
def InwardFinite33to64Tree320 : InwardFiniteTree := (.splitA 34816 (.splitQ 171136785840078848 (.splitQ 139611588448485376 (.splitA 27648 .leaf (.splitQ 117093590311632896 .leaf .leaf)) (.splitA 27648 .leaf .leaf)) (.splitA 27648 (.splitQ 198158383604301824 .leaf .leaf) (.splitQ 198158383604301824 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 139611588448485376 (.splitA 47104 (.splitQ 117093590311632896 .leaf .leaf) (.splitQ 117093590311632896 .leaf .leaf)) (.splitA 47104 (.splitA 40960 .leaf .leaf) .leaf)) (.splitA 47104 (.splitQ 198158383604301824 (.splitA 40960 .leaf .leaf) .leaf) (.splitQ 198158383604301824 .leaf .leaf))))
theorem InwardFinite33to64Pass320 : InwardFinite33to64Tree320.check InwardFinite33to64Box320=true := by decide +kernel
theorem InwardFinite33to64Cert320 : InwardFinite33to64Box320.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree320 InwardFinite33to64Pass320

def InwardFinite33to64Box325 : InwardFiniteBox := ⟨41,48,216172782113783808,306244774661193728,22016,34816⟩
def InwardFinite33to64Tree325 : InwardFiniteTree := (.splitA 27648 (.splitQ 270215977642229760 (.splitQ 252201579132747776 (.splitN 44 (.splitA 24576 .leaf .leaf) .leaf) (.splitN 44 .leaf .leaf)) (.splitN 44 (.splitA 24576 (.splitN 42 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 24576 .leaf .leaf))) (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 30720 .leaf .leaf) (.splitA 30720 .leaf .leaf)) (.splitN 44 (.splitA 30720 .leaf .leaf) (.splitA 30720 .leaf .leaf))))
theorem InwardFinite33to64Pass325 : InwardFinite33to64Tree325.check InwardFinite33to64Box325=true := by decide +kernel
theorem InwardFinite33to64Cert325 : InwardFinite33to64Box325.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree325 InwardFinite33to64Pass325

def InwardFinite33to64Box327 : InwardFiniteBox := ⟨41,44,306244774661193728,378302368699121664,22016,34816⟩
def InwardFinite33to64Tree327 : InwardFiniteTree := (.splitA 27648 (.splitN 42 (.splitQ 342273571680157696 (.splitA 24576 (.splitQ 324259173170675712 .leaf .leaf) .leaf) (.splitA 24576 (.splitN 41 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 24576 .leaf .leaf) (.splitA 24576 (.splitQ 360287970189639680 .leaf .leaf) .leaf))) (.splitQ 342273571680157696 (.splitA 30720 (.splitN 42 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitN 42 (.splitA 30720 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 30720 .leaf .leaf))))
theorem InwardFinite33to64Pass327 : InwardFinite33to64Tree327.check InwardFinite33to64Box327=true := by decide +kernel
theorem InwardFinite33to64Cert327 : InwardFinite33to64Box327.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree327 InwardFinite33to64Pass327

def InwardFinite33to64Box328 : InwardFiniteBox := ⟨45,48,306244774661193728,378302368699121664,22016,34816⟩
def InwardFinite33to64Tree328 : InwardFiniteTree := (.splitA 27648 (.splitQ 342273571680157696 (.splitA 24576 (.splitN 46 .leaf .leaf) .leaf) (.splitN 46 (.splitA 24576 .leaf .leaf) (.splitA 24576 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 30720 .leaf .leaf) (.splitA 30720 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf))))
theorem InwardFinite33to64Pass328 : InwardFinite33to64Tree328.check InwardFinite33to64Box328=true := by decide +kernel
theorem InwardFinite33to64Cert328 : InwardFinite33to64Box328.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree328 InwardFinite33to64Pass328

end SharpKL
