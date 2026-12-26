import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box224 : InwardFiniteBox := ⟨41,42,130604389193744384,171136785840078848,4736,9984⟩
def InwardFinite33to64Tree224 : InwardFiniteTree := (.splitA 6912 (.splitA 5760 .leaf (.splitN 41 .leaf .leaf)) (.splitA 7936 .leaf (.splitA 8704 .leaf .leaf)))
theorem InwardFinite33to64Pass224 : InwardFinite33to64Tree224.check InwardFinite33to64Box224=true := by decide +kernel
theorem InwardFinite33to64Cert224 : InwardFinite33to64Box224.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree224 InwardFinite33to64Pass224

def InwardFinite33to64Box226 : InwardFiniteBox := ⟨41,42,171136785840078848,216172782113783808,4736,9984⟩
def InwardFinite33to64Tree226 : InwardFiniteTree := (.splitA 6912 (.splitA 5760 .leaf (.splitN 41 .leaf .leaf)) (.splitA 8704 (.splitN 41 (.splitA 7680 .leaf .leaf) (.splitA 7680 .leaf .leaf)) (.splitQ 198158383604301824 .leaf .leaf)))
theorem InwardFinite33to64Pass226 : InwardFinite33to64Tree226.check InwardFinite33to64Box226=true := by decide +kernel
theorem InwardFinite33to64Cert226 : InwardFinite33to64Box226.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree226 InwardFinite33to64Pass226

def InwardFinite33to64Box227 : InwardFiniteBox := ⟨41,42,216172782113783808,414331165718085632,4736,9984⟩
def InwardFinite33to64Tree227 : InwardFiniteTree := (.splitN 41 (.splitA 5760 .leaf (.splitQ 279223176896970752 (.splitA 8192 (.splitA 6912 .leaf .leaf) (.splitQ 243194379878006784 .leaf .leaf)) (.splitQ 378302368699121664 (.splitA 8192 .leaf (.splitQ 324259173170675712 (.splitA 8960 .leaf .leaf) .leaf)) .skip))) (.splitA 7936 (.splitQ 243194379878006784 (.splitA 6272 .leaf .leaf) (.splitA 5504 .leaf (.splitQ 270215977642229760 .leaf (.splitQ 288230376151711744 .leaf .leaf)))) (.splitQ 279223176896970752 (.splitQ 243194379878006784 .leaf (.splitA 9216 .leaf .leaf)) (.splitQ 342273571680157696 (.splitQ 306244774661193728 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass227 : InwardFinite33to64Tree227.check InwardFinite33to64Box227=true := by decide +kernel
theorem InwardFinite33to64Cert227 : InwardFinite33to64Box227.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree227 InwardFinite33to64Pass227

def InwardFinite33to64Box229 : InwardFiniteBox := ⟨41,42,130604389193744384,234187180623265792,9984,13824⟩
def InwardFinite33to64Tree229 : InwardFiniteTree := (.splitQ 198158383604301824 (.splitA 11776 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 .leaf .leaf)) (.splitA 11776 (.splitN 41 .leaf .leaf) (.splitA 12800 .leaf .leaf)))
theorem InwardFinite33to64Pass229 : InwardFinite33to64Tree229.check InwardFinite33to64Box229=true := by decide +kernel
theorem InwardFinite33to64Cert229 : InwardFinite33to64Box229.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree229 InwardFinite33to64Pass229

def InwardFinite33to64Box230 : InwardFiniteBox := ⟨41,42,234187180623265792,414331165718085632,9984,13824⟩
def InwardFinite33to64Tree230 : InwardFiniteTree := (.splitQ 288230376151711744 (.splitA 11776 (.splitN 41 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf)) (.splitQ 261208778387488768 (.splitN 41 .leaf .leaf) (.splitN 41 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 11776 (.splitN 41 (.splitQ 306244774661193728 .leaf (.splitA 10752 .leaf .leaf)) (.splitQ 306244774661193728 .leaf (.splitA 10752 .leaf .leaf))) (.splitN 41 (.splitQ 324259173170675712 (.splitA 12800 .leaf .leaf) .leaf) (.splitQ 324259173170675712 (.splitA 12800 .leaf .leaf) .leaf))) (.splitQ 396316767208603648 (.splitN 41 (.splitQ 378302368699121664 (.splitA 11776 .leaf (.splitA 12800 .leaf .leaf)) .skip) (.splitA 11776 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf (.splitA 12800 .leaf .leaf)))) .skip)))
theorem InwardFinite33to64Pass230 : InwardFinite33to64Tree230.check InwardFinite33to64Box230=true := by decide +kernel
theorem InwardFinite33to64Cert230 : InwardFinite33to64Box230.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree230 InwardFinite33to64Pass230

def InwardFinite33to64Box233 : InwardFiniteBox := ⟨43,44,130604389193744384,171136785840078848,3712,9984⟩
def InwardFinite33to64Tree233 : InwardFiniteTree := (.splitA 6144 (.splitA 4736 .leaf (.splitA 5376 .leaf .leaf)) (.splitA 7552 (.splitA 6784 .leaf .leaf) (.splitA 8448 .leaf .leaf)))
theorem InwardFinite33to64Pass233 : InwardFinite33to64Tree233.check InwardFinite33to64Box233=true := by decide +kernel
theorem InwardFinite33to64Cert233 : InwardFinite33to64Box233.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree233 InwardFinite33to64Pass233

def InwardFinite33to64Box235 : InwardFiniteBox := ⟨43,44,171136785840078848,414331165718085632,3712,4736⟩
def InwardFinite33to64Tree235 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass235 : InwardFinite33to64Tree235.check InwardFinite33to64Box235=true := by decide +kernel
theorem InwardFinite33to64Cert235 : InwardFinite33to64Box235.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree235 InwardFinite33to64Pass235

def InwardFinite33to64Box237 : InwardFiniteBox := ⟨43,44,171136785840078848,216172782113783808,4736,9984⟩
def InwardFinite33to64Tree237 : InwardFiniteTree := (.splitA 6912 (.splitA 5760 .leaf (.splitN 43 .leaf .leaf)) (.splitA 7936 (.splitN 43 .leaf .leaf) (.splitA 8704 .leaf (.splitQ 198158383604301824 .leaf .leaf))))
theorem InwardFinite33to64Pass237 : InwardFinite33to64Tree237.check InwardFinite33to64Box237=true := by decide +kernel
theorem InwardFinite33to64Cert237 : InwardFinite33to64Box237.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree237 InwardFinite33to64Pass237

def InwardFinite33to64Box238 : InwardFiniteBox := ⟨43,44,216172782113783808,414331165718085632,4736,9984⟩
def InwardFinite33to64Tree238 : InwardFiniteTree := (.splitN 43 (.splitA 7936 (.splitQ 243194379878006784 (.splitA 6272 .leaf .leaf) (.splitQ 270215977642229760 (.splitA 6272 .leaf .leaf) (.splitA 5504 .leaf (.splitQ 324259173170675712 (.splitA 7296 .leaf .leaf) .leaf)))) (.splitQ 279223176896970752 (.splitQ 243194379878006784 .leaf (.splitA 9216 .leaf .leaf)) (.splitQ 342273571680157696 (.splitQ 306244774661193728 .leaf (.splitA 9216 .leaf .leaf)) .leaf))) (.splitA 7936 (.splitQ 279223176896970752 (.splitA 6272 .leaf (.splitA 7040 .leaf .leaf)) (.splitA 5504 .leaf (.splitQ 306244774661193728 .leaf .leaf))) (.splitQ 279223176896970752 (.splitQ 243194379878006784 .leaf (.splitA 8704 .leaf .leaf)) (.splitQ 342273571680157696 (.splitA 9216 (.splitQ 306244774661193728 .leaf .leaf) .leaf) (.splitA 9216 .leaf .leaf)))))
theorem InwardFinite33to64Pass238 : InwardFinite33to64Tree238.check InwardFinite33to64Box238=true := by decide +kernel
theorem InwardFinite33to64Cert238 : InwardFinite33to64Box238.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree238 InwardFinite33to64Pass238

def InwardFinite33to64Box240 : InwardFiniteBox := ⟨43,44,130604389193744384,288230376151711744,9984,13824⟩
def InwardFinite33to64Tree240 : InwardFiniteTree := (.splitQ 198158383604301824 (.splitA 11776 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 .leaf .leaf)) (.splitA 11776 (.splitQ 243194379878006784 (.splitQ 225179981368524800 .leaf .leaf) (.splitN 43 (.splitQ 270215977642229760 .leaf .leaf) (.splitQ 270215977642229760 .leaf .leaf))) (.splitQ 243194379878006784 (.splitQ 225179981368524800 .leaf .leaf) (.splitQ 270215977642229760 .leaf .leaf))))
theorem InwardFinite33to64Pass240 : InwardFinite33to64Tree240.check InwardFinite33to64Box240=true := by decide +kernel
theorem InwardFinite33to64Cert240 : InwardFinite33to64Box240.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree240 InwardFinite33to64Pass240

def InwardFinite33to64Box241 : InwardFiniteBox := ⟨43,44,288230376151711744,414331165718085632,9984,13824⟩
def InwardFinite33to64Tree241 : InwardFiniteTree := (.splitQ 342273571680157696 (.splitA 11776 (.splitN 43 (.splitQ 324259173170675712 (.splitA 10752 .leaf .leaf) .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitN 43 (.splitQ 324259173170675712 (.splitA 12800 .leaf .leaf) .leaf) (.splitQ 324259173170675712 .leaf .leaf))) (.splitN 43 (.splitQ 396316767208603648 (.splitA 11776 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf (.splitA 12800 .leaf .leaf))) .skip) (.splitA 11776 (.splitQ 378302368699121664 (.splitA 10752 .leaf .leaf) .leaf) (.splitQ 378302368699121664 (.splitA 12800 .leaf .leaf) (.splitA 12800 .leaf .leaf)))))
theorem InwardFinite33to64Pass241 : InwardFinite33to64Tree241.check InwardFinite33to64Box241=true := by decide +kernel
theorem InwardFinite33to64Cert241 : InwardFinite33to64Box241.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree241 InwardFinite33to64Pass241

def InwardFinite33to64Box242 : InwardFiniteBox := ⟨41,44,414331165718085632,576460752303423488,3712,13824⟩
def InwardFinite33to64Tree242 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass242 : InwardFinite33to64Tree242.check InwardFinite33to64Box242=true := by decide +kernel
theorem InwardFinite33to64Cert242 : InwardFinite33to64Box242.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree242 InwardFinite33to64Pass242

def InwardFinite33to64Box244 : InwardFiniteBox := ⟨41,44,29273397577908224,270215977642229760,13824,22016⟩
def InwardFinite33to64Tree244 : InwardFiniteTree := (.splitQ 153122387330596864 (.splitQ 103582791429521408 (.splitQ 69805794224242688 (.splitQ 45035996273704960 .leaf (.splitA 16384 .leaf .leaf)) (.splitA 16384 .leaf .leaf)) (.splitA 16384 .leaf (.splitQ 126100789566373888 .leaf .leaf))) (.splitQ 207165582859042816 (.splitA 16384 (.splitQ 180143985094819840 .leaf .leaf) (.splitA 18944 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf))) (.splitA 16384 (.splitN 42 (.splitQ 234187180623265792 .leaf (.splitA 15104 .leaf .leaf)) (.splitQ 234187180623265792 .leaf (.splitA 15104 .leaf .leaf))) (.splitA 18944 (.splitQ 234187180623265792 .leaf (.splitN 42 .leaf .leaf)) (.splitQ 234187180623265792 .leaf (.splitN 42 .leaf .leaf))))))
theorem InwardFinite33to64Pass244 : InwardFinite33to64Tree244.check InwardFinite33to64Box244=true := by decide +kernel
theorem InwardFinite33to64Cert244 : InwardFinite33to64Box244.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree244 InwardFinite33to64Pass244

def InwardFinite33to64Box248 : InwardFiniteBox := ⟨41,42,270215977642229760,324259173170675712,13824,22016⟩
def InwardFinite33to64Tree248 : InwardFiniteTree := (.splitA 16384 (.splitN 41 (.splitQ 306244774661193728 (.splitA 15104 .leaf .leaf) .leaf) (.splitQ 306244774661193728 .leaf .leaf)) (.splitA 18944 (.splitQ 306244774661193728 (.splitN 41 .leaf .leaf) (.splitN 41 .leaf .leaf)) (.splitQ 306244774661193728 (.splitQ 288230376151711744 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass248 : InwardFinite33to64Tree248.check InwardFinite33to64Box248=true := by decide +kernel
theorem InwardFinite33to64Cert248 : InwardFinite33to64Box248.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree248 InwardFinite33to64Pass248

def InwardFinite33to64Box249 : InwardFiniteBox := ⟨41,42,324259173170675712,414331165718085632,13824,22016⟩
def InwardFinite33to64Tree249 : InwardFiniteTree := (.splitA 18944 (.splitN 41 (.splitQ 378302368699121664 (.splitA 16896 (.splitA 15104 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 342273571680157696 .leaf .leaf)) (.splitQ 342273571680157696 .leaf .leaf)) .skip) (.splitQ 360287970189639680 (.splitA 15616 (.splitQ 342273571680157696 .leaf .leaf) (.splitA 16896 .leaf .leaf)) (.splitQ 396316767208603648 (.splitA 15616 .leaf (.splitA 16896 .leaf .leaf)) .skip))) (.splitQ 378302368699121664 (.splitN 41 (.splitQ 360287970189639680 (.splitQ 342273571680157696 .leaf .leaf) .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitN 41 .skip (.splitQ 396316767208603648 .leaf .skip))))
theorem InwardFinite33to64Pass249 : InwardFinite33to64Tree249.check InwardFinite33to64Box249=true := by decide +kernel
theorem InwardFinite33to64Cert249 : InwardFinite33to64Box249.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree249 InwardFinite33to64Pass249

def InwardFinite33to64Box251 : InwardFiniteBox := ⟨43,44,270215977642229760,360287970189639680,13824,22016⟩
def InwardFinite33to64Tree251 : InwardFiniteTree := (.splitA 16384 (.splitQ 324259173170675712 (.splitQ 306244774661193728 (.splitA 15104 .leaf .leaf) (.splitN 43 .leaf .leaf)) (.splitN 43 (.splitA 15104 .leaf .leaf) (.splitA 15104 .leaf .leaf))) (.splitQ 324259173170675712 (.splitA 18944 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)) (.splitA 18944 (.splitN 43 .leaf .leaf) (.splitN 43 .leaf .leaf))))
theorem InwardFinite33to64Pass251 : InwardFinite33to64Tree251.check InwardFinite33to64Box251=true := by decide +kernel
theorem InwardFinite33to64Cert251 : InwardFinite33to64Box251.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree251 InwardFinite33to64Pass251

def InwardFinite33to64Box252 : InwardFiniteBox := ⟨43,44,360287970189639680,414331165718085632,13824,22016⟩
def InwardFinite33to64Tree252 : InwardFiniteTree := (.splitA 16384 (.splitN 43 (.splitQ 396316767208603648 (.splitA 15104 .leaf .leaf) .skip) (.splitA 15104 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 18944 (.splitN 43 (.splitQ 396316767208603648 (.splitQ 378302368699121664 .leaf .leaf) .skip) (.splitQ 378302368699121664 .leaf (.splitA 17408 .leaf .leaf))) (.splitN 43 (.splitQ 396316767208603648 (.splitQ 378302368699121664 .leaf .leaf) .skip) (.splitQ 378302368699121664 .leaf (.splitQ 396316767208603648 .leaf .leaf)))))
theorem InwardFinite33to64Pass252 : InwardFinite33to64Tree252.check InwardFinite33to64Box252=true := by decide +kernel
theorem InwardFinite33to64Cert252 : InwardFinite33to64Box252.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree252 InwardFinite33to64Pass252

def InwardFinite33to64Box253 : InwardFiniteBox := ⟨41,44,414331165718085632,576460752303423488,13824,22016⟩
def InwardFinite33to64Tree253 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass253 : InwardFinite33to64Tree253.check InwardFinite33to64Box253=true := by decide +kernel
theorem InwardFinite33to64Cert253 : InwardFinite33to64Box253.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree253 InwardFinite33to64Pass253

end SharpKL
