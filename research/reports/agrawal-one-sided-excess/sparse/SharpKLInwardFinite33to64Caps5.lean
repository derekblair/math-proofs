import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box185 : InwardFiniteBox := ⟨37,40,216172782113783808,306244774661193728,32768,54272⟩
def InwardFinite33to64Tree185 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitA 43008 (.splitQ 243194379878006784 (.splitA 37888 .leaf .leaf) (.splitA 37888 .leaf .leaf)) (.splitQ 243194379878006784 .leaf (.splitA 48128 .leaf .leaf))) (.splitA 43008 (.splitA 37888 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitQ 288230376151711744 .leaf (.splitA 48128 .leaf .leaf))))
theorem InwardFinite33to64Pass185 : InwardFinite33to64Tree185.check InwardFinite33to64Box185=true := by decide +kernel
theorem InwardFinite33to64Cert185 : InwardFinite33to64Box185.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree185 InwardFinite33to64Pass185

def InwardFinite33to64Box186 : InwardFiniteBox := ⟨37,40,306244774661193728,360287970189639680,32768,54272⟩
def InwardFinite33to64Tree186 : InwardFiniteTree := (.splitA 43008 (.splitN 38 (.splitQ 342273571680157696 (.splitA 37888 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitN 37 .skip .leaf)) (.splitQ 342273571680157696 (.splitA 37888 (.splitQ 324259173170675712 .leaf .leaf) .leaf) (.splitA 37888 .leaf .leaf))) (.splitQ 342273571680157696 (.splitQ 324259173170675712 (.splitA 48128 .leaf .leaf) (.splitA 48128 .leaf .leaf)) (.splitN 37 .skip (.splitA 48128 .leaf .leaf))))
theorem InwardFinite33to64Pass186 : InwardFinite33to64Tree186.check InwardFinite33to64Box186=true := by decide +kernel
theorem InwardFinite33to64Cert186 : InwardFinite33to64Box186.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree186 InwardFinite33to64Pass186

def InwardFinite33to64Box188 : InwardFiniteBox := ⟨37,40,216172782113783808,306244774661193728,54272,131072⟩
def InwardFinite33to64Tree188 : InwardFiniteTree := (.splitA 86016 (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 64512 .leaf (.splitA 73728 .leaf .leaf)) (.splitA 64512 .leaf (.splitA 73728 .leaf .leaf))) (.splitA 64512 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 (.splitA 73728 .leaf .leaf) (.splitA 73728 .leaf .leaf)))) (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 108544 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 108544 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf))) (.splitA 108544 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))))
theorem InwardFinite33to64Pass188 : InwardFinite33to64Tree188.check InwardFinite33to64Box188=true := by decide +kernel
theorem InwardFinite33to64Cert188 : InwardFinite33to64Box188.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree188 InwardFinite33to64Pass188

def InwardFinite33to64Box189 : InwardFiniteBox := ⟨37,40,306244774661193728,360287970189639680,54272,131072⟩
def InwardFinite33to64Tree189 : InwardFiniteTree := (.splitA 86016 (.splitA 64512 (.splitQ 342273571680157696 (.splitQ 324259173170675712 .leaf .leaf) (.splitN 37 .skip .leaf)) (.splitQ 342273571680157696 (.splitQ 324259173170675712 (.splitA 73728 .leaf .leaf) (.splitA 73728 .leaf .leaf)) (.splitN 37 .skip (.splitA 73728 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitA 108544 (.splitQ 324259173170675712 (.splitA 96256 .leaf .leaf) (.splitA 96256 .leaf .leaf)) (.splitQ 324259173170675712 .leaf .leaf)) (.splitN 37 .skip (.splitA 108544 .leaf .leaf))))
theorem InwardFinite33to64Pass189 : InwardFinite33to64Tree189.check InwardFinite33to64Box189=true := by decide +kernel
theorem InwardFinite33to64Cert189 : InwardFinite33to64Box189.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree189 InwardFinite33to64Pass189

def InwardFinite33to64Box190 : InwardFiniteBox := ⟨37,40,360287970189639680,576460752303423488,22016,131072⟩
def InwardFinite33to64Tree190 : InwardFiniteTree := (.splitN 39 .skip (.splitQ 414331165718085632 (.splitA 54272 (.splitQ 378302368699121664 (.splitA 32768 (.splitA 27136 .leaf .leaf) (.splitA 43008 .leaf .leaf)) .skip) (.splitQ 378302368699121664 (.splitA 86016 (.splitA 64512 .leaf .leaf) (.splitA 108544 .leaf .leaf)) .skip)) .skip))
theorem InwardFinite33to64Pass190 : InwardFinite33to64Tree190.check InwardFinite33to64Box190=true := by decide +kernel
theorem InwardFinite33to64Cert190 : InwardFinite33to64Box190.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree190 InwardFinite33to64Pass190

def InwardFinite33to64Box192 : InwardFiniteBox := ⟨41,48,16,576460752303423488,0,94⟩
def InwardFinite33to64Tree192 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass192 : InwardFinite33to64Tree192.check InwardFinite33to64Box192=true := by decide +kernel
theorem InwardFinite33to64Cert192 : InwardFinite33to64Box192.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree192 InwardFinite33to64Pass192

def InwardFinite33to64Box195 : InwardFiniteBox := ⟨41,48,16,576460752303423488,94,368⟩
def InwardFinite33to64Tree195 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass195 : InwardFinite33to64Tree195.check InwardFinite33to64Box195=true := by decide +kernel
theorem InwardFinite33to64Cert195 : InwardFinite33to64Box195.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree195 InwardFinite33to64Pass195

def InwardFinite33to64Box197 : InwardFiniteBox := ⟨41,48,16,576460752303423488,368,976⟩
def InwardFinite33to64Tree197 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass197 : InwardFinite33to64Tree197.check InwardFinite33to64Box197=true := by decide +kernel
theorem InwardFinite33to64Cert197 : InwardFinite33to64Box197.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree197 InwardFinite33to64Pass197

def InwardFinite33to64Box199 : InwardFiniteBox := ⟨41,48,16,229376,976,22016⟩
def InwardFinite33to64Tree199 : InwardFiniteTree := (.splitA 4608 .leaf .leaf)
theorem InwardFinite33to64Pass199 : InwardFinite33to64Tree199.check InwardFinite33to64Box199=true := by decide +kernel
theorem InwardFinite33to64Cert199 : InwardFinite33to64Box199.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree199 InwardFinite33to64Pass199

def InwardFinite33to64Box202 : InwardFiniteBox := ⟨41,44,229376,576460752303423488,976,2048⟩
def InwardFinite33to64Tree202 : InwardFiniteTree := (.splitQ 285212672 .leaf (.splitQ 60129542144 .leaf (.splitQ 3435973836800 .leaf (.splitQ 1407374883553280 .leaf .leaf))))
theorem InwardFinite33to64Pass202 : InwardFinite33to64Tree202.check InwardFinite33to64Box202=true := by decide +kernel
theorem InwardFinite33to64Cert202 : InwardFinite33to64Box202.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree202 InwardFinite33to64Pass202

def InwardFinite33to64Box204 : InwardFiniteBox := ⟨41,44,229376,285212672,2048,22016⟩
def InwardFinite33to64Tree204 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass204 : InwardFinite33to64Tree204.check InwardFinite33to64Box204=true := by decide +kernel
theorem InwardFinite33to64Cert204 : InwardFinite33to64Box204.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree204 InwardFinite33to64Pass204

def InwardFinite33to64Box206 : InwardFiniteBox := ⟨41,44,285212672,60129542144,2048,22016⟩
def InwardFinite33to64Tree206 : InwardFiniteTree := (.splitA 6784 .leaf .leaf)
theorem InwardFinite33to64Pass206 : InwardFinite33to64Tree206.check InwardFinite33to64Box206=true := by decide +kernel
theorem InwardFinite33to64Cert206 : InwardFinite33to64Box206.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree206 InwardFinite33to64Pass206

def InwardFinite33to64Box208 : InwardFiniteBox := ⟨41,44,60129542144,3435973836800,2048,22016⟩
def InwardFinite33to64Tree208 : InwardFiniteTree := (.splitA 6784 .leaf .leaf)
theorem InwardFinite33to64Pass208 : InwardFinite33to64Tree208.check InwardFinite33to64Box208=true := by decide +kernel
theorem InwardFinite33to64Cert208 : InwardFinite33to64Box208.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree208 InwardFinite33to64Pass208

def InwardFinite33to64Box210 : InwardFiniteBox := ⟨41,44,3435973836800,29273397577908224,2048,22016⟩
def InwardFinite33to64Tree210 : InwardFiniteTree := (.splitA 6784 (.splitA 3712 (.splitA 2880 (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf)) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))) (.splitA 4992 (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf)) (.splitQ 2955487255461888 .leaf .leaf))) (.splitA 12288 (.splitQ 2955487255461888 .leaf (.splitA 8704 .leaf .leaf)) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))))
theorem InwardFinite33to64Pass210 : InwardFinite33to64Tree210.check InwardFinite33to64Box210=true := by decide +kernel
theorem InwardFinite33to64Cert210 : InwardFinite33to64Box210.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree210 InwardFinite33to64Pass210

def InwardFinite33to64Box212 : InwardFiniteBox := ⟨41,44,29273397577908224,576460752303423488,2048,3712⟩
def InwardFinite33to64Tree212 : InwardFiniteTree := (.splitN 42 (.splitQ 270215977642229760 (.splitQ 51791395714760704 (.splitA 2880 .leaf .leaf) (.splitN 41 .leaf .leaf)) .leaf) (.splitQ 270215977642229760 (.splitQ 51791395714760704 (.splitA 2880 .leaf .leaf) (.splitN 43 .leaf .leaf)) .leaf))
theorem InwardFinite33to64Pass212 : InwardFinite33to64Tree212.check InwardFinite33to64Box212=true := by decide +kernel
theorem InwardFinite33to64Cert212 : InwardFinite33to64Box212.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree212 InwardFinite33to64Pass212

def InwardFinite33to64Box216 : InwardFiniteBox := ⟨41,44,29273397577908224,130604389193744384,3712,7168⟩
def InwardFinite33to64Tree216 : InwardFiniteTree := (.splitA 5248 (.splitQ 60798594969501696 (.splitA 4224 .leaf (.splitN 42 .leaf .leaf)) (.splitN 42 (.splitQ 90071992547409920 (.splitA 4224 .leaf .leaf) (.splitA 4736 .leaf .leaf)) (.splitQ 90071992547409920 (.splitA 4224 .leaf .leaf) (.splitA 4736 .leaf .leaf)))) (.splitQ 90071992547409920 (.splitQ 65302194596872192 (.splitA 6144 .leaf .leaf) (.splitA 6144 .leaf .leaf)) (.splitA 6144 (.splitN 42 .leaf .leaf) (.splitN 42 .leaf .leaf))))
theorem InwardFinite33to64Pass216 : InwardFinite33to64Tree216.check InwardFinite33to64Box216=true := by decide +kernel
theorem InwardFinite33to64Cert216 : InwardFinite33to64Box216.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree216 InwardFinite33to64Pass216

def InwardFinite33to64Box217 : InwardFiniteBox := ⟨41,44,29273397577908224,130604389193744384,7168,13824⟩
def InwardFinite33to64Tree217 : InwardFiniteTree := (.splitA 9984 (.splitQ 90071992547409920 (.splitQ 65302194596872192 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitA 8064 (.splitN 42 .leaf .leaf) (.splitA 8960 .leaf .leaf))) (.splitQ 90071992547409920 (.splitQ 65302194596872192 .leaf .leaf) (.splitA 11776 .leaf .leaf)))
theorem InwardFinite33to64Pass217 : InwardFinite33to64Tree217.check InwardFinite33to64Box217=true := by decide +kernel
theorem InwardFinite33to64Cert217 : InwardFinite33to64Box217.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree217 InwardFinite33to64Pass217

def InwardFinite33to64Box222 : InwardFiniteBox := ⟨41,42,130604389193744384,414331165718085632,3712,4736⟩
def InwardFinite33to64Tree222 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass222 : InwardFinite33to64Tree222.check InwardFinite33to64Box222=true := by decide +kernel
theorem InwardFinite33to64Cert222 : InwardFinite33to64Box222.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree222 InwardFinite33to64Pass222

end SharpKL
