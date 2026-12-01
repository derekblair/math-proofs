import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box255 : InwardFiniteBox := ⟨45,48,229376,576460752303423488,976,2048⟩
def InwardFinite33to64Tree255 : InwardFiniteTree := (.splitQ 285212672 .leaf (.splitQ 60129542144 .leaf (.splitQ 3435973836800 .leaf (.splitQ 1407374883553280 .leaf (.splitN 46 .leaf .leaf)))))
theorem InwardFinite33to64Pass255 : InwardFinite33to64Tree255.check InwardFinite33to64Box255=true := by decide +kernel
theorem InwardFinite33to64Cert255 : InwardFinite33to64Box255.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree255 InwardFinite33to64Pass255

def InwardFinite33to64Box257 : InwardFiniteBox := ⟨45,48,229376,285212672,2048,22016⟩
def InwardFinite33to64Tree257 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass257 : InwardFinite33to64Tree257.check InwardFinite33to64Box257=true := by decide +kernel
theorem InwardFinite33to64Cert257 : InwardFinite33to64Box257.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree257 InwardFinite33to64Pass257

def InwardFinite33to64Box259 : InwardFiniteBox := ⟨45,48,285212672,60129542144,2048,22016⟩
def InwardFinite33to64Tree259 : InwardFiniteTree := (.splitA 6784 .leaf .leaf)
theorem InwardFinite33to64Pass259 : InwardFinite33to64Tree259.check InwardFinite33to64Box259=true := by decide +kernel
theorem InwardFinite33to64Cert259 : InwardFinite33to64Box259.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree259 InwardFinite33to64Pass259

def InwardFinite33to64Box261 : InwardFiniteBox := ⟨45,48,60129542144,3435973836800,2048,22016⟩
def InwardFinite33to64Tree261 : InwardFiniteTree := (.splitA 6784 .leaf .leaf)
theorem InwardFinite33to64Pass261 : InwardFinite33to64Tree261.check InwardFinite33to64Box261=true := by decide +kernel
theorem InwardFinite33to64Cert261 : InwardFinite33to64Box261.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree261 InwardFinite33to64Pass261

def InwardFinite33to64Box263 : InwardFiniteBox := ⟨45,48,3435973836800,29273397577908224,2048,22016⟩
def InwardFinite33to64Tree263 : InwardFiniteTree := (.splitA 6784 (.splitA 3712 (.splitA 2880 (.splitQ 2955487255461888 .leaf (.splitA 2432 .leaf .leaf)) (.splitQ 2955487255461888 .leaf .leaf)) (.splitA 4992 (.splitQ 2955487255461888 .leaf .leaf) (.splitQ 2955487255461888 .leaf .leaf))) (.splitA 12288 (.splitQ 2955487255461888 .leaf (.splitA 8704 .leaf .leaf)) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))))
theorem InwardFinite33to64Pass263 : InwardFinite33to64Tree263.check InwardFinite33to64Box263=true := by decide +kernel
theorem InwardFinite33to64Cert263 : InwardFinite33to64Box263.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree263 InwardFinite33to64Pass263

def InwardFinite33to64Box266 : InwardFiniteBox := ⟨45,48,29273397577908224,576460752303423488,2048,3328⟩
def InwardFinite33to64Tree266 : InwardFiniteTree := (.splitN 46 (.splitQ 60798594969501696 (.splitA 2688 .leaf .leaf) .leaf) (.splitQ 60798594969501696 (.splitA 2688 .leaf .leaf) (.splitQ 324259173170675712 (.splitN 47 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass266 : InwardFinite33to64Tree266.check InwardFinite33to64Box266=true := by decide +kernel
theorem InwardFinite33to64Cert266 : InwardFinite33to64Box266.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree266 InwardFinite33to64Pass266

def InwardFinite33to64Box268 : InwardFiniteBox := ⟨45,48,29273397577908224,130604389193744384,3328,12288⟩
def InwardFinite33to64Tree268 : InwardFiniteTree := (.splitA 6400 (.splitA 4480 (.splitQ 90071992547409920 (.splitQ 65302194596872192 (.splitA 3776 .leaf .leaf) (.splitN 46 .leaf .leaf)) (.splitN 46 .leaf (.splitA 4032 .leaf .leaf))) (.splitQ 90071992547409920 (.splitQ 65302194596872192 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf)) (.splitA 5376 (.splitN 46 .leaf .leaf) (.splitN 46 .leaf .leaf)))) (.splitA 8448 (.splitQ 90071992547409920 (.splitQ 65302194596872192 .leaf .leaf) (.splitA 7296 .leaf .leaf)) (.splitQ 90071992547409920 (.splitQ 65302194596872192 .leaf .leaf) (.splitA 10240 .leaf .leaf))))
theorem InwardFinite33to64Pass268 : InwardFinite33to64Tree268.check InwardFinite33to64Box268=true := by decide +kernel
theorem InwardFinite33to64Cert268 : InwardFinite33to64Box268.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree268 InwardFinite33to64Pass268

def InwardFinite33to64Box271 : InwardFiniteBox := ⟨45,46,130604389193744384,576460752303423488,3328,4480⟩
def InwardFinite33to64Tree271 : InwardFiniteTree := (.splitQ 414331165718085632 (.splitQ 171136785840078848 .leaf .leaf) .leaf)
theorem InwardFinite33to64Pass271 : InwardFinite33to64Tree271.check InwardFinite33to64Box271=true := by decide +kernel
theorem InwardFinite33to64Cert271 : InwardFinite33to64Box271.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree271 InwardFinite33to64Pass271

def InwardFinite33to64Box273 : InwardFiniteBox := ⟨45,46,130604389193744384,189151184349560832,4480,12288⟩
def InwardFinite33to64Tree273 : InwardFiniteTree := (.splitA 7296 (.splitA 5888 (.splitA 5120 .leaf (.splitN 45 .leaf .leaf)) (.splitA 6528 .leaf (.splitQ 153122387330596864 .leaf .leaf))) (.splitA 9216 (.splitA 7936 .leaf (.splitQ 171136785840078848 .leaf .leaf)) (.splitA 10752 (.splitQ 171136785840078848 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass273 : InwardFinite33to64Tree273.check InwardFinite33to64Box273=true := by decide +kernel
theorem InwardFinite33to64Cert273 : InwardFinite33to64Box273.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree273 InwardFinite33to64Pass273

def InwardFinite33to64Box277 : InwardFiniteBox := ⟨45,46,189151184349560832,234187180623265792,4480,9216⟩
def InwardFinite33to64Tree277 : InwardFiniteTree := (.splitA 6528 (.splitA 5504 .leaf (.splitN 45 .leaf .leaf)) (.splitA 7552 (.splitN 45 .leaf .leaf) (.splitA 8448 .leaf .leaf)))
theorem InwardFinite33to64Pass277 : InwardFinite33to64Tree277.check InwardFinite33to64Box277=true := by decide +kernel
theorem InwardFinite33to64Cert277 : InwardFinite33to64Box277.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree277 InwardFinite33to64Pass277

def InwardFinite33to64Box278 : InwardFiniteBox := ⟨45,46,234187180623265792,450359962737049600,4480,9216⟩
def InwardFinite33to64Tree278 : InwardFiniteTree := (.splitN 45 (.splitA 7552 (.splitQ 261208778387488768 (.splitA 6016 .leaf .leaf) (.splitA 5248 .leaf (.splitQ 288230376151711744 .leaf (.splitQ 324259173170675712 .leaf .leaf)))) (.splitQ 306244774661193728 (.splitQ 261208778387488768 .leaf (.splitA 8448 .leaf .leaf)) (.splitQ 414331165718085632 (.splitQ 360287970189639680 (.splitA 8448 .leaf .leaf) .leaf) .skip))) (.splitA 7552 (.splitQ 261208778387488768 (.splitA 6016 .leaf .leaf) (.splitQ 288230376151711744 (.splitA 6016 .leaf .leaf) (.splitA 5248 .leaf (.splitQ 324259173170675712 .leaf .leaf)))) (.splitQ 306244774661193728 (.splitQ 279223176896970752 (.splitA 8448 .leaf .leaf) .leaf) (.splitQ 342273571680157696 .leaf (.splitQ 396316767208603648 .leaf .leaf)))))
theorem InwardFinite33to64Pass278 : InwardFinite33to64Tree278.check InwardFinite33to64Box278=true := by decide +kernel
theorem InwardFinite33to64Cert278 : InwardFinite33to64Box278.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree278 InwardFinite33to64Pass278

def InwardFinite33to64Box279 : InwardFiniteBox := ⟨45,46,189151184349560832,450359962737049600,9216,12288⟩
def InwardFinite33to64Tree279 : InwardFiniteTree := (.splitQ 279223176896970752 (.splitQ 234187180623265792 (.splitA 10752 (.splitQ 216172782113783808 .leaf .leaf) .leaf) (.splitA 10752 (.splitN 45 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf))) (.splitQ 360287970189639680 (.splitA 10752 (.splitQ 324259173170675712 (.splitN 45 (.splitA 9984 .leaf .leaf) (.splitA 9984 .leaf .leaf)) (.splitN 45 .leaf .leaf)) (.splitQ 324259173170675712 (.splitN 45 .leaf .leaf) (.splitN 45 .leaf .leaf))) (.splitN 45 (.splitQ 414331165718085632 (.splitA 10752 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) .skip) (.splitA 10752 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)))))
theorem InwardFinite33to64Pass279 : InwardFinite33to64Tree279.check InwardFinite33to64Box279=true := by decide +kernel
theorem InwardFinite33to64Cert279 : InwardFinite33to64Box279.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree279 InwardFinite33to64Pass279

def InwardFinite33to64Box280 : InwardFiniteBox := ⟨45,46,450359962737049600,576460752303423488,4480,12288⟩
def InwardFinite33to64Tree280 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass280 : InwardFinite33to64Tree280.check InwardFinite33to64Box280=true := by decide +kernel
theorem InwardFinite33to64Cert280 : InwardFinite33to64Box280.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree280 InwardFinite33to64Pass280

def InwardFinite33to64Box282 : InwardFiniteBox := ⟨47,48,130604389193744384,576460752303423488,3328,4480⟩
def InwardFinite33to64Tree282 : InwardFiniteTree := (.splitQ 189151184349560832 (.splitA 4032 .leaf .leaf) .leaf)
theorem InwardFinite33to64Pass282 : InwardFinite33to64Tree282.check InwardFinite33to64Box282=true := by decide +kernel
theorem InwardFinite33to64Cert282 : InwardFinite33to64Box282.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree282 InwardFinite33to64Pass282

def InwardFinite33to64Box284 : InwardFiniteBox := ⟨47,48,130604389193744384,189151184349560832,4480,12288⟩
def InwardFinite33to64Tree284 : InwardFiniteTree := (.splitA 7296 (.splitA 5888 (.splitA 5120 .leaf (.splitN 47 .leaf .leaf)) (.splitA 6528 .leaf .leaf)) (.splitA 9216 (.splitA 7936 .leaf .leaf) (.splitA 10752 .leaf .leaf)))
theorem InwardFinite33to64Pass284 : InwardFinite33to64Tree284.check InwardFinite33to64Box284=true := by decide +kernel
theorem InwardFinite33to64Cert284 : InwardFinite33to64Box284.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree284 InwardFinite33to64Pass284

def InwardFinite33to64Box288 : InwardFiniteBox := ⟨47,48,189151184349560832,234187180623265792,4480,9216⟩
def InwardFinite33to64Tree288 : InwardFiniteTree := (.splitA 6528 (.splitA 5504 .leaf (.splitN 47 .leaf .leaf)) (.splitA 7552 (.splitN 47 .leaf .leaf) (.splitA 8448 .leaf .leaf)))
theorem InwardFinite33to64Pass288 : InwardFinite33to64Tree288.check InwardFinite33to64Box288=true := by decide +kernel
theorem InwardFinite33to64Cert288 : InwardFinite33to64Box288.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree288 InwardFinite33to64Pass288

def InwardFinite33to64Box289 : InwardFiniteBox := ⟨47,48,234187180623265792,450359962737049600,4480,9216⟩
def InwardFinite33to64Tree289 : InwardFiniteTree := (.splitA 7552 (.splitN 47 (.splitQ 306244774661193728 (.splitA 6016 .leaf (.splitA 6784 .leaf .leaf)) (.splitA 6784 .leaf (.splitQ 342273571680157696 .leaf .leaf))) (.splitQ 306244774661193728 (.splitA 6016 .leaf (.splitA 6784 .leaf .leaf)) (.splitA 6784 .leaf (.splitQ 342273571680157696 .leaf .leaf)))) (.splitQ 306244774661193728 (.splitN 47 (.splitQ 279223176896970752 (.splitA 8448 .leaf .leaf) .leaf) (.splitQ 279223176896970752 (.splitA 8448 .leaf .leaf) .leaf)) (.splitN 47 (.splitQ 378302368699121664 (.splitQ 342273571680157696 .leaf .leaf) .leaf) (.splitQ 378302368699121664 (.splitQ 342273571680157696 .leaf .leaf) (.splitA 8448 .leaf .leaf)))))
theorem InwardFinite33to64Pass289 : InwardFinite33to64Tree289.check InwardFinite33to64Box289=true := by decide +kernel
theorem InwardFinite33to64Cert289 : InwardFinite33to64Box289.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree289 InwardFinite33to64Pass289

def InwardFinite33to64Box290 : InwardFiniteBox := ⟨47,48,189151184349560832,450359962737049600,9216,12288⟩
def InwardFinite33to64Tree290 : InwardFiniteTree := (.splitQ 279223176896970752 (.splitQ 234187180623265792 (.splitA 10752 .leaf .leaf) (.splitA 10752 (.splitQ 261208778387488768 .leaf .leaf) .leaf)) (.splitQ 360287970189639680 (.splitA 10752 (.splitQ 324259173170675712 (.splitN 47 .leaf .leaf) (.splitN 47 .leaf .leaf)) (.splitQ 324259173170675712 (.splitN 47 .leaf .leaf) (.splitN 47 .leaf .leaf))) (.splitN 47 (.splitA 10752 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf (.splitQ 432345564227567616 .leaf .skip))) (.splitA 10752 (.splitQ 396316767208603648 .leaf (.splitA 9984 .leaf .leaf)) (.splitQ 396316767208603648 .leaf (.splitQ 414331165718085632 .leaf .leaf))))))
theorem InwardFinite33to64Pass290 : InwardFinite33to64Tree290.check InwardFinite33to64Box290=true := by decide +kernel
theorem InwardFinite33to64Cert290 : InwardFinite33to64Box290.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree290 InwardFinite33to64Pass290

end SharpKL
