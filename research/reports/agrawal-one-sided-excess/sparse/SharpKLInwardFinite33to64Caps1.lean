import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box44 : InwardFiniteBox := ⟨33,34,234187180623265792,342273571680157696,13824,18944⟩
def InwardFinite33to64Tree44 : InwardFiniteTree := (.splitN 33 (.splitQ 270215977642229760 (.splitA 16896 (.splitA 15104 .leaf (.splitQ 252201579132747776 .leaf .leaf)) (.splitQ 252201579132747776 .leaf .leaf)) (.splitQ 306244774661193728 (.splitA 16896 (.splitA 15104 .leaf (.splitQ 288230376151711744 .leaf .leaf)) (.splitQ 288230376151711744 .leaf .leaf)) .skip)) (.splitQ 270215977642229760 (.splitA 15616 (.splitQ 252201579132747776 .leaf .leaf) (.splitA 16896 .leaf (.splitQ 252201579132747776 .leaf .leaf))) (.splitA 16896 (.splitQ 288230376151711744 (.splitA 15104 .leaf .leaf) (.splitQ 324259173170675712 (.splitA 15104 .leaf .leaf) .skip)) (.splitQ 306244774661193728 (.splitQ 288230376151711744 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass44 : InwardFinite33to64Tree44.check InwardFinite33to64Box44=true := by decide +kernel
theorem InwardFinite33to64Cert44 : InwardFinite33to64Box44.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree44 InwardFinite33to64Pass44

def InwardFinite33to64Box45 : InwardFiniteBox := ⟨33,34,234187180623265792,342273571680157696,18944,22016⟩
def InwardFinite33to64Tree45 : InwardFiniteTree := (.splitQ 288230376151711744 (.splitN 33 (.splitQ 261208778387488768 .leaf (.splitA 20480 .leaf .leaf)) (.splitQ 261208778387488768 .leaf (.splitA 20480 .leaf .leaf))) (.splitQ 324259173170675712 (.splitN 33 (.splitQ 306244774661193728 .leaf .skip) (.splitA 20480 .leaf .leaf)) .skip))
theorem InwardFinite33to64Pass45 : InwardFinite33to64Tree45.check InwardFinite33to64Box45=true := by decide +kernel
theorem InwardFinite33to64Cert45 : InwardFinite33to64Box45.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree45 InwardFinite33to64Pass45

def InwardFinite33to64Box46 : InwardFiniteBox := ⟨33,34,342273571680157696,414331165718085632,13824,22016⟩
def InwardFinite33to64Tree46 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass46 : InwardFinite33to64Tree46.check InwardFinite33to64Box46=true := by decide +kernel
theorem InwardFinite33to64Cert46 : InwardFinite33to64Box46.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree46 InwardFinite33to64Pass46

def InwardFinite33to64Box47 : InwardFiniteBox := ⟨33,34,414331165718085632,576460752303423488,13824,22016⟩
def InwardFinite33to64Tree47 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass47 : InwardFinite33to64Tree47.check InwardFinite33to64Box47=true := by decide +kernel
theorem InwardFinite33to64Cert47 : InwardFinite33to64Box47.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree47 InwardFinite33to64Pass47

def InwardFinite33to64Box50 : InwardFiniteBox := ⟨35,36,29273397577908224,60798594969501696,3712,13824⟩
def InwardFinite33to64Tree50 : InwardFiniteTree := (.splitA 7168 (.splitA 5248 (.splitA 4224 .leaf .leaf) (.splitA 6144 .leaf .leaf)) (.splitA 9984 (.splitA 8064 .leaf .leaf) .leaf))
theorem InwardFinite33to64Pass50 : InwardFinite33to64Tree50.check InwardFinite33to64Box50=true := by decide +kernel
theorem InwardFinite33to64Cert50 : InwardFinite33to64Box50.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree50 InwardFinite33to64Pass50

def InwardFinite33to64Box52 : InwardFiniteBox := ⟨35,36,60798594969501696,576460752303423488,3712,5248⟩
def InwardFinite33to64Tree52 : InwardFiniteTree := (.splitQ 324259173170675712 (.splitQ 90071992547409920 (.splitA 4736 .leaf .leaf) (.splitN 35 .leaf .leaf)) .leaf)
theorem InwardFinite33to64Pass52 : InwardFinite33to64Tree52.check InwardFinite33to64Box52=true := by decide +kernel
theorem InwardFinite33to64Cert52 : InwardFinite33to64Box52.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree52 InwardFinite33to64Pass52

def InwardFinite33to64Box54 : InwardFiniteBox := ⟨35,36,60798594969501696,108086391056891904,5248,13824⟩
def InwardFinite33to64Tree54 : InwardFiniteTree := (.splitA 8064 (.splitA 6656 (.splitA 5888 .leaf (.splitQ 90071992547409920 .leaf .leaf)) (.splitQ 90071992547409920 .leaf .leaf)) (.splitA 10752 (.splitA 9216 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 .leaf .leaf)) (.splitQ 90071992547409920 .leaf .leaf)))
theorem InwardFinite33to64Pass54 : InwardFinite33to64Tree54.check InwardFinite33to64Box54=true := by decide +kernel
theorem InwardFinite33to64Cert54 : InwardFinite33to64Box54.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree54 InwardFinite33to64Pass54

def InwardFinite33to64Box57 : InwardFiniteBox := ⟨35,36,108086391056891904,139611588448485376,5248,13824⟩
def InwardFinite33to64Tree57 : InwardFiniteTree := (.splitA 8064 (.splitA 6656 (.splitN 35 .leaf .leaf) (.splitN 35 .leaf .leaf)) (.splitA 10752 (.splitA 9216 .leaf .leaf) (.splitA 12288 .leaf .leaf)))
theorem InwardFinite33to64Pass57 : InwardFinite33to64Tree57.check InwardFinite33to64Box57=true := by decide +kernel
theorem InwardFinite33to64Cert57 : InwardFinite33to64Box57.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree57 InwardFinite33to64Pass57

def InwardFinite33to64Box59 : InwardFiniteBox := ⟨35,36,139611588448485376,396316767208603648,5248,10752⟩
def InwardFinite33to64Tree59 : InwardFiniteTree := (.splitN 35 (.splitQ 180143985094819840 (.splitA 8448 (.splitA 6784 .leaf .leaf) (.splitA 9472 .leaf .leaf)) (.splitA 6272 .leaf (.splitQ 216172782113783808 (.splitA 8960 (.splitA 7936 .leaf .leaf) .leaf) (.splitQ 324259173170675712 (.splitA 8960 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 261208778387488768 (.splitQ 234187180623265792 .leaf .leaf) .leaf)) .skip)))) (.splitQ 180143985094819840 (.splitA 8448 (.splitA 6784 .leaf .leaf) (.splitA 9472 .leaf .leaf)) (.splitA 6272 .leaf (.splitQ 216172782113783808 (.splitA 8960 (.splitA 7936 .leaf .leaf) .leaf) (.splitA 8960 (.splitQ 243194379878006784 .leaf .leaf) (.splitQ 279223176896970752 (.splitQ 243194379878006784 .leaf .leaf) .leaf))))))
theorem InwardFinite33to64Pass59 : InwardFinite33to64Tree59.check InwardFinite33to64Box59=true := by decide +kernel
theorem InwardFinite33to64Cert59 : InwardFinite33to64Box59.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree59 InwardFinite33to64Pass59

def InwardFinite33to64Box60 : InwardFiniteBox := ⟨35,36,139611588448485376,396316767208603648,10752,13824⟩
def InwardFinite33to64Tree60 : InwardFiniteTree := (.splitQ 234187180623265792 (.splitQ 180143985094819840 (.splitA 12288 (.splitQ 162129586585337856 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)) (.splitN 35 (.splitA 12288 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 12288 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitN 35 (.splitQ 270215977642229760 (.splitA 12288 .leaf .leaf) (.splitA 12288 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))) (.splitQ 270215977642229760 (.splitA 12288 .leaf .leaf) (.splitA 12288 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)))) .skip))
theorem InwardFinite33to64Pass60 : InwardFinite33to64Tree60.check InwardFinite33to64Box60=true := by decide +kernel
theorem InwardFinite33to64Cert60 : InwardFinite33to64Box60.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree60 InwardFinite33to64Pass60

def InwardFinite33to64Box61 : InwardFiniteBox := ⟨35,36,396316767208603648,576460752303423488,5248,13824⟩
def InwardFinite33to64Tree61 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass61 : InwardFinite33to64Tree61.check InwardFinite33to64Box61=true := by decide +kernel
theorem InwardFinite33to64Cert61 : InwardFinite33to64Box61.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree61 InwardFinite33to64Pass61

def InwardFinite33to64Box63 : InwardFiniteBox := ⟨35,36,29273397577908224,130604389193744384,13824,22016⟩
def InwardFinite33to64Tree63 : InwardFiniteTree := (.splitQ 90071992547409920 (.splitQ 65302194596872192 (.splitA 16384 .leaf .leaf) (.splitA 16384 .leaf .leaf)) (.splitA 16384 .leaf (.splitA 18944 .leaf .leaf)))
theorem InwardFinite33to64Pass63 : InwardFinite33to64Tree63.check InwardFinite33to64Box63=true := by decide +kernel
theorem InwardFinite33to64Cert63 : InwardFinite33to64Box63.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree63 InwardFinite33to64Pass63

def InwardFinite33to64Box66 : InwardFiniteBox := ⟨35,36,130604389193744384,234187180623265792,13824,22016⟩
def InwardFinite33to64Tree66 : InwardFiniteTree := (.splitQ 198158383604301824 (.splitA 16384 (.splitQ 171136785840078848 (.splitQ 153122387330596864 .leaf .leaf) (.splitA 15104 .leaf .leaf)) (.splitQ 171136785840078848 (.splitA 18944 .leaf .leaf) (.splitA 18944 .leaf .leaf))) (.splitA 16384 (.splitN 35 (.splitQ 216172782113783808 .leaf .leaf) (.splitQ 216172782113783808 .leaf .leaf)) (.splitA 18944 (.splitQ 216172782113783808 .leaf .leaf) (.splitQ 216172782113783808 .leaf .leaf))))
theorem InwardFinite33to64Pass66 : InwardFinite33to64Tree66.check InwardFinite33to64Box66=true := by decide +kernel
theorem InwardFinite33to64Cert66 : InwardFinite33to64Box66.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree66 InwardFinite33to64Pass66

def InwardFinite33to64Box69 : InwardFiniteBox := ⟨35,36,234187180623265792,288230376151711744,13824,22016⟩
def InwardFinite33to64Tree69 : InwardFiniteTree := (.splitA 16384 (.splitN 35 (.splitQ 261208778387488768 (.splitA 15104 .leaf .leaf) (.splitA 15104 .leaf .leaf)) (.splitQ 261208778387488768 .leaf (.splitA 15104 .leaf .leaf))) (.splitA 18944 (.splitN 35 (.splitQ 261208778387488768 .leaf (.splitA 17408 .leaf .leaf)) (.splitQ 261208778387488768 .leaf .leaf)) (.splitQ 261208778387488768 (.splitN 35 .leaf .leaf) (.splitN 35 .leaf .leaf))))
theorem InwardFinite33to64Pass69 : InwardFinite33to64Tree69.check InwardFinite33to64Box69=true := by decide +kernel
theorem InwardFinite33to64Cert69 : InwardFinite33to64Box69.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree69 InwardFinite33to64Pass69

def InwardFinite33to64Box70 : InwardFiniteBox := ⟨35,36,288230376151711744,342273571680157696,13824,22016⟩
def InwardFinite33to64Tree70 : InwardFiniteTree := (.splitA 18944 (.splitN 35 (.splitQ 324259173170675712 (.splitA 16896 (.splitA 15104 .leaf (.splitQ 306244774661193728 .leaf .leaf)) (.splitQ 306244774661193728 .leaf .leaf)) .skip) (.splitA 16896 (.splitQ 306244774661193728 (.splitA 15104 .leaf .leaf) (.splitA 15104 .leaf .leaf)) (.splitQ 306244774661193728 .leaf (.splitQ 324259173170675712 .leaf .leaf)))) (.splitN 35 (.splitQ 324259173170675712 (.splitQ 306244774661193728 .leaf .leaf) .skip) (.splitQ 306244774661193728 .leaf (.splitA 20480 .leaf .leaf))))
theorem InwardFinite33to64Pass70 : InwardFinite33to64Tree70.check InwardFinite33to64Box70=true := by decide +kernel
theorem InwardFinite33to64Cert70 : InwardFinite33to64Box70.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree70 InwardFinite33to64Pass70

def InwardFinite33to64Box71 : InwardFiniteBox := ⟨35,36,342273571680157696,414331165718085632,13824,22016⟩
def InwardFinite33to64Tree71 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass71 : InwardFinite33to64Tree71.check InwardFinite33to64Box71=true := by decide +kernel
theorem InwardFinite33to64Cert71 : InwardFinite33to64Box71.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree71 InwardFinite33to64Pass71

def InwardFinite33to64Box72 : InwardFiniteBox := ⟨35,36,414331165718085632,576460752303423488,13824,22016⟩
def InwardFinite33to64Tree72 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass72 : InwardFinite33to64Tree72.check InwardFinite33to64Box72=true := by decide +kernel
theorem InwardFinite33to64Cert72 : InwardFinite33to64Box72.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree72 InwardFinite33to64Pass72

def InwardFinite33to64Box74 : InwardFiniteBox := ⟨37,40,16,576460752303423488,976,2048⟩
def InwardFinite33to64Tree74 : InwardFiniteTree := (.splitQ 229376 .leaf (.splitQ 285212672 .leaf (.splitQ 60129542144 .leaf (.splitN 38 .leaf .leaf))))
theorem InwardFinite33to64Pass74 : InwardFinite33to64Tree74.check InwardFinite33to64Box74=true := by decide +kernel
theorem InwardFinite33to64Cert74 : InwardFinite33to64Box74.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree74 InwardFinite33to64Pass74

end SharpKL
