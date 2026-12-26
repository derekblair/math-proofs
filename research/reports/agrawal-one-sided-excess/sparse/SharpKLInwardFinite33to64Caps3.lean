import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box115 : InwardFiniteBox := ⟨39,40,139611588448485376,180143985094819840,4736,9984⟩
def InwardFinite33to64Tree115 : InwardFiniteTree := (.splitA 6912 (.splitA 5760 .leaf (.splitN 39 .leaf .leaf)) (.splitA 8704 (.splitA 7680 .leaf (.splitN 39 .leaf .leaf)) (.splitQ 162129586585337856 .leaf .leaf)))
theorem InwardFinite33to64Pass115 : InwardFinite33to64Tree115.check InwardFinite33to64Box115=true := by decide +kernel
theorem InwardFinite33to64Cert115 : InwardFinite33to64Box115.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree115 InwardFinite33to64Pass115

def InwardFinite33to64Box116 : InwardFiniteBox := ⟨39,40,180143985094819840,396316767208603648,4736,9984⟩
def InwardFinite33to64Tree116 : InwardFiniteTree := (.splitN 39 (.splitA 5760 .leaf (.splitQ 216172782113783808 (.splitA 8192 (.splitA 6912 .leaf .leaf) .leaf) (.splitQ 243194379878006784 (.splitA 8192 .leaf .leaf) (.splitA 8192 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 288230376151711744 (.splitA 8960 .leaf .leaf) (.splitQ 360287970189639680 .leaf .skip)))))) (.splitQ 216172782113783808 (.splitA 7936 (.splitA 6272 .leaf .leaf) (.splitA 8704 .leaf .leaf)) (.splitA 5760 .leaf (.splitQ 243194379878006784 (.splitA 8192 (.splitA 6912 .leaf .leaf) .leaf) (.splitA 8192 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 (.splitA 8960 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)))))))
theorem InwardFinite33to64Pass116 : InwardFinite33to64Tree116.check InwardFinite33to64Box116=true := by decide +kernel
theorem InwardFinite33to64Cert116 : InwardFinite33to64Box116.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree116 InwardFinite33to64Pass116

def InwardFinite33to64Box118 : InwardFiniteBox := ⟨39,40,108086391056891904,207165582859042816,9984,13824⟩
def InwardFinite33to64Tree118 : InwardFiniteTree := (.splitQ 171136785840078848 (.splitA 11776 (.splitQ 144115188075855872 .leaf .leaf) (.splitQ 144115188075855872 .leaf .leaf)) (.splitA 11776 (.splitA 10752 .leaf .leaf) (.splitQ 189151184349560832 .leaf .leaf)))
theorem InwardFinite33to64Pass118 : InwardFinite33to64Tree118.check InwardFinite33to64Box118=true := by decide +kernel
theorem InwardFinite33to64Cert118 : InwardFinite33to64Box118.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree118 InwardFinite33to64Pass118

def InwardFinite33to64Box120 : InwardFiniteBox := ⟨39,40,207165582859042816,270215977642229760,9984,13824⟩
def InwardFinite33to64Tree120 : InwardFiniteTree := (.splitA 11776 (.splitN 39 (.splitQ 234187180623265792 .leaf (.splitA 10752 .leaf .leaf)) (.splitQ 234187180623265792 .leaf .leaf)) (.splitQ 234187180623265792 (.splitN 39 .leaf .leaf) (.splitN 39 (.splitA 12800 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass120 : InwardFinite33to64Tree120.check InwardFinite33to64Box120=true := by decide +kernel
theorem InwardFinite33to64Cert120 : InwardFinite33to64Box120.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree120 InwardFinite33to64Pass120

def InwardFinite33to64Box121 : InwardFiniteBox := ⟨39,40,270215977642229760,396316767208603648,9984,13824⟩
def InwardFinite33to64Tree121 : InwardFiniteTree := (.splitN 39 (.splitQ 360287970189639680 (.splitQ 306244774661193728 (.splitA 11776 (.splitA 10752 .leaf .leaf) (.splitA 12800 .leaf .leaf)) (.splitA 11776 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf (.splitA 12800 .leaf .leaf)))) .skip) (.splitQ 324259173170675712 (.splitA 11776 (.splitQ 288230376151711744 .leaf (.splitA 10752 .leaf .leaf)) (.splitQ 306244774661193728 (.splitA 12800 .leaf .leaf) .leaf)) (.splitQ 378302368699121664 (.splitA 11776 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 342273571680157696 .leaf .leaf)) .skip)))
theorem InwardFinite33to64Pass121 : InwardFinite33to64Tree121.check InwardFinite33to64Box121=true := by decide +kernel
theorem InwardFinite33to64Cert121 : InwardFinite33to64Box121.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree121 InwardFinite33to64Pass121

def InwardFinite33to64Box122 : InwardFiniteBox := ⟨39,40,396316767208603648,576460752303423488,3712,13824⟩
def InwardFinite33to64Tree122 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass122 : InwardFinite33to64Tree122.check InwardFinite33to64Box122=true := by decide +kernel
theorem InwardFinite33to64Cert122 : InwardFinite33to64Box122.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree122 InwardFinite33to64Pass122

def InwardFinite33to64Box124 : InwardFiniteBox := ⟨37,40,29273397577908224,130604389193744384,13824,22016⟩
def InwardFinite33to64Tree124 : InwardFiniteTree := (.splitQ 90071992547409920 (.splitQ 65302194596872192 (.splitA 16384 .leaf .leaf) (.splitA 16384 .leaf .leaf)) (.splitA 16384 .leaf (.splitA 18944 .leaf .leaf)))
theorem InwardFinite33to64Pass124 : InwardFinite33to64Tree124.check InwardFinite33to64Box124=true := by decide +kernel
theorem InwardFinite33to64Cert124 : InwardFinite33to64Box124.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree124 InwardFinite33to64Pass124

def InwardFinite33to64Box127 : InwardFiniteBox := ⟨37,40,130604389193744384,225179981368524800,13824,22016⟩
def InwardFinite33to64Tree127 : InwardFiniteTree := (.splitA 16384 (.splitQ 171136785840078848 (.splitQ 153122387330596864 .leaf .leaf) (.splitN 38 (.splitQ 198158383604301824 .leaf (.splitA 15104 .leaf .leaf)) (.splitQ 198158383604301824 .leaf .leaf))) (.splitQ 171136785840078848 (.splitA 18944 .leaf .leaf) (.splitA 18944 (.splitQ 207165582859042816 (.splitN 38 .leaf .leaf) (.splitN 38 .leaf .leaf)) (.splitQ 198158383604301824 .leaf (.splitN 38 .leaf .leaf)))))
theorem InwardFinite33to64Pass127 : InwardFinite33to64Tree127.check InwardFinite33to64Box127=true := by decide +kernel
theorem InwardFinite33to64Cert127 : InwardFinite33to64Box127.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree127 InwardFinite33to64Pass127

def InwardFinite33to64Box128 : InwardFiniteBox := ⟨37,40,225179981368524800,270215977642229760,13824,22016⟩
def InwardFinite33to64Tree128 : InwardFiniteTree := (.splitA 16384 (.splitN 38 (.splitN 37 (.splitQ 252201579132747776 .leaf .leaf) (.splitQ 252201579132747776 .leaf .leaf)) (.splitQ 252201579132747776 (.splitA 15104 .leaf .leaf) (.splitN 39 .leaf .leaf))) (.splitN 38 (.splitA 18944 (.splitQ 252201579132747776 (.splitN 37 .leaf .leaf) (.splitN 37 .leaf .leaf)) (.splitQ 252201579132747776 .leaf .leaf)) (.splitA 18944 (.splitQ 252201579132747776 .leaf .leaf) (.splitQ 252201579132747776 .leaf .leaf))))
theorem InwardFinite33to64Pass128 : InwardFinite33to64Tree128.check InwardFinite33to64Box128=true := by decide +kernel
theorem InwardFinite33to64Cert128 : InwardFinite33to64Box128.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree128 InwardFinite33to64Pass128

def InwardFinite33to64Box133 : InwardFiniteBox := ⟨37,38,270215977642229760,360287970189639680,13824,18944⟩
def InwardFinite33to64Tree133 : InwardFiniteTree := (.splitN 37 (.splitQ 306244774661193728 (.splitA 15616 (.splitQ 288230376151711744 .leaf .leaf) (.splitA 16896 .leaf (.splitQ 288230376151711744 .leaf .leaf))) (.splitQ 342273571680157696 (.splitA 16896 (.splitA 15104 .leaf (.splitQ 324259173170675712 .leaf .leaf)) (.splitQ 324259173170675712 .leaf .leaf)) .skip)) (.splitQ 306244774661193728 (.splitA 15616 (.splitQ 288230376151711744 .leaf .leaf) (.splitA 16896 .leaf .leaf)) (.splitA 16896 (.splitA 15104 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitQ 324259173170675712 .leaf (.splitQ 342273571680157696 .leaf .leaf)))))
theorem InwardFinite33to64Pass133 : InwardFinite33to64Tree133.check InwardFinite33to64Box133=true := by decide +kernel
theorem InwardFinite33to64Cert133 : InwardFinite33to64Box133.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree133 InwardFinite33to64Pass133

def InwardFinite33to64Box134 : InwardFiniteBox := ⟨37,38,270215977642229760,360287970189639680,18944,22016⟩
def InwardFinite33to64Tree134 : InwardFiniteTree := (.splitQ 324259173170675712 (.splitQ 306244774661193728 (.splitN 37 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitN 37 .leaf .leaf)) (.splitN 37 (.splitQ 342273571680157696 .leaf .skip) (.splitQ 342273571680157696 .leaf .leaf)))
theorem InwardFinite33to64Pass134 : InwardFinite33to64Tree134.check InwardFinite33to64Box134=true := by decide +kernel
theorem InwardFinite33to64Cert134 : InwardFinite33to64Box134.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree134 InwardFinite33to64Pass134

def InwardFinite33to64Box135 : InwardFiniteBox := ⟨37,38,360287970189639680,414331165718085632,13824,22016⟩
def InwardFinite33to64Tree135 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass135 : InwardFinite33to64Tree135.check InwardFinite33to64Box135=true := by decide +kernel
theorem InwardFinite33to64Cert135 : InwardFinite33to64Box135.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree135 InwardFinite33to64Pass135

def InwardFinite33to64Box137 : InwardFiniteBox := ⟨39,40,270215977642229760,324259173170675712,13824,22016⟩
def InwardFinite33to64Tree137 : InwardFiniteTree := (.splitA 16384 (.splitN 39 (.splitQ 306244774661193728 (.splitA 15104 .leaf .leaf) .leaf) (.splitQ 306244774661193728 (.splitA 15104 .leaf .leaf) .leaf)) (.splitA 18944 (.splitQ 306244774661193728 (.splitN 39 .leaf .leaf) (.splitN 39 .leaf .leaf)) (.splitQ 306244774661193728 (.splitQ 288230376151711744 .leaf .leaf) (.splitN 39 .leaf .leaf))))
theorem InwardFinite33to64Pass137 : InwardFinite33to64Tree137.check InwardFinite33to64Box137=true := by decide +kernel
theorem InwardFinite33to64Cert137 : InwardFinite33to64Box137.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree137 InwardFinite33to64Pass137

def InwardFinite33to64Box138 : InwardFiniteBox := ⟨39,40,324259173170675712,414331165718085632,13824,22016⟩
def InwardFinite33to64Tree138 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 16384 (.splitN 39 (.splitQ 360287970189639680 (.splitA 15104 .leaf .leaf) .skip) (.splitA 15104 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 342273571680157696 .leaf .leaf))) (.splitA 18944 (.splitN 39 (.splitQ 360287970189639680 (.splitQ 342273571680157696 .leaf .leaf) .skip) (.splitQ 342273571680157696 .leaf (.splitA 17408 .leaf .leaf))) (.splitN 39 (.splitQ 360287970189639680 (.splitQ 342273571680157696 .leaf .leaf) .skip) (.splitQ 342273571680157696 .leaf (.splitQ 360287970189639680 .leaf .leaf))))) .skip)
theorem InwardFinite33to64Pass138 : InwardFinite33to64Tree138.check InwardFinite33to64Box138=true := by decide +kernel
theorem InwardFinite33to64Cert138 : InwardFinite33to64Box138.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree138 InwardFinite33to64Pass138

def InwardFinite33to64Box139 : InwardFiniteBox := ⟨37,40,414331165718085632,576460752303423488,13824,22016⟩
def InwardFinite33to64Tree139 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass139 : InwardFinite33to64Tree139.check InwardFinite33to64Box139=true := by decide +kernel
theorem InwardFinite33to64Cert139 : InwardFinite33to64Box139.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree139 InwardFinite33to64Pass139

def InwardFinite33to64Box141 : InwardFiniteBox := ⟨33,40,16,229376,22016,131072⟩
def InwardFinite33to64Tree141 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass141 : InwardFinite33to64Tree141.check InwardFinite33to64Box141=true := by decide +kernel
theorem InwardFinite33to64Cert141 : InwardFinite33to64Box141.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree141 InwardFinite33to64Pass141

def InwardFinite33to64Box143 : InwardFiniteBox := ⟨33,40,229376,285212672,22016,131072⟩
def InwardFinite33to64Tree143 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass143 : InwardFinite33to64Tree143.check InwardFinite33to64Box143=true := by decide +kernel
theorem InwardFinite33to64Cert143 : InwardFinite33to64Box143.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree143 InwardFinite33to64Pass143

def InwardFinite33to64Box145 : InwardFiniteBox := ⟨33,40,285212672,60129542144,22016,131072⟩
def InwardFinite33to64Tree145 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass145 : InwardFinite33to64Tree145.check InwardFinite33to64Box145=true := by decide +kernel
theorem InwardFinite33to64Cert145 : InwardFinite33to64Box145.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree145 InwardFinite33to64Pass145

end SharpKL
