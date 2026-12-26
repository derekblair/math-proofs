import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box76 : InwardFiniteBox := ⟨37,40,16,229376,2048,22016⟩
def InwardFinite33to64Tree76 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass76 : InwardFinite33to64Tree76.check InwardFinite33to64Box76=true := by decide +kernel
theorem InwardFinite33to64Cert76 : InwardFinite33to64Box76.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree76 InwardFinite33to64Pass76

def InwardFinite33to64Box78 : InwardFiniteBox := ⟨37,40,229376,285212672,2048,22016⟩
def InwardFinite33to64Tree78 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass78 : InwardFinite33to64Tree78.check InwardFinite33to64Box78=true := by decide +kernel
theorem InwardFinite33to64Cert78 : InwardFinite33to64Box78.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree78 InwardFinite33to64Pass78

def InwardFinite33to64Box80 : InwardFiniteBox := ⟨37,40,285212672,60129542144,2048,22016⟩
def InwardFinite33to64Tree80 : InwardFiniteTree := (.splitA 6784 .leaf .leaf)
theorem InwardFinite33to64Pass80 : InwardFinite33to64Tree80.check InwardFinite33to64Box80=true := by decide +kernel
theorem InwardFinite33to64Cert80 : InwardFinite33to64Box80.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree80 InwardFinite33to64Pass80

def InwardFinite33to64Box82 : InwardFiniteBox := ⟨37,40,60129542144,3435973836800,2048,22016⟩
def InwardFinite33to64Tree82 : InwardFiniteTree := (.splitA 6784 .leaf .leaf)
theorem InwardFinite33to64Pass82 : InwardFinite33to64Tree82.check InwardFinite33to64Box82=true := by decide +kernel
theorem InwardFinite33to64Cert82 : InwardFinite33to64Box82.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree82 InwardFinite33to64Pass82

def InwardFinite33to64Box84 : InwardFiniteBox := ⟨37,40,3435973836800,576460752303423488,2048,3712⟩
def InwardFinite33to64Tree84 : InwardFiniteTree := (.splitQ 1407374883553280 .leaf (.splitN 38 (.splitQ 6473924464345088 .leaf (.splitQ 19140298416324608 (.splitA 2880 .leaf .leaf) (.splitQ 252201579132747776 (.splitN 37 .leaf .leaf) .leaf))) (.splitQ 29273397577908224 (.splitA 2880 .leaf .leaf) (.splitQ 270215977642229760 (.splitN 39 .leaf .leaf) .leaf))))
theorem InwardFinite33to64Pass84 : InwardFinite33to64Tree84.check InwardFinite33to64Box84=true := by decide +kernel
theorem InwardFinite33to64Cert84 : InwardFinite33to64Box84.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree84 InwardFinite33to64Pass84

def InwardFinite33to64Box86 : InwardFiniteBox := ⟨37,40,3435973836800,29273397577908224,3712,22016⟩
def InwardFinite33to64Tree86 : InwardFiniteTree := (.splitA 8704 (.splitA 5888 (.splitQ 2955487255461888 .leaf (.splitA 4608 (.splitQ 15762598695796736 .leaf .leaf) (.splitQ 15762598695796736 .leaf .leaf))) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))) (.splitA 13824 (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf)) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))))
theorem InwardFinite33to64Pass86 : InwardFinite33to64Tree86.check InwardFinite33to64Box86=true := by decide +kernel
theorem InwardFinite33to64Cert86 : InwardFinite33to64Box86.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree86 InwardFinite33to64Pass86

def InwardFinite33to64Box90 : InwardFiniteBox := ⟨37,38,29273397577908224,60798594969501696,3712,13824⟩
def InwardFinite33to64Tree90 : InwardFiniteTree := (.splitA 7168 (.splitA 5248 (.splitA 4224 .leaf .leaf) (.splitA 6144 .leaf .leaf)) (.splitA 9984 (.splitA 8064 .leaf .leaf) .leaf))
theorem InwardFinite33to64Pass90 : InwardFinite33to64Tree90.check InwardFinite33to64Box90=true := by decide +kernel
theorem InwardFinite33to64Cert90 : InwardFinite33to64Box90.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree90 InwardFinite33to64Pass90

def InwardFinite33to64Box92 : InwardFiniteBox := ⟨37,38,60798594969501696,108086391056891904,3712,13824⟩
def InwardFinite33to64Tree92 : InwardFiniteTree := (.splitA 7168 (.splitA 5248 (.splitA 4736 .leaf .leaf) (.splitA 6144 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 .leaf .leaf))) (.splitA 9984 (.splitA 8064 .leaf (.splitQ 90071992547409920 .leaf .leaf)) (.splitA 11776 .leaf .leaf)))
theorem InwardFinite33to64Pass92 : InwardFinite33to64Tree92.check InwardFinite33to64Box92=true := by decide +kernel
theorem InwardFinite33to64Cert92 : InwardFinite33to64Box92.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree92 InwardFinite33to64Pass92

def InwardFinite33to64Box95 : InwardFiniteBox := ⟨37,38,108086391056891904,396316767208603648,3712,5248⟩
def InwardFinite33to64Tree95 : InwardFiniteTree := (.splitN 37 .leaf .leaf)
theorem InwardFinite33to64Pass95 : InwardFinite33to64Tree95.check InwardFinite33to64Box95=true := by decide +kernel
theorem InwardFinite33to64Cert95 : InwardFinite33to64Box95.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree95 InwardFinite33to64Pass95

def InwardFinite33to64Box98 : InwardFiniteBox := ⟨37,38,108086391056891904,139611588448485376,5248,10752⟩
def InwardFinite33to64Tree98 : InwardFiniteTree := (.splitA 7296 (.splitA 6272 .leaf .leaf) (.splitA 8448 .leaf (.splitA 9472 .leaf .leaf)))
theorem InwardFinite33to64Pass98 : InwardFinite33to64Tree98.check InwardFinite33to64Box98=true := by decide +kernel
theorem InwardFinite33to64Cert98 : InwardFinite33to64Box98.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree98 InwardFinite33to64Pass98

def InwardFinite33to64Box100 : InwardFiniteBox := ⟨37,38,139611588448485376,180143985094819840,5248,10752⟩
def InwardFinite33to64Tree100 : InwardFiniteTree := (.splitA 8448 (.splitA 6784 (.splitN 37 .leaf .leaf) (.splitN 37 .leaf .leaf)) (.splitA 9472 (.splitN 37 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)))
theorem InwardFinite33to64Pass100 : InwardFinite33to64Tree100.check InwardFinite33to64Box100=true := by decide +kernel
theorem InwardFinite33to64Cert100 : InwardFinite33to64Box100.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree100 InwardFinite33to64Pass100

def InwardFinite33to64Box101 : InwardFiniteBox := ⟨37,38,180143985094819840,396316767208603648,5248,10752⟩
def InwardFinite33to64Tree101 : InwardFiniteTree := (.splitN 37 (.splitA 6272 .leaf (.splitQ 216172782113783808 (.splitA 8960 (.splitA 7936 .leaf .leaf) .leaf) (.splitQ 243194379878006784 (.splitA 8960 .leaf .leaf) (.splitQ 342273571680157696 (.splitA 8960 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 279223176896970752 .leaf .leaf)) .skip)))) (.splitQ 216172782113783808 (.splitA 8448 (.splitA 6784 .leaf .leaf) (.splitA 9472 .leaf .leaf)) (.splitA 6272 .leaf (.splitQ 243194379878006784 (.splitA 8960 (.splitA 7936 .leaf .leaf) .leaf) (.splitA 8960 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 288230376151711744 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 360287970189639680 (.splitQ 306244774661193728 .leaf .leaf) .skip)))))))
theorem InwardFinite33to64Pass101 : InwardFinite33to64Tree101.check InwardFinite33to64Box101=true := by decide +kernel
theorem InwardFinite33to64Cert101 : InwardFinite33to64Box101.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree101 InwardFinite33to64Pass101

def InwardFinite33to64Box102 : InwardFiniteBox := ⟨37,38,108086391056891904,396316767208603648,10752,13824⟩
def InwardFinite33to64Tree102 : InwardFiniteTree := (.splitQ 207165582859042816 (.splitQ 171136785840078848 (.splitQ 144115188075855872 (.splitA 12288 .leaf .leaf) (.splitA 12288 .leaf .leaf)) (.splitA 12288 (.splitN 37 .leaf .leaf) .leaf)) (.splitQ 270215977642229760 (.splitN 37 (.splitA 12288 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 12288 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf))) (.splitQ 360287970189639680 (.splitN 37 (.splitQ 306244774661193728 (.splitA 12288 .leaf .leaf) (.splitQ 342273571680157696 (.splitA 12288 .leaf .leaf) .skip)) (.splitQ 306244774661193728 (.splitA 12288 .leaf .leaf) (.splitA 12288 .leaf (.splitQ 324259173170675712 .leaf .leaf)))) .skip)))
theorem InwardFinite33to64Pass102 : InwardFinite33to64Tree102.check InwardFinite33to64Box102=true := by decide +kernel
theorem InwardFinite33to64Cert102 : InwardFinite33to64Box102.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree102 InwardFinite33to64Pass102

def InwardFinite33to64Box103 : InwardFiniteBox := ⟨37,38,396316767208603648,576460752303423488,3712,13824⟩
def InwardFinite33to64Tree103 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass103 : InwardFinite33to64Tree103.check InwardFinite33to64Box103=true := by decide +kernel
theorem InwardFinite33to64Cert103 : InwardFinite33to64Box103.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree103 InwardFinite33to64Pass103

def InwardFinite33to64Box105 : InwardFiniteBox := ⟨39,40,29273397577908224,60798594969501696,3712,13824⟩
def InwardFinite33to64Tree105 : InwardFiniteTree := (.splitA 7168 (.splitA 5248 (.splitA 4224 .leaf .leaf) (.splitA 6144 .leaf .leaf)) (.splitA 9984 .leaf .leaf))
theorem InwardFinite33to64Pass105 : InwardFinite33to64Tree105.check InwardFinite33to64Box105=true := by decide +kernel
theorem InwardFinite33to64Cert105 : InwardFinite33to64Box105.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree105 InwardFinite33to64Pass105

def InwardFinite33to64Box107 : InwardFiniteBox := ⟨39,40,60798594969501696,108086391056891904,3712,13824⟩
def InwardFinite33to64Tree107 : InwardFiniteTree := (.splitA 7168 (.splitA 5248 (.splitA 4736 .leaf .leaf) (.splitA 6144 .leaf .leaf)) (.splitA 9984 (.splitA 8064 .leaf (.splitQ 90071992547409920 .leaf .leaf)) (.splitA 11776 .leaf .leaf)))
theorem InwardFinite33to64Pass107 : InwardFinite33to64Tree107.check InwardFinite33to64Box107=true := by decide +kernel
theorem InwardFinite33to64Cert107 : InwardFinite33to64Box107.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree107 InwardFinite33to64Pass107

def InwardFinite33to64Box111 : InwardFiniteBox := ⟨39,40,108086391056891904,396316767208603648,3712,4736⟩
def InwardFinite33to64Tree111 : InwardFiniteTree := (.splitQ 139611588448485376 .leaf .leaf)
theorem InwardFinite33to64Pass111 : InwardFinite33to64Tree111.check InwardFinite33to64Box111=true := by decide +kernel
theorem InwardFinite33to64Cert111 : InwardFinite33to64Box111.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree111 InwardFinite33to64Pass111

def InwardFinite33to64Box113 : InwardFiniteBox := ⟨39,40,108086391056891904,139611588448485376,4736,9984⟩
def InwardFinite33to64Tree113 : InwardFiniteTree := (.splitA 6912 (.splitA 5760 .leaf .leaf) (.splitA 7936 .leaf (.splitA 8704 .leaf .leaf)))
theorem InwardFinite33to64Pass113 : InwardFinite33to64Tree113.check InwardFinite33to64Box113=true := by decide +kernel
theorem InwardFinite33to64Cert113 : InwardFinite33to64Box113.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree113 InwardFinite33to64Pass113

end SharpKL
