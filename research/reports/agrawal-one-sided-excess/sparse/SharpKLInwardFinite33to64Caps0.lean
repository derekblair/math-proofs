import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box3 : InwardFiniteBox := ⟨33,40,16,576460752303423488,0,94⟩
def InwardFinite33to64Tree3 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass3 : InwardFinite33to64Tree3.check InwardFinite33to64Box3=true := by decide +kernel
theorem InwardFinite33to64Cert3 : InwardFinite33to64Box3.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree3 InwardFinite33to64Pass3

def InwardFinite33to64Box6 : InwardFiniteBox := ⟨33,40,16,576460752303423488,94,368⟩
def InwardFinite33to64Tree6 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass6 : InwardFinite33to64Tree6.check InwardFinite33to64Box6=true := by decide +kernel
theorem InwardFinite33to64Cert6 : InwardFinite33to64Box6.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree6 InwardFinite33to64Pass6

def InwardFinite33to64Box8 : InwardFiniteBox := ⟨33,40,16,576460752303423488,368,976⟩
def InwardFinite33to64Tree8 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass8 : InwardFinite33to64Tree8.check InwardFinite33to64Box8=true := by decide +kernel
theorem InwardFinite33to64Cert8 : InwardFinite33to64Box8.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree8 InwardFinite33to64Pass8

def InwardFinite33to64Box11 : InwardFiniteBox := ⟨33,36,16,576460752303423488,976,2048⟩
def InwardFinite33to64Tree11 : InwardFiniteTree := (.splitQ 229376 .leaf (.splitQ 285212672 .leaf (.splitQ 60129542144 .leaf .leaf)))
theorem InwardFinite33to64Pass11 : InwardFinite33to64Tree11.check InwardFinite33to64Box11=true := by decide +kernel
theorem InwardFinite33to64Cert11 : InwardFinite33to64Box11.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree11 InwardFinite33to64Pass11

def InwardFinite33to64Box13 : InwardFiniteBox := ⟨33,36,16,229376,2048,22016⟩
def InwardFinite33to64Tree13 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass13 : InwardFinite33to64Tree13.check InwardFinite33to64Box13=true := by decide +kernel
theorem InwardFinite33to64Cert13 : InwardFinite33to64Box13.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree13 InwardFinite33to64Pass13

def InwardFinite33to64Box15 : InwardFiniteBox := ⟨33,36,229376,285212672,2048,22016⟩
def InwardFinite33to64Tree15 : InwardFiniteTree := .leaf
theorem InwardFinite33to64Pass15 : InwardFinite33to64Tree15.check InwardFinite33to64Box15=true := by decide +kernel
theorem InwardFinite33to64Cert15 : InwardFinite33to64Box15.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree15 InwardFinite33to64Pass15

def InwardFinite33to64Box17 : InwardFiniteBox := ⟨33,36,285212672,60129542144,2048,22016⟩
def InwardFinite33to64Tree17 : InwardFiniteTree := (.splitA 6784 .leaf .leaf)
theorem InwardFinite33to64Pass17 : InwardFinite33to64Tree17.check InwardFinite33to64Box17=true := by decide +kernel
theorem InwardFinite33to64Cert17 : InwardFinite33to64Box17.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree17 InwardFinite33to64Pass17

def InwardFinite33to64Box19 : InwardFiniteBox := ⟨33,36,60129542144,3435973836800,2048,22016⟩
def InwardFinite33to64Tree19 : InwardFiniteTree := (.splitA 6784 .leaf .leaf)
theorem InwardFinite33to64Pass19 : InwardFinite33to64Tree19.check InwardFinite33to64Box19=true := by decide +kernel
theorem InwardFinite33to64Cert19 : InwardFinite33to64Box19.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree19 InwardFinite33to64Pass19

def InwardFinite33to64Box21 : InwardFiniteBox := ⟨33,36,3435973836800,576460752303423488,2048,3712⟩
def InwardFinite33to64Tree21 : InwardFiniteTree := (.splitQ 1407374883553280 .leaf (.splitN 34 (.splitQ 6473924464345088 .leaf (.splitQ 189151184349560832 (.splitQ 14636698788954112 .leaf .leaf) .leaf)) (.splitQ 6473924464345088 .leaf (.splitQ 19140298416324608 (.splitA 2880 .leaf .leaf) (.splitQ 252201579132747776 (.splitN 35 .leaf .leaf) .leaf)))))
theorem InwardFinite33to64Pass21 : InwardFinite33to64Tree21.check InwardFinite33to64Box21=true := by decide +kernel
theorem InwardFinite33to64Cert21 : InwardFinite33to64Box21.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree21 InwardFinite33to64Pass21

def InwardFinite33to64Box23 : InwardFiniteBox := ⟨33,36,3435973836800,29273397577908224,3712,22016⟩
def InwardFinite33to64Tree23 : InwardFiniteTree := (.splitA 8704 (.splitA 5888 (.splitQ 2955487255461888 .leaf (.splitA 4608 (.splitQ 15762598695796736 .leaf .leaf) (.splitQ 15762598695796736 .leaf .leaf))) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))) (.splitA 13824 (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf)) (.splitQ 2955487255461888 .leaf (.splitQ 15762598695796736 .leaf .leaf))))
theorem InwardFinite33to64Pass23 : InwardFinite33to64Tree23.check InwardFinite33to64Box23=true := by decide +kernel
theorem InwardFinite33to64Cert23 : InwardFinite33to64Box23.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree23 InwardFinite33to64Pass23

def InwardFinite33to64Box27 : InwardFiniteBox := ⟨33,34,29273397577908224,60798594969501696,3712,13824⟩
def InwardFinite33to64Tree27 : InwardFiniteTree := (.splitA 7168 (.splitA 5248 (.splitA 4736 .leaf .leaf) (.splitA 6144 .leaf .leaf)) (.splitA 9984 (.splitA 8064 .leaf .leaf) (.splitA 11776 .leaf .leaf)))
theorem InwardFinite33to64Pass27 : InwardFinite33to64Tree27.check InwardFinite33to64Box27=true := by decide +kernel
theorem InwardFinite33to64Cert27 : InwardFinite33to64Box27.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree27 InwardFinite33to64Pass27

def InwardFinite33to64Box30 : InwardFiniteBox := ⟨33,34,60798594969501696,324259173170675712,3712,5248⟩
def InwardFinite33to64Tree30 : InwardFiniteTree := (.splitQ 90071992547409920 .leaf .leaf)
theorem InwardFinite33to64Pass30 : InwardFinite33to64Tree30.check InwardFinite33to64Box30=true := by decide +kernel
theorem InwardFinite33to64Cert30 : InwardFinite33to64Box30.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree30 InwardFinite33to64Pass30

def InwardFinite33to64Box32 : InwardFiniteBox := ⟨33,34,60798594969501696,135107988821114880,5248,13824⟩
def InwardFinite33to64Tree32 : InwardFiniteTree := (.splitA 8064 (.splitA 6656 (.splitQ 90071992547409920 (.splitA 5888 .leaf .leaf) (.splitN 33 .leaf .leaf)) (.splitQ 90071992547409920 .leaf (.splitN 33 .leaf .leaf))) (.splitA 10752 (.splitQ 90071992547409920 (.splitA 9216 .leaf .leaf) (.splitA 9216 (.splitQ 112589990684262400 .leaf .leaf) (.splitQ 112589990684262400 .leaf .leaf))) (.splitQ 90071992547409920 .leaf (.splitQ 112589990684262400 .leaf (.splitA 12288 .leaf .leaf)))))
theorem InwardFinite33to64Pass32 : InwardFinite33to64Tree32.check InwardFinite33to64Box32=true := by decide +kernel
theorem InwardFinite33to64Cert32 : InwardFinite33to64Box32.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree32 InwardFinite33to64Pass32

def InwardFinite33to64Box34 : InwardFiniteBox := ⟨33,34,135107988821114880,324259173170675712,5248,10752⟩
def InwardFinite33to64Tree34 : InwardFiniteTree := (.splitN 33 (.splitA 6272 .leaf (.splitQ 171136785840078848 (.splitA 8960 (.splitA 7936 .leaf .leaf) .leaf) (.splitQ 198158383604301824 (.splitA 8960 .leaf .leaf) (.splitA 7040 .leaf (.splitQ 225179981368524800 (.splitA 9472 .leaf .leaf) (.splitA 9472 .leaf .leaf)))))) (.splitQ 171136785840078848 (.splitA 8448 (.splitA 6784 .leaf .leaf) (.splitA 9472 .leaf .leaf)) (.splitA 6272 .leaf (.splitQ 198158383604301824 (.splitA 8960 (.splitA 7936 .leaf .leaf) .leaf) (.splitA 7040 .leaf (.splitQ 225179981368524800 (.splitA 9472 .leaf .leaf) (.splitA 9472 .leaf (.splitQ 261208778387488768 .leaf .leaf))))))))
theorem InwardFinite33to64Pass34 : InwardFinite33to64Tree34.check InwardFinite33to64Box34=true := by decide +kernel
theorem InwardFinite33to64Cert34 : InwardFinite33to64Box34.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree34 InwardFinite33to64Pass34

def InwardFinite33to64Box35 : InwardFiniteBox := ⟨33,34,135107988821114880,324259173170675712,10752,13824⟩
def InwardFinite33to64Tree35 : InwardFiniteTree := (.splitQ 216172782113783808 (.splitQ 171136785840078848 (.splitA 12288 (.splitN 33 .leaf .leaf) (.splitQ 153122387330596864 .leaf .leaf)) (.splitN 33 (.splitA 12288 (.splitQ 198158383604301824 .leaf .leaf) (.splitQ 198158383604301824 .leaf .leaf)) (.splitA 12288 (.splitQ 198158383604301824 .leaf .leaf) (.splitQ 198158383604301824 .leaf .leaf)))) (.splitN 33 (.splitQ 261208778387488768 (.splitA 12288 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 243194379878006784 .leaf .leaf)) (.splitA 12288 .leaf (.splitQ 279223176896970752 .leaf .leaf))) (.splitQ 261208778387488768 (.splitA 12288 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 243194379878006784 .leaf .leaf)) (.splitA 12288 .leaf (.splitQ 288230376151711744 .leaf .leaf)))))
theorem InwardFinite33to64Pass35 : InwardFinite33to64Tree35.check InwardFinite33to64Box35=true := by decide +kernel
theorem InwardFinite33to64Cert35 : InwardFinite33to64Box35.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree35 InwardFinite33to64Pass35

def InwardFinite33to64Box36 : InwardFiniteBox := ⟨33,34,324259173170675712,576460752303423488,3712,13824⟩
def InwardFinite33to64Tree36 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass36 : InwardFinite33to64Tree36.check InwardFinite33to64Box36=true := by decide +kernel
theorem InwardFinite33to64Cert36 : InwardFinite33to64Box36.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree36 InwardFinite33to64Pass36

def InwardFinite33to64Box38 : InwardFiniteBox := ⟨33,34,29273397577908224,130604389193744384,13824,22016⟩
def InwardFinite33to64Tree38 : InwardFiniteTree := (.splitQ 90071992547409920 (.splitQ 65302194596872192 (.splitA 16384 .leaf (.splitQ 42784196460019712 .leaf .leaf)) (.splitA 16384 .leaf .leaf)) (.splitA 16384 .leaf (.splitA 18944 .leaf .leaf)))
theorem InwardFinite33to64Pass38 : InwardFinite33to64Tree38.check InwardFinite33to64Box38=true := by decide +kernel
theorem InwardFinite33to64Cert38 : InwardFinite33to64Box38.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree38 InwardFinite33to64Pass38

def InwardFinite33to64Box41 : InwardFiniteBox := ⟨33,34,130604389193744384,234187180623265792,13824,22016⟩
def InwardFinite33to64Tree41 : InwardFiniteTree := (.splitQ 198158383604301824 (.splitA 16384 (.splitQ 171136785840078848 (.splitQ 153122387330596864 .leaf .leaf) (.splitN 33 .leaf .leaf)) (.splitQ 171136785840078848 (.splitA 18944 (.splitQ 153122387330596864 .leaf .leaf) .leaf) (.splitA 18944 .leaf .leaf))) (.splitA 16384 (.splitN 33 (.splitQ 216172782113783808 .leaf .leaf) (.splitQ 216172782113783808 .leaf .leaf)) (.splitA 18944 (.splitN 33 (.splitQ 216172782113783808 .leaf .leaf) .leaf) (.splitQ 216172782113783808 .leaf (.splitN 33 .leaf .leaf)))))
theorem InwardFinite33to64Pass41 : InwardFinite33to64Tree41.check InwardFinite33to64Box41=true := by decide +kernel
theorem InwardFinite33to64Cert41 : InwardFinite33to64Box41.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree41 InwardFinite33to64Pass41

end SharpKL
