import SharpKLInwardFinite33to64Caps0
import SharpKLInwardFinite33to64Caps1
import SharpKLInwardFinite33to64Caps2
import SharpKLInwardFinite33to64Caps3
import SharpKLInwardFinite33to64Caps4
import SharpKLInwardFinite33to64Caps5
import SharpKLInwardFinite33to64Caps6
import SharpKLInwardFinite33to64Caps7
import SharpKLInwardFinite33to64Caps8
import SharpKLInwardFinite33to64Caps9
import SharpKLInwardFinite33to64Caps10
import SharpKLInwardFinite33to64Caps11
import SharpKLInwardFinite33to64Caps12
import SharpKLInwardFinite33to64Caps13
import SharpKLInwardFinite33to64Caps14
import SharpKLInwardFinite33to64Caps15
import SharpKLInwardFinite33to64Caps16
import SharpKLInwardFinite33to64Caps17
import SharpKLInwardFinite33to64Caps18

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem InwardFinite33to64Cert33 : (⟨33,34,135107988821114880,324259173170675712,5248,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,34,135107988821114880,324259173170675712,5248,13824⟩) (m:=10752) InwardFinite33to64Cert34 InwardFinite33to64Cert35

theorem InwardFinite33to64Cert31 : (⟨33,34,60798594969501696,324259173170675712,5248,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,34,60798594969501696,324259173170675712,5248,13824⟩) (m:=135107988821114880) InwardFinite33to64Cert32 InwardFinite33to64Cert33

theorem InwardFinite33to64Cert29 : (⟨33,34,60798594969501696,324259173170675712,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,34,60798594969501696,324259173170675712,3712,13824⟩) (m:=5248) InwardFinite33to64Cert30 InwardFinite33to64Cert31

theorem InwardFinite33to64Cert28 : (⟨33,34,60798594969501696,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,34,60798594969501696,576460752303423488,3712,13824⟩) (m:=324259173170675712) InwardFinite33to64Cert29 InwardFinite33to64Cert36

theorem InwardFinite33to64Cert26 : (⟨33,34,29273397577908224,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,34,29273397577908224,576460752303423488,3712,13824⟩) (m:=60798594969501696) InwardFinite33to64Cert27 InwardFinite33to64Cert28

theorem InwardFinite33to64Cert43 : (⟨33,34,234187180623265792,342273571680157696,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,34,234187180623265792,342273571680157696,13824,22016⟩) (m:=18944) InwardFinite33to64Cert44 InwardFinite33to64Cert45

theorem InwardFinite33to64Cert42 : (⟨33,34,234187180623265792,414331165718085632,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,34,234187180623265792,414331165718085632,13824,22016⟩) (m:=342273571680157696) InwardFinite33to64Cert43 InwardFinite33to64Cert46

theorem InwardFinite33to64Cert40 : (⟨33,34,130604389193744384,414331165718085632,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,34,130604389193744384,414331165718085632,13824,22016⟩) (m:=234187180623265792) InwardFinite33to64Cert41 InwardFinite33to64Cert42

theorem InwardFinite33to64Cert39 : (⟨33,34,130604389193744384,576460752303423488,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,34,130604389193744384,576460752303423488,13824,22016⟩) (m:=414331165718085632) InwardFinite33to64Cert40 InwardFinite33to64Cert47

theorem InwardFinite33to64Cert37 : (⟨33,34,29273397577908224,576460752303423488,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,34,29273397577908224,576460752303423488,13824,22016⟩) (m:=130604389193744384) InwardFinite33to64Cert38 InwardFinite33to64Cert39

theorem InwardFinite33to64Cert25 : (⟨33,34,29273397577908224,576460752303423488,3712,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,34,29273397577908224,576460752303423488,3712,22016⟩) (m:=13824) InwardFinite33to64Cert26 InwardFinite33to64Cert37

theorem InwardFinite33to64Cert58 : (⟨35,36,139611588448485376,396316767208603648,5248,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨35,36,139611588448485376,396316767208603648,5248,13824⟩) (m:=10752) InwardFinite33to64Cert59 InwardFinite33to64Cert60

theorem InwardFinite33to64Cert56 : (⟨35,36,108086391056891904,396316767208603648,5248,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,108086391056891904,396316767208603648,5248,13824⟩) (m:=139611588448485376) InwardFinite33to64Cert57 InwardFinite33to64Cert58

theorem InwardFinite33to64Cert55 : (⟨35,36,108086391056891904,576460752303423488,5248,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,108086391056891904,576460752303423488,5248,13824⟩) (m:=396316767208603648) InwardFinite33to64Cert56 InwardFinite33to64Cert61

theorem InwardFinite33to64Cert53 : (⟨35,36,60798594969501696,576460752303423488,5248,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,60798594969501696,576460752303423488,5248,13824⟩) (m:=108086391056891904) InwardFinite33to64Cert54 InwardFinite33to64Cert55

theorem InwardFinite33to64Cert51 : (⟨35,36,60798594969501696,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨35,36,60798594969501696,576460752303423488,3712,13824⟩) (m:=5248) InwardFinite33to64Cert52 InwardFinite33to64Cert53

theorem InwardFinite33to64Cert49 : (⟨35,36,29273397577908224,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,29273397577908224,576460752303423488,3712,13824⟩) (m:=60798594969501696) InwardFinite33to64Cert50 InwardFinite33to64Cert51

theorem InwardFinite33to64Cert68 : (⟨35,36,234187180623265792,342273571680157696,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,234187180623265792,342273571680157696,13824,22016⟩) (m:=288230376151711744) InwardFinite33to64Cert69 InwardFinite33to64Cert70

theorem InwardFinite33to64Cert67 : (⟨35,36,234187180623265792,414331165718085632,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,234187180623265792,414331165718085632,13824,22016⟩) (m:=342273571680157696) InwardFinite33to64Cert68 InwardFinite33to64Cert71

theorem InwardFinite33to64Cert65 : (⟨35,36,130604389193744384,414331165718085632,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,130604389193744384,414331165718085632,13824,22016⟩) (m:=234187180623265792) InwardFinite33to64Cert66 InwardFinite33to64Cert67

theorem InwardFinite33to64Cert64 : (⟨35,36,130604389193744384,576460752303423488,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,130604389193744384,576460752303423488,13824,22016⟩) (m:=414331165718085632) InwardFinite33to64Cert65 InwardFinite33to64Cert72

theorem InwardFinite33to64Cert62 : (⟨35,36,29273397577908224,576460752303423488,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨35,36,29273397577908224,576460752303423488,13824,22016⟩) (m:=130604389193744384) InwardFinite33to64Cert63 InwardFinite33to64Cert64

theorem InwardFinite33to64Cert48 : (⟨35,36,29273397577908224,576460752303423488,3712,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨35,36,29273397577908224,576460752303423488,3712,22016⟩) (m:=13824) InwardFinite33to64Cert49 InwardFinite33to64Cert62

theorem InwardFinite33to64Cert24 : (⟨33,36,29273397577908224,576460752303423488,3712,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨33,36,29273397577908224,576460752303423488,3712,22016⟩) (m:=34) InwardFinite33to64Cert25 InwardFinite33to64Cert48

theorem InwardFinite33to64Cert22 : (⟨33,36,3435973836800,576460752303423488,3712,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,3435973836800,576460752303423488,3712,22016⟩) (m:=29273397577908224) InwardFinite33to64Cert23 InwardFinite33to64Cert24

theorem InwardFinite33to64Cert20 : (⟨33,36,3435973836800,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,36,3435973836800,576460752303423488,2048,22016⟩) (m:=3712) InwardFinite33to64Cert21 InwardFinite33to64Cert22

theorem InwardFinite33to64Cert18 : (⟨33,36,60129542144,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,60129542144,576460752303423488,2048,22016⟩) (m:=3435973836800) InwardFinite33to64Cert19 InwardFinite33to64Cert20

theorem InwardFinite33to64Cert16 : (⟨33,36,285212672,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,285212672,576460752303423488,2048,22016⟩) (m:=60129542144) InwardFinite33to64Cert17 InwardFinite33to64Cert18

theorem InwardFinite33to64Cert14 : (⟨33,36,229376,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,229376,576460752303423488,2048,22016⟩) (m:=285212672) InwardFinite33to64Cert15 InwardFinite33to64Cert16

theorem InwardFinite33to64Cert12 : (⟨33,36,16,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,16,576460752303423488,2048,22016⟩) (m:=229376) InwardFinite33to64Cert13 InwardFinite33to64Cert14

theorem InwardFinite33to64Cert10 : (⟨33,36,16,576460752303423488,976,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,36,16,576460752303423488,976,22016⟩) (m:=2048) InwardFinite33to64Cert11 InwardFinite33to64Cert12

theorem InwardFinite33to64Cert99 : (⟨37,38,139611588448485376,396316767208603648,5248,10752⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,38,139611588448485376,396316767208603648,5248,10752⟩) (m:=180143985094819840) InwardFinite33to64Cert100 InwardFinite33to64Cert101

theorem InwardFinite33to64Cert97 : (⟨37,38,108086391056891904,396316767208603648,5248,10752⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,38,108086391056891904,396316767208603648,5248,10752⟩) (m:=139611588448485376) InwardFinite33to64Cert98 InwardFinite33to64Cert99

theorem InwardFinite33to64Cert96 : (⟨37,38,108086391056891904,396316767208603648,5248,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨37,38,108086391056891904,396316767208603648,5248,13824⟩) (m:=10752) InwardFinite33to64Cert97 InwardFinite33to64Cert102

theorem InwardFinite33to64Cert94 : (⟨37,38,108086391056891904,396316767208603648,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨37,38,108086391056891904,396316767208603648,3712,13824⟩) (m:=5248) InwardFinite33to64Cert95 InwardFinite33to64Cert96

theorem InwardFinite33to64Cert93 : (⟨37,38,108086391056891904,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,38,108086391056891904,576460752303423488,3712,13824⟩) (m:=396316767208603648) InwardFinite33to64Cert94 InwardFinite33to64Cert103

theorem InwardFinite33to64Cert91 : (⟨37,38,60798594969501696,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,38,60798594969501696,576460752303423488,3712,13824⟩) (m:=108086391056891904) InwardFinite33to64Cert92 InwardFinite33to64Cert93

theorem InwardFinite33to64Cert89 : (⟨37,38,29273397577908224,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,38,29273397577908224,576460752303423488,3712,13824⟩) (m:=60798594969501696) InwardFinite33to64Cert90 InwardFinite33to64Cert91

theorem InwardFinite33to64Cert114 : (⟨39,40,139611588448485376,396316767208603648,4736,9984⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨39,40,139611588448485376,396316767208603648,4736,9984⟩) (m:=180143985094819840) InwardFinite33to64Cert115 InwardFinite33to64Cert116

theorem InwardFinite33to64Cert112 : (⟨39,40,108086391056891904,396316767208603648,4736,9984⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨39,40,108086391056891904,396316767208603648,4736,9984⟩) (m:=139611588448485376) InwardFinite33to64Cert113 InwardFinite33to64Cert114

theorem InwardFinite33to64Cert110 : (⟨39,40,108086391056891904,396316767208603648,3712,9984⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨39,40,108086391056891904,396316767208603648,3712,9984⟩) (m:=4736) InwardFinite33to64Cert111 InwardFinite33to64Cert112

theorem InwardFinite33to64Cert119 : (⟨39,40,207165582859042816,396316767208603648,9984,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨39,40,207165582859042816,396316767208603648,9984,13824⟩) (m:=270215977642229760) InwardFinite33to64Cert120 InwardFinite33to64Cert121

theorem InwardFinite33to64Cert117 : (⟨39,40,108086391056891904,396316767208603648,9984,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨39,40,108086391056891904,396316767208603648,9984,13824⟩) (m:=207165582859042816) InwardFinite33to64Cert118 InwardFinite33to64Cert119

theorem InwardFinite33to64Cert109 : (⟨39,40,108086391056891904,396316767208603648,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨39,40,108086391056891904,396316767208603648,3712,13824⟩) (m:=9984) InwardFinite33to64Cert110 InwardFinite33to64Cert117

theorem InwardFinite33to64Cert108 : (⟨39,40,108086391056891904,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨39,40,108086391056891904,576460752303423488,3712,13824⟩) (m:=396316767208603648) InwardFinite33to64Cert109 InwardFinite33to64Cert122

theorem InwardFinite33to64Cert106 : (⟨39,40,60798594969501696,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨39,40,60798594969501696,576460752303423488,3712,13824⟩) (m:=108086391056891904) InwardFinite33to64Cert107 InwardFinite33to64Cert108

theorem InwardFinite33to64Cert104 : (⟨39,40,29273397577908224,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨39,40,29273397577908224,576460752303423488,3712,13824⟩) (m:=60798594969501696) InwardFinite33to64Cert105 InwardFinite33to64Cert106

theorem InwardFinite33to64Cert88 : (⟨37,40,29273397577908224,576460752303423488,3712,13824⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨37,40,29273397577908224,576460752303423488,3712,13824⟩) (m:=38) InwardFinite33to64Cert89 InwardFinite33to64Cert104

theorem InwardFinite33to64Cert126 : (⟨37,40,130604389193744384,270215977642229760,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,130604389193744384,270215977642229760,13824,22016⟩) (m:=225179981368524800) InwardFinite33to64Cert127 InwardFinite33to64Cert128

theorem InwardFinite33to64Cert132 : (⟨37,38,270215977642229760,360287970189639680,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨37,38,270215977642229760,360287970189639680,13824,22016⟩) (m:=18944) InwardFinite33to64Cert133 InwardFinite33to64Cert134

theorem InwardFinite33to64Cert131 : (⟨37,38,270215977642229760,414331165718085632,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,38,270215977642229760,414331165718085632,13824,22016⟩) (m:=360287970189639680) InwardFinite33to64Cert132 InwardFinite33to64Cert135

theorem InwardFinite33to64Cert136 : (⟨39,40,270215977642229760,414331165718085632,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨39,40,270215977642229760,414331165718085632,13824,22016⟩) (m:=324259173170675712) InwardFinite33to64Cert137 InwardFinite33to64Cert138

theorem InwardFinite33to64Cert130 : (⟨37,40,270215977642229760,414331165718085632,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨37,40,270215977642229760,414331165718085632,13824,22016⟩) (m:=38) InwardFinite33to64Cert131 InwardFinite33to64Cert136

theorem InwardFinite33to64Cert129 : (⟨37,40,270215977642229760,576460752303423488,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,270215977642229760,576460752303423488,13824,22016⟩) (m:=414331165718085632) InwardFinite33to64Cert130 InwardFinite33to64Cert139

theorem InwardFinite33to64Cert125 : (⟨37,40,130604389193744384,576460752303423488,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,130604389193744384,576460752303423488,13824,22016⟩) (m:=270215977642229760) InwardFinite33to64Cert126 InwardFinite33to64Cert129

theorem InwardFinite33to64Cert123 : (⟨37,40,29273397577908224,576460752303423488,13824,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,29273397577908224,576460752303423488,13824,22016⟩) (m:=130604389193744384) InwardFinite33to64Cert124 InwardFinite33to64Cert125

theorem InwardFinite33to64Cert87 : (⟨37,40,29273397577908224,576460752303423488,3712,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨37,40,29273397577908224,576460752303423488,3712,22016⟩) (m:=13824) InwardFinite33to64Cert88 InwardFinite33to64Cert123

theorem InwardFinite33to64Cert85 : (⟨37,40,3435973836800,576460752303423488,3712,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,3435973836800,576460752303423488,3712,22016⟩) (m:=29273397577908224) InwardFinite33to64Cert86 InwardFinite33to64Cert87

theorem InwardFinite33to64Cert83 : (⟨37,40,3435973836800,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨37,40,3435973836800,576460752303423488,2048,22016⟩) (m:=3712) InwardFinite33to64Cert84 InwardFinite33to64Cert85

theorem InwardFinite33to64Cert81 : (⟨37,40,60129542144,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,60129542144,576460752303423488,2048,22016⟩) (m:=3435973836800) InwardFinite33to64Cert82 InwardFinite33to64Cert83

theorem InwardFinite33to64Cert79 : (⟨37,40,285212672,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,285212672,576460752303423488,2048,22016⟩) (m:=60129542144) InwardFinite33to64Cert80 InwardFinite33to64Cert81

theorem InwardFinite33to64Cert77 : (⟨37,40,229376,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,229376,576460752303423488,2048,22016⟩) (m:=285212672) InwardFinite33to64Cert78 InwardFinite33to64Cert79

theorem InwardFinite33to64Cert75 : (⟨37,40,16,576460752303423488,2048,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨37,40,16,576460752303423488,2048,22016⟩) (m:=229376) InwardFinite33to64Cert76 InwardFinite33to64Cert77

theorem InwardFinite33to64Cert73 : (⟨37,40,16,576460752303423488,976,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨37,40,16,576460752303423488,976,22016⟩) (m:=2048) InwardFinite33to64Cert74 InwardFinite33to64Cert75

theorem InwardFinite33to64Cert9 : (⟨33,40,16,576460752303423488,976,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨33,40,16,576460752303423488,976,22016⟩) (m:=36) InwardFinite33to64Cert10 InwardFinite33to64Cert73

theorem InwardFinite33to64Cert7 : (⟨33,40,16,576460752303423488,368,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,40,16,576460752303423488,368,22016⟩) (m:=976) InwardFinite33to64Cert8 InwardFinite33to64Cert9

theorem InwardFinite33to64Cert5 : (⟨33,40,16,576460752303423488,94,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,40,16,576460752303423488,94,22016⟩) (m:=368) InwardFinite33to64Cert6 InwardFinite33to64Cert7

theorem InwardFinite33to64Cert152 : (⟨33,40,99079191802150912,216172782113783808,22016,54272⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,40,99079191802150912,216172782113783808,22016,54272⟩) (m:=32768) InwardFinite33to64Cert153 InwardFinite33to64Cert154

theorem InwardFinite33to64Cert150 : (⟨33,40,10696049115004928,216172782113783808,22016,54272⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,40,10696049115004928,216172782113783808,22016,54272⟩) (m:=99079191802150912) InwardFinite33to64Cert151 InwardFinite33to64Cert152

theorem InwardFinite33to64Cert157 : (⟨33,40,99079191802150912,216172782113783808,54272,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,40,99079191802150912,216172782113783808,54272,131072⟩) (m:=171136785840078848) InwardFinite33to64Cert158 InwardFinite33to64Cert159

theorem InwardFinite33to64Cert155 : (⟨33,40,10696049115004928,216172782113783808,54272,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,40,10696049115004928,216172782113783808,54272,131072⟩) (m:=99079191802150912) InwardFinite33to64Cert156 InwardFinite33to64Cert157

theorem InwardFinite33to64Cert149 : (⟨33,40,10696049115004928,216172782113783808,22016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,40,10696049115004928,216172782113783808,22016,131072⟩) (m:=54272) InwardFinite33to64Cert150 InwardFinite33to64Cert155

theorem InwardFinite33to64Cert165 : (⟨33,36,216172782113783808,306244774661193728,22016,32768⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,216172782113783808,306244774661193728,22016,32768⟩) (m:=270215977642229760) InwardFinite33to64Cert166 InwardFinite33to64Cert167

theorem InwardFinite33to64Cert164 : (⟨33,36,216172782113783808,360287970189639680,22016,32768⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,216172782113783808,360287970189639680,22016,32768⟩) (m:=306244774661193728) InwardFinite33to64Cert165 InwardFinite33to64Cert168

theorem InwardFinite33to64Cert169 : (⟨33,36,216172782113783808,360287970189639680,32768,54272⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,216172782113783808,360287970189639680,32768,54272⟩) (m:=306244774661193728) InwardFinite33to64Cert170 InwardFinite33to64Cert171

theorem InwardFinite33to64Cert163 : (⟨33,36,216172782113783808,360287970189639680,22016,54272⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,36,216172782113783808,360287970189639680,22016,54272⟩) (m:=32768) InwardFinite33to64Cert164 InwardFinite33to64Cert169

theorem InwardFinite33to64Cert173 : (⟨33,36,216172782113783808,306244774661193728,54272,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,36,216172782113783808,306244774661193728,54272,131072⟩) (m:=86016) InwardFinite33to64Cert174 InwardFinite33to64Cert175

theorem InwardFinite33to64Cert172 : (⟨33,36,216172782113783808,360287970189639680,54272,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,216172782113783808,360287970189639680,54272,131072⟩) (m:=306244774661193728) InwardFinite33to64Cert173 InwardFinite33to64Cert176

theorem InwardFinite33to64Cert162 : (⟨33,36,216172782113783808,360287970189639680,22016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨33,36,216172782113783808,360287970189639680,22016,131072⟩) (m:=54272) InwardFinite33to64Cert163 InwardFinite33to64Cert172

theorem InwardFinite33to64Cert161 : (⟨33,36,216172782113783808,576460752303423488,22016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨33,36,216172782113783808,576460752303423488,22016,131072⟩) (m:=360287970189639680) InwardFinite33to64Cert162 InwardFinite33to64Cert177

end SharpKL
