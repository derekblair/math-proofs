import SharpKLInwardFinite65to128Caps0
import SharpKLInwardFinite65to128Caps1
import SharpKLInwardFinite65to128Caps2
import SharpKLInwardFinite65to128Caps3
import SharpKLInwardFinite65to128Caps4
import SharpKLInwardFinite65to128Caps5
import SharpKLInwardFinite65to128Caps6
import SharpKLInwardFinite65to128Caps7
import SharpKLInwardFinite65to128Caps8
import SharpKLInwardFinite65to128Caps9
import SharpKLInwardFinite65to128Caps10
import SharpKLInwardFinite65to128Caps11
import SharpKLInwardFinite65to128Caps12
import SharpKLInwardFinite65to128Caps13
import SharpKLInwardFinite65to128Caps14
import SharpKLInwardFinite65to128Caps15
import SharpKLInwardFinite65to128Caps16
import SharpKLInwardFinite65to128Caps17
import SharpKLInwardFinite65to128Caps18
import SharpKLInwardFinite65to128Caps19
import SharpKLInwardFinite65to128Caps20
import SharpKLInwardFinite65to128Caps21
import SharpKLInwardFinite65to128Caps22
import SharpKLInwardFinite65to128Caps23
import SharpKLInwardFinite65to128Caps24
import SharpKLInwardFinite65to128Caps25

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem InwardFinite65to128Cert28 : (⟨65,68,56294995342131200,252201579132747776,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,68,56294995342131200,252201579132747776,3200,12032⟩) (m:=6144) InwardFinite65to128Cert29 InwardFinite65to128Cert30

theorem InwardFinite65to128Cert37 : (⟨65,66,324259173170675712,612489549322387456,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,66,324259173170675712,612489549322387456,3200,8064⟩) (m:=6528) InwardFinite65to128Cert38 InwardFinite65to128Cert39

theorem InwardFinite65to128Cert36 : (⟨65,66,324259173170675712,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,66,324259173170675712,828662331436171264,3200,8064⟩) (m:=612489549322387456) InwardFinite65to128Cert37 InwardFinite65to128Cert40

theorem InwardFinite65to128Cert34 : (⟨65,66,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,66,252201579132747776,828662331436171264,3200,8064⟩) (m:=324259173170675712) InwardFinite65to128Cert35 InwardFinite65to128Cert36

theorem InwardFinite65to128Cert43 : (⟨67,68,324259173170675712,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨67,68,324259173170675712,828662331436171264,3200,8064⟩) (m:=6528) InwardFinite65to128Cert44 InwardFinite65to128Cert45

theorem InwardFinite65to128Cert41 : (⟨67,68,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨67,68,252201579132747776,828662331436171264,3200,8064⟩) (m:=324259173170675712) InwardFinite65to128Cert42 InwardFinite65to128Cert43

theorem InwardFinite65to128Cert33 : (⟨65,68,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨65,68,252201579132747776,828662331436171264,3200,8064⟩) (m:=66) InwardFinite65to128Cert34 InwardFinite65to128Cert41

theorem InwardFinite65to128Cert49 : (⟨65,68,450359962737049600,684547143360315392,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨65,68,450359962737049600,684547143360315392,8064,12032⟩) (m:=66) InwardFinite65to128Cert50 InwardFinite65to128Cert51

theorem InwardFinite65to128Cert48 : (⟨65,68,450359962737049600,828662331436171264,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,68,450359962737049600,828662331436171264,8064,12032⟩) (m:=684547143360315392) InwardFinite65to128Cert49 InwardFinite65to128Cert52

theorem InwardFinite65to128Cert46 : (⟨65,68,252201579132747776,828662331436171264,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,68,252201579132747776,828662331436171264,8064,12032⟩) (m:=450359962737049600) InwardFinite65to128Cert47 InwardFinite65to128Cert48

theorem InwardFinite65to128Cert32 : (⟨65,68,252201579132747776,828662331436171264,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,68,252201579132747776,828662331436171264,3200,12032⟩) (m:=8064) InwardFinite65to128Cert33 InwardFinite65to128Cert46

theorem InwardFinite65to128Cert31 : (⟨65,68,252201579132747776,1152921504606846976,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,68,252201579132747776,1152921504606846976,3200,12032⟩) (m:=828662331436171264) InwardFinite65to128Cert32 InwardFinite65to128Cert53

theorem InwardFinite65to128Cert27 : (⟨65,68,56294995342131200,1152921504606846976,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,68,56294995342131200,1152921504606846976,3200,12032⟩) (m:=252201579132747776) InwardFinite65to128Cert28 InwardFinite65to128Cert31

theorem InwardFinite65to128Cert25 : (⟨65,68,56294995342131200,1152921504606846976,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,68,56294995342131200,1152921504606846976,1984,12032⟩) (m:=3200) InwardFinite65to128Cert26 InwardFinite65to128Cert27

theorem InwardFinite65to128Cert23 : (⟨65,68,5497558138880,1152921504606846976,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,68,5497558138880,1152921504606846976,1984,12032⟩) (m:=56294995342131200) InwardFinite65to128Cert24 InwardFinite65to128Cert25

theorem InwardFinite65to128Cert21 : (⟨65,68,5497558138880,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,68,5497558138880,1152921504606846976,1152,12032⟩) (m:=1984) InwardFinite65to128Cert22 InwardFinite65to128Cert23

theorem InwardFinite65to128Cert67 : (⟨69,70,324259173170675712,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨69,70,324259173170675712,828662331436171264,3200,8064⟩) (m:=6528) InwardFinite65to128Cert68 InwardFinite65to128Cert69

theorem InwardFinite65to128Cert65 : (⟨69,70,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨69,70,252201579132747776,828662331436171264,3200,8064⟩) (m:=324259173170675712) InwardFinite65to128Cert66 InwardFinite65to128Cert67

theorem InwardFinite65to128Cert75 : (⟨71,72,414331165718085632,684547143360315392,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨71,72,414331165718085632,684547143360315392,3200,8064⟩) (m:=6528) InwardFinite65to128Cert76 InwardFinite65to128Cert77

theorem InwardFinite65to128Cert74 : (⟨71,72,414331165718085632,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨71,72,414331165718085632,828662331436171264,3200,8064⟩) (m:=684547143360315392) InwardFinite65to128Cert75 InwardFinite65to128Cert78

theorem InwardFinite65to128Cert72 : (⟨71,72,324259173170675712,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨71,72,324259173170675712,828662331436171264,3200,8064⟩) (m:=414331165718085632) InwardFinite65to128Cert73 InwardFinite65to128Cert74

theorem InwardFinite65to128Cert70 : (⟨71,72,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨71,72,252201579132747776,828662331436171264,3200,8064⟩) (m:=324259173170675712) InwardFinite65to128Cert71 InwardFinite65to128Cert72

theorem InwardFinite65to128Cert64 : (⟨69,72,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨69,72,252201579132747776,828662331436171264,3200,8064⟩) (m:=70) InwardFinite65to128Cert65 InwardFinite65to128Cert70

theorem InwardFinite65to128Cert82 : (⟨69,72,450359962737049600,684547143360315392,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨69,72,450359962737049600,684547143360315392,8064,12032⟩) (m:=576460752303423488) InwardFinite65to128Cert83 InwardFinite65to128Cert84

theorem InwardFinite65to128Cert81 : (⟨69,72,450359962737049600,828662331436171264,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨69,72,450359962737049600,828662331436171264,8064,12032⟩) (m:=684547143360315392) InwardFinite65to128Cert82 InwardFinite65to128Cert85

theorem InwardFinite65to128Cert79 : (⟨69,72,252201579132747776,828662331436171264,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨69,72,252201579132747776,828662331436171264,8064,12032⟩) (m:=450359962737049600) InwardFinite65to128Cert80 InwardFinite65to128Cert81

theorem InwardFinite65to128Cert63 : (⟨69,72,252201579132747776,828662331436171264,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨69,72,252201579132747776,828662331436171264,3200,12032⟩) (m:=8064) InwardFinite65to128Cert64 InwardFinite65to128Cert79

theorem InwardFinite65to128Cert62 : (⟨69,72,252201579132747776,1152921504606846976,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨69,72,252201579132747776,1152921504606846976,3200,12032⟩) (m:=828662331436171264) InwardFinite65to128Cert63 InwardFinite65to128Cert86

theorem InwardFinite65to128Cert60 : (⟨69,72,56294995342131200,1152921504606846976,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨69,72,56294995342131200,1152921504606846976,3200,12032⟩) (m:=252201579132747776) InwardFinite65to128Cert61 InwardFinite65to128Cert62

theorem InwardFinite65to128Cert58 : (⟨69,72,56294995342131200,1152921504606846976,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨69,72,56294995342131200,1152921504606846976,1984,12032⟩) (m:=3200) InwardFinite65to128Cert59 InwardFinite65to128Cert60

theorem InwardFinite65to128Cert56 : (⟨69,72,5497558138880,1152921504606846976,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨69,72,5497558138880,1152921504606846976,1984,12032⟩) (m:=56294995342131200) InwardFinite65to128Cert57 InwardFinite65to128Cert58

theorem InwardFinite65to128Cert54 : (⟨69,72,5497558138880,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨69,72,5497558138880,1152921504606846976,1152,12032⟩) (m:=1984) InwardFinite65to128Cert55 InwardFinite65to128Cert56

theorem InwardFinite65to128Cert20 : (⟨65,72,5497558138880,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨65,72,5497558138880,1152921504606846976,1152,12032⟩) (m:=68) InwardFinite65to128Cert21 InwardFinite65to128Cert54

theorem InwardFinite65to128Cert18 : (⟨65,72,94489280512,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,72,94489280512,1152921504606846976,1152,12032⟩) (m:=5497558138880) InwardFinite65to128Cert19 InwardFinite65to128Cert20

theorem InwardFinite65to128Cert16 : (⟨65,72,402653184,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,72,402653184,1152921504606846976,1152,12032⟩) (m:=94489280512) InwardFinite65to128Cert17 InwardFinite65to128Cert18

theorem InwardFinite65to128Cert14 : (⟨65,72,262144,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,72,262144,1152921504606846976,1152,12032⟩) (m:=402653184) InwardFinite65to128Cert15 InwardFinite65to128Cert16

theorem InwardFinite65to128Cert12 : (⟨65,72,16,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨65,72,16,1152921504606846976,1152,12032⟩) (m:=262144) InwardFinite65to128Cert13 InwardFinite65to128Cert14

theorem InwardFinite65to128Cert10 : (⟨65,72,16,1152921504606846976,528,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,72,16,1152921504606846976,528,12032⟩) (m:=1152) InwardFinite65to128Cert11 InwardFinite65to128Cert12

theorem InwardFinite65to128Cert8 : (⟨65,72,16,1152921504606846976,200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,72,16,1152921504606846976,200,12032⟩) (m:=528) InwardFinite65to128Cert9 InwardFinite65to128Cert10

theorem InwardFinite65to128Cert6 : (⟨65,72,16,1152921504606846976,51,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,72,16,1152921504606846976,51,12032⟩) (m:=200) InwardFinite65to128Cert7 InwardFinite65to128Cert8

theorem InwardFinite65to128Cert4 : (⟨65,72,16,1152921504606846976,0,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨65,72,16,1152921504606846976,0,12032⟩) (m:=51) InwardFinite65to128Cert5 InwardFinite65to128Cert6

theorem InwardFinite65to128Cert120 : (⟨73,74,414331165718085632,684547143360315392,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨73,74,414331165718085632,684547143360315392,3200,8064⟩) (m:=6528) InwardFinite65to128Cert121 InwardFinite65to128Cert122

theorem InwardFinite65to128Cert119 : (⟨73,74,414331165718085632,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,74,414331165718085632,828662331436171264,3200,8064⟩) (m:=684547143360315392) InwardFinite65to128Cert120 InwardFinite65to128Cert123

theorem InwardFinite65to128Cert117 : (⟨73,74,324259173170675712,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,74,324259173170675712,828662331436171264,3200,8064⟩) (m:=414331165718085632) InwardFinite65to128Cert118 InwardFinite65to128Cert119

theorem InwardFinite65to128Cert115 : (⟨73,74,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,74,252201579132747776,828662331436171264,3200,8064⟩) (m:=324259173170675712) InwardFinite65to128Cert116 InwardFinite65to128Cert117

theorem InwardFinite65to128Cert126 : (⟨75,76,450359962737049600,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨75,76,450359962737049600,828662331436171264,3200,8064⟩) (m:=6528) InwardFinite65to128Cert127 InwardFinite65to128Cert128

theorem InwardFinite65to128Cert124 : (⟨75,76,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨75,76,252201579132747776,828662331436171264,3200,8064⟩) (m:=450359962737049600) InwardFinite65to128Cert125 InwardFinite65to128Cert126

theorem InwardFinite65to128Cert114 : (⟨73,76,252201579132747776,828662331436171264,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨73,76,252201579132747776,828662331436171264,3200,8064⟩) (m:=74) InwardFinite65to128Cert115 InwardFinite65to128Cert124

theorem InwardFinite65to128Cert132 : (⟨73,76,576460752303423488,756604737398243328,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨73,76,576460752303423488,756604737398243328,8064,12032⟩) (m:=74) InwardFinite65to128Cert133 InwardFinite65to128Cert134

theorem InwardFinite65to128Cert131 : (⟨73,76,576460752303423488,828662331436171264,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,76,576460752303423488,828662331436171264,8064,12032⟩) (m:=756604737398243328) InwardFinite65to128Cert132 InwardFinite65to128Cert135

theorem InwardFinite65to128Cert129 : (⟨73,76,252201579132747776,828662331436171264,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,76,252201579132747776,828662331436171264,8064,12032⟩) (m:=576460752303423488) InwardFinite65to128Cert130 InwardFinite65to128Cert131

theorem InwardFinite65to128Cert113 : (⟨73,76,252201579132747776,828662331436171264,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨73,76,252201579132747776,828662331436171264,3200,12032⟩) (m:=8064) InwardFinite65to128Cert114 InwardFinite65to128Cert129

theorem InwardFinite65to128Cert112 : (⟨73,76,252201579132747776,1152921504606846976,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,76,252201579132747776,1152921504606846976,3200,12032⟩) (m:=828662331436171264) InwardFinite65to128Cert113 InwardFinite65to128Cert136

theorem InwardFinite65to128Cert110 : (⟨73,76,56294995342131200,1152921504606846976,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,76,56294995342131200,1152921504606846976,3200,12032⟩) (m:=252201579132747776) InwardFinite65to128Cert111 InwardFinite65to128Cert112

theorem InwardFinite65to128Cert108 : (⟨73,76,56294995342131200,1152921504606846976,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨73,76,56294995342131200,1152921504606846976,1984,12032⟩) (m:=3200) InwardFinite65to128Cert109 InwardFinite65to128Cert110

theorem InwardFinite65to128Cert106 : (⟨73,76,56294995342131200,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨73,76,56294995342131200,1152921504606846976,1152,12032⟩) (m:=1984) InwardFinite65to128Cert107 InwardFinite65to128Cert108

theorem InwardFinite65to128Cert148 : (⟨77,78,450359962737049600,828662331436171264,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨77,78,450359962737049600,828662331436171264,2880,7424⟩) (m:=5888) InwardFinite65to128Cert149 InwardFinite65to128Cert150

theorem InwardFinite65to128Cert146 : (⟨77,78,252201579132747776,828662331436171264,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨77,78,252201579132747776,828662331436171264,2880,7424⟩) (m:=450359962737049600) InwardFinite65to128Cert147 InwardFinite65to128Cert148

theorem InwardFinite65to128Cert144 : (⟨77,78,252201579132747776,828662331436171264,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨77,78,252201579132747776,828662331436171264,1984,7424⟩) (m:=2880) InwardFinite65to128Cert145 InwardFinite65to128Cert146

theorem InwardFinite65to128Cert154 : (⟨79,80,252201579132747776,828662331436171264,2624,5504⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨79,80,252201579132747776,828662331436171264,2624,5504⟩) (m:=324259173170675712) InwardFinite65to128Cert155 InwardFinite65to128Cert156

theorem InwardFinite65to128Cert152 : (⟨79,80,252201579132747776,828662331436171264,1984,5504⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨79,80,252201579132747776,828662331436171264,1984,5504⟩) (m:=2624) InwardFinite65to128Cert153 InwardFinite65to128Cert154

theorem InwardFinite65to128Cert151 : (⟨79,80,252201579132747776,828662331436171264,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨79,80,252201579132747776,828662331436171264,1984,7424⟩) (m:=5504) InwardFinite65to128Cert152 InwardFinite65to128Cert157

theorem InwardFinite65to128Cert143 : (⟨77,80,252201579132747776,828662331436171264,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨77,80,252201579132747776,828662331436171264,1984,7424⟩) (m:=78) InwardFinite65to128Cert144 InwardFinite65to128Cert151

theorem InwardFinite65to128Cert161 : (⟨77,80,576460752303423488,756604737398243328,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨77,80,576460752303423488,756604737398243328,7424,12032⟩) (m:=9216) InwardFinite65to128Cert162 InwardFinite65to128Cert163

theorem InwardFinite65to128Cert160 : (⟨77,80,576460752303423488,828662331436171264,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨77,80,576460752303423488,828662331436171264,7424,12032⟩) (m:=756604737398243328) InwardFinite65to128Cert161 InwardFinite65to128Cert164

theorem InwardFinite65to128Cert158 : (⟨77,80,252201579132747776,828662331436171264,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨77,80,252201579132747776,828662331436171264,7424,12032⟩) (m:=576460752303423488) InwardFinite65to128Cert159 InwardFinite65to128Cert160

theorem InwardFinite65to128Cert142 : (⟨77,80,252201579132747776,828662331436171264,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨77,80,252201579132747776,828662331436171264,1984,12032⟩) (m:=7424) InwardFinite65to128Cert143 InwardFinite65to128Cert158

theorem InwardFinite65to128Cert141 : (⟨77,80,252201579132747776,1152921504606846976,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨77,80,252201579132747776,1152921504606846976,1984,12032⟩) (m:=828662331436171264) InwardFinite65to128Cert142 InwardFinite65to128Cert165

theorem InwardFinite65to128Cert139 : (⟨77,80,56294995342131200,1152921504606846976,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨77,80,56294995342131200,1152921504606846976,1984,12032⟩) (m:=252201579132747776) InwardFinite65to128Cert140 InwardFinite65to128Cert141

theorem InwardFinite65to128Cert137 : (⟨77,80,56294995342131200,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨77,80,56294995342131200,1152921504606846976,1152,12032⟩) (m:=1984) InwardFinite65to128Cert138 InwardFinite65to128Cert139

theorem InwardFinite65to128Cert105 : (⟨73,80,56294995342131200,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨73,80,56294995342131200,1152921504606846976,1152,12032⟩) (m:=76) InwardFinite65to128Cert106 InwardFinite65to128Cert137

theorem InwardFinite65to128Cert103 : (⟨73,80,5497558138880,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,80,5497558138880,1152921504606846976,1152,12032⟩) (m:=56294995342131200) InwardFinite65to128Cert104 InwardFinite65to128Cert105

theorem InwardFinite65to128Cert101 : (⟨73,80,94489280512,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,80,94489280512,1152921504606846976,1152,12032⟩) (m:=5497558138880) InwardFinite65to128Cert102 InwardFinite65to128Cert103

theorem InwardFinite65to128Cert99 : (⟨73,80,402653184,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,80,402653184,1152921504606846976,1152,12032⟩) (m:=94489280512) InwardFinite65to128Cert100 InwardFinite65to128Cert101

theorem InwardFinite65to128Cert97 : (⟨73,80,262144,1152921504606846976,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,80,262144,1152921504606846976,1152,12032⟩) (m:=402653184) InwardFinite65to128Cert98 InwardFinite65to128Cert99

theorem InwardFinite65to128Cert95 : (⟨73,80,262144,1152921504606846976,528,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨73,80,262144,1152921504606846976,528,12032⟩) (m:=1152) InwardFinite65to128Cert96 InwardFinite65to128Cert97

theorem InwardFinite65to128Cert93 : (⟨73,80,16,1152921504606846976,528,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨73,80,16,1152921504606846976,528,12032⟩) (m:=262144) InwardFinite65to128Cert94 InwardFinite65to128Cert95

theorem InwardFinite65to128Cert91 : (⟨73,80,16,1152921504606846976,200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨73,80,16,1152921504606846976,200,12032⟩) (m:=528) InwardFinite65to128Cert92 InwardFinite65to128Cert93

theorem InwardFinite65to128Cert89 : (⟨73,80,16,1152921504606846976,51,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨73,80,16,1152921504606846976,51,12032⟩) (m:=200) InwardFinite65to128Cert90 InwardFinite65to128Cert91

theorem InwardFinite65to128Cert87 : (⟨73,80,16,1152921504606846976,0,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨73,80,16,1152921504606846976,0,12032⟩) (m:=51) InwardFinite65to128Cert88 InwardFinite65to128Cert89

end SharpKL
