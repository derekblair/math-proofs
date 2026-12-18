import SharpKLInwardFinite257to384Caps0
import SharpKLInwardFinite257to384Caps1
import SharpKLInwardFinite257to384Caps2
import SharpKLInwardFinite257to384Caps3
import SharpKLInwardFinite257to384Caps4
import SharpKLInwardFinite257to384Caps5
import SharpKLInwardFinite257to384Caps6
import SharpKLInwardFinite257to384Caps7
import SharpKLInwardFinite257to384Caps8
import SharpKLInwardFinite257to384Caps9
import SharpKLInwardFinite257to384Caps10
import SharpKLInwardFinite257to384Caps11
import SharpKLInwardFinite257to384Caps12
import SharpKLInwardFinite257to384Caps13
import SharpKLInwardFinite257to384Caps14
import SharpKLInwardFinite257to384Caps15
import SharpKLInwardFinite257to384Caps16
import SharpKLInwardFinite257to384Caps17
import SharpKLInwardFinite257to384Caps18
import SharpKLInwardFinite257to384Caps19
import SharpKLInwardFinite257to384Caps20
import SharpKLInwardFinite257to384Caps21
import SharpKLInwardFinite257to384Caps22
import SharpKLInwardFinite257to384Caps23
import SharpKLInwardFinite257to384Caps24
import SharpKLInwardFinite257to384Caps25
import SharpKLInwardFinite257to384Caps26
import SharpKLInwardFinite257to384Caps27
import SharpKLInwardFinite257to384Caps28
import SharpKLInwardFinite257to384Caps29
import SharpKLInwardFinite257to384Caps30
import SharpKLInwardFinite257to384Caps31
import SharpKLInwardFinite257to384Caps32
import SharpKLInwardFinite257to384Caps33
import SharpKLInwardFinite257to384Caps34

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem InwardFinite257to384Cert32 : (⟨257,260,1125899906842624000,2585066186110664704,720,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨257,260,1125899906842624000,2585066186110664704,720,1888⟩) (m:=1504) InwardFinite257to384Cert33 InwardFinite257to384Cert34

theorem InwardFinite257to384Cert30 : (⟨257,260,639511147086610432,2585066186110664704,720,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨257,260,639511147086610432,2585066186110664704,720,1888⟩) (m:=1125899906842624000) InwardFinite257to384Cert31 InwardFinite257to384Cert32

theorem InwardFinite257to384Cert28 : (⟨257,260,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨257,260,639511147086610432,2585066186110664704,496,1888⟩) (m:=720) InwardFinite257to384Cert29 InwardFinite257to384Cert30

theorem InwardFinite257to384Cert39 : (⟨261,264,1125899906842624000,2585066186110664704,720,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨261,264,1125899906842624000,2585066186110664704,720,1888⟩) (m:=1504) InwardFinite257to384Cert40 InwardFinite257to384Cert41

theorem InwardFinite257to384Cert37 : (⟨261,264,639511147086610432,2585066186110664704,720,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨261,264,639511147086610432,2585066186110664704,720,1888⟩) (m:=1125899906842624000) InwardFinite257to384Cert38 InwardFinite257to384Cert39

theorem InwardFinite257to384Cert35 : (⟨261,264,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨261,264,639511147086610432,2585066186110664704,496,1888⟩) (m:=720) InwardFinite257to384Cert36 InwardFinite257to384Cert37

theorem InwardFinite257to384Cert27 : (⟨257,264,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨257,264,639511147086610432,2585066186110664704,496,1888⟩) (m:=260) InwardFinite257to384Cert28 InwardFinite257to384Cert35

theorem InwardFinite257to384Cert25 : (⟨257,264,69805794224242688,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨257,264,69805794224242688,2585066186110664704,496,1888⟩) (m:=639511147086610432) InwardFinite257to384Cert26 InwardFinite257to384Cert27

theorem InwardFinite257to384Cert23 : (⟨257,264,69805794224242688,2585066186110664704,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨257,264,69805794224242688,2585066186110664704,336,1888⟩) (m:=496) InwardFinite257to384Cert24 InwardFinite257to384Cert25

theorem InwardFinite257to384Cert22 : (⟨257,264,69805794224242688,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨257,264,69805794224242688,3458764513820540928,336,1888⟩) (m:=2585066186110664704) InwardFinite257to384Cert23 InwardFinite257to384Cert42

theorem InwardFinite257to384Cert20 : (⟨257,264,272678883688448,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨257,264,272678883688448,3458764513820540928,336,1888⟩) (m:=69805794224242688) InwardFinite257to384Cert21 InwardFinite257to384Cert22

theorem InwardFinite257to384Cert18 : (⟨257,264,171798691840,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨257,264,171798691840,3458764513820540928,336,1888⟩) (m:=272678883688448) InwardFinite257to384Cert19 InwardFinite257to384Cert20

theorem InwardFinite257to384Cert16 : (⟨257,264,171798691840,3458764513820540928,192,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨257,264,171798691840,3458764513820540928,192,1888⟩) (m:=336) InwardFinite257to384Cert17 InwardFinite257to384Cert18

theorem InwardFinite257to384Cert14 : (⟨257,264,8388608,3458764513820540928,192,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨257,264,8388608,3458764513820540928,192,1888⟩) (m:=171798691840) InwardFinite257to384Cert15 InwardFinite257to384Cert16

theorem InwardFinite257to384Cert61 : (⟨265,268,1125899906842624000,2585066186110664704,720,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨265,268,1125899906842624000,2585066186110664704,720,1888⟩) (m:=1504) InwardFinite257to384Cert62 InwardFinite257to384Cert63

theorem InwardFinite257to384Cert59 : (⟨265,268,639511147086610432,2585066186110664704,720,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨265,268,639511147086610432,2585066186110664704,720,1888⟩) (m:=1125899906842624000) InwardFinite257to384Cert60 InwardFinite257to384Cert61

theorem InwardFinite257to384Cert57 : (⟨265,268,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨265,268,639511147086610432,2585066186110664704,496,1888⟩) (m:=720) InwardFinite257to384Cert58 InwardFinite257to384Cert59

theorem InwardFinite257to384Cert68 : (⟨269,272,1125899906842624000,2585066186110664704,720,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨269,272,1125899906842624000,2585066186110664704,720,1888⟩) (m:=1504) InwardFinite257to384Cert69 InwardFinite257to384Cert70

theorem InwardFinite257to384Cert66 : (⟨269,272,639511147086610432,2585066186110664704,720,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨269,272,639511147086610432,2585066186110664704,720,1888⟩) (m:=1125899906842624000) InwardFinite257to384Cert67 InwardFinite257to384Cert68

theorem InwardFinite257to384Cert64 : (⟨269,272,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨269,272,639511147086610432,2585066186110664704,496,1888⟩) (m:=720) InwardFinite257to384Cert65 InwardFinite257to384Cert66

theorem InwardFinite257to384Cert56 : (⟨265,272,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨265,272,639511147086610432,2585066186110664704,496,1888⟩) (m:=268) InwardFinite257to384Cert57 InwardFinite257to384Cert64

theorem InwardFinite257to384Cert54 : (⟨265,272,69805794224242688,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨265,272,69805794224242688,2585066186110664704,496,1888⟩) (m:=639511147086610432) InwardFinite257to384Cert55 InwardFinite257to384Cert56

theorem InwardFinite257to384Cert52 : (⟨265,272,69805794224242688,2585066186110664704,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨265,272,69805794224242688,2585066186110664704,336,1888⟩) (m:=496) InwardFinite257to384Cert53 InwardFinite257to384Cert54

theorem InwardFinite257to384Cert51 : (⟨265,272,69805794224242688,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨265,272,69805794224242688,3458764513820540928,336,1888⟩) (m:=2585066186110664704) InwardFinite257to384Cert52 InwardFinite257to384Cert71

theorem InwardFinite257to384Cert49 : (⟨265,272,272678883688448,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨265,272,272678883688448,3458764513820540928,336,1888⟩) (m:=69805794224242688) InwardFinite257to384Cert50 InwardFinite257to384Cert51

theorem InwardFinite257to384Cert47 : (⟨265,272,171798691840,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨265,272,171798691840,3458764513820540928,336,1888⟩) (m:=272678883688448) InwardFinite257to384Cert48 InwardFinite257to384Cert49

theorem InwardFinite257to384Cert45 : (⟨265,272,171798691840,3458764513820540928,192,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨265,272,171798691840,3458764513820540928,192,1888⟩) (m:=336) InwardFinite257to384Cert46 InwardFinite257to384Cert47

theorem InwardFinite257to384Cert43 : (⟨265,272,8388608,3458764513820540928,192,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨265,272,8388608,3458764513820540928,192,1888⟩) (m:=171798691840) InwardFinite257to384Cert44 InwardFinite257to384Cert45

theorem InwardFinite257to384Cert13 : (⟨257,272,8388608,3458764513820540928,192,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨257,272,8388608,3458764513820540928,192,1888⟩) (m:=264) InwardFinite257to384Cert14 InwardFinite257to384Cert43

theorem InwardFinite257to384Cert11 : (⟨257,272,16,3458764513820540928,192,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨257,272,16,3458764513820540928,192,1888⟩) (m:=8388608) InwardFinite257to384Cert12 InwardFinite257to384Cert13

theorem InwardFinite257to384Cert9 : (⟨257,272,16,3458764513820540928,90,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨257,272,16,3458764513820540928,90,1888⟩) (m:=192) InwardFinite257to384Cert10 InwardFinite257to384Cert11

theorem InwardFinite257to384Cert7 : (⟨257,272,16,3458764513820540928,31,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨257,272,16,3458764513820540928,31,1888⟩) (m:=90) InwardFinite257to384Cert8 InwardFinite257to384Cert9

theorem InwardFinite257to384Cert5 : (⟨257,272,16,3458764513820540928,0,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨257,272,16,3458764513820540928,0,1888⟩) (m:=31) InwardFinite257to384Cert6 InwardFinite257to384Cert7

theorem InwardFinite257to384Cert95 : (⟨273,276,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨273,276,639511147086610432,2585066186110664704,496,1888⟩) (m:=1376) InwardFinite257to384Cert96 InwardFinite257to384Cert97

theorem InwardFinite257to384Cert98 : (⟨277,280,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨277,280,639511147086610432,2585066186110664704,496,1888⟩) (m:=1376) InwardFinite257to384Cert99 InwardFinite257to384Cert100

theorem InwardFinite257to384Cert94 : (⟨273,280,639511147086610432,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨273,280,639511147086610432,2585066186110664704,496,1888⟩) (m:=276) InwardFinite257to384Cert95 InwardFinite257to384Cert98

theorem InwardFinite257to384Cert92 : (⟨273,280,69805794224242688,2585066186110664704,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨273,280,69805794224242688,2585066186110664704,496,1888⟩) (m:=639511147086610432) InwardFinite257to384Cert93 InwardFinite257to384Cert94

theorem InwardFinite257to384Cert90 : (⟨273,280,69805794224242688,2585066186110664704,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨273,280,69805794224242688,2585066186110664704,336,1888⟩) (m:=496) InwardFinite257to384Cert91 InwardFinite257to384Cert92

theorem InwardFinite257to384Cert89 : (⟨273,280,69805794224242688,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨273,280,69805794224242688,3458764513820540928,336,1888⟩) (m:=2585066186110664704) InwardFinite257to384Cert90 InwardFinite257to384Cert101

theorem InwardFinite257to384Cert87 : (⟨273,280,272678883688448,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨273,280,272678883688448,3458764513820540928,336,1888⟩) (m:=69805794224242688) InwardFinite257to384Cert88 InwardFinite257to384Cert89

theorem InwardFinite257to384Cert85 : (⟨273,280,171798691840,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨273,280,171798691840,3458764513820540928,336,1888⟩) (m:=272678883688448) InwardFinite257to384Cert86 InwardFinite257to384Cert87

theorem InwardFinite257to384Cert83 : (⟨273,280,171798691840,3458764513820540928,192,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨273,280,171798691840,3458764513820540928,192,1888⟩) (m:=336) InwardFinite257to384Cert84 InwardFinite257to384Cert85

theorem InwardFinite257to384Cert114 : (⟨281,284,855683929200394240,2801238968224448512,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨281,284,855683929200394240,2801238968224448512,496,1888⟩) (m:=1376) InwardFinite257to384Cert115 InwardFinite257to384Cert116

theorem InwardFinite257to384Cert117 : (⟨285,288,855683929200394240,2801238968224448512,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨285,288,855683929200394240,2801238968224448512,496,1888⟩) (m:=1376) InwardFinite257to384Cert118 InwardFinite257to384Cert119

theorem InwardFinite257to384Cert113 : (⟨281,288,855683929200394240,2801238968224448512,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨281,288,855683929200394240,2801238968224448512,496,1888⟩) (m:=284) InwardFinite257to384Cert114 InwardFinite257to384Cert117

theorem InwardFinite257to384Cert112 : (⟨281,288,855683929200394240,3458764513820540928,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨281,288,855683929200394240,3458764513820540928,496,1888⟩) (m:=2801238968224448512) InwardFinite257to384Cert113 InwardFinite257to384Cert120

theorem InwardFinite257to384Cert110 : (⟨281,288,69805794224242688,3458764513820540928,496,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨281,288,69805794224242688,3458764513820540928,496,1888⟩) (m:=855683929200394240) InwardFinite257to384Cert111 InwardFinite257to384Cert112

theorem InwardFinite257to384Cert108 : (⟨281,288,69805794224242688,3458764513820540928,336,1888⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨281,288,69805794224242688,3458764513820540928,336,1888⟩) (m:=496) InwardFinite257to384Cert109 InwardFinite257to384Cert110

end SharpKL
