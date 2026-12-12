import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box6 : InwardFiniteBox := ⟨257,272,16,3458764513820540928,0,31⟩
def InwardFinite257to384Tree6 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass6 : InwardFinite257to384Tree6.checkFold InwardFinite257to384Box6=true := by decide +kernel
theorem InwardFinite257to384Cert6 : InwardFinite257to384Box6.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree6 InwardFinite257to384Pass6

def InwardFinite257to384Box8 : InwardFiniteBox := ⟨257,272,16,3458764513820540928,31,90⟩
def InwardFinite257to384Tree8 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass8 : InwardFinite257to384Tree8.checkFold InwardFinite257to384Box8=true := by decide +kernel
theorem InwardFinite257to384Cert8 : InwardFinite257to384Box8.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree8 InwardFinite257to384Pass8

def InwardFinite257to384Box10 : InwardFiniteBox := ⟨257,272,16,3458764513820540928,90,192⟩
def InwardFinite257to384Tree10 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass10 : InwardFinite257to384Tree10.checkFold InwardFinite257to384Box10=true := by decide +kernel
theorem InwardFinite257to384Cert10 : InwardFinite257to384Box10.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree10 InwardFinite257to384Pass10

def InwardFinite257to384Box12 : InwardFiniteBox := ⟨257,272,16,8388608,192,1888⟩
def InwardFinite257to384Tree12 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass12 : InwardFinite257to384Tree12.checkFold InwardFinite257to384Box12=true := by decide +kernel
theorem InwardFinite257to384Cert12 : InwardFinite257to384Box12.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree12 InwardFinite257to384Pass12

def InwardFinite257to384Box15 : InwardFiniteBox := ⟨257,264,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree15 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass15 : InwardFinite257to384Tree15.checkFold InwardFinite257to384Box15=true := by decide +kernel
theorem InwardFinite257to384Cert15 : InwardFinite257to384Box15.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree15 InwardFinite257to384Pass15

def InwardFinite257to384Box17 : InwardFiniteBox := ⟨257,264,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree17 : InwardFiniteTree := (.splitQ 1918533441259831296 (.splitQ 11258999068426240 .leaf .leaf) .leaf)
theorem InwardFinite257to384Pass17 : InwardFinite257to384Tree17.checkFold InwardFinite257to384Box17=true := by decide +kernel
theorem InwardFinite257to384Cert17 : InwardFinite257to384Box17.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree17 InwardFinite257to384Pass17

def InwardFinite257to384Box19 : InwardFiniteBox := ⟨257,264,171798691840,272678883688448,336,1888⟩
def InwardFinite257to384Tree19 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite257to384Pass19 : InwardFinite257to384Tree19.checkFold InwardFinite257to384Box19=true := by decide +kernel
theorem InwardFinite257to384Cert19 : InwardFinite257to384Box19.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree19 InwardFinite257to384Pass19

def InwardFinite257to384Box21 : InwardFiniteBox := ⟨257,264,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree21 : InwardFiniteTree := (.splitA 800 (.splitA 496 (.splitQ 17451448556060672 .leaf .leaf) (.splitA 640 .leaf .leaf)) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass21 : InwardFinite257to384Tree21.checkFold InwardFinite257to384Box21=true := by decide +kernel
theorem InwardFinite257to384Cert21 : InwardFinite257to384Box21.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree21 InwardFinite257to384Pass21

def InwardFinite257to384Box24 : InwardFiniteBox := ⟨257,264,69805794224242688,2585066186110664704,336,496⟩
def InwardFinite257to384Tree24 : InwardFiniteTree := (.splitN 260 (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf))
theorem InwardFinite257to384Pass24 : InwardFinite257to384Tree24.checkFold InwardFinite257to384Box24=true := by decide +kernel
theorem InwardFinite257to384Cert24 : InwardFinite257to384Box24.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree24 InwardFinite257to384Pass24

def InwardFinite257to384Box26 : InwardFiniteBox := ⟨257,264,69805794224242688,639511147086610432,496,1888⟩
def InwardFinite257to384Tree26 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 315251973915934720 (.splitA 592 .leaf (.splitQ 153122387330596864 .leaf .leaf)) (.splitN 260 (.splitA 592 .leaf .leaf) (.splitA 592 .leaf .leaf))) (.splitQ 315251973915934720 (.splitQ 234187180623265792 .leaf .leaf) (.splitA 832 (.splitQ 477381560501272576 .leaf .leaf) (.splitQ 477381560501272576 .leaf .leaf)))) (.splitA 1376 (.splitQ 315251973915934720 (.splitA 1120 .leaf .leaf) (.splitA 1120 (.splitQ 477381560501272576 .leaf .leaf) (.splitQ 477381560501272576 .leaf .leaf))) (.splitQ 315251973915934720 (.splitQ 153122387330596864 .leaf .leaf) (.splitQ 477381560501272576 .leaf .leaf))))
theorem InwardFinite257to384Pass26 : InwardFinite257to384Tree26.checkFold InwardFinite257to384Box26=true := by decide +kernel
theorem InwardFinite257to384Cert26 : InwardFinite257to384Box26.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree26 InwardFinite257to384Pass26

def InwardFinite257to384Box29 : InwardFiniteBox := ⟨257,260,639511147086610432,2585066186110664704,496,720⟩
def InwardFinite257to384Tree29 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass29 : InwardFinite257to384Tree29.checkFold InwardFinite257to384Box29=true := by decide +kernel
theorem InwardFinite257to384Cert29 : InwardFinite257to384Box29.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree29 InwardFinite257to384Pass29

def InwardFinite257to384Box31 : InwardFiniteBox := ⟨257,260,639511147086610432,1125899906842624000,720,1888⟩
def InwardFinite257to384Tree31 : InwardFiniteTree := (.splitA 1152 (.splitA 992 (.splitQ 882705526964617216 (.splitA 848 .leaf .leaf) (.splitA 848 .leaf .leaf)) (.splitQ 882705526964617216 .leaf .leaf)) (.splitA 1504 (.splitQ 882705526964617216 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf)) (.splitQ 882705526964617216 .leaf (.splitA 1696 .leaf .leaf))))
theorem InwardFinite257to384Pass31 : InwardFinite257to384Tree31.checkFold InwardFinite257to384Box31=true := by decide +kernel
theorem InwardFinite257to384Cert31 : InwardFinite257to384Box31.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree31 InwardFinite257to384Pass31

def InwardFinite257to384Box33 : InwardFiniteBox := ⟨257,260,1125899906842624000,2585066186110664704,720,1504⟩
def InwardFinite257to384Tree33 : InwardFiniteTree := (.splitN 258 (.splitA 848 .leaf (.splitQ 1486187877032263680 (.splitA 1280 (.splitA 1120 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1280 (.splitQ 1756403854674493440 (.splitA 1120 .leaf .leaf) .leaf) (.splitQ 1756403854674493440 .leaf (.splitQ 2377900603251621888 (.splitQ 1909526242005090304 .leaf .leaf) .skip))))) (.splitA 848 .leaf (.splitQ 1486187877032263680 (.splitA 1280 (.splitA 1120 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1280 (.splitQ 1756403854674493440 (.splitA 1120 .leaf .leaf) .leaf) (.splitQ 1756403854674493440 .leaf (.splitQ 2377900603251621888 (.splitQ 2062648629335687168 .leaf .leaf) .skip))))))
theorem InwardFinite257to384Pass33 : InwardFinite257to384Tree33.checkFold InwardFinite257to384Box33=true := by decide +kernel
theorem InwardFinite257to384Cert33 : InwardFinite257to384Box33.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree33 InwardFinite257to384Pass33

def InwardFinite257to384Box34 : InwardFiniteBox := ⟨257,260,1125899906842624000,2585066186110664704,1504,1888⟩
def InwardFinite257to384Tree34 : InwardFiniteTree := (.splitQ 1855483046476644352 (.splitQ 1486187877032263680 (.splitA 1696 (.splitQ 1306043891937443840 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1696 (.splitQ 1666331862127083520 .leaf (.splitN 258 .leaf .leaf)) (.splitQ 1666331862127083520 .leaf (.splitN 258 .leaf .leaf)))) (.splitQ 2395915001761103872 (.splitN 258 (.splitQ 2125699024118874112 (.splitA 1696 .leaf .leaf) .leaf) (.splitQ 2125699024118874112 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf))) .skip))
theorem InwardFinite257to384Pass34 : InwardFinite257to384Tree34.checkFold InwardFinite257to384Box34=true := by decide +kernel
theorem InwardFinite257to384Cert34 : InwardFinite257to384Box34.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree34 InwardFinite257to384Pass34

def InwardFinite257to384Box36 : InwardFiniteBox := ⟨261,264,639511147086610432,2585066186110664704,496,720⟩
def InwardFinite257to384Tree36 : InwardFiniteTree := (.splitQ 2098677426354651136 (.splitN 262 .leaf .leaf) .leaf)
theorem InwardFinite257to384Pass36 : InwardFinite257to384Tree36.checkFold InwardFinite257to384Box36=true := by decide +kernel
theorem InwardFinite257to384Cert36 : InwardFinite257to384Box36.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree36 InwardFinite257to384Pass36

def InwardFinite257to384Box38 : InwardFiniteBox := ⟨261,264,639511147086610432,1125899906842624000,720,1888⟩
def InwardFinite257to384Tree38 : InwardFiniteTree := (.splitA 1152 (.splitA 992 (.splitQ 882705526964617216 (.splitA 848 .leaf .leaf) (.splitA 848 .leaf .leaf)) (.splitQ 882705526964617216 .leaf .leaf)) (.splitA 1504 (.splitQ 882705526964617216 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf)) (.splitQ 882705526964617216 .leaf (.splitA 1696 .leaf .leaf))))
theorem InwardFinite257to384Pass38 : InwardFinite257to384Tree38.checkFold InwardFinite257to384Box38=true := by decide +kernel
theorem InwardFinite257to384Cert38 : InwardFinite257to384Box38.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree38 InwardFinite257to384Pass38

def InwardFinite257to384Box40 : InwardFiniteBox := ⟨261,264,1125899906842624000,2585066186110664704,720,1504⟩
def InwardFinite257to384Tree40 : InwardFiniteTree := (.splitN 262 (.splitA 848 .leaf (.splitQ 1486187877032263680 (.splitA 1280 (.splitA 1120 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1280 (.splitQ 1756403854674493440 (.splitA 1120 .leaf .leaf) .leaf) (.splitQ 1756403854674493440 .leaf (.splitQ 2377900603251621888 (.splitQ 2062648629335687168 .leaf .leaf) .skip))))) (.splitA 848 .leaf (.splitQ 1486187877032263680 (.splitA 1280 (.splitA 1120 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1280 (.splitQ 1756403854674493440 (.splitA 1120 .leaf .leaf) .leaf) (.splitQ 1756403854674493440 .leaf (.splitQ 1963569437533536256 .leaf .leaf))))))
theorem InwardFinite257to384Pass40 : InwardFinite257to384Tree40.checkFold InwardFinite257to384Box40=true := by decide +kernel
theorem InwardFinite257to384Cert40 : InwardFinite257to384Box40.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree40 InwardFinite257to384Pass40

def InwardFinite257to384Box41 : InwardFiniteBox := ⟨261,264,1125899906842624000,2585066186110664704,1504,1888⟩
def InwardFinite257to384Tree41 : InwardFiniteTree := (.splitQ 1855483046476644352 (.splitQ 1486187877032263680 (.splitA 1696 (.splitQ 1306043891937443840 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1696 (.splitQ 1666331862127083520 .leaf (.splitN 262 .leaf .leaf)) (.splitQ 1666331862127083520 .leaf .leaf))) (.splitQ 2395915001761103872 (.splitQ 2125699024118874112 (.splitA 1696 (.splitN 262 .leaf .leaf) (.splitN 262 .leaf .leaf)) (.splitN 262 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf))) .skip))
theorem InwardFinite257to384Pass41 : InwardFinite257to384Tree41.checkFold InwardFinite257to384Box41=true := by decide +kernel
theorem InwardFinite257to384Cert41 : InwardFinite257to384Box41.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree41 InwardFinite257to384Pass41

def InwardFinite257to384Box42 : InwardFiniteBox := ⟨257,264,2585066186110664704,3458764513820540928,336,1888⟩
def InwardFinite257to384Tree42 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass42 : InwardFinite257to384Tree42.checkFold InwardFinite257to384Box42=true := by decide +kernel
theorem InwardFinite257to384Cert42 : InwardFinite257to384Box42.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree42 InwardFinite257to384Pass42

def InwardFinite257to384Box44 : InwardFiniteBox := ⟨265,272,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree44 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass44 : InwardFinite257to384Tree44.checkFold InwardFinite257to384Box44=true := by decide +kernel
theorem InwardFinite257to384Cert44 : InwardFinite257to384Box44.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree44 InwardFinite257to384Pass44

def InwardFinite257to384Box46 : InwardFiniteBox := ⟨265,272,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree46 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 2296835809958952960 (.splitQ 17451448556060672 .leaf .leaf) .leaf))
theorem InwardFinite257to384Pass46 : InwardFinite257to384Tree46.checkFold InwardFinite257to384Box46=true := by decide +kernel
theorem InwardFinite257to384Cert46 : InwardFinite257to384Box46.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree46 InwardFinite257to384Pass46

def InwardFinite257to384Box48 : InwardFiniteBox := ⟨265,272,171798691840,272678883688448,336,1888⟩
def InwardFinite257to384Tree48 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite257to384Pass48 : InwardFinite257to384Tree48.checkFold InwardFinite257to384Box48=true := by decide +kernel
theorem InwardFinite257to384Cert48 : InwardFinite257to384Box48.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree48 InwardFinite257to384Pass48

def InwardFinite257to384Box50 : InwardFiniteBox := ⟨265,272,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree50 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf (.splitA 640 .leaf .leaf)) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass50 : InwardFinite257to384Tree50.checkFold InwardFinite257to384Box50=true := by decide +kernel
theorem InwardFinite257to384Cert50 : InwardFinite257to384Box50.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree50 InwardFinite257to384Pass50

def InwardFinite257to384Box53 : InwardFiniteBox := ⟨265,272,69805794224242688,2585066186110664704,336,496⟩
def InwardFinite257to384Tree53 : InwardFiniteTree := (.splitN 268 (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf))
theorem InwardFinite257to384Pass53 : InwardFinite257to384Tree53.checkFold InwardFinite257to384Box53=true := by decide +kernel
theorem InwardFinite257to384Cert53 : InwardFinite257to384Box53.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree53 InwardFinite257to384Pass53

def InwardFinite257to384Box55 : InwardFiniteBox := ⟨265,272,69805794224242688,639511147086610432,496,1888⟩
def InwardFinite257to384Tree55 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 315251973915934720 (.splitA 592 .leaf .leaf) (.splitA 592 (.splitN 268 .leaf .leaf) (.splitN 268 .leaf .leaf))) (.splitQ 315251973915934720 (.splitQ 153122387330596864 .leaf .leaf) (.splitA 832 (.splitQ 477381560501272576 .leaf .leaf) (.splitQ 477381560501272576 .leaf .leaf)))) (.splitA 1376 (.splitQ 315251973915934720 (.splitA 1120 .leaf .leaf) (.splitA 1120 (.splitQ 477381560501272576 .leaf .leaf) (.splitQ 477381560501272576 .leaf .leaf))) (.splitQ 315251973915934720 (.splitQ 153122387330596864 .leaf .leaf) (.splitQ 477381560501272576 .leaf .leaf))))
theorem InwardFinite257to384Pass55 : InwardFinite257to384Tree55.checkFold InwardFinite257to384Box55=true := by decide +kernel
theorem InwardFinite257to384Cert55 : InwardFinite257to384Box55.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree55 InwardFinite257to384Pass55

def InwardFinite257to384Box58 : InwardFiniteBox := ⟨265,268,639511147086610432,2585066186110664704,496,720⟩
def InwardFinite257to384Tree58 : InwardFiniteTree := (.splitQ 2098677426354651136 (.splitN 266 .leaf .leaf) .leaf)
theorem InwardFinite257to384Pass58 : InwardFinite257to384Tree58.checkFold InwardFinite257to384Box58=true := by decide +kernel
theorem InwardFinite257to384Cert58 : InwardFinite257to384Box58.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree58 InwardFinite257to384Pass58

def InwardFinite257to384Box60 : InwardFiniteBox := ⟨265,268,639511147086610432,1125899906842624000,720,1888⟩
def InwardFinite257to384Tree60 : InwardFiniteTree := (.splitA 1152 (.splitA 992 (.splitQ 882705526964617216 (.splitA 848 .leaf .leaf) (.splitA 848 .leaf .leaf)) (.splitQ 882705526964617216 .leaf .leaf)) (.splitA 1504 (.splitQ 882705526964617216 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf)) (.splitQ 882705526964617216 .leaf (.splitA 1696 .leaf .leaf))))
theorem InwardFinite257to384Pass60 : InwardFinite257to384Tree60.checkFold InwardFinite257to384Box60=true := by decide +kernel
theorem InwardFinite257to384Cert60 : InwardFinite257to384Box60.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree60 InwardFinite257to384Pass60

end SharpKL
