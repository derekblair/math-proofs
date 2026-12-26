import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box62 : InwardFiniteBox := ⟨265,268,1125899906842624000,2585066186110664704,720,1504⟩
def InwardFinite257to384Tree62 : InwardFiniteTree := (.splitN 266 (.splitA 848 .leaf (.splitQ 1486187877032263680 (.splitA 1280 (.splitA 1120 (.splitA 1008 .leaf .leaf) .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1280 (.splitQ 1756403854674493440 (.splitA 1120 .leaf .leaf) .leaf) (.splitQ 1756403854674493440 .leaf (.splitQ 1963569437533536256 .leaf .leaf))))) (.splitA 848 .leaf (.splitQ 1486187877032263680 (.splitA 1280 (.splitA 1120 (.splitA 1008 .leaf .leaf) .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1280 (.splitQ 1756403854674493440 (.splitA 1120 .leaf .leaf) .leaf) (.splitQ 1756403854674493440 .leaf (.splitQ 1963569437533536256 .leaf .leaf))))))
theorem InwardFinite257to384Pass62 : InwardFinite257to384Tree62.checkFold InwardFinite257to384Box62=true := by decide +kernel
theorem InwardFinite257to384Cert62 : InwardFinite257to384Box62.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree62 InwardFinite257to384Pass62

def InwardFinite257to384Box63 : InwardFiniteBox := ⟨265,268,1125899906842624000,2585066186110664704,1504,1888⟩
def InwardFinite257to384Tree63 : InwardFiniteTree := (.splitQ 1855483046476644352 (.splitQ 1486187877032263680 (.splitA 1696 (.splitQ 1306043891937443840 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1696 (.splitQ 1666331862127083520 .leaf (.splitN 266 .leaf .leaf)) (.splitQ 1666331862127083520 .leaf .leaf))) (.splitN 266 (.splitQ 2035627031571464192 (.splitA 1696 .leaf .leaf) (.splitQ 2440950998034808832 (.splitA 1696 .leaf (.splitQ 2233785415175766016 .leaf .leaf)) .skip)) (.splitQ 2035627031571464192 (.splitA 1696 .leaf .leaf) (.splitQ 2440950998034808832 (.splitA 1696 .leaf (.splitQ 2233785415175766016 .leaf .leaf)) .skip))))
theorem InwardFinite257to384Pass63 : InwardFinite257to384Tree63.checkFold InwardFinite257to384Box63=true := by decide +kernel
theorem InwardFinite257to384Cert63 : InwardFinite257to384Box63.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree63 InwardFinite257to384Pass63

def InwardFinite257to384Box65 : InwardFiniteBox := ⟨269,272,639511147086610432,2585066186110664704,496,720⟩
def InwardFinite257to384Tree65 : InwardFiniteTree := (.splitQ 2098677426354651136 (.splitN 270 .leaf .leaf) .leaf)
theorem InwardFinite257to384Pass65 : InwardFinite257to384Tree65.checkFold InwardFinite257to384Box65=true := by decide +kernel
theorem InwardFinite257to384Cert65 : InwardFinite257to384Box65.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree65 InwardFinite257to384Pass65

def InwardFinite257to384Box67 : InwardFiniteBox := ⟨269,272,639511147086610432,1125899906842624000,720,1888⟩
def InwardFinite257to384Tree67 : InwardFiniteTree := (.splitA 1152 (.splitA 896 (.splitQ 882705526964617216 .leaf .leaf) (.splitQ 882705526964617216 (.splitA 992 .leaf .leaf) (.splitA 992 .leaf .leaf))) (.splitA 1504 (.splitQ 882705526964617216 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf)) (.splitQ 882705526964617216 .leaf .leaf)))
theorem InwardFinite257to384Pass67 : InwardFinite257to384Tree67.checkFold InwardFinite257to384Box67=true := by decide +kernel
theorem InwardFinite257to384Cert67 : InwardFinite257to384Box67.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree67 InwardFinite257to384Pass67

def InwardFinite257to384Box69 : InwardFiniteBox := ⟨269,272,1125899906842624000,2585066186110664704,720,1504⟩
def InwardFinite257to384Tree69 : InwardFiniteTree := (.splitN 270 (.splitQ 1486187877032263680 (.splitA 1216 (.splitA 1008 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 848 .leaf (.splitA 1280 (.splitQ 1756403854674493440 (.splitA 1120 .leaf .leaf) (.splitA 912 .leaf .leaf)) (.splitQ 1756403854674493440 .leaf (.splitQ 1963569437533536256 .leaf .leaf))))) (.splitQ 1486187877032263680 (.splitA 1216 (.splitA 1008 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 848 .leaf (.splitA 1280 (.splitQ 1756403854674493440 (.splitA 1120 .leaf .leaf) (.splitA 912 .leaf (.splitQ 1963569437533536256 .leaf .leaf))) (.splitQ 1756403854674493440 .leaf (.splitQ 1963569437533536256 .leaf .leaf))))))
theorem InwardFinite257to384Pass69 : InwardFinite257to384Tree69.checkFold InwardFinite257to384Box69=true := by decide +kernel
theorem InwardFinite257to384Cert69 : InwardFinite257to384Box69.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree69 InwardFinite257to384Pass69

def InwardFinite257to384Box70 : InwardFiniteBox := ⟨269,272,1125899906842624000,2585066186110664704,1504,1888⟩
def InwardFinite257to384Tree70 : InwardFiniteTree := (.splitQ 1855483046476644352 (.splitQ 1486187877032263680 (.splitA 1696 (.splitQ 1306043891937443840 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 1696 (.splitQ 1666331862127083520 .leaf .leaf) (.splitQ 1666331862127083520 .leaf .leaf))) (.splitQ 2215771016666284032 (.splitA 1696 (.splitN 270 (.splitQ 2035627031571464192 .leaf .leaf) (.splitQ 2035627031571464192 .leaf .leaf)) (.splitQ 2035627031571464192 (.splitN 270 .leaf .leaf) (.splitN 270 .leaf .leaf))) (.splitQ 2485986994308513792 (.splitN 270 (.splitA 1696 .leaf .leaf) (.splitA 1696 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass70 : InwardFinite257to384Tree70.checkFold InwardFinite257to384Box70=true := by decide +kernel
theorem InwardFinite257to384Cert70 : InwardFinite257to384Box70.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree70 InwardFinite257to384Pass70

def InwardFinite257to384Box71 : InwardFiniteBox := ⟨265,272,2585066186110664704,3458764513820540928,336,1888⟩
def InwardFinite257to384Tree71 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass71 : InwardFinite257to384Tree71.checkFold InwardFinite257to384Box71=true := by decide +kernel
theorem InwardFinite257to384Cert71 : InwardFinite257to384Box71.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree71 InwardFinite257to384Pass71

def InwardFinite257to384Box73 : InwardFiniteBox := ⟨273,288,16,3458764513820540928,0,31⟩
def InwardFinite257to384Tree73 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass73 : InwardFinite257to384Tree73.checkFold InwardFinite257to384Box73=true := by decide +kernel
theorem InwardFinite257to384Cert73 : InwardFinite257to384Box73.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree73 InwardFinite257to384Pass73

def InwardFinite257to384Box75 : InwardFiniteBox := ⟨273,288,16,3458764513820540928,31,90⟩
def InwardFinite257to384Tree75 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass75 : InwardFinite257to384Tree75.checkFold InwardFinite257to384Box75=true := by decide +kernel
theorem InwardFinite257to384Cert75 : InwardFinite257to384Box75.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree75 InwardFinite257to384Pass75

def InwardFinite257to384Box77 : InwardFiniteBox := ⟨273,288,16,3458764513820540928,90,192⟩
def InwardFinite257to384Tree77 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass77 : InwardFinite257to384Tree77.checkFold InwardFinite257to384Box77=true := by decide +kernel
theorem InwardFinite257to384Cert77 : InwardFinite257to384Box77.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree77 InwardFinite257to384Pass77

def InwardFinite257to384Box79 : InwardFiniteBox := ⟨273,288,16,8388608,192,1888⟩
def InwardFinite257to384Tree79 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass79 : InwardFinite257to384Tree79.checkFold InwardFinite257to384Box79=true := by decide +kernel
theorem InwardFinite257to384Cert79 : InwardFinite257to384Box79.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree79 InwardFinite257to384Pass79

def InwardFinite257to384Box81 : InwardFiniteBox := ⟨273,288,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree81 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass81 : InwardFinite257to384Tree81.checkFold InwardFinite257to384Box81=true := by decide +kernel
theorem InwardFinite257to384Cert81 : InwardFinite257to384Box81.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree81 InwardFinite257to384Pass81

def InwardFinite257to384Box84 : InwardFiniteBox := ⟨273,280,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree84 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 2296835809958952960 (.splitQ 17451448556060672 .leaf .leaf) .leaf))
theorem InwardFinite257to384Pass84 : InwardFinite257to384Tree84.checkFold InwardFinite257to384Box84=true := by decide +kernel
theorem InwardFinite257to384Cert84 : InwardFinite257to384Box84.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree84 InwardFinite257to384Pass84

def InwardFinite257to384Box86 : InwardFiniteBox := ⟨273,280,171798691840,272678883688448,336,1888⟩
def InwardFinite257to384Tree86 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite257to384Pass86 : InwardFinite257to384Tree86.checkFold InwardFinite257to384Box86=true := by decide +kernel
theorem InwardFinite257to384Cert86 : InwardFinite257to384Box86.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree86 InwardFinite257to384Pass86

def InwardFinite257to384Box88 : InwardFiniteBox := ⟨273,280,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree88 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf (.splitA 640 .leaf .leaf)) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass88 : InwardFinite257to384Tree88.checkFold InwardFinite257to384Box88=true := by decide +kernel
theorem InwardFinite257to384Cert88 : InwardFinite257to384Box88.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree88 InwardFinite257to384Pass88

def InwardFinite257to384Box91 : InwardFiniteBox := ⟨273,280,69805794224242688,2585066186110664704,336,496⟩
def InwardFinite257to384Tree91 : InwardFiniteTree := (.splitN 276 (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf))
theorem InwardFinite257to384Pass91 : InwardFinite257to384Tree91.checkFold InwardFinite257to384Box91=true := by decide +kernel
theorem InwardFinite257to384Cert91 : InwardFinite257to384Box91.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree91 InwardFinite257to384Pass91

def InwardFinite257to384Box93 : InwardFiniteBox := ⟨273,280,69805794224242688,639511147086610432,496,1888⟩
def InwardFinite257to384Tree93 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 315251973915934720 (.splitA 592 .leaf .leaf) (.splitA 592 (.splitN 276 .leaf .leaf) (.splitN 276 .leaf .leaf))) (.splitQ 315251973915934720 (.splitQ 153122387330596864 .leaf .leaf) (.splitA 832 (.splitQ 477381560501272576 .leaf .leaf) (.splitQ 477381560501272576 .leaf .leaf)))) (.splitA 1376 (.splitQ 315251973915934720 (.splitQ 153122387330596864 .leaf .leaf) (.splitA 1120 .leaf (.splitQ 477381560501272576 .leaf .leaf))) (.splitQ 315251973915934720 .leaf (.splitQ 477381560501272576 .leaf .leaf))))
theorem InwardFinite257to384Pass93 : InwardFinite257to384Tree93.checkFold InwardFinite257to384Box93=true := by decide +kernel
theorem InwardFinite257to384Cert93 : InwardFinite257to384Box93.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree93 InwardFinite257to384Pass93

def InwardFinite257to384Box96 : InwardFiniteBox := ⟨273,276,639511147086610432,2585066186110664704,496,1376⟩
def InwardFinite257to384Tree96 : InwardFiniteTree := (.splitA 656 .leaf (.splitQ 1125899906842624000 (.splitA 928 (.splitA 784 (.splitQ 882705526964617216 .leaf .leaf) (.splitQ 882705526964617216 .leaf .leaf)) (.splitA 1088 (.splitQ 882705526964617216 .leaf .leaf) (.splitQ 882705526964617216 .leaf (.splitA 1216 .leaf .leaf)))) (.splitN 274 (.splitA 784 .leaf (.splitQ 1486187877032263680 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitA 880 .leaf (.splitQ 1756403854674493440 (.splitA 1216 .leaf .leaf) (.splitA 1216 .leaf (.splitQ 1963569437533536256 .leaf .leaf)))))) (.splitA 784 .leaf (.splitQ 1486187877032263680 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitQ 1756403854674493440 (.splitA 1152 .leaf .leaf) (.splitA 1152 .leaf (.splitQ 1963569437533536256 .leaf .leaf))))))))
theorem InwardFinite257to384Pass96 : InwardFinite257to384Tree96.checkFold InwardFinite257to384Box96=true := by decide +kernel
theorem InwardFinite257to384Cert96 : InwardFinite257to384Box96.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree96 InwardFinite257to384Pass96

def InwardFinite257to384Box97 : InwardFiniteBox := ⟨273,276,639511147086610432,2585066186110664704,1376,1888⟩
def InwardFinite257to384Tree97 : InwardFiniteTree := (.splitQ 1612288666598637568 (.splitQ 1125899906842624000 (.splitQ 882705526964617216 (.splitA 1632 .leaf .leaf) (.splitA 1632 .leaf .leaf)) (.splitA 1632 (.splitQ 1369094286720630784 .leaf (.splitA 1504 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf .leaf))) (.splitQ 2098677426354651136 (.splitA 1632 (.splitQ 1855483046476644352 (.splitA 1504 .leaf .leaf) (.splitN 274 .leaf .leaf)) (.splitQ 1855483046476644352 (.splitA 1760 .leaf .leaf) (.splitN 274 .leaf .leaf))) (.splitA 1632 (.splitN 274 .leaf (.splitQ 2215771016666284032 .leaf .leaf)) (.splitN 274 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2341871806232657920 .leaf .leaf)))))
theorem InwardFinite257to384Pass97 : InwardFinite257to384Tree97.checkFold InwardFinite257to384Box97=true := by decide +kernel
theorem InwardFinite257to384Cert97 : InwardFinite257to384Box97.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree97 InwardFinite257to384Pass97

end SharpKL
