import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box99 : InwardFiniteBox := ⟨277,280,639511147086610432,2585066186110664704,496,1376⟩
def InwardFinite257to384Tree99 : InwardFiniteTree := (.splitA 656 .leaf (.splitQ 1125899906842624000 (.splitA 928 (.splitA 784 (.splitQ 882705526964617216 .leaf .leaf) (.splitQ 882705526964617216 .leaf .leaf)) (.splitA 1088 (.splitQ 882705526964617216 .leaf .leaf) (.splitQ 882705526964617216 .leaf (.splitA 1216 .leaf .leaf)))) (.splitN 278 (.splitA 784 .leaf (.splitQ 1486187877032263680 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitQ 1756403854674493440 (.splitA 1152 .leaf .leaf) (.splitA 1152 .leaf (.splitQ 1963569437533536256 .leaf .leaf))))) (.splitA 784 .leaf (.splitQ 1486187877032263680 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1306043891937443840 .leaf .leaf)) (.splitQ 1756403854674493440 (.splitA 1152 (.splitA 1008 .leaf .leaf) .leaf) (.splitA 1152 .leaf (.splitQ 1963569437533536256 .leaf .leaf))))))))
theorem InwardFinite257to384Pass99 : InwardFinite257to384Tree99.checkFold InwardFinite257to384Box99=true := by decide +kernel
theorem InwardFinite257to384Cert99 : InwardFinite257to384Box99.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree99 InwardFinite257to384Pass99

def InwardFinite257to384Box100 : InwardFiniteBox := ⟨277,280,639511147086610432,2585066186110664704,1376,1888⟩
def InwardFinite257to384Tree100 : InwardFiniteTree := (.splitQ 1612288666598637568 (.splitQ 1125899906842624000 (.splitQ 882705526964617216 (.splitA 1632 .leaf .leaf) (.splitA 1632 .leaf .leaf)) (.splitA 1632 (.splitQ 1369094286720630784 .leaf (.splitA 1504 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf .leaf))) (.splitQ 2098677426354651136 (.splitA 1632 (.splitQ 1855483046476644352 (.splitA 1504 .leaf .leaf) (.splitN 278 .leaf .leaf)) (.splitQ 1855483046476644352 (.splitA 1760 .leaf .leaf) (.splitN 278 .leaf .leaf))) (.splitA 1632 (.splitN 278 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2341871806232657920 .leaf .leaf)) (.splitN 278 (.splitQ 2341871806232657920 .leaf .leaf) (.splitQ 2341871806232657920 .leaf .leaf)))))
theorem InwardFinite257to384Pass100 : InwardFinite257to384Tree100.checkFold InwardFinite257to384Box100=true := by decide +kernel
theorem InwardFinite257to384Cert100 : InwardFinite257to384Box100.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree100 InwardFinite257to384Pass100

def InwardFinite257to384Box101 : InwardFiniteBox := ⟨273,280,2585066186110664704,3458764513820540928,336,1888⟩
def InwardFinite257to384Tree101 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass101 : InwardFinite257to384Tree101.checkFold InwardFinite257to384Box101=true := by decide +kernel
theorem InwardFinite257to384Cert101 : InwardFinite257to384Box101.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree101 InwardFinite257to384Pass101

def InwardFinite257to384Box103 : InwardFiniteBox := ⟨281,288,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree103 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 2296835809958952960 (.splitQ 17451448556060672 .leaf .leaf) .leaf))
theorem InwardFinite257to384Pass103 : InwardFinite257to384Tree103.checkFold InwardFinite257to384Box103=true := by decide +kernel
theorem InwardFinite257to384Cert103 : InwardFinite257to384Box103.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree103 InwardFinite257to384Pass103

def InwardFinite257to384Box105 : InwardFiniteBox := ⟨281,288,171798691840,272678883688448,336,1888⟩
def InwardFinite257to384Tree105 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite257to384Pass105 : InwardFinite257to384Tree105.checkFold InwardFinite257to384Box105=true := by decide +kernel
theorem InwardFinite257to384Cert105 : InwardFinite257to384Box105.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree105 InwardFinite257to384Pass105

def InwardFinite257to384Box107 : InwardFiniteBox := ⟨281,288,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree107 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass107 : InwardFinite257to384Tree107.checkFold InwardFinite257to384Box107=true := by decide +kernel
theorem InwardFinite257to384Cert107 : InwardFinite257to384Box107.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree107 InwardFinite257to384Pass107

def InwardFinite257to384Box109 : InwardFiniteBox := ⟨281,288,69805794224242688,3458764513820540928,336,496⟩
def InwardFinite257to384Tree109 : InwardFiniteTree := (.splitQ 2585066186110664704 (.splitN 284 (.splitQ 1936547839769313280 (.splitQ 1450159080013299712 (.splitQ 351280770934898688 .leaf .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 477381560501272576 (.splitQ 234187180623265792 .leaf .leaf) .leaf) .leaf)) .leaf)
theorem InwardFinite257to384Pass109 : InwardFinite257to384Tree109.checkFold InwardFinite257to384Box109=true := by decide +kernel
theorem InwardFinite257to384Cert109 : InwardFinite257to384Box109.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree109 InwardFinite257to384Pass109

def InwardFinite257to384Box111 : InwardFiniteBox := ⟨281,288,69805794224242688,855683929200394240,496,1888⟩
def InwardFinite257to384Tree111 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 423338364972826624 (.splitA 592 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitN 284 (.splitA 592 .leaf (.splitQ 639511147086610432 .leaf .leaf)) (.splitA 592 .leaf (.splitQ 639511147086610432 .leaf .leaf)))) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf (.splitA 832 .leaf .leaf)) (.splitA 832 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)))) (.splitQ 423338364972826624 (.splitA 1376 (.splitQ 207165582859042816 .leaf (.splitA 1120 .leaf .leaf)) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 1376 (.splitA 1120 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)) (.splitQ 639511147086610432 .leaf (.splitA 1632 .leaf .leaf)))))
theorem InwardFinite257to384Pass111 : InwardFinite257to384Tree111.checkFold InwardFinite257to384Box111=true := by decide +kernel
theorem InwardFinite257to384Cert111 : InwardFinite257to384Box111.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree111 InwardFinite257to384Pass111

def InwardFinite257to384Box115 : InwardFiniteBox := ⟨281,284,855683929200394240,2801238968224448512,496,1376⟩
def InwardFinite257to384Tree115 : InwardFiniteTree := (.splitA 656 .leaf (.splitQ 1342072688956407808 (.splitA 1088 (.splitA 848 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 (.splitA 944 .leaf .leaf) (.splitA 992 .leaf .leaf))) (.splitQ 1098878309078401024 (.splitA 1216 .leaf .leaf) (.splitA 1216 .leaf .leaf))) (.splitN 282 (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 .leaf (.splitQ 1972576636788277248 .leaf .leaf)))) (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 .leaf .leaf) (.splitQ 1972576636788277248 .leaf (.splitQ 2594073385365405696 (.splitQ 2278821411449470976 .leaf .leaf) .skip))))))))
theorem InwardFinite257to384Pass115 : InwardFinite257to384Tree115.checkFold InwardFinite257to384Box115=true := by decide +kernel
theorem InwardFinite257to384Cert115 : InwardFinite257to384Box115.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree115 InwardFinite257to384Pass115

def InwardFinite257to384Box116 : InwardFiniteBox := ⟨281,284,855683929200394240,2801238968224448512,1376,1888⟩
def InwardFinite257to384Tree116 : InwardFiniteTree := (.splitQ 1828461448712421376 (.splitQ 1342072688956407808 (.splitQ 1098878309078401024 (.splitA 1632 .leaf .leaf) (.splitA 1632 .leaf .leaf)) (.splitA 1632 (.splitQ 1585267068834414592 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf)) (.splitQ 1585267068834414592 .leaf (.splitA 1760 .leaf .leaf)))) (.splitQ 2071655828590428160 (.splitA 1632 (.splitN 282 .leaf .leaf) (.splitA 1760 .leaf .leaf)) (.splitQ 2612087783874887680 (.splitA 1632 (.splitN 282 (.splitQ 2341871806232657920 .leaf .leaf) (.splitQ 2341871806232657920 .leaf .leaf)) (.splitQ 2341871806232657920 (.splitN 282 (.splitQ 2206763817411543040 .leaf .leaf) (.splitQ 2206763817411543040 .leaf .leaf)) (.splitN 282 .leaf .leaf))) .skip)))
theorem InwardFinite257to384Pass116 : InwardFinite257to384Tree116.checkFold InwardFinite257to384Box116=true := by decide +kernel
theorem InwardFinite257to384Cert116 : InwardFinite257to384Box116.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree116 InwardFinite257to384Pass116

def InwardFinite257to384Box118 : InwardFiniteBox := ⟨285,288,855683929200394240,2801238968224448512,496,1376⟩
def InwardFinite257to384Tree118 : InwardFiniteTree := (.splitA 656 .leaf (.splitQ 1342072688956407808 (.splitA 1088 (.splitA 848 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 (.splitA 944 .leaf .leaf) (.splitA 992 .leaf .leaf))) (.splitQ 1098878309078401024 (.splitA 1216 .leaf .leaf) (.splitA 1216 .leaf .leaf))) (.splitN 286 (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 .leaf .leaf) (.splitQ 1972576636788277248 .leaf (.splitQ 2594073385365405696 (.splitQ 2278821411449470976 .leaf .leaf) .skip))))) (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 .leaf .leaf) (.splitQ 1972576636788277248 .leaf (.splitQ 2179742219647320064 .leaf .leaf))))))))
theorem InwardFinite257to384Pass118 : InwardFinite257to384Tree118.checkFold InwardFinite257to384Box118=true := by decide +kernel
theorem InwardFinite257to384Cert118 : InwardFinite257to384Box118.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree118 InwardFinite257to384Pass118

end SharpKL
