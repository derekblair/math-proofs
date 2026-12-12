import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box216 : InwardFiniteBox := ⟨289,296,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree216 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass216 : InwardFinite257to384Tree216.checkFold InwardFinite257to384Box216=true := by decide +kernel
theorem InwardFinite257to384Cert216 : InwardFinite257to384Box216.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree216 InwardFinite257to384Pass216

def InwardFinite257to384Box218 : InwardFiniteBox := ⟨289,296,69805794224242688,3458764513820540928,336,496⟩
def InwardFinite257to384Tree218 : InwardFiniteTree := (.splitQ 2585066186110664704 (.splitN 292 (.splitQ 1936547839769313280 (.splitQ 477381560501272576 (.splitQ 234187180623265792 .leaf .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 477381560501272576 (.splitQ 234187180623265792 .leaf .leaf) .leaf) .leaf)) .leaf)
theorem InwardFinite257to384Pass218 : InwardFinite257to384Tree218.checkFold InwardFinite257to384Box218=true := by decide +kernel
theorem InwardFinite257to384Cert218 : InwardFinite257to384Box218.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree218 InwardFinite257to384Pass218

def InwardFinite257to384Box220 : InwardFiniteBox := ⟨289,296,69805794224242688,855683929200394240,496,1888⟩
def InwardFinite257to384Tree220 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 423338364972826624 (.splitA 592 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitN 292 (.splitA 592 .leaf (.splitQ 639511147086610432 .leaf .leaf)) (.splitA 592 .leaf (.splitQ 639511147086610432 .leaf .leaf)))) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 832 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)))) (.splitQ 423338364972826624 (.splitA 1376 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 1376 (.splitA 1120 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass220 : InwardFinite257to384Tree220.checkFold InwardFinite257to384Box220=true := by decide +kernel
theorem InwardFinite257to384Cert220 : InwardFinite257to384Box220.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree220 InwardFinite257to384Pass220

def InwardFinite257to384Box224 : InwardFiniteBox := ⟨289,292,855683929200394240,2801238968224448512,496,1376⟩
def InwardFinite257to384Tree224 : InwardFiniteTree := (.splitA 656 .leaf (.splitQ 1342072688956407808 (.splitA 1088 (.splitA 848 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 (.splitA 944 .leaf .leaf) (.splitA 992 .leaf .leaf))) (.splitQ 1098878309078401024 (.splitA 1216 .leaf .leaf) (.splitA 1216 .leaf .leaf))) (.splitN 290 (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 .leaf .leaf) (.splitQ 1972576636788277248 .leaf (.splitQ 2179742219647320064 .leaf .leaf))))) (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 .leaf .leaf) (.splitQ 1972576636788277248 .leaf (.splitQ 2179742219647320064 .leaf .leaf))))))))
theorem InwardFinite257to384Pass224 : InwardFinite257to384Tree224.checkFold InwardFinite257to384Box224=true := by decide +kernel
theorem InwardFinite257to384Cert224 : InwardFinite257to384Box224.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree224 InwardFinite257to384Pass224

def InwardFinite257to384Box225 : InwardFiniteBox := ⟨293,296,855683929200394240,2801238968224448512,496,1376⟩
def InwardFinite257to384Tree225 : InwardFiniteTree := (.splitA 656 .leaf (.splitQ 1342072688956407808 (.splitA 928 (.splitA 784 .leaf (.splitQ 1098878309078401024 .leaf .leaf)) (.splitA 1088 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf (.splitA 1216 .leaf .leaf)))) (.splitN 294 (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 .leaf .leaf) (.splitQ 1972576636788277248 .leaf (.splitQ 2179742219647320064 .leaf .leaf))))) (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 (.splitA 1008 .leaf .leaf) .leaf) (.splitQ 1972576636788277248 .leaf (.splitQ 2179742219647320064 .leaf .leaf))))))))
theorem InwardFinite257to384Pass225 : InwardFinite257to384Tree225.checkFold InwardFinite257to384Box225=true := by decide +kernel
theorem InwardFinite257to384Cert225 : InwardFinite257to384Box225.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree225 InwardFinite257to384Pass225

def InwardFinite257to384Box227 : InwardFiniteBox := ⟨289,296,855683929200394240,1828461448712421376,1376,1888⟩
def InwardFinite257to384Tree227 : InwardFiniteTree := (.splitQ 1342072688956407808 (.splitA 1632 (.splitQ 1098878309078401024 .leaf (.splitA 1504 .leaf .leaf)) (.splitQ 1098878309078401024 .leaf .leaf)) (.splitA 1632 (.splitQ 1585267068834414592 (.splitN 292 (.splitA 1504 .leaf .leaf) .leaf) (.splitN 292 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf))) (.splitQ 1585267068834414592 (.splitA 1760 .leaf .leaf) (.splitN 292 (.splitA 1760 .leaf .leaf) .leaf))))
theorem InwardFinite257to384Pass227 : InwardFinite257to384Tree227.checkFold InwardFinite257to384Box227=true := by decide +kernel
theorem InwardFinite257to384Cert227 : InwardFinite257to384Box227.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree227 InwardFinite257to384Pass227

def InwardFinite257to384Box228 : InwardFiniteBox := ⟨289,296,1828461448712421376,2801238968224448512,1376,1888⟩
def InwardFinite257to384Tree228 : InwardFiniteTree := (.splitN 292 (.splitQ 2314850208468434944 (.splitA 1632 (.splitQ 2071655828590428160 (.splitA 1504 .leaf .leaf) (.splitN 290 .leaf .leaf)) (.splitQ 2071655828590428160 (.splitA 1760 .leaf .leaf) (.splitN 290 .leaf .leaf))) (.splitQ 2675138178658074624 (.splitA 1632 (.splitN 290 .leaf .leaf) (.splitN 290 (.splitQ 2494994193563254784 .leaf .leaf) (.splitQ 2494994193563254784 .leaf .leaf))) .skip)) (.splitQ 2314850208468434944 (.splitA 1632 (.splitQ 2071655828590428160 (.splitA 1504 .leaf .leaf) (.splitN 294 .leaf .leaf)) (.splitQ 2071655828590428160 (.splitA 1760 .leaf .leaf) (.splitN 294 .leaf .leaf))) (.splitQ 2675138178658074624 (.splitA 1632 (.splitN 294 .leaf (.splitQ 2494994193563254784 .leaf .leaf)) (.splitN 294 (.splitQ 2494994193563254784 .leaf .leaf) (.splitQ 2494994193563254784 .leaf .leaf))) .skip)))
theorem InwardFinite257to384Pass228 : InwardFinite257to384Tree228.checkFold InwardFinite257to384Box228=true := by decide +kernel
theorem InwardFinite257to384Cert228 : InwardFinite257to384Box228.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree228 InwardFinite257to384Pass228

def InwardFinite257to384Box229 : InwardFiniteBox := ⟨289,296,2801238968224448512,3458764513820540928,496,1888⟩
def InwardFinite257to384Tree229 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass229 : InwardFinite257to384Tree229.checkFold InwardFinite257to384Box229=true := by decide +kernel
theorem InwardFinite257to384Cert229 : InwardFinite257to384Box229.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree229 InwardFinite257to384Pass229

def InwardFinite257to384Box231 : InwardFiniteBox := ⟨297,304,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree231 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 2296835809958952960 (.splitQ 17451448556060672 .leaf (.splitQ 1648317463617601536 (.splitN 300 .leaf .leaf) .leaf)) .leaf))
theorem InwardFinite257to384Pass231 : InwardFinite257to384Tree231.checkFold InwardFinite257to384Box231=true := by decide +kernel
theorem InwardFinite257to384Cert231 : InwardFinite257to384Box231.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree231 InwardFinite257to384Pass231

def InwardFinite257to384Box233 : InwardFiniteBox := ⟨297,304,171798691840,272678883688448,336,1888⟩
def InwardFinite257to384Tree233 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite257to384Pass233 : InwardFinite257to384Tree233.checkFold InwardFinite257to384Box233=true := by decide +kernel
theorem InwardFinite257to384Cert233 : InwardFinite257to384Box233.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree233 InwardFinite257to384Pass233

def InwardFinite257to384Box235 : InwardFiniteBox := ⟨297,304,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree235 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass235 : InwardFinite257to384Tree235.checkFold InwardFinite257to384Box235=true := by decide +kernel
theorem InwardFinite257to384Cert235 : InwardFinite257to384Box235.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree235 InwardFinite257to384Pass235

def InwardFinite257to384Box237 : InwardFiniteBox := ⟨297,304,69805794224242688,3458764513820540928,336,496⟩
def InwardFinite257to384Tree237 : InwardFiniteTree := (.splitQ 2585066186110664704 (.splitN 300 (.splitQ 1936547839769313280 (.splitQ 477381560501272576 (.splitQ 234187180623265792 .leaf .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 477381560501272576 (.splitQ 234187180623265792 .leaf .leaf) .leaf) .leaf)) .leaf)
theorem InwardFinite257to384Pass237 : InwardFinite257to384Tree237.checkFold InwardFinite257to384Box237=true := by decide +kernel
theorem InwardFinite257to384Cert237 : InwardFinite257to384Box237.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree237 InwardFinite257to384Pass237

def InwardFinite257to384Box239 : InwardFiniteBox := ⟨297,304,69805794224242688,855683929200394240,496,1888⟩
def InwardFinite257to384Tree239 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 423338364972826624 (.splitA 592 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 592 (.splitN 300 .leaf .leaf) (.splitQ 639511147086610432 .leaf (.splitN 300 .leaf .leaf)))) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 832 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)))) (.splitQ 423338364972826624 (.splitA 1376 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 1376 (.splitA 1120 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass239 : InwardFinite257to384Tree239.checkFold InwardFinite257to384Box239=true := by decide +kernel
theorem InwardFinite257to384Cert239 : InwardFinite257to384Box239.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree239 InwardFinite257to384Pass239

end SharpKL
