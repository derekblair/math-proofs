import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box243 : InwardFiniteBox := ⟨297,300,855683929200394240,2801238968224448512,496,1376⟩
def InwardFinite257to384Tree243 : InwardFiniteTree := (.splitA 656 .leaf (.splitQ 1342072688956407808 (.splitA 928 (.splitA 784 .leaf (.splitQ 1098878309078401024 .leaf .leaf)) (.splitA 1088 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf (.splitA 1216 .leaf .leaf)))) (.splitN 298 (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 (.splitA 1008 .leaf .leaf) .leaf) (.splitQ 2251799813685248000 (.splitQ 1972576636788277248 .leaf .leaf) .leaf)))) (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 (.splitA 1008 .leaf .leaf) .leaf) (.splitQ 2251799813685248000 (.splitQ 1972576636788277248 .leaf .leaf) .leaf)))))))
theorem InwardFinite257to384Pass243 : InwardFinite257to384Tree243.checkFold InwardFinite257to384Box243=true := by decide +kernel
theorem InwardFinite257to384Cert243 : InwardFinite257to384Box243.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree243 InwardFinite257to384Pass243

def InwardFinite257to384Box245 : InwardFiniteBox := ⟨301,304,855683929200394240,2801238968224448512,496,656⟩
def InwardFinite257to384Tree245 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass245 : InwardFinite257to384Tree245.checkFold InwardFinite257to384Box245=true := by decide +kernel
theorem InwardFinite257to384Cert245 : InwardFinite257to384Box245.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree245 InwardFinite257to384Pass245

def InwardFinite257to384Box246 : InwardFiniteBox := ⟨301,304,855683929200394240,2801238968224448512,656,1376⟩
def InwardFinite257to384Tree246 : InwardFiniteTree := (.splitQ 1342072688956407808 (.splitA 928 (.splitA 784 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf .leaf)) (.splitA 1088 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf (.splitA 1216 .leaf .leaf)))) (.splitN 302 (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 (.splitA 1008 .leaf .leaf) .leaf) (.splitQ 2251799813685248000 (.splitQ 1972576636788277248 .leaf .leaf) .leaf)))) (.splitA 784 .leaf (.splitQ 1702360659146047488 (.splitA 1152 (.splitA 1008 .leaf .leaf) (.splitQ 1522216674051227648 .leaf .leaf)) (.splitA 1152 (.splitQ 1972576636788277248 (.splitA 1008 .leaf .leaf) (.splitQ 2179742219647320064 .leaf .leaf)) (.splitQ 2251799813685248000 (.splitQ 1972576636788277248 .leaf .leaf) .leaf))))))
theorem InwardFinite257to384Pass246 : InwardFinite257to384Tree246.checkFold InwardFinite257to384Box246=true := by decide +kernel
theorem InwardFinite257to384Cert246 : InwardFinite257to384Box246.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree246 InwardFinite257to384Pass246

def InwardFinite257to384Box248 : InwardFiniteBox := ⟨297,304,855683929200394240,1828461448712421376,1376,1888⟩
def InwardFinite257to384Tree248 : InwardFiniteTree := (.splitQ 1342072688956407808 (.splitA 1632 (.splitQ 1098878309078401024 .leaf (.splitA 1504 .leaf .leaf)) (.splitQ 1098878309078401024 .leaf .leaf)) (.splitA 1632 (.splitQ 1585267068834414592 (.splitN 300 .leaf .leaf) (.splitN 300 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf))) (.splitQ 1585267068834414592 .leaf (.splitN 300 .leaf .leaf))))
theorem InwardFinite257to384Pass248 : InwardFinite257to384Tree248.checkFold InwardFinite257to384Box248=true := by decide +kernel
theorem InwardFinite257to384Cert248 : InwardFinite257to384Box248.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree248 InwardFinite257to384Pass248

def InwardFinite257to384Box249 : InwardFiniteBox := ⟨297,304,1828461448712421376,2801238968224448512,1376,1888⟩
def InwardFinite257to384Tree249 : InwardFiniteTree := (.splitQ 2314850208468434944 (.splitN 300 (.splitA 1632 (.splitQ 2071655828590428160 (.splitA 1504 .leaf .leaf) (.splitN 298 .leaf .leaf)) (.splitQ 2071655828590428160 (.splitA 1760 .leaf .leaf) (.splitN 298 .leaf .leaf))) (.splitA 1632 (.splitQ 2071655828590428160 (.splitA 1504 .leaf .leaf) (.splitN 302 .leaf .leaf)) (.splitQ 2071655828590428160 (.splitA 1760 .leaf .leaf) (.splitA 1760 .leaf .leaf)))) (.splitN 300 (.splitA 1632 (.splitN 298 (.splitQ 2431943798780067840 .leaf .leaf) (.splitQ 2431943798780067840 .leaf .leaf)) (.splitN 298 (.splitQ 2558044588346441728 .leaf .leaf) (.splitQ 2558044588346441728 .leaf .leaf))) (.splitA 1632 (.splitN 302 (.splitQ 2558044588346441728 .leaf .leaf) (.splitQ 2558044588346441728 .leaf .leaf)) (.splitQ 2558044588346441728 (.splitN 302 .leaf .leaf) (.splitN 302 .leaf .leaf)))))
theorem InwardFinite257to384Pass249 : InwardFinite257to384Tree249.checkFold InwardFinite257to384Box249=true := by decide +kernel
theorem InwardFinite257to384Cert249 : InwardFinite257to384Box249.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree249 InwardFinite257to384Pass249

def InwardFinite257to384Box250 : InwardFiniteBox := ⟨297,304,2801238968224448512,3458764513820540928,496,1888⟩
def InwardFinite257to384Tree250 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass250 : InwardFinite257to384Tree250.checkFold InwardFinite257to384Box250=true := by decide +kernel
theorem InwardFinite257to384Cert250 : InwardFinite257to384Box250.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree250 InwardFinite257to384Pass250

def InwardFinite257to384Box252 : InwardFiniteBox := ⟨305,320,16,3458764513820540928,0,31⟩
def InwardFinite257to384Tree252 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass252 : InwardFinite257to384Tree252.checkFold InwardFinite257to384Box252=true := by decide +kernel
theorem InwardFinite257to384Cert252 : InwardFinite257to384Box252.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree252 InwardFinite257to384Pass252

def InwardFinite257to384Box254 : InwardFiniteBox := ⟨305,320,16,3458764513820540928,31,90⟩
def InwardFinite257to384Tree254 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass254 : InwardFinite257to384Tree254.checkFold InwardFinite257to384Box254=true := by decide +kernel
theorem InwardFinite257to384Cert254 : InwardFinite257to384Box254.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree254 InwardFinite257to384Pass254

def InwardFinite257to384Box256 : InwardFiniteBox := ⟨305,320,16,3458764513820540928,90,192⟩
def InwardFinite257to384Tree256 : InwardFiniteTree := (.splitQ 8388608 .leaf (.splitN 312 .leaf .leaf))
theorem InwardFinite257to384Pass256 : InwardFinite257to384Tree256.checkFold InwardFinite257to384Box256=true := by decide +kernel
theorem InwardFinite257to384Cert256 : InwardFinite257to384Box256.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree256 InwardFinite257to384Pass256

def InwardFinite257to384Box258 : InwardFiniteBox := ⟨305,320,16,8388608,192,1888⟩
def InwardFinite257to384Tree258 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass258 : InwardFinite257to384Tree258.checkFold InwardFinite257to384Box258=true := by decide +kernel
theorem InwardFinite257to384Cert258 : InwardFinite257to384Box258.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree258 InwardFinite257to384Pass258

def InwardFinite257to384Box260 : InwardFiniteBox := ⟨305,320,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree260 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass260 : InwardFinite257to384Tree260.checkFold InwardFinite257to384Box260=true := by decide +kernel
theorem InwardFinite257to384Cert260 : InwardFinite257to384Box260.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree260 InwardFinite257to384Pass260

def InwardFinite257to384Box263 : InwardFiniteBox := ⟨305,312,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree263 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 2296835809958952960 (.splitQ 17451448556060672 .leaf (.splitN 308 .leaf .leaf)) .leaf))
theorem InwardFinite257to384Pass263 : InwardFinite257to384Tree263.checkFold InwardFinite257to384Box263=true := by decide +kernel
theorem InwardFinite257to384Cert263 : InwardFinite257to384Box263.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree263 InwardFinite257to384Pass263

def InwardFinite257to384Box265 : InwardFiniteBox := ⟨305,312,171798691840,272678883688448,336,1888⟩
def InwardFinite257to384Tree265 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite257to384Pass265 : InwardFinite257to384Tree265.checkFold InwardFinite257to384Box265=true := by decide +kernel
theorem InwardFinite257to384Cert265 : InwardFinite257to384Box265.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree265 InwardFinite257to384Pass265

def InwardFinite257to384Box267 : InwardFiniteBox := ⟨305,312,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree267 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass267 : InwardFinite257to384Tree267.checkFold InwardFinite257to384Box267=true := by decide +kernel
theorem InwardFinite257to384Cert267 : InwardFinite257to384Box267.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree267 InwardFinite257to384Pass267

def InwardFinite257to384Box269 : InwardFiniteBox := ⟨305,312,69805794224242688,3458764513820540928,336,496⟩
def InwardFinite257to384Tree269 : InwardFiniteTree := (.splitQ 2585066186110664704 (.splitN 308 (.splitQ 1936547839769313280 (.splitQ 477381560501272576 (.splitQ 234187180623265792 .leaf .leaf) .leaf) .leaf) (.splitQ 1936547839769313280 (.splitQ 477381560501272576 (.splitQ 234187180623265792 .leaf .leaf) .leaf) .leaf)) .leaf)
theorem InwardFinite257to384Pass269 : InwardFinite257to384Tree269.checkFold InwardFinite257to384Box269=true := by decide +kernel
theorem InwardFinite257to384Cert269 : InwardFinite257to384Box269.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree269 InwardFinite257to384Pass269

def InwardFinite257to384Box271 : InwardFiniteBox := ⟨305,312,69805794224242688,855683929200394240,496,1888⟩
def InwardFinite257to384Tree271 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 423338364972826624 (.splitA 592 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 592 (.splitN 308 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 832 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)))) (.splitQ 423338364972826624 (.splitA 1376 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 1376 (.splitA 1120 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass271 : InwardFinite257to384Tree271.checkFold InwardFinite257to384Box271=true := by decide +kernel
theorem InwardFinite257to384Cert271 : InwardFinite257to384Box271.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree271 InwardFinite257to384Pass271

def InwardFinite257to384Box276 : InwardFiniteBox := ⟨305,308,855683929200394240,2801238968224448512,496,656⟩
def InwardFinite257to384Tree276 : InwardFiniteTree := (.splitQ 2314850208468434944 (.splitQ 1215971899390033920 .leaf .leaf) .leaf)
theorem InwardFinite257to384Pass276 : InwardFinite257to384Tree276.checkFold InwardFinite257to384Box276=true := by decide +kernel
theorem InwardFinite257to384Cert276 : InwardFinite257to384Box276.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree276 InwardFinite257to384Pass276

end SharpKL
