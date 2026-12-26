import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box277 : InwardFiniteBox := ⟨305,308,855683929200394240,2801238968224448512,656,1376⟩
def InwardFinite257to384Tree277 : InwardFiniteTree := (.splitQ 1342072688956407808 (.splitA 928 (.splitA 784 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf .leaf)) (.splitA 1088 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf (.splitA 1216 .leaf .leaf)))) (.splitQ 1702360659146047488 (.splitA 1088 (.splitA 848 .leaf (.splitA 992 .leaf .leaf)) (.splitA 1216 .leaf (.splitQ 1522216674051227648 .leaf .leaf))) (.splitA 1088 (.splitN 306 (.splitA 752 .leaf (.splitQ 1972576636788277248 .leaf .leaf)) (.splitA 752 .leaf (.splitQ 1972576636788277248 .leaf .leaf))) (.splitQ 2251799813685248000 (.splitQ 1972576636788277248 (.splitA 1216 .leaf .leaf) (.splitA 1216 .leaf (.splitN 306 .leaf .leaf))) (.splitN 306 (.splitA 1280 .leaf .leaf) (.splitA 1280 .leaf .leaf))))))
theorem InwardFinite257to384Pass277 : InwardFinite257to384Tree277.checkFold InwardFinite257to384Box277=true := by decide +kernel
theorem InwardFinite257to384Cert277 : InwardFinite257to384Box277.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree277 InwardFinite257to384Pass277

def InwardFinite257to384Box278 : InwardFiniteBox := ⟨305,308,2801238968224448512,3458764513820540928,496,1376⟩
def InwardFinite257to384Tree278 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass278 : InwardFinite257to384Tree278.checkFold InwardFinite257to384Box278=true := by decide +kernel
theorem InwardFinite257to384Cert278 : InwardFinite257to384Box278.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree278 InwardFinite257to384Pass278

def InwardFinite257to384Box281 : InwardFiniteBox := ⟨309,312,855683929200394240,2801238968224448512,496,656⟩
def InwardFinite257to384Tree281 : InwardFiniteTree := (.splitQ 1342072688956407808 .leaf .leaf)
theorem InwardFinite257to384Pass281 : InwardFinite257to384Tree281.checkFold InwardFinite257to384Box281=true := by decide +kernel
theorem InwardFinite257to384Cert281 : InwardFinite257to384Box281.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree281 InwardFinite257to384Pass281

def InwardFinite257to384Box282 : InwardFiniteBox := ⟨309,312,855683929200394240,2801238968224448512,656,1376⟩
def InwardFinite257to384Tree282 : InwardFiniteTree := (.splitQ 1342072688956407808 (.splitA 928 (.splitA 784 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf .leaf)) (.splitA 1088 (.splitQ 1098878309078401024 .leaf .leaf) (.splitQ 1098878309078401024 .leaf (.splitA 1216 .leaf .leaf)))) (.splitQ 1702360659146047488 (.splitA 1088 (.splitA 848 .leaf (.splitA 992 .leaf .leaf)) (.splitA 1216 .leaf (.splitQ 1522216674051227648 .leaf .leaf))) (.splitA 1088 (.splitN 310 (.splitA 752 .leaf (.splitQ 1972576636788277248 (.splitA 976 .leaf .leaf) .leaf)) (.splitA 752 .leaf (.splitQ 1972576636788277248 (.splitA 976 .leaf .leaf) .leaf))) (.splitQ 2251799813685248000 (.splitQ 1972576636788277248 (.splitA 1216 .leaf .leaf) (.splitA 1216 .leaf (.splitN 310 .leaf .leaf))) (.splitN 310 (.splitQ 2522015791327477760 .leaf .leaf) (.splitQ 2522015791327477760 .leaf .leaf))))))
theorem InwardFinite257to384Pass282 : InwardFinite257to384Tree282.checkFold InwardFinite257to384Box282=true := by decide +kernel
theorem InwardFinite257to384Cert282 : InwardFinite257to384Box282.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree282 InwardFinite257to384Pass282

def InwardFinite257to384Box283 : InwardFiniteBox := ⟨309,312,2801238968224448512,3458764513820540928,496,1376⟩
def InwardFinite257to384Tree283 : InwardFiniteTree := (.splitN 310 .skip .leaf)
theorem InwardFinite257to384Pass283 : InwardFinite257to384Tree283.checkFold InwardFinite257to384Box283=true := by decide +kernel
theorem InwardFinite257to384Cert283 : InwardFinite257to384Box283.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree283 InwardFinite257to384Pass283

def InwardFinite257to384Box285 : InwardFiniteBox := ⟨305,312,855683929200394240,1504202275541745664,1376,1888⟩
def InwardFinite257to384Tree285 : InwardFiniteTree := (.splitQ 1179943102371069952 (.splitA 1632 .leaf .leaf) (.splitA 1632 (.splitQ 1342072688956407808 .leaf .leaf) .leaf))
theorem InwardFinite257to384Pass285 : InwardFinite257to384Tree285.checkFold InwardFinite257to384Box285=true := by decide +kernel
theorem InwardFinite257to384Cert285 : InwardFinite257to384Box285.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree285 InwardFinite257to384Pass285

def InwardFinite257to384Box288 : InwardFiniteBox := ⟨305,312,1504202275541745664,2233785415175766016,1376,1888⟩
def InwardFinite257to384Tree288 : InwardFiniteTree := (.splitQ 1864490245731385344 (.splitA 1632 (.splitN 308 (.splitQ 1684346260636565504 .leaf .leaf) (.splitQ 1684346260636565504 .leaf .leaf)) (.splitQ 1684346260636565504 .leaf (.splitN 308 .leaf .leaf))) (.splitA 1632 (.splitN 308 (.splitQ 2044634230826205184 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf)) (.splitQ 2044634230826205184 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf))) (.splitN 308 (.splitQ 2044634230826205184 .leaf (.splitA 1760 .leaf .leaf)) (.splitQ 2044634230826205184 .leaf .leaf))))
theorem InwardFinite257to384Pass288 : InwardFinite257to384Tree288.checkFold InwardFinite257to384Box288=true := by decide +kernel
theorem InwardFinite257to384Cert288 : InwardFinite257to384Box288.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree288 InwardFinite257to384Pass288

def InwardFinite257to384Box289 : InwardFiniteBox := ⟨305,312,2233785415175766016,2963368554809786368,1376,1888⟩
def InwardFinite257to384Tree289 : InwardFiniteTree := (.splitN 308 (.splitA 1632 (.splitN 306 (.splitQ 2774217370460225536 (.splitQ 2504001392817995776 .leaf .leaf) .skip) (.splitQ 2413929400270585856 .leaf (.splitQ 2819253366733930496 (.splitQ 2612087783874887680 .leaf .leaf) .skip))) (.splitQ 2594073385365405696 (.splitQ 2413929400270585856 (.splitN 306 .leaf .leaf) (.splitN 306 .leaf .leaf)) (.splitQ 2864289363007635456 (.splitQ 2792231768969707520 (.splitN 306 .leaf .leaf) .skip) .skip))) (.splitA 1632 (.splitQ 2594073385365405696 (.splitN 310 (.splitQ 2413929400270585856 .leaf .leaf) (.splitQ 2413929400270585856 .leaf .leaf)) (.splitQ 2864289363007635456 (.splitN 310 .leaf .leaf) .skip)) (.splitQ 2594073385365405696 (.splitQ 2413929400270585856 (.splitA 1760 .leaf .leaf) (.splitN 310 .leaf .leaf)) (.splitQ 2864289363007635456 (.splitN 310 .leaf .leaf) .skip))))
theorem InwardFinite257to384Pass289 : InwardFinite257to384Tree289.checkFold InwardFinite257to384Box289=true := by decide +kernel
theorem InwardFinite257to384Cert289 : InwardFinite257to384Box289.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree289 InwardFinite257to384Pass289

def InwardFinite257to384Box290 : InwardFiniteBox := ⟨305,312,2963368554809786368,3458764513820540928,1376,1888⟩
def InwardFinite257to384Tree290 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass290 : InwardFinite257to384Tree290.checkFold InwardFinite257to384Box290=true := by decide +kernel
theorem InwardFinite257to384Cert290 : InwardFinite257to384Box290.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree290 InwardFinite257to384Pass290

def InwardFinite257to384Box292 : InwardFiniteBox := ⟨313,320,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree292 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 69805794224242688 (.splitA 280 .leaf .leaf) .leaf))
theorem InwardFinite257to384Pass292 : InwardFinite257to384Tree292.checkFold InwardFinite257to384Box292=true := by decide +kernel
theorem InwardFinite257to384Cert292 : InwardFinite257to384Box292.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree292 InwardFinite257to384Pass292

def InwardFinite257to384Box294 : InwardFiniteBox := ⟨313,320,171798691840,272678883688448,336,1888⟩
def InwardFinite257to384Tree294 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite257to384Pass294 : InwardFinite257to384Tree294.checkFold InwardFinite257to384Box294=true := by decide +kernel
theorem InwardFinite257to384Cert294 : InwardFinite257to384Box294.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree294 InwardFinite257to384Pass294

def InwardFinite257to384Box296 : InwardFiniteBox := ⟨313,320,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree296 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass296 : InwardFinite257to384Tree296.checkFold InwardFinite257to384Box296=true := by decide +kernel
theorem InwardFinite257to384Cert296 : InwardFinite257to384Box296.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree296 InwardFinite257to384Pass296

def InwardFinite257to384Box298 : InwardFiniteBox := ⟨313,320,69805794224242688,3458764513820540928,336,496⟩
def InwardFinite257to384Tree298 : InwardFiniteTree := (.splitQ 2585066186110664704 (.splitQ 639511147086610432 (.splitQ 315251973915934720 (.splitA 416 .leaf .leaf) (.splitN 316 .leaf .leaf)) (.splitN 316 .leaf .leaf)) .leaf)
theorem InwardFinite257to384Pass298 : InwardFinite257to384Tree298.checkFold InwardFinite257to384Box298=true := by decide +kernel
theorem InwardFinite257to384Cert298 : InwardFinite257to384Box298.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree298 InwardFinite257to384Pass298

def InwardFinite257to384Box300 : InwardFiniteBox := ⟨313,320,69805794224242688,855683929200394240,496,1888⟩
def InwardFinite257to384Tree300 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 423338364972826624 (.splitA 592 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 592 (.splitN 316 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 832 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)))) (.splitQ 423338364972826624 (.splitA 1376 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 1376 (.splitA 1120 (.splitQ 639511147086610432 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf)) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass300 : InwardFinite257to384Tree300.checkFold InwardFinite257to384Box300=true := by decide +kernel
theorem InwardFinite257to384Cert300 : InwardFinite257to384Box300.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree300 InwardFinite257to384Pass300

def InwardFinite257to384Box304 : InwardFiniteBox := ⟨313,316,855683929200394240,3458764513820540928,496,656⟩
def InwardFinite257to384Tree304 : InwardFiniteTree := (.splitQ 2801238968224448512 (.splitQ 1342072688956407808 .leaf .leaf) .leaf)
theorem InwardFinite257to384Pass304 : InwardFinite257to384Tree304.checkFold InwardFinite257to384Box304=true := by decide +kernel
theorem InwardFinite257to384Cert304 : InwardFinite257to384Box304.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree304 InwardFinite257to384Pass304

def InwardFinite257to384Box306 : InwardFiniteBox := ⟨313,316,855683929200394240,1504202275541745664,656,1376⟩
def InwardFinite257to384Tree306 : InwardFiniteTree := (.splitA 928 (.splitQ 1179943102371069952 (.splitA 784 .leaf .leaf) (.splitA 784 .leaf .leaf)) (.splitA 1088 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 (.splitA 1216 .leaf .leaf) (.splitA 1216 .leaf .leaf))))
theorem InwardFinite257to384Pass306 : InwardFinite257to384Tree306.checkFold InwardFinite257to384Box306=true := by decide +kernel
theorem InwardFinite257to384Cert306 : InwardFinite257to384Box306.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree306 InwardFinite257to384Pass306

end SharpKL
