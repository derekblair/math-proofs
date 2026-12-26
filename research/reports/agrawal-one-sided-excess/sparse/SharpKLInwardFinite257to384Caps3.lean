import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box119 : InwardFiniteBox := ⟨285,288,855683929200394240,2801238968224448512,1376,1888⟩
def InwardFinite257to384Tree119 : InwardFiniteTree := (.splitQ 1828461448712421376 (.splitQ 1342072688956407808 (.splitQ 1098878309078401024 (.splitA 1632 .leaf .leaf) (.splitA 1632 .leaf .leaf)) (.splitA 1632 (.splitQ 1585267068834414592 (.splitA 1504 .leaf .leaf) (.splitA 1504 .leaf .leaf)) (.splitQ 1585267068834414592 .leaf (.splitA 1760 .leaf .leaf)))) (.splitQ 2071655828590428160 (.splitA 1632 (.splitA 1504 .leaf .leaf) (.splitA 1760 .leaf .leaf)) (.splitQ 2612087783874887680 (.splitA 1632 (.splitN 286 (.splitQ 2341871806232657920 .leaf .leaf) (.splitQ 2341871806232657920 .leaf .leaf)) (.splitQ 2341871806232657920 (.splitN 286 (.splitQ 2206763817411543040 .leaf .leaf) (.splitQ 2206763817411543040 .leaf .leaf)) (.splitN 286 .leaf .leaf))) .skip)))
theorem InwardFinite257to384Pass119 : InwardFinite257to384Tree119.checkFold InwardFinite257to384Box119=true := by decide +kernel
theorem InwardFinite257to384Cert119 : InwardFinite257to384Box119.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree119 InwardFinite257to384Pass119

def InwardFinite257to384Box120 : InwardFiniteBox := ⟨281,288,2801238968224448512,3458764513820540928,496,1888⟩
def InwardFinite257to384Tree120 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass120 : InwardFinite257to384Tree120.checkFold InwardFinite257to384Box120=true := by decide +kernel
theorem InwardFinite257to384Cert120 : InwardFinite257to384Box120.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree120 InwardFinite257to384Pass120

def InwardFinite257to384Box123 : InwardFiniteBox := ⟨257,288,16,720575940379279360,1888,4736⟩
def InwardFinite257to384Tree123 : InwardFiniteTree := (.splitA 3072 (.splitQ 123145302310912 .leaf (.splitQ 207165582859042816 (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitQ 459367161991790592 (.splitA 2368 .leaf .leaf) (.splitA 2368 (.splitQ 585467951558164480 .leaf .leaf) (.splitQ 585467951558164480 .leaf .leaf))))) (.splitQ 123145302310912 .leaf (.splitQ 207165582859042816 (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf)) (.splitQ 459367161991790592 (.splitQ 333266372425416704 .leaf .leaf) (.splitA 3712 .leaf .leaf)))))
theorem InwardFinite257to384Pass123 : InwardFinite257to384Tree123.checkFold InwardFinite257to384Box123=true := by decide +kernel
theorem InwardFinite257to384Cert123 : InwardFinite257to384Box123.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree123 InwardFinite257to384Pass123

def InwardFinite257to384Box127 : InwardFiniteBox := ⟨257,272,720575940379279360,1405123083739594752,1888,3072⟩
def InwardFinite257to384Tree127 : InwardFiniteTree := (.splitA 2368 (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf (.splitA 2048 .leaf .leaf)) (.splitN 264 (.splitQ 1233986297899515904 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf .leaf)) (.splitQ 1233986297899515904 .leaf (.splitA 2048 .leaf .leaf)))) (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf .leaf) (.splitA 2688 (.splitQ 1233986297899515904 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf))))
theorem InwardFinite257to384Pass127 : InwardFinite257to384Tree127.checkFold InwardFinite257to384Box127=true := by decide +kernel
theorem InwardFinite257to384Cert127 : InwardFinite257to384Box127.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree127 InwardFinite257to384Pass127

def InwardFinite257to384Box132 : InwardFiniteBox := ⟨257,264,1405123083739594752,1981583836043018240,1888,3072⟩
def InwardFinite257to384Tree132 : InwardFiniteTree := (.splitA 2368 (.splitQ 1693353459891306496 (.splitA 2048 (.splitN 260 .leaf .leaf) (.splitQ 1549238271815450624 .leaf (.splitN 260 .leaf .leaf))) (.splitN 260 (.splitA 2176 (.splitQ 1837468647967162368 (.splitN 258 .leaf .leaf) (.splitN 258 .leaf .leaf)) (.splitQ 1837468647967162368 .leaf .leaf)) (.splitA 2048 (.splitQ 1837468647967162368 .leaf .leaf) (.splitQ 1837468647967162368 .leaf (.splitA 2176 .leaf .leaf))))) (.splitQ 1693353459891306496 (.splitA 2688 (.splitQ 1549238271815450624 .leaf .leaf) (.splitQ 1549238271815450624 .leaf .leaf)) (.splitA 2688 (.splitN 260 (.splitQ 1837468647967162368 .leaf .leaf) (.splitQ 1837468647967162368 .leaf .leaf)) (.splitQ 1837468647967162368 .leaf (.splitN 260 .leaf .leaf)))))
theorem InwardFinite257to384Pass132 : InwardFinite257to384Tree132.checkFold InwardFinite257to384Box132=true := by decide +kernel
theorem InwardFinite257to384Cert132 : InwardFinite257to384Box132.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree132 InwardFinite257to384Pass132

def InwardFinite257to384Box135 : InwardFiniteBox := ⟨257,264,1981583836043018240,2413929400270585856,1888,2368⟩
def InwardFinite257to384Tree135 : InwardFiniteTree := (.splitN 260 (.splitN 258 (.splitA 2176 (.splitQ 2197756618156802048 (.splitQ 2089670227099910144 .leaf .leaf) .leaf) (.splitQ 2197756618156802048 .leaf .leaf)) (.splitA 2176 (.splitQ 2197756618156802048 (.splitQ 2089670227099910144 .leaf .leaf) .leaf) (.splitQ 2197756618156802048 .leaf .leaf))) (.splitQ 2197756618156802048 (.splitA 2176 (.splitN 262 (.splitQ 2089670227099910144 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf)) (.splitN 262 .leaf .leaf)) (.splitN 262 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf))))
theorem InwardFinite257to384Pass135 : InwardFinite257to384Tree135.checkFold InwardFinite257to384Box135=true := by decide +kernel
theorem InwardFinite257to384Cert135 : InwardFinite257to384Box135.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree135 InwardFinite257to384Pass135

def InwardFinite257to384Box136 : InwardFiniteBox := ⟨257,264,1981583836043018240,2413929400270585856,2368,3072⟩
def InwardFinite257to384Tree136 : InwardFiniteTree := (.splitN 260 (.splitA 2688 (.splitQ 2197756618156802048 (.splitN 258 (.splitQ 2089670227099910144 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf)) (.splitQ 2359886204742139904 (.splitN 258 .leaf .leaf) .skip)) (.splitQ 2197756618156802048 (.splitQ 2089670227099910144 .leaf .leaf) (.splitQ 2359886204742139904 (.splitN 258 .leaf .leaf) .skip))) (.splitA 2688 (.splitQ 2197756618156802048 (.splitQ 2089670227099910144 .leaf .leaf) (.splitN 262 .leaf .leaf)) (.splitQ 2197756618156802048 (.splitQ 2089670227099910144 .leaf .leaf) (.splitN 262 .leaf .leaf))))
theorem InwardFinite257to384Pass136 : InwardFinite257to384Tree136.checkFold InwardFinite257to384Box136=true := by decide +kernel
theorem InwardFinite257to384Cert136 : InwardFinite257to384Box136.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree136 InwardFinite257to384Pass136

def InwardFinite257to384Box137 : InwardFiniteBox := ⟨257,264,2413929400270585856,2558044588346441728,1888,3072⟩
def InwardFinite257to384Tree137 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass137 : InwardFinite257to384Tree137.checkFold InwardFinite257to384Box137=true := by decide +kernel
theorem InwardFinite257to384Cert137 : InwardFinite257to384Box137.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree137 InwardFinite257to384Pass137

def InwardFinite257to384Box139 : InwardFiniteBox := ⟨265,272,1405123083739594752,1981583836043018240,1888,3072⟩
def InwardFinite257to384Tree139 : InwardFiniteTree := (.splitA 2368 (.splitQ 1693353459891306496 (.splitA 2048 (.splitN 268 .leaf .leaf) (.splitQ 1549238271815450624 .leaf (.splitN 268 .leaf .leaf))) (.splitN 268 (.splitA 2048 (.splitQ 1837468647967162368 .leaf .leaf) (.splitQ 1837468647967162368 .leaf (.splitA 2176 .leaf .leaf))) (.splitA 2048 (.splitQ 1837468647967162368 .leaf .leaf) (.splitQ 1837468647967162368 .leaf .leaf)))) (.splitQ 1693353459891306496 (.splitA 2688 (.splitQ 1549238271815450624 .leaf .leaf) (.splitQ 1549238271815450624 .leaf .leaf)) (.splitA 2688 (.splitQ 1837468647967162368 .leaf (.splitN 268 .leaf .leaf)) (.splitQ 1837468647967162368 .leaf (.splitN 268 .leaf .leaf)))))
theorem InwardFinite257to384Pass139 : InwardFinite257to384Tree139.checkFold InwardFinite257to384Box139=true := by decide +kernel
theorem InwardFinite257to384Cert139 : InwardFinite257to384Box139.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree139 InwardFinite257to384Pass139

def InwardFinite257to384Box141 : InwardFiniteBox := ⟨265,272,1981583836043018240,2558044588346441728,1888,2368⟩
def InwardFinite257to384Tree141 : InwardFiniteTree := (.splitN 268 (.splitQ 2269814212194729984 (.splitA 2176 (.splitN 266 (.splitQ 2125699024118874112 .leaf .leaf) (.splitQ 2125699024118874112 .leaf .leaf)) (.splitQ 2125699024118874112 .leaf .leaf)) (.splitQ 2485986994308513792 (.splitQ 2431943798780067840 (.splitN 266 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf)) .skip) .skip)) (.splitQ 2269814212194729984 (.splitA 2176 (.splitN 270 (.splitQ 2125699024118874112 .leaf .leaf) (.splitQ 2125699024118874112 .leaf .leaf)) (.splitQ 2125699024118874112 .leaf .leaf)) (.splitQ 2485986994308513792 (.splitN 270 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass141 : InwardFinite257to384Tree141.checkFold InwardFinite257to384Box141=true := by decide +kernel
theorem InwardFinite257to384Cert141 : InwardFinite257to384Box141.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree141 InwardFinite257to384Pass141

def InwardFinite257to384Box142 : InwardFiniteBox := ⟨265,272,1981583836043018240,2558044588346441728,2368,3072⟩
def InwardFinite257to384Tree142 : InwardFiniteTree := (.splitN 268 (.splitA 2688 (.splitQ 2269814212194729984 (.splitQ 2125699024118874112 .leaf (.splitN 266 .leaf .leaf)) (.splitQ 2485986994308513792 (.splitQ 2431943798780067840 (.splitN 266 .leaf .leaf) .skip) .skip)) (.splitQ 2269814212194729984 (.splitQ 2125699024118874112 .leaf (.splitA 2880 .leaf .leaf)) (.splitQ 2485986994308513792 (.splitQ 2431943798780067840 (.splitN 266 .leaf .leaf) .skip) .skip))) (.splitQ 2269814212194729984 (.splitA 2688 (.splitQ 2125699024118874112 .leaf (.splitN 270 .leaf .leaf)) (.splitQ 2125699024118874112 .leaf .leaf)) (.splitQ 2485986994308513792 (.splitA 2688 (.splitN 270 .leaf .leaf) (.splitN 270 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass142 : InwardFinite257to384Tree142.checkFold InwardFinite257to384Box142=true := by decide +kernel
theorem InwardFinite257to384Cert142 : InwardFinite257to384Box142.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree142 InwardFinite257to384Pass142

def InwardFinite257to384Box143 : InwardFiniteBox := ⟨257,272,2558044588346441728,2945354156300304384,1888,3072⟩
def InwardFinite257to384Tree143 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass143 : InwardFinite257to384Tree143.checkFold InwardFinite257to384Box143=true := by decide +kernel
theorem InwardFinite257to384Cert143 : InwardFinite257to384Box143.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree143 InwardFinite257to384Pass143

def InwardFinite257to384Box144 : InwardFiniteBox := ⟨257,272,2945354156300304384,3458764513820540928,1888,3072⟩
def InwardFinite257to384Tree144 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass144 : InwardFinite257to384Tree144.checkFold InwardFinite257to384Box144=true := by decide +kernel
theorem InwardFinite257to384Cert144 : InwardFinite257to384Box144.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree144 InwardFinite257to384Pass144

def InwardFinite257to384Box146 : InwardFiniteBox := ⟨257,272,720575940379279360,1405123083739594752,3072,4736⟩
def InwardFinite257to384Tree146 : InwardFiniteTree := (.splitQ 1062849512059437056 (.splitA 3712 (.splitQ 891712726219358208 .leaf .leaf) (.splitQ 891712726219358208 .leaf .leaf)) (.splitA 3712 (.splitQ 1233986297899515904 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf)))
theorem InwardFinite257to384Pass146 : InwardFinite257to384Tree146.checkFold InwardFinite257to384Box146=true := by decide +kernel
theorem InwardFinite257to384Cert146 : InwardFinite257to384Box146.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree146 InwardFinite257to384Pass146

end SharpKL
