import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box150 : InwardFiniteBox := ⟨257,272,1405123083739594752,1981583836043018240,3072,4736⟩
def InwardFinite257to384Tree150 : InwardFiniteTree := (.splitA 3712 (.splitQ 1693353459891306496 (.splitQ 1549238271815450624 .leaf (.splitA 3392 .leaf .leaf)) (.splitN 264 (.splitQ 1837468647967162368 .leaf (.splitA 3392 .leaf .leaf)) (.splitQ 1837468647967162368 .leaf (.splitA 3392 .leaf .leaf)))) (.splitQ 1693353459891306496 (.splitQ 1549238271815450624 .leaf (.splitA 4032 .leaf .leaf)) (.splitQ 1837468647967162368 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitN 264 .leaf .leaf)))))
theorem InwardFinite257to384Pass150 : InwardFinite257to384Tree150.checkFold InwardFinite257to384Box150=true := by decide +kernel
theorem InwardFinite257to384Cert150 : InwardFinite257to384Box150.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree150 InwardFinite257to384Pass150

def InwardFinite257to384Box152 : InwardFiniteBox := ⟨257,264,1981583836043018240,2558044588346441728,3072,4736⟩
def InwardFinite257to384Tree152 : InwardFiniteTree := (.splitQ 2413929400270585856 (.splitA 3712 (.splitQ 2197756618156802048 (.splitN 260 (.splitA 3392 (.splitQ 2089670227099910144 .leaf .leaf) .leaf) (.splitA 3392 .leaf .leaf)) (.splitN 260 (.splitQ 2359886204742139904 (.splitA 3392 .leaf .leaf) .skip) (.splitA 3392 (.splitQ 2305843009213693952 .leaf .leaf) .leaf))) (.splitQ 2197756618156802048 (.splitA 4032 (.splitQ 2089670227099910144 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf)) (.splitA 4032 (.splitN 260 .leaf .leaf) (.splitN 260 .leaf (.splitA 4352 .leaf .leaf))))) .skip)
theorem InwardFinite257to384Pass152 : InwardFinite257to384Tree152.checkFold InwardFinite257to384Box152=true := by decide +kernel
theorem InwardFinite257to384Cert152 : InwardFinite257to384Box152.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree152 InwardFinite257to384Pass152

def InwardFinite257to384Box153 : InwardFiniteBox := ⟨265,272,1981583836043018240,2558044588346441728,3072,4736⟩
def InwardFinite257to384Tree153 : InwardFiniteTree := (.splitA 3712 (.splitQ 2269814212194729984 (.splitQ 2125699024118874112 (.splitA 3392 .leaf .leaf) (.splitA 3392 (.splitN 268 .leaf .leaf) .leaf)) (.splitQ 2485986994308513792 (.splitN 268 (.splitQ 2431943798780067840 (.splitA 3392 .leaf .leaf) .skip) (.splitA 3392 .leaf .leaf)) .skip)) (.splitQ 2269814212194729984 (.splitQ 2125699024118874112 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf)) (.splitQ 2485986994308513792 (.splitA 4032 (.splitN 268 .leaf .leaf) (.splitN 268 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass153 : InwardFinite257to384Tree153.checkFold InwardFinite257to384Box153=true := by decide +kernel
theorem InwardFinite257to384Cert153 : InwardFinite257to384Box153.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree153 InwardFinite257to384Pass153

def InwardFinite257to384Box154 : InwardFiniteBox := ⟨257,272,2558044588346441728,2945354156300304384,3072,4736⟩
def InwardFinite257to384Tree154 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass154 : InwardFinite257to384Tree154.checkFold InwardFinite257to384Box154=true := by decide +kernel
theorem InwardFinite257to384Cert154 : InwardFinite257to384Box154.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree154 InwardFinite257to384Pass154

def InwardFinite257to384Box155 : InwardFiniteBox := ⟨257,272,2945354156300304384,3458764513820540928,3072,4736⟩
def InwardFinite257to384Tree155 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass155 : InwardFinite257to384Tree155.checkFold InwardFinite257to384Box155=true := by decide +kernel
theorem InwardFinite257to384Cert155 : InwardFinite257to384Box155.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree155 InwardFinite257to384Pass155

def InwardFinite257to384Box158 : InwardFiniteBox := ⟨273,288,720575940379279360,1405123083739594752,1888,3072⟩
def InwardFinite257to384Tree158 : InwardFiniteTree := (.splitA 2368 (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf .leaf) (.splitA 2048 (.splitQ 1233986297899515904 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf))) (.splitQ 1062849512059437056 (.splitQ 891712726219358208 .leaf .leaf) (.splitA 2688 (.splitQ 1233986297899515904 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf))))
theorem InwardFinite257to384Pass158 : InwardFinite257to384Tree158.checkFold InwardFinite257to384Box158=true := by decide +kernel
theorem InwardFinite257to384Cert158 : InwardFinite257to384Box158.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree158 InwardFinite257to384Pass158

def InwardFinite257to384Box163 : InwardFiniteBox := ⟨273,280,1405123083739594752,1981583836043018240,1888,3072⟩
def InwardFinite257to384Tree163 : InwardFiniteTree := (.splitA 2368 (.splitQ 1693353459891306496 (.splitA 2048 (.splitQ 1549238271815450624 .leaf .leaf) (.splitQ 1549238271815450624 .leaf .leaf)) (.splitN 276 (.splitA 2048 (.splitQ 1837468647967162368 .leaf .leaf) (.splitQ 1837468647967162368 .leaf .leaf)) (.splitA 2048 (.splitQ 1837468647967162368 .leaf .leaf) (.splitQ 1837468647967162368 .leaf .leaf)))) (.splitQ 1693353459891306496 (.splitA 2688 (.splitQ 1549238271815450624 .leaf .leaf) .leaf) (.splitA 2688 (.splitQ 1837468647967162368 .leaf (.splitN 276 .leaf .leaf)) (.splitQ 1837468647967162368 .leaf .leaf))))
theorem InwardFinite257to384Pass163 : InwardFinite257to384Tree163.checkFold InwardFinite257to384Box163=true := by decide +kernel
theorem InwardFinite257to384Cert163 : InwardFinite257to384Box163.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree163 InwardFinite257to384Pass163

def InwardFinite257to384Box165 : InwardFiniteBox := ⟨273,280,1981583836043018240,2558044588346441728,1888,2368⟩
def InwardFinite257to384Tree165 : InwardFiniteTree := (.splitN 276 (.splitQ 2269814212194729984 (.splitA 2176 (.splitQ 2125699024118874112 (.splitN 274 .leaf .leaf) (.splitN 274 .leaf .leaf)) (.splitQ 2125699024118874112 .leaf .leaf)) (.splitN 274 (.splitQ 2485986994308513792 (.splitA 2176 .leaf .leaf) .skip) (.splitA 2176 (.splitA 2048 .leaf .leaf) .leaf))) (.splitQ 2269814212194729984 (.splitA 2176 (.splitQ 2125699024118874112 (.splitN 278 .leaf .leaf) (.splitN 278 .leaf .leaf)) (.splitQ 2125699024118874112 .leaf .leaf)) (.splitN 278 (.splitA 2176 (.splitA 2048 .leaf .leaf) .leaf) (.splitA 2176 (.splitQ 2413929400270585856 .leaf .leaf) .leaf))))
theorem InwardFinite257to384Pass165 : InwardFinite257to384Tree165.checkFold InwardFinite257to384Box165=true := by decide +kernel
theorem InwardFinite257to384Cert165 : InwardFinite257to384Box165.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree165 InwardFinite257to384Pass165

def InwardFinite257to384Box166 : InwardFiniteBox := ⟨273,280,1981583836043018240,2558044588346441728,2368,3072⟩
def InwardFinite257to384Tree166 : InwardFiniteTree := (.splitQ 2269814212194729984 (.splitA 2688 (.splitN 276 (.splitQ 2125699024118874112 .leaf .leaf) (.splitQ 2125699024118874112 .leaf .leaf)) (.splitQ 2125699024118874112 (.splitN 276 .leaf .leaf) (.splitN 276 .leaf .leaf))) (.splitN 276 (.splitA 2688 (.splitN 274 .leaf (.splitQ 2413929400270585856 .leaf .leaf)) (.splitN 274 .leaf (.splitA 2880 .leaf .leaf))) (.splitA 2688 (.splitQ 2413929400270585856 (.splitN 278 .leaf .leaf) (.splitN 278 .leaf .leaf)) (.splitQ 2413929400270585856 .leaf (.splitN 278 .leaf .leaf)))))
theorem InwardFinite257to384Pass166 : InwardFinite257to384Tree166.checkFold InwardFinite257to384Box166=true := by decide +kernel
theorem InwardFinite257to384Cert166 : InwardFinite257to384Box166.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree166 InwardFinite257to384Pass166

def InwardFinite257to384Box167 : InwardFiniteBox := ⟨273,280,2558044588346441728,2945354156300304384,1888,3072⟩
def InwardFinite257to384Tree167 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass167 : InwardFinite257to384Tree167.checkFold InwardFinite257to384Box167=true := by decide +kernel
theorem InwardFinite257to384Cert167 : InwardFinite257to384Box167.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree167 InwardFinite257to384Pass167

def InwardFinite257to384Box169 : InwardFiniteBox := ⟨281,288,1405123083739594752,2170735020392579072,1888,3072⟩
def InwardFinite257to384Tree169 : InwardFiniteTree := (.splitA 2368 (.splitQ 1783425452438716416 (.splitQ 1594274268089155584 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf))) (.splitN 284 (.splitQ 1972576636788277248 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf))) (.splitQ 1972576636788277248 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf (.splitA 2176 .leaf .leaf))))) (.splitQ 1783425452438716416 (.splitA 2688 (.splitQ 1594274268089155584 .leaf .leaf) (.splitQ 1594274268089155584 .leaf .leaf)) (.splitA 2688 (.splitQ 1972576636788277248 (.splitN 284 .leaf .leaf) (.splitN 284 .leaf .leaf)) (.splitQ 1972576636788277248 .leaf (.splitN 284 .leaf .leaf)))))
theorem InwardFinite257to384Pass169 : InwardFinite257to384Tree169.checkFold InwardFinite257to384Box169=true := by decide +kernel
theorem InwardFinite257to384Cert169 : InwardFinite257to384Box169.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree169 InwardFinite257to384Pass169

def InwardFinite257to384Box173 : InwardFiniteBox := ⟨281,288,2170735020392579072,2603080584620146688,1888,2368⟩
def InwardFinite257to384Tree173 : InwardFiniteTree := (.splitN 284 (.splitQ 2386907802506362880 (.splitA 2176 (.splitN 282 .leaf .leaf) (.splitN 282 .leaf .leaf)) (.splitN 282 (.splitQ 2549037389091700736 (.splitA 2176 .leaf .leaf) .skip) (.splitA 2176 .leaf .leaf))) (.splitQ 2386907802506362880 (.splitA 2048 (.splitN 286 .leaf .leaf) (.splitA 2176 .leaf (.splitQ 2278821411449470976 .leaf .leaf))) (.splitA 2176 (.splitN 286 .leaf .leaf) (.splitN 286 .leaf .leaf))))
theorem InwardFinite257to384Pass173 : InwardFinite257to384Tree173.checkFold InwardFinite257to384Box173=true := by decide +kernel
theorem InwardFinite257to384Cert173 : InwardFinite257to384Box173.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree173 InwardFinite257to384Pass173

def InwardFinite257to384Box174 : InwardFiniteBox := ⟨281,288,2170735020392579072,2603080584620146688,2368,3072⟩
def InwardFinite257to384Tree174 : InwardFiniteTree := (.splitN 284 (.splitA 2688 (.splitQ 2386907802506362880 (.splitQ 2278821411449470976 .leaf .leaf) (.splitN 282 .leaf .leaf)) (.splitQ 2386907802506362880 (.splitQ 2278821411449470976 .leaf .leaf) (.splitN 282 .leaf .leaf))) (.splitA 2688 (.splitQ 2386907802506362880 (.splitQ 2278821411449470976 .leaf .leaf) (.splitN 286 .leaf .leaf)) (.splitQ 2386907802506362880 (.splitQ 2278821411449470976 .leaf .leaf) (.splitQ 2494994193563254784 .leaf .leaf))))
theorem InwardFinite257to384Pass174 : InwardFinite257to384Tree174.checkFold InwardFinite257to384Box174=true := by decide +kernel
theorem InwardFinite257to384Cert174 : InwardFinite257to384Box174.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree174 InwardFinite257to384Pass174

def InwardFinite257to384Box175 : InwardFiniteBox := ⟨281,288,2603080584620146688,2747195772696002560,1888,3072⟩
def InwardFinite257to384Tree175 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass175 : InwardFinite257to384Tree175.checkFold InwardFinite257to384Box175=true := by decide +kernel
theorem InwardFinite257to384Cert175 : InwardFinite257to384Box175.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree175 InwardFinite257to384Pass175

def InwardFinite257to384Box176 : InwardFiniteBox := ⟨281,288,2747195772696002560,2945354156300304384,1888,3072⟩
def InwardFinite257to384Tree176 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass176 : InwardFinite257to384Tree176.checkFold InwardFinite257to384Box176=true := by decide +kernel
theorem InwardFinite257to384Cert176 : InwardFinite257to384Box176.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree176 InwardFinite257to384Pass176

def InwardFinite257to384Box177 : InwardFiniteBox := ⟨273,288,2945354156300304384,3458764513820540928,1888,3072⟩
def InwardFinite257to384Tree177 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass177 : InwardFinite257to384Tree177.checkFold InwardFinite257to384Box177=true := by decide +kernel
theorem InwardFinite257to384Cert177 : InwardFinite257to384Box177.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree177 InwardFinite257to384Pass177

end SharpKL
