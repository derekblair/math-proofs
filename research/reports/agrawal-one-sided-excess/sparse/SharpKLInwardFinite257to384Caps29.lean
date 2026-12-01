import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box743 : InwardFiniteBox := ⟨321,384,2089670227099910144,2774217370460225536,12032,22016⟩
def InwardFinite257to384Tree743 : InwardFiniteTree := (.splitQ 2431943798780067840 (.splitA 15616 (.splitQ 2260807012939988992 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 2260807012939988992 (.splitA 18432 (.splitQ 2170735020392579072 .leaf .leaf) (.splitQ 2170735020392579072 .leaf .leaf)) (.splitA 18432 (.splitQ 2341871806232657920 .leaf .leaf) (.splitQ 2341871806232657920 .leaf .leaf)))) (.splitA 15616 (.splitQ 2603080584620146688 (.splitA 13824 (.splitQ 2513008592072736768 .leaf .leaf) .leaf) (.splitA 13824 (.splitQ 2684145377912815616 .leaf .leaf) (.splitQ 2684145377912815616 .leaf .leaf))) (.splitQ 2603080584620146688 (.splitA 18432 (.splitQ 2513008592072736768 .leaf .leaf) (.splitQ 2513008592072736768 .leaf .leaf)) (.splitA 18432 (.splitQ 2684145377912815616 .leaf .leaf) (.splitQ 2684145377912815616 .leaf .leaf)))))
theorem InwardFinite257to384Pass743 : InwardFinite257to384Tree743.checkFold InwardFinite257to384Box743=true := by decide +kernel
theorem InwardFinite257to384Cert743 : InwardFinite257to384Box743.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree743 InwardFinite257to384Pass743

def InwardFinite257to384Box744 : InwardFiniteBox := ⟨321,384,2089670227099910144,2774217370460225536,22016,39936⟩
def InwardFinite257to384Tree744 : InwardFiniteTree := (.splitQ 2431943798780067840 (.splitQ 2260807012939988992 (.splitA 29184 (.splitQ 2170735020392579072 .leaf (.splitA 25600 .leaf .leaf)) (.splitQ 2170735020392579072 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf))) (.splitA 29184 (.splitQ 2341871806232657920 .leaf (.splitA 25600 .leaf .leaf)) (.splitQ 2341871806232657920 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf)))) (.splitQ 2603080584620146688 (.splitA 29184 (.splitQ 2513008592072736768 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 2513008592072736768 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf))) (.splitA 29184 (.splitQ 2684145377912815616 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 2684145377912815616 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitQ 2729181374186520576 .leaf .leaf))))))
theorem InwardFinite257to384Pass744 : InwardFinite257to384Tree744.checkFold InwardFinite257to384Box744=true := by decide +kernel
theorem InwardFinite257to384Cert744 : InwardFinite257to384Box744.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree744 InwardFinite257to384Pass744

def InwardFinite257to384Box747 : InwardFiniteBox := ⟨321,384,2774217370460225536,3116490942140383232,12032,22016⟩
def InwardFinite257to384Tree747 : InwardFiniteTree := (.splitA 15616 (.splitQ 2945354156300304384 (.splitA 13824 (.splitQ 2855282163752894464 .leaf .leaf) (.splitQ 2855282163752894464 .leaf .leaf)) (.splitN 336 .leaf (.splitA 13824 (.splitQ 3026418949592973312 .leaf .leaf) .leaf))) (.splitQ 2945354156300304384 (.splitA 18432 (.splitQ 2855282163752894464 .leaf .leaf) (.splitQ 2855282163752894464 .leaf .leaf)) (.splitA 18432 (.splitN 336 .leaf (.splitQ 3026418949592973312 .leaf .leaf)) (.splitQ 3026418949592973312 .leaf (.splitN 336 .leaf .leaf)))))
theorem InwardFinite257to384Pass747 : InwardFinite257to384Tree747.checkFold InwardFinite257to384Box747=true := by decide +kernel
theorem InwardFinite257to384Cert747 : InwardFinite257to384Box747.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree747 InwardFinite257to384Pass747

def InwardFinite257to384Box748 : InwardFiniteBox := ⟨321,384,3116490942140383232,3458764513820540928,12032,22016⟩
def InwardFinite257to384Tree748 : InwardFiniteTree := (.splitN 336 .skip (.splitA 15616 (.splitQ 3287627727980462080 (.splitN 360 (.splitN 342 .skip .leaf) (.splitA 13824 .leaf .leaf)) (.splitN 360 .skip (.splitA 13824 .leaf .leaf))) (.splitQ 3287627727980462080 (.splitA 18432 (.splitN 360 .leaf .leaf) (.splitQ 3197555735433052160 .leaf .leaf)) (.splitN 360 .skip (.splitA 18432 .leaf .leaf)))))
theorem InwardFinite257to384Pass748 : InwardFinite257to384Tree748.checkFold InwardFinite257to384Box748=true := by decide +kernel
theorem InwardFinite257to384Cert748 : InwardFinite257to384Box748.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree748 InwardFinite257to384Pass748

def InwardFinite257to384Box750 : InwardFiniteBox := ⟨321,384,2774217370460225536,3116490942140383232,22016,39936⟩
def InwardFinite257to384Tree750 : InwardFiniteTree := (.splitQ 2945354156300304384 (.splitA 29184 (.splitQ 2855282163752894464 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 2855282163752894464 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitQ 2900318160026599424 .leaf .leaf)))) (.splitA 29184 (.splitQ 3026418949592973312 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 3026418949592973312 (.splitA 32768 .leaf (.splitN 352 .leaf .leaf)) (.splitA 32768 .leaf (.splitN 336 .leaf .leaf)))))
theorem InwardFinite257to384Pass750 : InwardFinite257to384Tree750.checkFold InwardFinite257to384Box750=true := by decide +kernel
theorem InwardFinite257to384Cert750 : InwardFinite257to384Box750.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree750 InwardFinite257to384Pass750

def InwardFinite257to384Box751 : InwardFiniteBox := ⟨321,384,3116490942140383232,3458764513820540928,22016,39936⟩
def InwardFinite257to384Tree751 : InwardFiniteTree := (.splitN 336 .skip (.splitQ 3287627727980462080 (.splitA 29184 (.splitQ 3197555735433052160 (.splitA 25600 .leaf .leaf) (.splitN 348 .skip (.splitA 25600 .leaf .leaf))) (.splitQ 3197555735433052160 (.splitA 32768 .leaf .leaf) (.splitN 348 .skip (.splitA 32768 .leaf .leaf)))) (.splitN 360 .skip (.splitA 29184 (.splitQ 3368692521273131008 .leaf .leaf) (.splitQ 3368692521273131008 (.splitA 32768 .leaf .leaf) (.splitN 372 .skip .leaf))))))
theorem InwardFinite257to384Pass751 : InwardFinite257to384Tree751.checkFold InwardFinite257to384Box751=true := by decide +kernel
theorem InwardFinite257to384Cert751 : InwardFinite257to384Box751.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree751 InwardFinite257to384Pass751

def InwardFinite257to384Box754 : InwardFiniteBox := ⟨257,384,16,327680,39936,131072⟩
def InwardFinite257to384Tree754 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass754 : InwardFinite257to384Tree754.checkFold InwardFinite257to384Box754=true := by decide +kernel
theorem InwardFinite257to384Cert754 : InwardFinite257to384Box754.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree754 InwardFinite257to384Pass754

def InwardFinite257to384Box756 : InwardFiniteBox := ⟨257,384,327680,520093696,39936,131072⟩
def InwardFinite257to384Tree756 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass756 : InwardFinite257to384Tree756.checkFold InwardFinite257to384Box756=true := by decide +kernel
theorem InwardFinite257to384Cert756 : InwardFinite257to384Box756.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree756 InwardFinite257to384Pass756

def InwardFinite257to384Box758 : InwardFiniteBox := ⟨257,384,520093696,133143986176,39936,131072⟩
def InwardFinite257to384Tree758 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass758 : InwardFinite257to384Tree758.checkFold InwardFinite257to384Box758=true := by decide +kernel
theorem InwardFinite257to384Cert758 : InwardFinite257to384Box758.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree758 InwardFinite257to384Pass758

def InwardFinite257to384Box760 : InwardFiniteBox := ⟨257,384,133143986176,34902897112121344,39936,131072⟩
def InwardFinite257to384Tree760 : InwardFiniteTree := (.splitA 71680 (.splitQ 3161095929856 .leaf (.splitQ 31885837205504 .leaf (.splitQ 6192449487634432 .leaf (.splitQ 14636698788954112 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf))))) (.splitQ 3161095929856 .leaf (.splitQ 31885837205504 .leaf (.splitQ 184717953466368 .leaf (.splitQ 9007199254740992 (.splitA 100352 .leaf .leaf) (.splitQ 17451448556060672 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 25895697857380352 .leaf .leaf) (.splitQ 25895697857380352 .leaf .leaf))))))))
theorem InwardFinite257to384Pass760 : InwardFinite257to384Tree760.checkFold InwardFinite257to384Box760=true := by decide +kernel
theorem InwardFinite257to384Cert760 : InwardFinite257to384Box760.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree760 InwardFinite257to384Pass760

end SharpKL
