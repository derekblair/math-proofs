import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box814 : InwardFiniteBox := ⟨289,384,2774217370460225536,2945354156300304384,71680,131072⟩
def InwardFinite257to384Tree814 : InwardFiniteTree := (.splitA 100352 (.splitQ 2855282163752894464 (.splitA 86016 (.splitN 312 .leaf (.splitQ 2810246167479189504 .leaf .leaf)) (.splitN 312 .leaf (.splitQ 2810246167479189504 .leaf .leaf))) (.splitN 312 .skip (.splitA 86016 (.splitQ 2900318160026599424 .leaf .leaf) (.splitQ 2900318160026599424 .leaf .leaf)))) (.splitQ 2855282163752894464 (.splitN 312 .leaf (.splitQ 2810246167479189504 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitN 312 .skip (.splitQ 2900318160026599424 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite257to384Pass814 : InwardFinite257to384Tree814.checkFold InwardFinite257to384Box814=true := by decide +kernel
theorem InwardFinite257to384Cert814 : InwardFinite257to384Box814.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree814 InwardFinite257to384Pass814

def InwardFinite257to384Box815 : InwardFiniteBox := ⟨289,384,2945354156300304384,3116490942140383232,71680,131072⟩
def InwardFinite257to384Tree815 : InwardFiniteTree := (.splitN 312 .skip (.splitA 100352 (.splitQ 3026418949592973312 (.splitA 86016 (.splitQ 2981382953319268352 .leaf .leaf) (.splitQ 2981382953319268352 .leaf .leaf)) (.splitN 330 .skip (.splitA 86016 (.splitQ 3071454945866678272 .leaf .leaf) (.splitQ 3071454945866678272 .leaf .leaf)))) (.splitQ 3026418949592973312 (.splitQ 2981382953319268352 (.splitA 114688 .leaf .leaf) (.splitN 330 .skip (.splitA 114688 .leaf .leaf))) (.splitN 330 .skip (.splitQ 3071454945866678272 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))))))
theorem InwardFinite257to384Pass815 : InwardFinite257to384Tree815.checkFold InwardFinite257to384Box815=true := by decide +kernel
theorem InwardFinite257to384Cert815 : InwardFinite257to384Box815.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree815 InwardFinite257to384Pass815

def InwardFinite257to384Box817 : InwardFiniteBox := ⟨289,336,3116490942140383232,3458764513820540928,39936,131072⟩
def InwardFinite257to384Tree817 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass817 : InwardFinite257to384Tree817.checkFold InwardFinite257to384Box817=true := by decide +kernel
theorem InwardFinite257to384Cert817 : InwardFinite257to384Box817.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree817 InwardFinite257to384Pass817

def InwardFinite257to384Box819 : InwardFiniteBox := ⟨337,384,3116490942140383232,3458764513820540928,39936,71680⟩
def InwardFinite257to384Tree819 : InwardFiniteTree := (.splitQ 3287627727980462080 (.splitA 54272 (.splitQ 3197555735433052160 (.splitA 47104 .leaf .leaf) (.splitN 348 .skip (.splitA 47104 .leaf .leaf))) (.splitQ 3197555735433052160 (.splitA 61440 .leaf .leaf) (.splitN 348 .skip (.splitQ 3242591731706757120 .leaf .leaf)))) (.splitN 360 .skip (.splitA 54272 (.splitQ 3368692521273131008 (.splitA 47104 .leaf .leaf) (.splitN 372 .skip .leaf)) (.splitQ 3368692521273131008 (.splitA 61440 .leaf .leaf) (.splitN 372 .skip (.splitQ 3413728517546835968 .leaf .leaf))))))
theorem InwardFinite257to384Pass819 : InwardFinite257to384Tree819.checkFold InwardFinite257to384Box819=true := by decide +kernel
theorem InwardFinite257to384Cert819 : InwardFinite257to384Box819.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree819 InwardFinite257to384Pass819

def InwardFinite257to384Box820 : InwardFiniteBox := ⟨337,384,3116490942140383232,3458764513820540928,71680,131072⟩
def InwardFinite257to384Tree820 : InwardFiniteTree := (.splitQ 3287627727980462080 (.splitA 100352 (.splitQ 3197555735433052160 (.splitA 86016 (.splitQ 3152519739159347200 .leaf .leaf) (.splitQ 3152519739159347200 .leaf .leaf)) (.splitN 348 .skip (.splitA 86016 (.splitQ 3242591731706757120 .leaf .leaf) (.splitQ 3242591731706757120 .leaf .leaf)))) (.splitQ 3197555735433052160 (.splitQ 3152519739159347200 .leaf (.splitN 348 .skip .leaf)) (.splitN 348 .skip (.splitQ 3242591731706757120 .leaf .leaf)))) (.splitN 360 .skip (.splitA 100352 (.splitQ 3368692521273131008 (.splitA 86016 .leaf .leaf) (.splitN 372 .skip (.splitA 86016 .leaf .leaf))) (.splitQ 3368692521273131008 (.splitQ 3323656524999426048 .leaf .leaf) (.splitN 372 .skip (.splitQ 3413728517546835968 .leaf .leaf))))))
theorem InwardFinite257to384Pass820 : InwardFinite257to384Tree820.checkFold InwardFinite257to384Box820=true := by decide +kernel
theorem InwardFinite257to384Cert820 : InwardFinite257to384Box820.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree820 InwardFinite257to384Pass820

end SharpKL
