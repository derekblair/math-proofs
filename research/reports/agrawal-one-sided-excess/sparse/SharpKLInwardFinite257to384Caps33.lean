import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box799 : InwardFiniteBox := ⟨257,384,2431943798780067840,2603080584620146688,39936,71680⟩
def InwardFinite257to384Tree799 : InwardFiniteTree := (.splitA 54272 (.splitN 288 (.splitN 264 .skip (.splitQ 2513008592072736768 (.splitA 47104 .leaf .leaf) (.splitN 276 .skip (.splitA 47104 .leaf .leaf)))) (.splitQ 2513008592072736768 (.splitA 47104 (.splitN 336 .leaf .leaf) (.splitN 336 .leaf .leaf)) (.splitA 47104 (.splitN 336 .leaf .leaf) (.splitQ 2558044588346441728 .leaf .leaf)))) (.splitQ 2513008592072736768 (.splitN 288 (.splitN 264 .skip (.splitQ 2467972595799031808 .leaf .leaf)) (.splitA 61440 (.splitQ 2467972595799031808 .leaf .leaf) (.splitQ 2467972595799031808 .leaf .leaf))) (.splitN 288 (.splitN 272 .skip (.splitN 276 .skip (.splitQ 2558044588346441728 .leaf .leaf))) (.splitQ 2558044588346441728 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)))))
theorem InwardFinite257to384Pass799 : InwardFinite257to384Tree799.checkFold InwardFinite257to384Box799=true := by decide +kernel
theorem InwardFinite257to384Cert799 : InwardFinite257to384Box799.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree799 InwardFinite257to384Pass799

def InwardFinite257to384Box800 : InwardFiniteBox := ⟨257,384,2603080584620146688,2774217370460225536,39936,71680⟩
def InwardFinite257to384Tree800 : InwardFiniteTree := (.splitN 288 .skip (.splitA 54272 (.splitQ 2684145377912815616 (.splitA 47104 (.splitN 336 .leaf .leaf) (.splitN 336 .leaf .leaf)) (.splitA 47104 (.splitN 336 (.splitQ 2729181374186520576 .leaf .leaf) .leaf) (.splitN 336 (.splitQ 2729181374186520576 .leaf .leaf) .leaf))) (.splitQ 2684145377912815616 (.splitA 61440 (.splitN 336 .leaf .leaf) (.splitQ 2639109381639110656 .leaf (.splitN 336 .leaf .leaf))) (.splitQ 2729181374186520576 (.splitA 61440 .leaf (.splitN 336 .leaf .leaf)) (.splitA 61440 .leaf (.splitN 336 .leaf .leaf))))))
theorem InwardFinite257to384Pass800 : InwardFinite257to384Tree800.checkFold InwardFinite257to384Box800=true := by decide +kernel
theorem InwardFinite257to384Cert800 : InwardFinite257to384Box800.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree800 InwardFinite257to384Pass800

def InwardFinite257to384Box803 : InwardFiniteBox := ⟨257,384,2431943798780067840,2603080584620146688,71680,100352⟩
def InwardFinite257to384Tree803 : InwardFiniteTree := (.splitQ 2513008592072736768 (.splitN 288 (.splitN 264 .skip (.splitA 86016 (.splitQ 2467972595799031808 .leaf .leaf) (.splitQ 2467972595799031808 .leaf .leaf))) (.splitA 86016 (.splitQ 2467972595799031808 .leaf (.splitN 336 .leaf .leaf)) (.splitQ 2467972595799031808 .leaf .leaf))) (.splitN 288 (.splitN 272 .skip (.splitN 276 .skip (.splitA 86016 .leaf .leaf))) (.splitA 86016 (.splitQ 2558044588346441728 (.splitN 336 .leaf .leaf) (.splitN 336 .leaf .leaf)) (.splitQ 2558044588346441728 .leaf (.splitN 336 .leaf .leaf)))))
theorem InwardFinite257to384Pass803 : InwardFinite257to384Tree803.checkFold InwardFinite257to384Box803=true := by decide +kernel
theorem InwardFinite257to384Cert803 : InwardFinite257to384Box803.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree803 InwardFinite257to384Pass803

def InwardFinite257to384Box804 : InwardFiniteBox := ⟨257,384,2431943798780067840,2603080584620146688,100352,131072⟩
def InwardFinite257to384Tree804 : InwardFiniteTree := (.splitQ 2513008592072736768 (.splitN 288 (.splitN 264 .skip (.splitQ 2467972595799031808 .leaf .leaf)) (.splitQ 2467972595799031808 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitN 288 (.splitN 272 .skip (.splitN 276 .skip (.splitQ 2558044588346441728 .leaf .leaf))) (.splitQ 2558044588346441728 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf (.splitN 336 .leaf .leaf)))))
theorem InwardFinite257to384Pass804 : InwardFinite257to384Tree804.checkFold InwardFinite257to384Box804=true := by decide +kernel
theorem InwardFinite257to384Cert804 : InwardFinite257to384Box804.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree804 InwardFinite257to384Pass804

def InwardFinite257to384Box805 : InwardFiniteBox := ⟨257,384,2603080584620146688,2774217370460225536,71680,131072⟩
def InwardFinite257to384Tree805 : InwardFiniteTree := (.splitN 288 .skip (.splitA 100352 (.splitQ 2684145377912815616 (.splitA 86016 (.splitQ 2639109381639110656 .leaf (.splitN 336 .leaf .leaf)) (.splitQ 2639109381639110656 .leaf (.splitN 336 .leaf .leaf))) (.splitA 86016 (.splitQ 2729181374186520576 (.splitN 336 .leaf .leaf) (.splitN 336 .leaf .leaf)) (.splitQ 2729181374186520576 (.splitN 336 .leaf .leaf) (.splitN 336 .leaf .leaf)))) (.splitQ 2684145377912815616 (.splitQ 2639109381639110656 (.splitA 114688 .leaf .leaf) (.splitA 114688 (.splitN 336 .leaf .leaf) (.splitN 336 .leaf .leaf))) (.splitQ 2729181374186520576 (.splitA 114688 (.splitN 336 .leaf .leaf) (.splitN 336 .leaf .leaf)) (.splitA 114688 (.splitN 336 .leaf .leaf) (.splitN 336 .leaf .leaf))))))
theorem InwardFinite257to384Pass805 : InwardFinite257to384Tree805.checkFold InwardFinite257to384Box805=true := by decide +kernel
theorem InwardFinite257to384Cert805 : InwardFinite257to384Box805.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree805 InwardFinite257to384Pass805

def InwardFinite257to384Box807 : InwardFiniteBox := ⟨257,288,2774217370460225536,3458764513820540928,39936,131072⟩
def InwardFinite257to384Tree807 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass807 : InwardFinite257to384Tree807.checkFold InwardFinite257to384Box807=true := by decide +kernel
theorem InwardFinite257to384Cert807 : InwardFinite257to384Box807.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree807 InwardFinite257to384Pass807

def InwardFinite257to384Box811 : InwardFiniteBox := ⟨289,384,2774217370460225536,2945354156300304384,39936,71680⟩
def InwardFinite257to384Tree811 : InwardFiniteTree := (.splitA 54272 (.splitN 312 .leaf (.splitQ 2855282163752894464 (.splitA 47104 (.splitQ 2810246167479189504 .leaf .leaf) .leaf) (.splitA 47104 (.splitQ 2900318160026599424 .leaf .leaf) (.splitQ 2900318160026599424 .leaf .leaf)))) (.splitQ 2855282163752894464 (.splitN 312 .leaf (.splitA 61440 .leaf (.splitQ 2810246167479189504 .leaf .leaf))) (.splitN 312 .skip (.splitQ 2900318160026599424 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)))))
theorem InwardFinite257to384Pass811 : InwardFinite257to384Tree811.checkFold InwardFinite257to384Box811=true := by decide +kernel
theorem InwardFinite257to384Cert811 : InwardFinite257to384Box811.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree811 InwardFinite257to384Pass811

def InwardFinite257to384Box812 : InwardFiniteBox := ⟨289,384,2945354156300304384,3116490942140383232,39936,71680⟩
def InwardFinite257to384Tree812 : InwardFiniteTree := (.splitN 312 .skip (.splitA 54272 (.splitQ 3026418949592973312 (.splitA 47104 (.splitN 330 .leaf .leaf) (.splitN 330 .leaf .leaf)) (.splitN 330 .skip (.splitA 47104 .leaf .leaf))) (.splitQ 3026418949592973312 (.splitA 61440 (.splitN 330 .leaf .leaf) (.splitN 330 .leaf .leaf)) (.splitN 330 .skip (.splitQ 3071454945866678272 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))))))
theorem InwardFinite257to384Pass812 : InwardFinite257to384Tree812.checkFold InwardFinite257to384Box812=true := by decide +kernel
theorem InwardFinite257to384Cert812 : InwardFinite257to384Box812.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree812 InwardFinite257to384Pass812

end SharpKL
