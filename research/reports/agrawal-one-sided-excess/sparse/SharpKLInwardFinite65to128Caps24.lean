import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box868 : InwardFiniteBox := ⟨81,92,756604737398243328,864691128455135232,39936,71680⟩
def InwardFinite65to128Tree868 : InwardFiniteTree := (.splitN 83 .skip (.splitA 54272 (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitA 47104 .leaf .leaf) (.splitN 86 .skip (.splitA 47104 .leaf .leaf))) (.splitN 90 .skip .leaf)) (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitA 61440 .leaf .leaf) (.splitN 86 .skip (.splitA 61440 .leaf .leaf))) (.splitN 90 .skip .leaf))))
theorem InwardFinite65to128Pass868 : InwardFinite65to128Tree868.checkFold InwardFinite65to128Box868=true := by decide +kernel
theorem InwardFinite65to128Cert868 : InwardFinite65to128Box868.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree868 InwardFinite65to128Pass868

def InwardFinite65to128Box869 : InwardFiniteBox := ⟨81,92,756604737398243328,864691128455135232,71680,131072⟩
def InwardFinite65to128Tree869 : InwardFiniteTree := (.splitN 83 .skip (.splitA 100352 (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitA 86016 .leaf .leaf) (.splitN 86 .skip (.splitA 86016 .leaf .leaf))) (.splitN 90 .skip (.splitN 91 .skip (.splitA 86016 .leaf .leaf)))) (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitA 114688 .leaf .leaf) (.splitN 86 .skip (.splitA 114688 .leaf .leaf))) (.splitN 90 .skip (.splitN 91 .skip .leaf)))))
theorem InwardFinite65to128Pass869 : InwardFinite65to128Tree869.checkFold InwardFinite65to128Box869=true := by decide +kernel
theorem InwardFinite65to128Cert869 : InwardFinite65to128Box869.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree869 InwardFinite65to128Pass869

def InwardFinite65to128Box870 : InwardFiniteBox := ⟨81,92,864691128455135232,936748722493063168,39936,131072⟩
def InwardFinite65to128Tree870 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass870 : InwardFinite65to128Tree870.checkFold InwardFinite65to128Box870=true := by decide +kernel
theorem InwardFinite65to128Cert870 : InwardFinite65to128Box870.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree870 InwardFinite65to128Pass870

def InwardFinite65to128Box871 : InwardFiniteBox := ⟨81,92,936748722493063168,1152921504606846976,39936,131072⟩
def InwardFinite65to128Tree871 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass871 : InwardFinite65to128Tree871.checkFold InwardFinite65to128Box871=true := by decide +kernel
theorem InwardFinite65to128Cert871 : InwardFinite65to128Box871.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree871 InwardFinite65to128Pass871

def InwardFinite65to128Box873 : InwardFiniteBox := ⟨93,128,16,262144,39936,131072⟩
def InwardFinite65to128Tree873 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass873 : InwardFinite65to128Tree873.checkFold InwardFinite65to128Box873=true := by decide +kernel
theorem InwardFinite65to128Cert873 : InwardFinite65to128Box873.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree873 InwardFinite65to128Pass873

def InwardFinite65to128Box875 : InwardFiniteBox := ⟨93,128,262144,402653184,39936,131072⟩
def InwardFinite65to128Tree875 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass875 : InwardFinite65to128Tree875.checkFold InwardFinite65to128Box875=true := by decide +kernel
theorem InwardFinite65to128Cert875 : InwardFinite65to128Box875.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree875 InwardFinite65to128Pass875

def InwardFinite65to128Box877 : InwardFiniteBox := ⟨93,128,402653184,94489280512,39936,131072⟩
def InwardFinite65to128Tree877 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass877 : InwardFinite65to128Tree877.checkFold InwardFinite65to128Box877=true := by decide +kernel
theorem InwardFinite65to128Cert877 : InwardFinite65to128Box877.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree877 InwardFinite65to128Pass877

def InwardFinite65to128Box879 : InwardFiniteBox := ⟨93,128,94489280512,19140298416324608,39936,131072⟩
def InwardFinite65to128Tree879 : InwardFiniteTree := (.splitA 71680 (.splitQ 1924145348608 .leaf (.splitQ 18691697672192 .leaf (.splitA 54272 (.splitQ 3518437208883200 .leaf (.splitQ 8162774324609024 .leaf .leaf)) (.splitQ 109951162777600 .leaf (.splitQ 5348024557502464 .leaf .leaf))))) (.splitQ 1924145348608 .leaf (.splitQ 18691697672192 .leaf (.splitQ 109951162777600 .leaf (.splitA 100352 (.splitQ 5348024557502464 .leaf (.splitQ 10133099161583616 .leaf .leaf)) (.splitQ 404620279021568 .leaf (.splitQ 7318349394477056 .leaf (.splitQ 11821949021847552 .leaf .leaf))))))))
theorem InwardFinite65to128Pass879 : InwardFinite65to128Tree879.checkFold InwardFinite65to128Box879=true := by decide +kernel
theorem InwardFinite65to128Cert879 : InwardFinite65to128Box879.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree879 InwardFinite65to128Pass879

def InwardFinite65to128Box883 : InwardFiniteBox := ⟨93,128,19140298416324608,108086391056891904,39936,131072⟩
def InwardFinite65to128Tree883 : InwardFiniteTree := (.splitQ 67553994410557440 (.splitA 71680 (.splitQ 34902897112121344 (.splitA 54272 .leaf .leaf) (.splitQ 49539595901075456 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf))) (.splitQ 34902897112121344 (.splitA 100352 (.splitQ 27021597764222976 .leaf .leaf) (.splitQ 27021597764222976 .leaf .leaf)) (.splitQ 49539595901075456 (.splitA 100352 .leaf .leaf) (.splitA 100352 .leaf .leaf)))) (.splitA 71680 (.splitA 54272 (.splitQ 85568392920039424 .leaf .leaf) (.splitQ 85568392920039424 .leaf .leaf)) (.splitQ 85568392920039424 (.splitA 100352 .leaf .leaf) (.splitA 100352 .leaf .leaf))))
theorem InwardFinite65to128Pass883 : InwardFinite65to128Tree883.checkFold InwardFinite65to128Box883=true := by decide +kernel
theorem InwardFinite65to128Cert883 : InwardFinite65to128Box883.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree883 InwardFinite65to128Pass883

def InwardFinite65to128Box884 : InwardFiniteBox := ⟨93,128,108086391056891904,198158383604301824,39936,131072⟩
def InwardFinite65to128Tree884 : InwardFiniteTree := (.splitA 71680 (.splitQ 162129586585337856 (.splitA 54272 (.splitQ 130604389193744384 .leaf .leaf) (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 54272 .leaf .leaf)) (.splitQ 162129586585337856 (.splitQ 130604389193744384 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 144115188075855872 .leaf .leaf) (.splitQ 144115188075855872 .leaf .leaf))) (.splitA 100352 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf))))
theorem InwardFinite65to128Pass884 : InwardFinite65to128Tree884.checkFold InwardFinite65to128Box884=true := by decide +kernel
theorem InwardFinite65to128Cert884 : InwardFinite65to128Box884.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree884 InwardFinite65to128Pass884

def InwardFinite65to128Box886 : InwardFiniteBox := ⟨93,128,198158383604301824,279223176896970752,39936,131072⟩
def InwardFinite65to128Tree886 : InwardFiniteTree := (.splitA 71680 (.splitQ 234187180623265792 (.splitA 54272 .leaf .leaf) (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf))) (.splitQ 234187180623265792 (.splitA 100352 (.splitQ 216172782113783808 .leaf .leaf) (.splitQ 216172782113783808 .leaf .leaf)) (.splitA 100352 (.splitQ 261208778387488768 (.splitA 86016 .leaf .leaf) .leaf) (.splitQ 252201579132747776 .leaf .leaf))))
theorem InwardFinite65to128Pass886 : InwardFinite65to128Tree886.checkFold InwardFinite65to128Box886=true := by decide +kernel
theorem InwardFinite65to128Cert886 : InwardFinite65to128Box886.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree886 InwardFinite65to128Pass886

def InwardFinite65to128Box887 : InwardFiniteBox := ⟨93,128,279223176896970752,432345564227567616,39936,131072⟩
def InwardFinite65to128Tree887 : InwardFiniteTree := (.splitA 71680 (.splitQ 342273571680157696 (.splitA 54272 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)) (.splitA 54272 (.splitQ 396316767208603648 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf)) (.splitQ 396316767208603648 (.splitQ 378302368699121664 (.splitQ 360287970189639680 .leaf .leaf) .leaf) (.splitA 61440 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitA 100352 (.splitQ 306244774661193728 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 306244774661193728 .leaf (.splitQ 324259173170675712 .leaf .leaf))) (.splitQ 396316767208603648 (.splitA 100352 (.splitQ 378302368699121664 (.splitA 86016 .leaf .leaf) .leaf) (.splitQ 360287970189639680 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)))))
theorem InwardFinite65to128Pass887 : InwardFinite65to128Tree887.checkFold InwardFinite65to128Box887=true := by decide +kernel
theorem InwardFinite65to128Cert887 : InwardFinite65to128Box887.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree887 InwardFinite65to128Pass887

def InwardFinite65to128Box892 : InwardFiniteBox := ⟨93,128,432345564227567616,612489549322387456,39936,71680⟩
def InwardFinite65to128Tree892 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitQ 486388759756013568 (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 468374361246531584 (.splitA 61440 .leaf .leaf) .leaf)) (.splitA 54272 (.splitA 47104 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)) (.splitQ 522417556774977536 (.splitA 61440 .leaf .leaf) .leaf))) (.splitA 54272 (.splitQ 576460752303423488 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite65to128Pass892 : InwardFinite65to128Tree892.checkFold InwardFinite65to128Box892=true := by decide +kernel
theorem InwardFinite65to128Cert892 : InwardFinite65to128Box892.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree892 InwardFinite65to128Pass892

def InwardFinite65to128Box893 : InwardFiniteBox := ⟨93,128,432345564227567616,612489549322387456,71680,131072⟩
def InwardFinite65to128Tree893 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitQ 486388759756013568 (.splitA 100352 (.splitA 86016 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 468374361246531584 (.splitQ 450359962737049600 .leaf .leaf) .leaf)) (.splitA 100352 (.splitA 86016 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)) (.splitQ 522417556774977536 (.splitQ 504403158265495552 .leaf .leaf) .leaf))) (.splitA 100352 (.splitQ 576460752303423488 (.splitA 86016 (.splitQ 558446353793941504 .leaf .leaf) .leaf) (.splitA 86016 (.splitN 110 .leaf .leaf) (.splitN 110 .leaf .leaf))) (.splitQ 576460752303423488 (.splitQ 558446353793941504 .leaf .leaf) (.splitA 114688 .leaf (.splitN 110 .leaf .leaf)))))
theorem InwardFinite65to128Pass893 : InwardFinite65to128Tree893.checkFold InwardFinite65to128Box893=true := by decide +kernel
theorem InwardFinite65to128Cert893 : InwardFinite65to128Box893.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree893 InwardFinite65to128Pass893

def InwardFinite65to128Box895 : InwardFiniteBox := ⟨93,128,612489549322387456,756604737398243328,39936,71680⟩
def InwardFinite65to128Tree895 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 54272 (.splitQ 648518346341351424 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitN 101 .leaf .leaf) .leaf)) (.splitQ 648518346341351424 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf (.splitN 101 .leaf .leaf)))) (.splitA 54272 (.splitQ 720575940379279360 (.splitA 47104 (.splitN 101 .leaf .leaf) (.splitN 101 .leaf .leaf)) (.splitA 47104 (.splitN 101 .leaf .leaf) (.splitN 101 .leaf .leaf))) (.splitQ 720575940379279360 (.splitA 61440 (.splitN 101 .leaf .leaf) (.splitN 101 .leaf .leaf)) (.splitA 61440 (.splitN 101 .leaf .leaf) (.splitN 101 .leaf .leaf)))))
theorem InwardFinite65to128Pass895 : InwardFinite65to128Tree895.checkFold InwardFinite65to128Box895=true := by decide +kernel
theorem InwardFinite65to128Cert895 : InwardFinite65to128Box895.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree895 InwardFinite65to128Pass895

def InwardFinite65to128Box897 : InwardFiniteBox := ⟨93,128,612489549322387456,684547143360315392,71680,131072⟩
def InwardFinite65to128Tree897 : InwardFiniteTree := (.splitA 100352 (.splitQ 648518346341351424 (.splitA 86016 (.splitN 110 .leaf .leaf) (.splitN 110 .leaf .leaf)) (.splitA 86016 (.splitN 110 .leaf .leaf) (.splitN 110 .leaf .leaf))) (.splitQ 648518346341351424 (.splitA 114688 (.splitN 110 .leaf .leaf) (.splitN 110 .leaf .leaf)) (.splitA 114688 (.splitN 110 .leaf .leaf) (.splitN 110 .leaf .leaf))))
theorem InwardFinite65to128Pass897 : InwardFinite65to128Tree897.checkFold InwardFinite65to128Box897=true := by decide +kernel
theorem InwardFinite65to128Cert897 : InwardFinite65to128Box897.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree897 InwardFinite65to128Pass897

def InwardFinite65to128Box898 : InwardFiniteBox := ⟨93,128,684547143360315392,756604737398243328,71680,131072⟩
def InwardFinite65to128Tree898 : InwardFiniteTree := (.splitA 100352 (.splitQ 720575940379279360 (.splitA 86016 (.splitN 101 .leaf .leaf) (.splitN 110 .leaf .leaf)) (.splitA 86016 (.splitN 101 .leaf .leaf) (.splitN 101 .leaf .leaf))) (.splitQ 720575940379279360 (.splitA 114688 (.splitN 110 .leaf .leaf) (.splitN 110 .leaf .leaf)) (.splitA 114688 (.splitN 101 .leaf .leaf) (.splitN 101 .leaf .leaf))))
theorem InwardFinite65to128Pass898 : InwardFinite65to128Tree898.checkFold InwardFinite65to128Box898=true := by decide +kernel
theorem InwardFinite65to128Cert898 : InwardFinite65to128Box898.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree898 InwardFinite65to128Pass898

def InwardFinite65to128Box901 : InwardFiniteBox := ⟨93,128,756604737398243328,864691128455135232,39936,71680⟩
def InwardFinite65to128Tree901 : InwardFiniteTree := (.splitA 54272 (.splitQ 828662331436171264 (.splitN 101 (.splitQ 792633534417207296 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf))) (.splitN 101 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitN 115 .leaf .leaf) .leaf))) (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitN 101 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)) (.splitN 101 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))) (.splitN 101 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf (.splitN 115 .leaf .leaf)))))
theorem InwardFinite65to128Pass901 : InwardFinite65to128Tree901.checkFold InwardFinite65to128Box901=true := by decide +kernel
theorem InwardFinite65to128Cert901 : InwardFinite65to128Box901.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree901 InwardFinite65to128Pass901

end SharpKL
