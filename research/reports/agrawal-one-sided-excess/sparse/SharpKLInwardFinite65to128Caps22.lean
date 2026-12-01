import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box795 : InwardFiniteBox := ⟨97,128,648518346341351424,756604737398243328,22016,39936⟩
def InwardFinite65to128Tree795 : InwardFiniteTree := (.splitA 29184 (.splitQ 720575940379279360 (.splitA 25600 (.splitN 104 .leaf (.splitQ 684547143360315392 .leaf .leaf)) (.splitQ 684547143360315392 .leaf .leaf)) (.splitN 104 .leaf (.splitA 25600 .leaf .leaf))) (.splitQ 720575940379279360 (.splitQ 684547143360315392 (.splitA 32768 .leaf (.splitN 112 .leaf .leaf)) (.splitA 32768 .leaf (.splitN 112 .leaf .leaf))) (.splitA 32768 .leaf (.splitN 112 .leaf .leaf))))
theorem InwardFinite65to128Pass795 : InwardFinite65to128Tree795.checkFold InwardFinite65to128Box795=true := by decide +kernel
theorem InwardFinite65to128Cert795 : InwardFinite65to128Box795.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree795 InwardFinite65to128Pass795

def InwardFinite65to128Box796 : InwardFiniteBox := ⟨97,128,756604737398243328,864691128455135232,22016,39936⟩
def InwardFinite65to128Tree796 : InwardFiniteTree := (.splitA 29184 (.splitN 104 (.splitQ 828662331436171264 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 828662331436171264 (.splitA 25600 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitA 25600 .leaf .leaf))) (.splitQ 828662331436171264 (.splitN 104 (.splitQ 792633534417207296 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf))) (.splitN 104 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitN 116 .leaf .leaf)))))
theorem InwardFinite65to128Pass796 : InwardFinite65to128Tree796.checkFold InwardFinite65to128Box796=true := by decide +kernel
theorem InwardFinite65to128Cert796 : InwardFinite65to128Box796.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree796 InwardFinite65to128Pass796

def InwardFinite65to128Box798 : InwardFiniteBox := ⟨97,104,864691128455135232,1152921504606846976,22016,39936⟩
def InwardFinite65to128Tree798 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitQ 972777519512027136 (.splitA 29184 (.splitQ 936748722493063168 (.splitA 25600 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitN 102 .skip .leaf)) (.splitQ 936748722493063168 (.splitQ 900719925474099200 (.splitA 32768 .leaf .leaf) (.splitN 98 .skip (.splitA 32768 .leaf .leaf))) (.splitN 102 .skip .leaf))) .skip) .skip)
theorem InwardFinite65to128Pass798 : InwardFinite65to128Tree798.checkFold InwardFinite65to128Box798=true := by decide +kernel
theorem InwardFinite65to128Cert798 : InwardFinite65to128Box798.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree798 InwardFinite65to128Pass798

def InwardFinite65to128Box800 : InwardFiniteBox := ⟨105,128,864691128455135232,1008806316530991104,22016,39936⟩
def InwardFinite65to128Tree800 : InwardFiniteTree := (.splitA 29184 (.splitQ 936748722493063168 (.splitN 116 (.splitA 25600 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitA 25600 .leaf .leaf)) (.splitN 116 (.splitA 25600 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitA 25600 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 32768 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 (.splitN 116 .leaf .leaf) (.splitN 116 .leaf .leaf))) (.splitN 116 (.splitA 32768 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitQ 972777519512027136 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf)))))
theorem InwardFinite65to128Pass800 : InwardFinite65to128Tree800.checkFold InwardFinite65to128Box800=true := by decide +kernel
theorem InwardFinite65to128Cert800 : InwardFinite65to128Box800.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree800 InwardFinite65to128Pass800

def InwardFinite65to128Box801 : InwardFiniteBox := ⟨105,128,1008806316530991104,1152921504606846976,22016,39936⟩
def InwardFinite65to128Tree801 : InwardFiniteTree := (.splitN 110 .skip (.splitA 29184 (.splitQ 1080863910568919040 (.splitA 25600 (.splitN 119 (.splitQ 1044835113549955072 .leaf .leaf) .leaf) (.splitN 119 .leaf .leaf)) (.splitN 119 .skip (.splitA 25600 .leaf .leaf))) (.splitQ 1080863910568919040 (.splitA 32768 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 (.splitN 119 .leaf .leaf) (.splitN 115 .skip .leaf))) (.splitN 119 .skip (.splitA 32768 .leaf (.splitQ 1116892707587883008 .leaf .leaf))))))
theorem InwardFinite65to128Pass801 : InwardFinite65to128Tree801.checkFold InwardFinite65to128Box801=true := by decide +kernel
theorem InwardFinite65to128Cert801 : InwardFinite65to128Box801.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree801 InwardFinite65to128Pass801

def InwardFinite65to128Box804 : InwardFiniteBox := ⟨65,80,16,262144,39936,131072⟩
def InwardFinite65to128Tree804 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass804 : InwardFinite65to128Tree804.checkFold InwardFinite65to128Box804=true := by decide +kernel
theorem InwardFinite65to128Cert804 : InwardFinite65to128Box804.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree804 InwardFinite65to128Pass804

def InwardFinite65to128Box806 : InwardFiniteBox := ⟨65,80,262144,402653184,39936,131072⟩
def InwardFinite65to128Tree806 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass806 : InwardFinite65to128Tree806.checkFold InwardFinite65to128Box806=true := by decide +kernel
theorem InwardFinite65to128Cert806 : InwardFinite65to128Box806.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree806 InwardFinite65to128Pass806

def InwardFinite65to128Box808 : InwardFiniteBox := ⟨65,80,402653184,94489280512,39936,131072⟩
def InwardFinite65to128Tree808 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass808 : InwardFinite65to128Tree808.checkFold InwardFinite65to128Box808=true := by decide +kernel
theorem InwardFinite65to128Cert808 : InwardFinite65to128Box808.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree808 InwardFinite65to128Pass808

def InwardFinite65to128Box810 : InwardFiniteBox := ⟨65,80,94489280512,19140298416324608,39936,131072⟩
def InwardFinite65to128Tree810 : InwardFiniteTree := (.splitA 71680 (.splitQ 1924145348608 .leaf (.splitQ 18691697672192 .leaf (.splitA 54272 (.splitQ 3518437208883200 .leaf (.splitQ 8162774324609024 .leaf .leaf)) (.splitQ 109951162777600 .leaf (.splitQ 5348024557502464 .leaf .leaf))))) (.splitQ 1924145348608 .leaf (.splitQ 18691697672192 .leaf (.splitQ 109951162777600 .leaf (.splitA 100352 (.splitQ 5348024557502464 .leaf (.splitQ 10133099161583616 .leaf .leaf)) (.splitQ 404620279021568 .leaf (.splitQ 7318349394477056 .leaf (.splitQ 11821949021847552 .leaf .leaf))))))))
theorem InwardFinite65to128Pass810 : InwardFinite65to128Tree810.checkFold InwardFinite65to128Box810=true := by decide +kernel
theorem InwardFinite65to128Cert810 : InwardFinite65to128Box810.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree810 InwardFinite65to128Pass810

def InwardFinite65to128Box814 : InwardFiniteBox := ⟨65,80,19140298416324608,108086391056891904,39936,131072⟩
def InwardFinite65to128Tree814 : InwardFiniteTree := (.splitQ 67553994410557440 (.splitA 71680 (.splitQ 34902897112121344 (.splitA 54272 .leaf .leaf) (.splitQ 49539595901075456 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf))) (.splitQ 34902897112121344 (.splitA 100352 (.splitQ 27021597764222976 .leaf .leaf) (.splitQ 27021597764222976 .leaf .leaf)) (.splitQ 49539595901075456 (.splitA 100352 .leaf .leaf) (.splitA 100352 .leaf .leaf)))) (.splitA 71680 (.splitA 54272 (.splitQ 85568392920039424 .leaf .leaf) (.splitQ 85568392920039424 .leaf .leaf)) (.splitQ 85568392920039424 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitQ 94575592174780416 .leaf .leaf)))))
theorem InwardFinite65to128Pass814 : InwardFinite65to128Tree814.checkFold InwardFinite65to128Box814=true := by decide +kernel
theorem InwardFinite65to128Cert814 : InwardFinite65to128Box814.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree814 InwardFinite65to128Pass814

def InwardFinite65to128Box815 : InwardFiniteBox := ⟨65,80,108086391056891904,198158383604301824,39936,131072⟩
def InwardFinite65to128Tree815 : InwardFiniteTree := (.splitA 71680 (.splitQ 162129586585337856 (.splitA 54272 (.splitQ 130604389193744384 .leaf .leaf) (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 54272 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf))) (.splitQ 162129586585337856 (.splitQ 130604389193744384 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 144115188075855872 .leaf .leaf) (.splitQ 144115188075855872 .leaf .leaf))) (.splitA 100352 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf))))
theorem InwardFinite65to128Pass815 : InwardFinite65to128Tree815.checkFold InwardFinite65to128Box815=true := by decide +kernel
theorem InwardFinite65to128Cert815 : InwardFinite65to128Box815.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree815 InwardFinite65to128Pass815

def InwardFinite65to128Box818 : InwardFiniteBox := ⟨65,80,198158383604301824,342273571680157696,39936,71680⟩
def InwardFinite65to128Tree818 : InwardFiniteTree := (.splitQ 279223176896970752 (.splitQ 234187180623265792 (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 216172782113783808 .leaf .leaf)) (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf))) (.splitA 54272 (.splitQ 306244774661193728 .leaf (.splitA 47104 .leaf .leaf)) (.splitQ 306244774661193728 .leaf (.splitQ 324259173170675712 .leaf .leaf))))
theorem InwardFinite65to128Pass818 : InwardFinite65to128Tree818.checkFold InwardFinite65to128Box818=true := by decide +kernel
theorem InwardFinite65to128Cert818 : InwardFinite65to128Box818.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree818 InwardFinite65to128Pass818

def InwardFinite65to128Box819 : InwardFiniteBox := ⟨65,80,198158383604301824,342273571680157696,71680,131072⟩
def InwardFinite65to128Tree819 : InwardFiniteTree := (.splitQ 279223176896970752 (.splitQ 234187180623265792 (.splitA 100352 (.splitQ 216172782113783808 .leaf .leaf) (.splitQ 216172782113783808 .leaf .leaf)) (.splitA 100352 (.splitQ 261208778387488768 (.splitA 86016 .leaf .leaf) .leaf) (.splitQ 261208778387488768 (.splitQ 252201579132747776 .leaf .leaf) .leaf))) (.splitA 100352 (.splitQ 306244774661193728 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 306244774661193728 (.splitA 114688 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf))))
theorem InwardFinite65to128Pass819 : InwardFinite65to128Tree819.checkFold InwardFinite65to128Box819=true := by decide +kernel
theorem InwardFinite65to128Cert819 : InwardFinite65to128Box819.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree819 InwardFinite65to128Pass819

def InwardFinite65to128Box820 : InwardFiniteBox := ⟨65,80,342273571680157696,432345564227567616,39936,131072⟩
def InwardFinite65to128Tree820 : InwardFiniteTree := (.splitA 71680 (.splitA 54272 (.splitQ 396316767208603648 (.splitA 47104 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 47104 .leaf .leaf)) (.splitQ 396316767208603648 (.splitQ 378302368699121664 (.splitQ 360287970189639680 .leaf .leaf) .leaf) (.splitA 61440 .leaf .leaf))) (.splitQ 396316767208603648 (.splitA 100352 (.splitQ 378302368699121664 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 378302368699121664 (.splitQ 360287970189639680 .leaf .leaf) .leaf)) (.splitA 100352 (.splitA 86016 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 414331165718085632 .leaf .leaf))))
theorem InwardFinite65to128Pass820 : InwardFinite65to128Tree820.checkFold InwardFinite65to128Box820=true := by decide +kernel
theorem InwardFinite65to128Cert820 : InwardFinite65to128Box820.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree820 InwardFinite65to128Pass820

def InwardFinite65to128Box826 : InwardFiniteBox := ⟨65,80,432345564227567616,540431955284459520,39936,71680⟩
def InwardFinite65to128Tree826 : InwardFiniteTree := (.splitA 54272 (.splitQ 486388759756013568 (.splitA 47104 (.splitQ 468374361246531584 (.splitQ 450359962737049600 .leaf .leaf) .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitA 47104 (.splitQ 522417556774977536 (.splitN 72 .leaf .leaf) .leaf) (.splitQ 522417556774977536 (.splitQ 504403158265495552 .leaf .leaf) .leaf))) (.splitQ 486388759756013568 (.splitQ 468374361246531584 (.splitA 61440 .leaf (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 61440 .leaf .leaf)) (.splitQ 522417556774977536 (.splitA 61440 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf .leaf)) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite65to128Pass826 : InwardFinite65to128Tree826.checkFold InwardFinite65to128Box826=true := by decide +kernel
theorem InwardFinite65to128Cert826 : InwardFinite65to128Box826.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree826 InwardFinite65to128Pass826

def InwardFinite65to128Box827 : InwardFiniteBox := ⟨65,80,540431955284459520,612489549322387456,39936,71680⟩
def InwardFinite65to128Tree827 : InwardFiniteTree := (.splitA 54272 (.splitQ 576460752303423488 (.splitA 47104 (.splitN 72 .leaf .leaf) (.splitN 72 .leaf .leaf)) (.splitN 72 (.splitA 47104 (.splitN 68 .leaf .leaf) (.splitN 68 .leaf .leaf)) (.splitA 47104 .leaf .leaf))) (.splitQ 576460752303423488 (.splitA 61440 (.splitN 72 .leaf .leaf) (.splitQ 558446353793941504 .leaf .leaf)) (.splitN 72 (.splitA 61440 .leaf (.splitN 68 .leaf .leaf)) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite65to128Pass827 : InwardFinite65to128Tree827.checkFold InwardFinite65to128Box827=true := by decide +kernel
theorem InwardFinite65to128Cert827 : InwardFinite65to128Box827.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree827 InwardFinite65to128Pass827

def InwardFinite65to128Box829 : InwardFiniteBox := ⟨65,80,432345564227567616,540431955284459520,71680,131072⟩
def InwardFinite65to128Tree829 : InwardFiniteTree := (.splitQ 486388759756013568 (.splitA 100352 (.splitA 86016 (.splitQ 468374361246531584 (.splitQ 450359962737049600 .leaf .leaf) .leaf) (.splitQ 468374361246531584 (.splitQ 450359962737049600 .leaf .leaf) .leaf)) (.splitQ 468374361246531584 (.splitQ 450359962737049600 .leaf (.splitA 114688 .leaf .leaf)) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitA 86016 (.splitQ 522417556774977536 (.splitQ 504403158265495552 .leaf .leaf) .leaf) (.splitQ 522417556774977536 (.splitQ 504403158265495552 .leaf .leaf) .leaf)) (.splitQ 522417556774977536 (.splitQ 504403158265495552 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite65to128Pass829 : InwardFinite65to128Tree829.checkFold InwardFinite65to128Box829=true := by decide +kernel
theorem InwardFinite65to128Cert829 : InwardFinite65to128Box829.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree829 InwardFinite65to128Pass829

def InwardFinite65to128Box830 : InwardFiniteBox := ⟨65,80,540431955284459520,612489549322387456,71680,131072⟩
def InwardFinite65to128Tree830 : InwardFiniteTree := (.splitA 100352 (.splitQ 576460752303423488 (.splitA 86016 (.splitQ 558446353793941504 .leaf (.splitN 72 .leaf .leaf)) (.splitQ 558446353793941504 .leaf .leaf)) (.splitA 86016 (.splitN 72 (.splitA 77824 .leaf .leaf) .leaf) (.splitN 72 (.splitN 68 .leaf .leaf) .leaf))) (.splitQ 576460752303423488 (.splitQ 558446353793941504 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)) (.splitA 114688 (.splitN 72 (.splitN 68 .leaf .leaf) .leaf) (.splitN 72 (.splitN 68 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass830 : InwardFinite65to128Tree830.checkFold InwardFinite65to128Box830=true := by decide +kernel
theorem InwardFinite65to128Cert830 : InwardFinite65to128Box830.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree830 InwardFinite65to128Pass830

end SharpKL
