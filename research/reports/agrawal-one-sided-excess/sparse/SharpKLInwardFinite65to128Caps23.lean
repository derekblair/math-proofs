import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box833 : InwardFiniteBox := ⟨65,68,612489549322387456,756604737398243328,39936,71680⟩
def InwardFinite65to128Tree833 : InwardFiniteTree := (.splitQ 648518346341351424 (.splitN 67 .skip (.splitA 54272 (.splitA 47104 .leaf .leaf) .leaf)) .skip)
theorem InwardFinite65to128Pass833 : InwardFinite65to128Tree833.checkFold InwardFinite65to128Box833=true := by decide +kernel
theorem InwardFinite65to128Cert833 : InwardFinite65to128Box833.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree833 InwardFinite65to128Pass833

def InwardFinite65to128Box834 : InwardFiniteBox := ⟨69,80,612489549322387456,756604737398243328,39936,71680⟩
def InwardFinite65to128Tree834 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 54272 (.splitQ 648518346341351424 (.splitA 47104 (.splitN 74 .leaf .leaf) (.splitN 74 .leaf .leaf)) (.splitN 71 .skip (.splitA 47104 (.splitN 74 .leaf .leaf) .leaf))) (.splitQ 648518346341351424 (.splitA 61440 (.splitN 74 .leaf .leaf) (.splitN 74 .leaf .leaf)) (.splitN 71 .skip (.splitA 61440 .leaf (.splitN 74 .leaf .leaf))))) (.splitN 74 .skip (.splitA 54272 (.splitQ 720575940379279360 (.splitA 47104 .leaf .leaf) (.splitN 78 .skip (.splitN 79 .skip .leaf))) (.splitQ 720575940379279360 (.splitA 61440 .leaf .leaf) (.splitN 78 .skip .leaf)))))
theorem InwardFinite65to128Pass834 : InwardFinite65to128Tree834.checkFold InwardFinite65to128Box834=true := by decide +kernel
theorem InwardFinite65to128Cert834 : InwardFinite65to128Box834.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree834 InwardFinite65to128Pass834

def InwardFinite65to128Box836 : InwardFiniteBox := ⟨65,80,612489549322387456,684547143360315392,71680,131072⟩
def InwardFinite65to128Tree836 : InwardFiniteTree := (.splitA 100352 (.splitQ 648518346341351424 (.splitA 86016 (.splitN 72 (.splitN 66 .skip (.splitA 77824 .leaf .leaf)) .leaf) (.splitN 72 (.splitN 66 .skip (.splitA 92160 .leaf .leaf)) .leaf)) (.splitN 68 .skip (.splitN 71 .skip (.splitA 86016 (.splitA 77824 .leaf .leaf) (.splitN 74 .leaf .leaf))))) (.splitQ 648518346341351424 (.splitA 114688 (.splitN 72 (.splitN 66 .skip (.splitA 106496 .leaf .leaf)) .leaf) (.splitN 72 (.splitN 66 .skip (.splitA 122880 .leaf .leaf)) .leaf)) (.splitN 68 .skip (.splitN 71 .skip (.splitA 114688 (.splitN 74 .leaf .leaf) (.splitN 74 .leaf .leaf))))))
theorem InwardFinite65to128Pass836 : InwardFinite65to128Tree836.checkFold InwardFinite65to128Box836=true := by decide +kernel
theorem InwardFinite65to128Cert836 : InwardFinite65to128Box836.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree836 InwardFinite65to128Pass836

def InwardFinite65to128Box837 : InwardFiniteBox := ⟨65,80,684547143360315392,756604737398243328,71680,131072⟩
def InwardFinite65to128Tree837 : InwardFiniteTree := (.splitN 72 .skip (.splitN 74 .skip (.splitA 100352 (.splitQ 720575940379279360 (.splitA 86016 .leaf .leaf) (.splitN 78 .skip (.splitN 79 .skip (.splitA 86016 .leaf .leaf)))) (.splitQ 720575940379279360 (.splitA 114688 .leaf .leaf) (.splitN 78 .skip (.splitN 79 .skip (.splitA 114688 .leaf .leaf)))))))
theorem InwardFinite65to128Pass837 : InwardFinite65to128Tree837.checkFold InwardFinite65to128Box837=true := by decide +kernel
theorem InwardFinite65to128Cert837 : InwardFinite65to128Box837.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree837 InwardFinite65to128Pass837

def InwardFinite65to128Box838 : InwardFiniteBox := ⟨65,80,756604737398243328,936748722493063168,39936,131072⟩
def InwardFinite65to128Tree838 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass838 : InwardFinite65to128Tree838.checkFold InwardFinite65to128Box838=true := by decide +kernel
theorem InwardFinite65to128Cert838 : InwardFinite65to128Box838.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree838 InwardFinite65to128Pass838

def InwardFinite65to128Box839 : InwardFiniteBox := ⟨65,80,936748722493063168,1152921504606846976,39936,131072⟩
def InwardFinite65to128Tree839 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass839 : InwardFinite65to128Tree839.checkFold InwardFinite65to128Box839=true := by decide +kernel
theorem InwardFinite65to128Cert839 : InwardFinite65to128Box839.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree839 InwardFinite65to128Pass839

def InwardFinite65to128Box842 : InwardFiniteBox := ⟨81,92,16,262144,39936,131072⟩
def InwardFinite65to128Tree842 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass842 : InwardFinite65to128Tree842.checkFold InwardFinite65to128Box842=true := by decide +kernel
theorem InwardFinite65to128Cert842 : InwardFinite65to128Box842.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree842 InwardFinite65to128Pass842

def InwardFinite65to128Box844 : InwardFiniteBox := ⟨81,92,262144,402653184,39936,131072⟩
def InwardFinite65to128Tree844 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass844 : InwardFinite65to128Tree844.checkFold InwardFinite65to128Box844=true := by decide +kernel
theorem InwardFinite65to128Cert844 : InwardFinite65to128Box844.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree844 InwardFinite65to128Pass844

def InwardFinite65to128Box846 : InwardFiniteBox := ⟨81,92,402653184,94489280512,39936,131072⟩
def InwardFinite65to128Tree846 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass846 : InwardFinite65to128Tree846.checkFold InwardFinite65to128Box846=true := by decide +kernel
theorem InwardFinite65to128Cert846 : InwardFinite65to128Box846.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree846 InwardFinite65to128Pass846

def InwardFinite65to128Box848 : InwardFiniteBox := ⟨81,92,94489280512,19140298416324608,39936,131072⟩
def InwardFinite65to128Tree848 : InwardFiniteTree := (.splitA 71680 (.splitQ 1924145348608 .leaf (.splitQ 18691697672192 .leaf (.splitA 54272 (.splitQ 3518437208883200 .leaf (.splitQ 8162774324609024 .leaf .leaf)) (.splitQ 109951162777600 .leaf (.splitQ 5348024557502464 .leaf .leaf))))) (.splitQ 1924145348608 .leaf (.splitQ 18691697672192 .leaf (.splitQ 109951162777600 .leaf (.splitA 100352 (.splitQ 5348024557502464 .leaf (.splitQ 10133099161583616 .leaf .leaf)) (.splitQ 404620279021568 .leaf (.splitQ 7318349394477056 .leaf (.splitQ 11821949021847552 .leaf .leaf))))))))
theorem InwardFinite65to128Pass848 : InwardFinite65to128Tree848.checkFold InwardFinite65to128Box848=true := by decide +kernel
theorem InwardFinite65to128Cert848 : InwardFinite65to128Box848.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree848 InwardFinite65to128Pass848

def InwardFinite65to128Box852 : InwardFiniteBox := ⟨81,92,19140298416324608,108086391056891904,39936,131072⟩
def InwardFinite65to128Tree852 : InwardFiniteTree := (.splitQ 67553994410557440 (.splitA 71680 (.splitQ 34902897112121344 (.splitA 54272 .leaf .leaf) (.splitQ 49539595901075456 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf))) (.splitQ 34902897112121344 (.splitA 100352 (.splitQ 27021597764222976 .leaf .leaf) (.splitQ 27021597764222976 .leaf .leaf)) (.splitQ 49539595901075456 (.splitA 100352 .leaf .leaf) (.splitA 100352 .leaf .leaf)))) (.splitA 71680 (.splitA 54272 (.splitQ 85568392920039424 .leaf .leaf) (.splitQ 85568392920039424 .leaf .leaf)) (.splitQ 85568392920039424 (.splitA 100352 .leaf .leaf) (.splitA 100352 .leaf .leaf))))
theorem InwardFinite65to128Pass852 : InwardFinite65to128Tree852.checkFold InwardFinite65to128Box852=true := by decide +kernel
theorem InwardFinite65to128Cert852 : InwardFinite65to128Box852.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree852 InwardFinite65to128Pass852

def InwardFinite65to128Box853 : InwardFiniteBox := ⟨81,92,108086391056891904,198158383604301824,39936,131072⟩
def InwardFinite65to128Tree853 : InwardFiniteTree := (.splitA 71680 (.splitQ 162129586585337856 (.splitA 54272 (.splitQ 130604389193744384 .leaf .leaf) (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 54272 .leaf .leaf)) (.splitQ 139611588448485376 (.splitA 100352 (.splitQ 121597189939003392 .leaf .leaf) (.splitQ 121597189939003392 .leaf .leaf)) (.splitQ 162129586585337856 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 180143985094819840 .leaf .leaf) (.splitQ 180143985094819840 .leaf .leaf)))))
theorem InwardFinite65to128Pass853 : InwardFinite65to128Tree853.checkFold InwardFinite65to128Box853=true := by decide +kernel
theorem InwardFinite65to128Cert853 : InwardFinite65to128Box853.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree853 InwardFinite65to128Pass853

def InwardFinite65to128Box855 : InwardFiniteBox := ⟨81,92,198158383604301824,279223176896970752,39936,131072⟩
def InwardFinite65to128Tree855 : InwardFiniteTree := (.splitA 71680 (.splitQ 234187180623265792 (.splitA 54272 .leaf .leaf) (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf))) (.splitQ 234187180623265792 (.splitA 100352 (.splitQ 216172782113783808 .leaf .leaf) (.splitQ 216172782113783808 .leaf .leaf)) (.splitA 100352 (.splitQ 252201579132747776 .leaf .leaf) (.splitQ 252201579132747776 .leaf .leaf))))
theorem InwardFinite65to128Pass855 : InwardFinite65to128Tree855.checkFold InwardFinite65to128Box855=true := by decide +kernel
theorem InwardFinite65to128Cert855 : InwardFinite65to128Box855.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree855 InwardFinite65to128Pass855

def InwardFinite65to128Box856 : InwardFiniteBox := ⟨81,92,279223176896970752,432345564227567616,39936,131072⟩
def InwardFinite65to128Tree856 : InwardFiniteTree := (.splitA 71680 (.splitQ 342273571680157696 (.splitA 54272 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)) (.splitA 54272 (.splitQ 396316767208603648 (.splitA 47104 .leaf .leaf) .leaf) (.splitQ 396316767208603648 (.splitQ 378302368699121664 .leaf .leaf) .leaf))) (.splitQ 342273571680157696 (.splitA 100352 (.splitQ 306244774661193728 .leaf (.splitA 86016 .leaf .leaf)) (.splitQ 306244774661193728 .leaf (.splitQ 324259173170675712 .leaf .leaf))) (.splitQ 378302368699121664 (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 100352 (.splitQ 414331165718085632 (.splitA 86016 .leaf .leaf) .leaf) (.splitQ 396316767208603648 .leaf (.splitQ 414331165718085632 .leaf .leaf))))))
theorem InwardFinite65to128Pass856 : InwardFinite65to128Tree856.checkFold InwardFinite65to128Box856=true := by decide +kernel
theorem InwardFinite65to128Cert856 : InwardFinite65to128Box856.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree856 InwardFinite65to128Pass856

def InwardFinite65to128Box861 : InwardFiniteBox := ⟨81,92,432345564227567616,612489549322387456,39936,71680⟩
def InwardFinite65to128Tree861 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitQ 486388759756013568 (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 522417556774977536 (.splitA 61440 .leaf .leaf) .leaf))) (.splitA 54272 (.splitQ 576460752303423488 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite65to128Pass861 : InwardFinite65to128Tree861.checkFold InwardFinite65to128Box861=true := by decide +kernel
theorem InwardFinite65to128Cert861 : InwardFinite65to128Box861.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree861 InwardFinite65to128Pass861

def InwardFinite65to128Box862 : InwardFiniteBox := ⟨81,92,432345564227567616,612489549322387456,71680,131072⟩
def InwardFinite65to128Tree862 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitQ 486388759756013568 (.splitA 100352 (.splitA 86016 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 468374361246531584 (.splitQ 450359962737049600 .leaf .leaf) .leaf)) (.splitA 100352 (.splitA 86016 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)) (.splitQ 522417556774977536 (.splitQ 504403158265495552 .leaf .leaf) .leaf))) (.splitA 100352 (.splitQ 576460752303423488 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 576460752303423488 (.splitQ 558446353793941504 .leaf .leaf) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite65to128Pass862 : InwardFinite65to128Tree862.checkFold InwardFinite65to128Box862=true := by decide +kernel
theorem InwardFinite65to128Cert862 : InwardFinite65to128Box862.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree862 InwardFinite65to128Pass862

def InwardFinite65to128Box864 : InwardFiniteBox := ⟨81,92,612489549322387456,756604737398243328,39936,71680⟩
def InwardFinite65to128Tree864 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 54272 (.splitQ 648518346341351424 (.splitA 47104 .leaf .leaf) (.splitA 47104 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))) (.splitA 54272 (.splitQ 720575940379279360 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitN 86 .leaf .leaf) .leaf)) (.splitQ 720575940379279360 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf (.splitN 86 .leaf .leaf)))))
theorem InwardFinite65to128Pass864 : InwardFinite65to128Tree864.checkFold InwardFinite65to128Box864=true := by decide +kernel
theorem InwardFinite65to128Cert864 : InwardFinite65to128Box864.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree864 InwardFinite65to128Pass864

def InwardFinite65to128Box865 : InwardFiniteBox := ⟨81,92,612489549322387456,756604737398243328,71680,131072⟩
def InwardFinite65to128Tree865 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 100352 (.splitQ 648518346341351424 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 720575940379279360 (.splitA 86016 (.splitA 77824 .leaf .leaf) (.splitN 86 .leaf .leaf)) (.splitA 86016 (.splitA 77824 .leaf .leaf) (.splitN 86 .leaf .leaf))) (.splitQ 720575940379279360 (.splitA 114688 .leaf (.splitN 86 .leaf .leaf)) (.splitA 114688 (.splitN 86 .leaf .leaf) (.splitN 86 .leaf .leaf)))))
theorem InwardFinite65to128Pass865 : InwardFinite65to128Tree865.checkFold InwardFinite65to128Box865=true := by decide +kernel
theorem InwardFinite65to128Cert865 : InwardFinite65to128Box865.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree865 InwardFinite65to128Pass865

end SharpKL
