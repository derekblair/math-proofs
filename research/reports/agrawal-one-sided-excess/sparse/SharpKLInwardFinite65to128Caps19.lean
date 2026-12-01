import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box688 : InwardFiniteBox := ⟨73,80,198158383604301824,432345564227567616,12032,39936⟩
def InwardFinite65to128Tree688 : InwardFiniteTree := (.splitA 22016 (.splitQ 342273571680157696 (.splitQ 279223176896970752 (.splitA 15616 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 15616 (.splitA 13824 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 396316767208603648 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitA 18432 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitQ 279223176896970752 (.splitA 29184 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 29184 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf))) (.splitA 29184 (.splitQ 396316767208603648 (.splitA 25600 .leaf .leaf) .leaf) (.splitQ 396316767208603648 (.splitA 35840 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass688 : InwardFinite65to128Tree688.checkFold InwardFinite65to128Box688=true := by decide +kernel
theorem InwardFinite65to128Cert688 : InwardFinite65to128Box688.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree688 InwardFinite65to128Pass688

def InwardFinite65to128Box693 : InwardFiniteBox := ⟨73,80,432345564227567616,612489549322387456,12032,22016⟩
def InwardFinite65to128Tree693 : InwardFiniteTree := (.splitA 15616 (.splitQ 540431955284459520 (.splitQ 504403158265495552 (.splitA 13824 (.splitN 76 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitN 76 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf))) (.splitN 76 (.splitA 13824 (.splitQ 576460752303423488 .leaf (.splitN 74 .leaf .leaf)) (.splitQ 576460752303423488 .leaf .leaf)) (.splitA 13824 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)))) (.splitQ 540431955284459520 (.splitA 18432 (.splitQ 486388759756013568 .leaf (.splitN 76 .leaf .leaf)) (.splitQ 486388759756013568 .leaf (.splitA 19968 .leaf .leaf))) (.splitA 18432 (.splitN 76 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 576460752303423488 .leaf (.splitN 76 .leaf .leaf)))))
theorem InwardFinite65to128Pass693 : InwardFinite65to128Tree693.checkFold InwardFinite65to128Box693=true := by decide +kernel
theorem InwardFinite65to128Cert693 : InwardFinite65to128Box693.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree693 InwardFinite65to128Pass693

def InwardFinite65to128Box695 : InwardFiniteBox := ⟨73,80,612489549322387456,756604737398243328,12032,15616⟩
def InwardFinite65to128Tree695 : InwardFiniteTree := (.splitN 76 (.splitQ 720575940379279360 (.splitN 74 (.splitQ 684547143360315392 (.splitA 13824 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) .skip) (.splitA 13824 (.splitQ 684547143360315392 (.splitQ 648518346341351424 .leaf .leaf) .leaf) (.splitQ 684547143360315392 (.splitQ 648518346341351424 .leaf .leaf) .leaf))) .skip) (.splitQ 684547143360315392 (.splitA 13824 (.splitN 78 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitQ 648518346341351424 .leaf .leaf)) (.splitN 78 (.splitQ 720575940379279360 (.splitA 13824 .leaf .leaf) .skip) (.splitA 13824 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)))))
theorem InwardFinite65to128Pass695 : InwardFinite65to128Tree695.checkFold InwardFinite65to128Box695=true := by decide +kernel
theorem InwardFinite65to128Cert695 : InwardFinite65to128Box695.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree695 InwardFinite65to128Pass695

def InwardFinite65to128Box696 : InwardFiniteBox := ⟨73,80,612489549322387456,756604737398243328,15616,22016⟩
def InwardFinite65to128Tree696 : InwardFiniteTree := (.splitN 76 (.splitQ 720575940379279360 (.splitA 18432 (.splitQ 684547143360315392 (.splitQ 648518346341351424 (.splitN 74 .leaf .leaf) (.splitN 74 .leaf .leaf)) (.splitN 75 .skip .leaf)) (.splitQ 684547143360315392 (.splitQ 648518346341351424 .leaf (.splitA 19968 .leaf .leaf)) (.splitN 75 .skip .leaf))) .skip) (.splitQ 684547143360315392 (.splitA 18432 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 18432 (.splitQ 720575940379279360 (.splitN 78 .leaf .leaf) (.splitN 79 .skip .leaf)) (.splitQ 720575940379279360 .leaf (.splitN 79 .skip .leaf)))))
theorem InwardFinite65to128Pass696 : InwardFinite65to128Tree696.checkFold InwardFinite65to128Box696=true := by decide +kernel
theorem InwardFinite65to128Cert696 : InwardFinite65to128Box696.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree696 InwardFinite65to128Pass696

def InwardFinite65to128Box698 : InwardFiniteBox := ⟨73,80,432345564227567616,612489549322387456,22016,39936⟩
def InwardFinite65to128Tree698 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 29184 (.splitQ 486388759756013568 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 486388759756013568 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitQ 522417556774977536 .leaf .leaf)))) (.splitA 29184 (.splitA 25600 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf))))
theorem InwardFinite65to128Pass698 : InwardFinite65to128Tree698.checkFold InwardFinite65to128Box698=true := by decide +kernel
theorem InwardFinite65to128Cert698 : InwardFinite65to128Box698.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree698 InwardFinite65to128Pass698

def InwardFinite65to128Box699 : InwardFiniteBox := ⟨73,80,612489549322387456,756604737398243328,22016,39936⟩
def InwardFinite65to128Tree699 : InwardFiniteTree := (.splitA 29184 (.splitQ 684547143360315392 (.splitA 25600 (.splitQ 648518346341351424 (.splitN 76 .leaf .leaf) (.splitN 76 .leaf .leaf)) (.splitQ 648518346341351424 .leaf (.splitN 76 .leaf .leaf))) (.splitN 74 .skip (.splitA 25600 (.splitQ 720575940379279360 (.splitN 77 .leaf .leaf) (.splitN 78 .skip .leaf)) (.splitQ 720575940379279360 .leaf (.splitN 78 .skip .leaf))))) (.splitQ 684547143360315392 (.splitQ 648518346341351424 (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)) (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf))) (.splitN 74 .skip (.splitQ 720575940379279360 (.splitA 32768 .leaf .leaf) (.splitN 78 .skip (.splitN 79 .skip .leaf))))))
theorem InwardFinite65to128Pass699 : InwardFinite65to128Tree699.checkFold InwardFinite65to128Box699=true := by decide +kernel
theorem InwardFinite65to128Cert699 : InwardFinite65to128Box699.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree699 InwardFinite65to128Pass699

def InwardFinite65to128Box700 : InwardFiniteBox := ⟨73,80,756604737398243328,936748722493063168,12032,39936⟩
def InwardFinite65to128Tree700 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass700 : InwardFinite65to128Tree700.checkFold InwardFinite65to128Box700=true := by decide +kernel
theorem InwardFinite65to128Cert700 : InwardFinite65to128Box700.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree700 InwardFinite65to128Pass700

def InwardFinite65to128Box701 : InwardFiniteBox := ⟨73,80,936748722493063168,1152921504606846976,12032,39936⟩
def InwardFinite65to128Tree701 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass701 : InwardFinite65to128Tree701.checkFold InwardFinite65to128Box701=true := by decide +kernel
theorem InwardFinite65to128Cert701 : InwardFinite65to128Box701.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree701 InwardFinite65to128Pass701

def InwardFinite65to128Box703 : InwardFiniteBox := ⟨81,96,16,262144,12032,39936⟩
def InwardFinite65to128Tree703 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass703 : InwardFinite65to128Tree703.checkFold InwardFinite65to128Box703=true := by decide +kernel
theorem InwardFinite65to128Cert703 : InwardFinite65to128Box703.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree703 InwardFinite65to128Pass703

def InwardFinite65to128Box705 : InwardFiniteBox := ⟨81,96,262144,402653184,12032,39936⟩
def InwardFinite65to128Tree705 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass705 : InwardFinite65to128Tree705.checkFold InwardFinite65to128Box705=true := by decide +kernel
theorem InwardFinite65to128Cert705 : InwardFinite65to128Box705.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree705 InwardFinite65to128Pass705

def InwardFinite65to128Box708 : InwardFiniteBox := ⟨81,88,402653184,94489280512,12032,39936⟩
def InwardFinite65to128Tree708 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass708 : InwardFinite65to128Tree708.checkFold InwardFinite65to128Box708=true := by decide +kernel
theorem InwardFinite65to128Cert708 : InwardFinite65to128Box708.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree708 InwardFinite65to128Pass708

def InwardFinite65to128Box710 : InwardFiniteBox := ⟨81,88,94489280512,19140298416324608,12032,39936⟩
def InwardFinite65to128Tree710 : InwardFiniteTree := (.splitA 22016 (.splitQ 1924145348608 .leaf (.splitQ 1899956092796928 .leaf (.splitQ 10696049115004928 .leaf .leaf))) (.splitQ 1924145348608 .leaf (.splitQ 18691697672192 .leaf (.splitQ 3518437208883200 .leaf (.splitA 29184 .leaf .leaf)))))
theorem InwardFinite65to128Pass710 : InwardFinite65to128Tree710.checkFold InwardFinite65to128Box710=true := by decide +kernel
theorem InwardFinite65to128Cert710 : InwardFinite65to128Box710.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree710 InwardFinite65to128Pass710

def InwardFinite65to128Box713 : InwardFiniteBox := ⟨81,88,19140298416324608,198158383604301824,12032,39936⟩
def InwardFinite65to128Tree713 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitA 22016 (.splitQ 67553994410557440 (.splitA 15616 .leaf (.splitQ 34902897112121344 .leaf .leaf)) (.splitA 15616 .leaf .leaf)) (.splitQ 67553994410557440 (.splitQ 34902897112121344 (.splitA 29184 .leaf .leaf) (.splitA 29184 .leaf .leaf)) (.splitA 29184 .leaf .leaf))) (.splitA 22016 (.splitA 15616 (.splitQ 162129586585337856 .leaf .leaf) (.splitQ 162129586585337856 .leaf .leaf)) (.splitQ 162129586585337856 (.splitA 29184 .leaf (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 29184 .leaf .leaf))))
theorem InwardFinite65to128Pass713 : InwardFinite65to128Tree713.checkFold InwardFinite65to128Box713=true := by decide +kernel
theorem InwardFinite65to128Cert713 : InwardFinite65to128Box713.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree713 InwardFinite65to128Pass713

def InwardFinite65to128Box714 : InwardFiniteBox := ⟨81,88,198158383604301824,432345564227567616,12032,39936⟩
def InwardFinite65to128Tree714 : InwardFiniteTree := (.splitA 22016 (.splitQ 342273571680157696 (.splitQ 279223176896970752 (.splitA 15616 .leaf (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 15616 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 396316767208603648 .leaf .leaf) (.splitA 18432 .leaf (.splitQ 396316767208603648 .leaf .leaf)))) (.splitQ 342273571680157696 (.splitQ 279223176896970752 (.splitA 29184 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 29184 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf))) (.splitA 29184 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 (.splitA 35840 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass714 : InwardFinite65to128Tree714.checkFold InwardFinite65to128Box714=true := by decide +kernel
theorem InwardFinite65to128Cert714 : InwardFinite65to128Box714.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree714 InwardFinite65to128Pass714

def InwardFinite65to128Box719 : InwardFiniteBox := ⟨81,88,432345564227567616,612489549322387456,12032,22016⟩
def InwardFinite65to128Tree719 : InwardFiniteTree := (.splitA 15616 (.splitQ 540431955284459520 (.splitQ 486388759756013568 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitA 13824 (.splitN 84 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf))) (.splitQ 540431955284459520 (.splitQ 486388759756013568 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf)) (.splitA 18432 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf))))
theorem InwardFinite65to128Pass719 : InwardFinite65to128Tree719.checkFold InwardFinite65to128Box719=true := by decide +kernel
theorem InwardFinite65to128Cert719 : InwardFinite65to128Box719.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree719 InwardFinite65to128Pass719

def InwardFinite65to128Box720 : InwardFiniteBox := ⟨81,88,612489549322387456,756604737398243328,12032,22016⟩
def InwardFinite65to128Tree720 : InwardFiniteTree := (.splitA 15616 (.splitN 84 (.splitQ 684547143360315392 (.splitA 13824 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 13824 (.splitN 82 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitQ 720575940379279360 .leaf .leaf))) (.splitQ 684547143360315392 (.splitA 13824 (.splitQ 648518346341351424 .leaf .leaf) .leaf) (.splitA 13824 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)))) (.splitQ 684547143360315392 (.splitA 18432 (.splitN 84 (.splitQ 648518346341351424 .leaf .leaf) .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 18432 (.splitN 84 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 84 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)))))
theorem InwardFinite65to128Pass720 : InwardFinite65to128Tree720.checkFold InwardFinite65to128Box720=true := by decide +kernel
theorem InwardFinite65to128Cert720 : InwardFinite65to128Box720.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree720 InwardFinite65to128Pass720

def InwardFinite65to128Box721 : InwardFiniteBox := ⟨81,88,756604737398243328,936748722493063168,12032,22016⟩
def InwardFinite65to128Tree721 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitN 82 .skip (.splitA 15616 (.splitN 85 (.splitQ 792633534417207296 (.splitN 83 .skip (.splitA 13824 .leaf .leaf)) .skip) (.splitA 13824 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf))) (.splitA 18432 (.splitN 85 (.splitQ 792633534417207296 .leaf .skip) (.splitQ 792633534417207296 .leaf .leaf)) (.splitN 85 (.splitQ 792633534417207296 .leaf .skip) (.splitQ 792633534417207296 .leaf .leaf))))) .skip)
theorem InwardFinite65to128Pass721 : InwardFinite65to128Tree721.checkFold InwardFinite65to128Box721=true := by decide +kernel
theorem InwardFinite65to128Cert721 : InwardFinite65to128Box721.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree721 InwardFinite65to128Pass721

def InwardFinite65to128Box724 : InwardFiniteBox := ⟨81,88,432345564227567616,612489549322387456,22016,39936⟩
def InwardFinite65to128Tree724 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 29184 (.splitQ 486388759756013568 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 486388759756013568 (.splitA 35840 .leaf .leaf) (.splitA 32768 .leaf .leaf))) (.splitA 29184 (.splitQ 576460752303423488 .leaf (.splitA 25600 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf))))
theorem InwardFinite65to128Pass724 : InwardFinite65to128Tree724.checkFold InwardFinite65to128Box724=true := by decide +kernel
theorem InwardFinite65to128Cert724 : InwardFinite65to128Box724.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree724 InwardFinite65to128Pass724

end SharpKL
