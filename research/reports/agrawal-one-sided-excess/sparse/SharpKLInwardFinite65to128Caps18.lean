import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box653 : InwardFiniteBox := ⟨65,72,262144,402653184,12032,39936⟩
def InwardFinite65to128Tree653 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass653 : InwardFinite65to128Tree653.checkFold InwardFinite65to128Box653=true := by decide +kernel
theorem InwardFinite65to128Cert653 : InwardFinite65to128Box653.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree653 InwardFinite65to128Pass653

def InwardFinite65to128Box655 : InwardFiniteBox := ⟨65,72,402653184,94489280512,12032,39936⟩
def InwardFinite65to128Tree655 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass655 : InwardFinite65to128Tree655.checkFold InwardFinite65to128Box655=true := by decide +kernel
theorem InwardFinite65to128Cert655 : InwardFinite65to128Box655.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree655 InwardFinite65to128Pass655

def InwardFinite65to128Box657 : InwardFiniteBox := ⟨65,72,94489280512,19140298416324608,12032,39936⟩
def InwardFinite65to128Tree657 : InwardFiniteTree := (.splitA 22016 (.splitQ 1924145348608 .leaf (.splitQ 1899956092796928 .leaf (.splitQ 10696049115004928 .leaf .leaf))) (.splitQ 1924145348608 .leaf (.splitA 29184 (.splitQ 1899956092796928 .leaf .leaf) (.splitQ 18691697672192 .leaf (.splitQ 3518437208883200 .leaf .leaf)))))
theorem InwardFinite65to128Pass657 : InwardFinite65to128Tree657.checkFold InwardFinite65to128Box657=true := by decide +kernel
theorem InwardFinite65to128Cert657 : InwardFinite65to128Box657.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree657 InwardFinite65to128Pass657

def InwardFinite65to128Box660 : InwardFiniteBox := ⟨65,72,19140298416324608,198158383604301824,12032,39936⟩
def InwardFinite65to128Tree660 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitA 22016 (.splitQ 67553994410557440 (.splitA 15616 .leaf (.splitQ 34902897112121344 .leaf .leaf)) (.splitA 15616 .leaf .leaf)) (.splitQ 67553994410557440 (.splitQ 34902897112121344 (.splitA 29184 .leaf .leaf) (.splitA 29184 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 85568392920039424 .leaf .leaf)))) (.splitA 22016 (.splitA 15616 (.splitQ 162129586585337856 .leaf .leaf) (.splitQ 162129586585337856 (.splitQ 139611588448485376 .leaf .leaf) .leaf)) (.splitQ 162129586585337856 (.splitA 29184 (.splitQ 139611588448485376 .leaf .leaf) (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 29184 .leaf .leaf))))
theorem InwardFinite65to128Pass660 : InwardFinite65to128Tree660.checkFold InwardFinite65to128Box660=true := by decide +kernel
theorem InwardFinite65to128Cert660 : InwardFinite65to128Box660.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree660 InwardFinite65to128Pass660

def InwardFinite65to128Box662 : InwardFiniteBox := ⟨65,72,198158383604301824,432345564227567616,12032,22016⟩
def InwardFinite65to128Tree662 : InwardFiniteTree := (.splitQ 342273571680157696 (.splitA 15616 (.splitQ 279223176896970752 (.splitQ 234187180623265792 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 279223176896970752 (.splitQ 234187180623265792 .leaf (.splitA 18432 .leaf .leaf)) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 396316767208603648 (.splitA 13824 (.splitN 68 .leaf .leaf) .leaf) (.splitA 13824 (.splitN 68 .leaf .leaf) .leaf)) (.splitA 18432 (.splitQ 396316767208603648 .leaf .leaf) (.splitQ 396316767208603648 .leaf .leaf))))
theorem InwardFinite65to128Pass662 : InwardFinite65to128Tree662.checkFold InwardFinite65to128Box662=true := by decide +kernel
theorem InwardFinite65to128Cert662 : InwardFinite65to128Box662.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree662 InwardFinite65to128Pass662

def InwardFinite65to128Box663 : InwardFiniteBox := ⟨65,72,198158383604301824,432345564227567616,22016,39936⟩
def InwardFinite65to128Tree663 : InwardFiniteTree := (.splitQ 342273571680157696 (.splitQ 279223176896970752 (.splitA 29184 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf (.splitQ 261208778387488768 .leaf .leaf))) (.splitA 29184 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf))) (.splitA 29184 (.splitQ 396316767208603648 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 396316767208603648 (.splitA 32768 .leaf (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 32768 .leaf .leaf))))
theorem InwardFinite65to128Pass663 : InwardFinite65to128Tree663.checkFold InwardFinite65to128Box663=true := by decide +kernel
theorem InwardFinite65to128Cert663 : InwardFinite65to128Box663.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree663 InwardFinite65to128Pass663

def InwardFinite65to128Box669 : InwardFiniteBox := ⟨65,68,432345564227567616,612489549322387456,12032,15616⟩
def InwardFinite65to128Tree669 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitQ 504403158265495552 (.splitA 13824 (.splitQ 468374361246531584 .leaf (.splitN 66 .leaf .leaf)) (.splitQ 468374361246531584 .leaf .leaf)) (.splitA 13824 (.splitN 66 .leaf .leaf) (.splitN 66 .leaf .leaf))) (.splitN 66 (.splitA 13824 (.splitQ 576460752303423488 (.splitN 65 .leaf .leaf) (.splitN 65 .leaf .leaf)) (.splitQ 576460752303423488 .leaf .leaf)) (.splitA 13824 (.splitQ 576460752303423488 .leaf (.splitN 67 .leaf .leaf)) (.splitQ 576460752303423488 .leaf .leaf))))
theorem InwardFinite65to128Pass669 : InwardFinite65to128Tree669.checkFold InwardFinite65to128Box669=true := by decide +kernel
theorem InwardFinite65to128Cert669 : InwardFinite65to128Box669.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree669 InwardFinite65to128Pass669

def InwardFinite65to128Box670 : InwardFiniteBox := ⟨69,72,432345564227567616,612489549322387456,12032,15616⟩
def InwardFinite65to128Tree670 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitQ 486388759756013568 (.splitA 13824 .leaf .leaf) (.splitA 13824 (.splitN 70 .leaf .leaf) .leaf)) (.splitA 13824 (.splitN 70 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 576460752303423488 .leaf (.splitN 70 .leaf .leaf))))
theorem InwardFinite65to128Pass670 : InwardFinite65to128Tree670.checkFold InwardFinite65to128Box670=true := by decide +kernel
theorem InwardFinite65to128Cert670 : InwardFinite65to128Box670.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree670 InwardFinite65to128Pass670

def InwardFinite65to128Box671 : InwardFiniteBox := ⟨65,72,432345564227567616,612489549322387456,15616,22016⟩
def InwardFinite65to128Tree671 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 18432 (.splitQ 504403158265495552 (.splitN 68 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)) (.splitN 68 (.splitN 66 .leaf .leaf) .leaf)) (.splitQ 486388759756013568 (.splitN 68 .leaf .leaf) (.splitN 68 (.splitA 19968 .leaf .leaf) .leaf))) (.splitN 68 (.splitA 18432 (.splitN 66 (.splitQ 576460752303423488 .leaf (.splitA 17408 .leaf .leaf)) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 19968 .leaf .leaf) (.splitN 66 .leaf .leaf))) (.splitA 18432 (.splitQ 576460752303423488 .leaf (.splitN 70 .leaf .leaf)) (.splitQ 576460752303423488 .leaf (.splitA 19968 .leaf .leaf)))))
theorem InwardFinite65to128Pass671 : InwardFinite65to128Tree671.checkFold InwardFinite65to128Box671=true := by decide +kernel
theorem InwardFinite65to128Cert671 : InwardFinite65to128Box671.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree671 InwardFinite65to128Pass671

def InwardFinite65to128Box672 : InwardFiniteBox := ⟨65,72,612489549322387456,720575940379279360,12032,22016⟩
def InwardFinite65to128Tree672 : InwardFiniteTree := (.splitN 66 .skip (.splitQ 684547143360315392 (.splitA 15616 (.splitN 69 (.splitQ 648518346341351424 (.splitN 67 .skip (.splitA 13824 (.splitN 68 .leaf .leaf) .leaf)) .skip) (.splitA 13824 (.splitN 70 (.splitQ 648518346341351424 .leaf .skip) (.splitQ 648518346341351424 .leaf (.splitN 71 .skip .leaf))) (.splitQ 648518346341351424 (.splitN 70 .leaf .leaf) (.splitN 71 .skip .leaf)))) (.splitN 69 (.splitQ 648518346341351424 (.splitN 67 .skip (.splitA 18432 .leaf .leaf)) .skip) (.splitA 18432 (.splitQ 648518346341351424 (.splitN 70 .leaf .leaf) (.splitN 71 .skip .leaf)) (.splitQ 648518346341351424 .leaf (.splitN 71 .skip .leaf))))) .skip))
theorem InwardFinite65to128Pass672 : InwardFinite65to128Tree672.checkFold InwardFinite65to128Box672=true := by decide +kernel
theorem InwardFinite65to128Cert672 : InwardFinite65to128Box672.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree672 InwardFinite65to128Pass672

def InwardFinite65to128Box674 : InwardFiniteBox := ⟨65,72,432345564227567616,612489549322387456,22016,39936⟩
def InwardFinite65to128Tree674 : InwardFiniteTree := (.splitQ 540431955284459520 (.splitA 29184 (.splitQ 486388759756013568 (.splitA 25600 (.splitQ 468374361246531584 .leaf .leaf) .leaf) (.splitA 25600 (.splitN 68 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf))) (.splitQ 486388759756013568 (.splitA 32768 .leaf (.splitQ 468374361246531584 .leaf .leaf)) (.splitA 32768 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)))) (.splitA 29184 (.splitN 68 (.splitQ 576460752303423488 (.splitA 25600 .leaf .leaf) (.splitA 25600 (.splitN 66 .leaf .leaf) .leaf)) (.splitQ 576460752303423488 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf))) (.splitQ 576460752303423488 (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)) (.splitA 32768 (.splitN 68 .leaf .leaf) (.splitN 68 .leaf .leaf)))))
theorem InwardFinite65to128Pass674 : InwardFinite65to128Tree674.checkFold InwardFinite65to128Box674=true := by decide +kernel
theorem InwardFinite65to128Cert674 : InwardFinite65to128Box674.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree674 InwardFinite65to128Pass674

def InwardFinite65to128Box675 : InwardFiniteBox := ⟨65,72,612489549322387456,720575940379279360,22016,39936⟩
def InwardFinite65to128Tree675 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitN 66 .skip (.splitA 29184 (.splitN 69 (.splitQ 648518346341351424 (.splitN 67 .skip (.splitA 25600 .leaf .leaf)) .skip) (.splitQ 648518346341351424 (.splitA 25600 .leaf .leaf) (.splitN 71 .skip .leaf))) (.splitQ 648518346341351424 (.splitA 32768 .leaf (.splitA 35840 .leaf .leaf)) (.splitN 70 .skip (.splitN 71 .skip (.splitA 32768 .leaf .leaf)))))) .skip)
theorem InwardFinite65to128Pass675 : InwardFinite65to128Tree675.checkFold InwardFinite65to128Box675=true := by decide +kernel
theorem InwardFinite65to128Cert675 : InwardFinite65to128Box675.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree675 InwardFinite65to128Pass675

def InwardFinite65to128Box676 : InwardFiniteBox := ⟨65,72,720575940379279360,1152921504606846976,12032,39936⟩
def InwardFinite65to128Tree676 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass676 : InwardFinite65to128Tree676.checkFold InwardFinite65to128Box676=true := by decide +kernel
theorem InwardFinite65to128Cert676 : InwardFinite65to128Box676.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree676 InwardFinite65to128Pass676

def InwardFinite65to128Box678 : InwardFiniteBox := ⟨73,80,16,262144,12032,39936⟩
def InwardFinite65to128Tree678 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass678 : InwardFinite65to128Tree678.checkFold InwardFinite65to128Box678=true := by decide +kernel
theorem InwardFinite65to128Cert678 : InwardFinite65to128Box678.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree678 InwardFinite65to128Pass678

def InwardFinite65to128Box680 : InwardFiniteBox := ⟨73,80,262144,402653184,12032,39936⟩
def InwardFinite65to128Tree680 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass680 : InwardFinite65to128Tree680.checkFold InwardFinite65to128Box680=true := by decide +kernel
theorem InwardFinite65to128Cert680 : InwardFinite65to128Box680.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree680 InwardFinite65to128Pass680

def InwardFinite65to128Box682 : InwardFiniteBox := ⟨73,80,402653184,94489280512,12032,39936⟩
def InwardFinite65to128Tree682 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass682 : InwardFinite65to128Tree682.checkFold InwardFinite65to128Box682=true := by decide +kernel
theorem InwardFinite65to128Cert682 : InwardFinite65to128Box682.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree682 InwardFinite65to128Pass682

def InwardFinite65to128Box684 : InwardFiniteBox := ⟨73,80,94489280512,19140298416324608,12032,39936⟩
def InwardFinite65to128Tree684 : InwardFiniteTree := (.splitA 22016 (.splitQ 1924145348608 .leaf (.splitQ 1899956092796928 .leaf (.splitQ 10696049115004928 .leaf .leaf))) (.splitQ 1924145348608 .leaf (.splitA 29184 (.splitQ 1899956092796928 .leaf .leaf) (.splitQ 18691697672192 .leaf (.splitQ 3518437208883200 .leaf .leaf)))))
theorem InwardFinite65to128Pass684 : InwardFinite65to128Tree684.checkFold InwardFinite65to128Box684=true := by decide +kernel
theorem InwardFinite65to128Cert684 : InwardFinite65to128Box684.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree684 InwardFinite65to128Pass684

def InwardFinite65to128Box687 : InwardFiniteBox := ⟨73,80,19140298416324608,198158383604301824,12032,39936⟩
def InwardFinite65to128Tree687 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitA 22016 (.splitQ 67553994410557440 (.splitA 15616 .leaf (.splitQ 34902897112121344 .leaf .leaf)) (.splitA 15616 .leaf .leaf)) (.splitQ 67553994410557440 (.splitQ 34902897112121344 (.splitA 29184 .leaf .leaf) (.splitA 29184 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 85568392920039424 .leaf .leaf)))) (.splitA 22016 (.splitA 15616 (.splitQ 162129586585337856 .leaf .leaf) (.splitQ 162129586585337856 (.splitQ 139611588448485376 .leaf .leaf) .leaf)) (.splitQ 162129586585337856 (.splitA 29184 .leaf (.splitQ 130604389193744384 .leaf .leaf)) (.splitA 29184 .leaf .leaf))))
theorem InwardFinite65to128Pass687 : InwardFinite65to128Tree687.checkFold InwardFinite65to128Box687=true := by decide +kernel
theorem InwardFinite65to128Cert687 : InwardFinite65to128Box687.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree687 InwardFinite65to128Pass687

end SharpKL
