import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box78 : InwardFiniteBox := ⟨71,72,684547143360315392,828662331436171264,3200,8064⟩
def InwardFinite65to128Tree78 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass78 : InwardFinite65to128Tree78.checkFold InwardFinite65to128Box78=true := by decide +kernel
theorem InwardFinite65to128Cert78 : InwardFinite65to128Box78.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree78 InwardFinite65to128Pass78

def InwardFinite65to128Box80 : InwardFiniteBox := ⟨69,72,252201579132747776,450359962737049600,8064,12032⟩
def InwardFinite65to128Tree80 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitA 9984 (.splitQ 324259173170675712 (.splitQ 288230376151711744 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 9984 (.splitA 8960 (.splitN 70 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 414331165718085632 .leaf .leaf)))
theorem InwardFinite65to128Pass80 : InwardFinite65to128Tree80.checkFold InwardFinite65to128Box80=true := by decide +kernel
theorem InwardFinite65to128Cert80 : InwardFinite65to128Box80.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree80 InwardFinite65to128Pass80

def InwardFinite65to128Box83 : InwardFiniteBox := ⟨69,72,450359962737049600,576460752303423488,8064,12032⟩
def InwardFinite65to128Tree83 : InwardFiniteTree := (.splitA 9984 (.splitN 70 (.splitQ 504403158265495552 (.splitA 8960 .leaf .leaf) (.splitA 8960 (.splitN 69 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf))) (.splitQ 504403158265495552 (.splitA 8960 .leaf .leaf) (.splitA 8960 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)))) (.splitQ 504403158265495552 (.splitN 70 (.splitA 11008 .leaf .leaf) .leaf) (.splitN 70 (.splitQ 540431955284459520 (.splitA 11008 .leaf .leaf) (.splitA 11008 .leaf .leaf)) (.splitQ 540431955284459520 .leaf (.splitA 11008 .leaf .leaf)))))
theorem InwardFinite65to128Pass83 : InwardFinite65to128Tree83.checkFold InwardFinite65to128Box83=true := by decide +kernel
theorem InwardFinite65to128Cert83 : InwardFinite65to128Box83.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree83 InwardFinite65to128Pass83

def InwardFinite65to128Box84 : InwardFiniteBox := ⟨69,72,576460752303423488,684547143360315392,8064,12032⟩
def InwardFinite65to128Tree84 : InwardFiniteTree := (.splitN 70 (.splitQ 648518346341351424 (.splitA 9984 (.splitN 69 (.splitA 8960 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 8960 .leaf (.splitQ 612489549322387456 .leaf .leaf))) (.splitN 69 (.splitA 11008 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) .skip) (.splitA 9984 (.splitN 71 (.splitQ 648518346341351424 (.splitA 8960 .leaf (.splitQ 612489549322387456 .leaf .leaf)) .skip) (.splitA 8960 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitQ 612489549322387456 (.splitA 11008 .leaf .leaf) (.splitN 71 (.splitQ 648518346341351424 .leaf .skip) (.splitA 11008 .leaf .leaf)))))
theorem InwardFinite65to128Pass84 : InwardFinite65to128Tree84.checkFold InwardFinite65to128Box84=true := by decide +kernel
theorem InwardFinite65to128Cert84 : InwardFinite65to128Box84.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree84 InwardFinite65to128Pass84

def InwardFinite65to128Box85 : InwardFiniteBox := ⟨69,72,684547143360315392,828662331436171264,8064,12032⟩
def InwardFinite65to128Tree85 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass85 : InwardFinite65to128Tree85.checkFold InwardFinite65to128Box85=true := by decide +kernel
theorem InwardFinite65to128Cert85 : InwardFinite65to128Box85.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree85 InwardFinite65to128Pass85

def InwardFinite65to128Box86 : InwardFiniteBox := ⟨69,72,828662331436171264,1152921504606846976,3200,12032⟩
def InwardFinite65to128Tree86 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass86 : InwardFinite65to128Tree86.checkFold InwardFinite65to128Box86=true := by decide +kernel
theorem InwardFinite65to128Cert86 : InwardFinite65to128Box86.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree86 InwardFinite65to128Pass86

def InwardFinite65to128Box88 : InwardFiniteBox := ⟨73,80,16,1152921504606846976,0,51⟩
def InwardFinite65to128Tree88 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass88 : InwardFinite65to128Tree88.checkFold InwardFinite65to128Box88=true := by decide +kernel
theorem InwardFinite65to128Cert88 : InwardFinite65to128Box88.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree88 InwardFinite65to128Pass88

def InwardFinite65to128Box90 : InwardFiniteBox := ⟨73,80,16,1152921504606846976,51,200⟩
def InwardFinite65to128Tree90 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass90 : InwardFinite65to128Tree90.checkFold InwardFinite65to128Box90=true := by decide +kernel
theorem InwardFinite65to128Cert90 : InwardFinite65to128Box90.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree90 InwardFinite65to128Pass90

def InwardFinite65to128Box92 : InwardFiniteBox := ⟨73,80,16,1152921504606846976,200,528⟩
def InwardFinite65to128Tree92 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass92 : InwardFinite65to128Tree92.checkFold InwardFinite65to128Box92=true := by decide +kernel
theorem InwardFinite65to128Cert92 : InwardFinite65to128Box92.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree92 InwardFinite65to128Pass92

def InwardFinite65to128Box94 : InwardFiniteBox := ⟨73,80,16,262144,528,12032⟩
def InwardFinite65to128Tree94 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite65to128Pass94 : InwardFinite65to128Tree94.checkFold InwardFinite65to128Box94=true := by decide +kernel
theorem InwardFinite65to128Cert94 : InwardFinite65to128Box94.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree94 InwardFinite65to128Pass94

def InwardFinite65to128Box96 : InwardFiniteBox := ⟨73,80,262144,1152921504606846976,528,1152⟩
def InwardFinite65to128Tree96 : InwardFiniteTree := (.splitQ 402653184 .leaf (.splitN 76 (.splitQ 94489280512 .leaf (.splitQ 334251534843904 .leaf .leaf)) (.splitQ 94489280512 .leaf (.splitQ 334251534843904 .leaf (.splitN 78 .leaf .leaf)))))
theorem InwardFinite65to128Pass96 : InwardFinite65to128Tree96.checkFold InwardFinite65to128Box96=true := by decide +kernel
theorem InwardFinite65to128Cert96 : InwardFinite65to128Box96.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree96 InwardFinite65to128Pass96

def InwardFinite65to128Box98 : InwardFiniteBox := ⟨73,80,262144,402653184,1152,12032⟩
def InwardFinite65to128Tree98 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass98 : InwardFinite65to128Tree98.checkFold InwardFinite65to128Box98=true := by decide +kernel
theorem InwardFinite65to128Cert98 : InwardFinite65to128Box98.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree98 InwardFinite65to128Pass98

def InwardFinite65to128Box100 : InwardFiniteBox := ⟨73,80,402653184,94489280512,1152,12032⟩
def InwardFinite65to128Tree100 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass100 : InwardFinite65to128Tree100.checkFold InwardFinite65to128Box100=true := by decide +kernel
theorem InwardFinite65to128Cert100 : InwardFinite65to128Box100.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree100 InwardFinite65to128Pass100

def InwardFinite65to128Box102 : InwardFiniteBox := ⟨73,80,94489280512,5497558138880,1152,12032⟩
def InwardFinite65to128Tree102 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass102 : InwardFinite65to128Tree102.checkFold InwardFinite65to128Box102=true := by decide +kernel
theorem InwardFinite65to128Cert102 : InwardFinite65to128Box102.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree102 InwardFinite65to128Pass102

def InwardFinite65to128Box104 : InwardFiniteBox := ⟨73,80,5497558138880,56294995342131200,1152,12032⟩
def InwardFinite65to128Tree104 : InwardFiniteTree := (.splitA 3648 (.splitA 1984 (.splitA 1568 (.splitQ 5348024557502464 .leaf (.splitN 76 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf))) (.splitA 2752 (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf (.splitA 2304 .leaf .leaf))) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 .leaf .leaf)))) (.splitA 6656 (.splitQ 5348024557502464 .leaf (.splitA 4864 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitQ 30399297484750848 (.splitA 8448 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass104 : InwardFinite65to128Tree104.checkFold InwardFinite65to128Box104=true := by decide +kernel
theorem InwardFinite65to128Cert104 : InwardFinite65to128Box104.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree104 InwardFinite65to128Pass104

def InwardFinite65to128Box107 : InwardFiniteBox := ⟨73,76,56294995342131200,1152921504606846976,1152,1984⟩
def InwardFinite65to128Tree107 : InwardFiniteTree := (.splitN 74 (.splitQ 540431955284459520 (.splitQ 99079191802150912 .leaf .leaf) .leaf) (.splitQ 540431955284459520 (.splitQ 99079191802150912 .leaf .leaf) .leaf))
theorem InwardFinite65to128Pass107 : InwardFinite65to128Tree107.checkFold InwardFinite65to128Box107=true := by decide +kernel
theorem InwardFinite65to128Cert107 : InwardFinite65to128Box107.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree107 InwardFinite65to128Pass107

def InwardFinite65to128Box109 : InwardFiniteBox := ⟨73,76,56294995342131200,1152921504606846976,1984,3200⟩
def InwardFinite65to128Tree109 : InwardFiniteTree := (.splitQ 117093590311632896 (.splitA 2560 (.splitA 2240 .leaf .leaf) .leaf) (.splitQ 207165582859042816 (.splitA 2560 (.splitN 74 .leaf .leaf) (.splitN 74 (.splitA 2880 .leaf .leaf) (.splitA 2880 .leaf .leaf))) (.splitQ 756604737398243328 (.splitN 74 (.splitQ 270215977642229760 (.splitA 2560 .leaf .leaf) (.splitN 73 .leaf .leaf)) (.splitQ 270215977642229760 (.splitA 2560 .leaf .leaf) (.splitN 75 .leaf (.splitQ 558446353793941504 (.splitQ 324259173170675712 .leaf .leaf) .leaf)))) .skip)))
theorem InwardFinite65to128Pass109 : InwardFinite65to128Tree109.checkFold InwardFinite65to128Box109=true := by decide +kernel
theorem InwardFinite65to128Cert109 : InwardFinite65to128Box109.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree109 InwardFinite65to128Pass109

def InwardFinite65to128Box111 : InwardFiniteBox := ⟨73,76,56294995342131200,252201579132747776,3200,12032⟩
def InwardFinite65to128Tree111 : InwardFiniteTree := (.splitA 6144 (.splitA 4224 (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 3648 .leaf .leaf) (.splitA 3648 .leaf .leaf)) (.splitA 3648 (.splitN 74 .leaf .leaf) (.splitN 74 .leaf .leaf))) (.splitQ 171136785840078848 (.splitQ 126100789566373888 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitA 5120 (.splitQ 225179981368524800 .leaf .leaf) (.splitQ 225179981368524800 .leaf .leaf)))) (.splitQ 171136785840078848 (.splitA 8064 (.splitQ 126100789566373888 .leaf .leaf) (.splitQ 99079191802150912 .leaf (.splitA 9984 .leaf .leaf))) (.splitA 8064 (.splitA 7040 .leaf .leaf) (.splitA 9984 .leaf .leaf))))
theorem InwardFinite65to128Pass111 : InwardFinite65to128Tree111.checkFold InwardFinite65to128Box111=true := by decide +kernel
theorem InwardFinite65to128Cert111 : InwardFinite65to128Box111.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree111 InwardFinite65to128Pass111

end SharpKL
