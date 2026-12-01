import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box150 : InwardFiniteBox := ⟨77,78,450359962737049600,828662331436171264,5888,7424⟩
def InwardFinite65to128Tree150 : InwardFiniteTree := (.splitQ 576460752303423488 (.splitQ 504403158265495552 (.splitA 6656 .leaf .leaf) (.splitA 6656 (.splitN 77 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf))) (.splitQ 756604737398243328 (.splitQ 648518346341351424 (.splitA 6656 (.splitN 77 .leaf .leaf) (.splitN 77 .leaf .leaf)) (.splitQ 720575940379279360 (.splitN 77 (.splitA 6656 .leaf .leaf) (.splitA 6656 .leaf .leaf)) .skip)) .skip))
theorem InwardFinite65to128Pass150 : InwardFinite65to128Tree150.checkFold InwardFinite65to128Box150=true := by decide +kernel
theorem InwardFinite65to128Cert150 : InwardFinite65to128Box150.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree150 InwardFinite65to128Pass150

def InwardFinite65to128Box153 : InwardFiniteBox := ⟨79,80,252201579132747776,828662331436171264,1984,2624⟩
def InwardFinite65to128Tree153 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass153 : InwardFinite65to128Tree153.checkFold InwardFinite65to128Box153=true := by decide +kernel
theorem InwardFinite65to128Cert153 : InwardFinite65to128Box153.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree153 InwardFinite65to128Pass153

def InwardFinite65to128Box155 : InwardFiniteBox := ⟨79,80,252201579132747776,324259173170675712,2624,5504⟩
def InwardFinite65to128Tree155 : InwardFiniteTree := (.splitA 3712 (.splitA 3136 .leaf .leaf) (.splitA 4352 .leaf (.splitA 4864 .leaf .leaf)))
theorem InwardFinite65to128Pass155 : InwardFinite65to128Tree155.checkFold InwardFinite65to128Box155=true := by decide +kernel
theorem InwardFinite65to128Cert155 : InwardFinite65to128Box155.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree155 InwardFinite65to128Pass155

def InwardFinite65to128Box156 : InwardFiniteBox := ⟨79,80,324259173170675712,828662331436171264,2624,5504⟩
def InwardFinite65to128Tree156 : InwardFiniteTree := (.splitQ 414331165718085632 (.splitA 3712 (.splitA 3136 .leaf .leaf) (.splitA 4352 (.splitQ 378302368699121664 .leaf .leaf) (.splitA 4864 .leaf .leaf))) (.splitA 3136 .leaf (.splitQ 486388759756013568 (.splitA 4608 (.splitA 4032 (.splitA 3584 .leaf .leaf) .leaf) (.splitA 4992 .leaf .leaf)) (.splitN 79 (.splitQ 720575940379279360 (.splitA 4608 (.splitQ 558446353793941504 (.splitA 4032 .leaf .leaf) .leaf) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) .leaf)) .skip) (.splitA 4608 (.splitQ 540431955284459520 (.splitA 4032 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 612489549322387456 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 756604737398243328 .leaf .skip)))))))
theorem InwardFinite65to128Pass156 : InwardFinite65to128Tree156.checkFold InwardFinite65to128Box156=true := by decide +kernel
theorem InwardFinite65to128Cert156 : InwardFinite65to128Box156.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree156 InwardFinite65to128Pass156

def InwardFinite65to128Box157 : InwardFiniteBox := ⟨79,80,252201579132747776,828662331436171264,5504,7424⟩
def InwardFinite65to128Tree157 : InwardFiniteTree := (.splitQ 450359962737049600 (.splitQ 378302368699121664 (.splitQ 324259173170675712 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf)) (.splitA 6400 .leaf .leaf)) (.splitQ 576460752303423488 (.splitA 6400 (.splitQ 504403158265495552 .leaf (.splitN 79 .leaf .leaf)) (.splitQ 504403158265495552 .leaf (.splitQ 540431955284459520 .leaf .leaf))) (.splitQ 756604737398243328 (.splitQ 648518346341351424 (.splitA 6400 (.splitN 79 .leaf .leaf) (.splitN 79 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitA 6400 (.splitN 79 .leaf (.splitQ 684547143360315392 .leaf .leaf)) (.splitN 79 (.splitQ 720575940379279360 (.splitQ 684547143360315392 .leaf .leaf) .skip) (.splitQ 684547143360315392 .leaf .leaf)))) .skip)))
theorem InwardFinite65to128Pass157 : InwardFinite65to128Tree157.checkFold InwardFinite65to128Box157=true := by decide +kernel
theorem InwardFinite65to128Cert157 : InwardFinite65to128Box157.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree157 InwardFinite65to128Pass157

def InwardFinite65to128Box159 : InwardFiniteBox := ⟨77,80,252201579132747776,576460752303423488,7424,12032⟩
def InwardFinite65to128Tree159 : InwardFiniteTree := (.splitQ 396316767208603648 (.splitA 9216 (.splitQ 342273571680157696 (.splitQ 306244774661193728 .leaf .leaf) .leaf) (.splitQ 342273571680157696 (.splitQ 306244774661193728 .leaf .leaf) .leaf)) (.splitA 9216 (.splitQ 486388759756013568 (.splitQ 450359962737049600 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitN 78 (.splitQ 540431955284459520 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitQ 540431955284459520 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)))) (.splitQ 486388759756013568 (.splitA 10496 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 10496 (.splitQ 540431955284459520 (.splitN 78 .leaf .leaf) (.splitN 78 .leaf .leaf)) (.splitQ 540431955284459520 .leaf .leaf)))))
theorem InwardFinite65to128Pass159 : InwardFinite65to128Tree159.checkFold InwardFinite65to128Box159=true := by decide +kernel
theorem InwardFinite65to128Cert159 : InwardFinite65to128Box159.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree159 InwardFinite65to128Pass159

def InwardFinite65to128Box162 : InwardFiniteBox := ⟨77,80,576460752303423488,756604737398243328,7424,9216⟩
def InwardFinite65to128Tree162 : InwardFiniteTree := (.splitN 78 (.splitQ 648518346341351424 (.splitA 8064 (.splitN 77 .leaf .leaf) (.splitQ 612489549322387456 .leaf (.splitN 77 .leaf .leaf))) (.splitQ 720575940379279360 (.splitN 77 (.splitA 8448 .leaf .leaf) (.splitA 8448 (.splitQ 684547143360315392 .leaf .leaf) .leaf)) .skip)) (.splitQ 648518346341351424 (.splitA 8064 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitN 79 (.splitQ 720575940379279360 (.splitA 8448 (.splitQ 684547143360315392 .leaf .leaf) .leaf) .skip) (.splitA 8448 (.splitQ 684547143360315392 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf)))))
theorem InwardFinite65to128Pass162 : InwardFinite65to128Tree162.checkFold InwardFinite65to128Box162=true := by decide +kernel
theorem InwardFinite65to128Cert162 : InwardFinite65to128Box162.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree162 InwardFinite65to128Pass162

def InwardFinite65to128Box163 : InwardFiniteBox := ⟨77,80,576460752303423488,756604737398243328,9216,12032⟩
def InwardFinite65to128Tree163 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 10496 (.splitN 78 (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 77 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) .leaf)) (.splitQ 648518346341351424 (.splitN 78 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitN 78 .leaf .leaf))) (.splitN 78 (.splitQ 720575940379279360 (.splitA 10496 (.splitN 77 .leaf .leaf) (.splitN 77 .leaf .leaf)) .skip) (.splitA 10496 (.splitN 79 (.splitQ 720575940379279360 .leaf .skip) (.splitQ 720575940379279360 .leaf .leaf)) (.splitQ 720575940379279360 .leaf .leaf))))
theorem InwardFinite65to128Pass163 : InwardFinite65to128Tree163.checkFold InwardFinite65to128Box163=true := by decide +kernel
theorem InwardFinite65to128Cert163 : InwardFinite65to128Box163.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree163 InwardFinite65to128Pass163

def InwardFinite65to128Box164 : InwardFiniteBox := ⟨77,80,756604737398243328,828662331436171264,7424,12032⟩
def InwardFinite65to128Tree164 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass164 : InwardFinite65to128Tree164.checkFold InwardFinite65to128Box164=true := by decide +kernel
theorem InwardFinite65to128Cert164 : InwardFinite65to128Box164.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree164 InwardFinite65to128Pass164

def InwardFinite65to128Box165 : InwardFiniteBox := ⟨77,80,828662331436171264,1152921504606846976,1984,12032⟩
def InwardFinite65to128Tree165 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass165 : InwardFinite65to128Tree165.checkFold InwardFinite65to128Box165=true := by decide +kernel
theorem InwardFinite65to128Cert165 : InwardFinite65to128Box165.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree165 InwardFinite65to128Pass165

def InwardFinite65to128Box168 : InwardFiniteBox := ⟨81,88,16,1152921504606846976,0,51⟩
def InwardFinite65to128Tree168 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass168 : InwardFinite65to128Tree168.checkFold InwardFinite65to128Box168=true := by decide +kernel
theorem InwardFinite65to128Cert168 : InwardFinite65to128Box168.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree168 InwardFinite65to128Pass168

def InwardFinite65to128Box170 : InwardFiniteBox := ⟨81,88,16,1152921504606846976,51,200⟩
def InwardFinite65to128Tree170 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass170 : InwardFinite65to128Tree170.checkFold InwardFinite65to128Box170=true := by decide +kernel
theorem InwardFinite65to128Cert170 : InwardFinite65to128Box170.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree170 InwardFinite65to128Pass170

def InwardFinite65to128Box172 : InwardFiniteBox := ⟨81,88,16,1152921504606846976,200,528⟩
def InwardFinite65to128Tree172 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass172 : InwardFinite65to128Tree172.checkFold InwardFinite65to128Box172=true := by decide +kernel
theorem InwardFinite65to128Cert172 : InwardFinite65to128Box172.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree172 InwardFinite65to128Pass172

def InwardFinite65to128Box174 : InwardFiniteBox := ⟨81,88,16,262144,528,12032⟩
def InwardFinite65to128Tree174 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite65to128Pass174 : InwardFinite65to128Tree174.checkFold InwardFinite65to128Box174=true := by decide +kernel
theorem InwardFinite65to128Cert174 : InwardFinite65to128Box174.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree174 InwardFinite65to128Pass174

def InwardFinite65to128Box176 : InwardFiniteBox := ⟨81,88,262144,1152921504606846976,528,1152⟩
def InwardFinite65to128Tree176 : InwardFiniteTree := (.splitQ 402653184 .leaf (.splitQ 94489280512 .leaf (.splitN 84 (.splitQ 5497558138880 .leaf (.splitQ 2533274790395904 .leaf .leaf)) (.splitQ 5497558138880 .leaf (.splitQ 2533274790395904 .leaf (.splitN 86 .leaf .leaf))))))
theorem InwardFinite65to128Pass176 : InwardFinite65to128Tree176.checkFold InwardFinite65to128Box176=true := by decide +kernel
theorem InwardFinite65to128Cert176 : InwardFinite65to128Box176.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree176 InwardFinite65to128Pass176

def InwardFinite65to128Box178 : InwardFiniteBox := ⟨81,88,262144,402653184,1152,12032⟩
def InwardFinite65to128Tree178 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass178 : InwardFinite65to128Tree178.checkFold InwardFinite65to128Box178=true := by decide +kernel
theorem InwardFinite65to128Cert178 : InwardFinite65to128Box178.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree178 InwardFinite65to128Pass178

def InwardFinite65to128Box180 : InwardFiniteBox := ⟨81,88,402653184,94489280512,1152,12032⟩
def InwardFinite65to128Tree180 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass180 : InwardFinite65to128Tree180.checkFold InwardFinite65to128Box180=true := by decide +kernel
theorem InwardFinite65to128Cert180 : InwardFinite65to128Box180.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree180 InwardFinite65to128Pass180

def InwardFinite65to128Box182 : InwardFiniteBox := ⟨81,88,94489280512,5497558138880,1152,12032⟩
def InwardFinite65to128Tree182 : InwardFiniteTree := (.splitA 3648 .leaf .leaf)
theorem InwardFinite65to128Pass182 : InwardFinite65to128Tree182.checkFold InwardFinite65to128Box182=true := by decide +kernel
theorem InwardFinite65to128Cert182 : InwardFinite65to128Box182.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree182 InwardFinite65to128Pass182

end SharpKL
