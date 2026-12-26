import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box224 : InwardFiniteBox := ⟨85,86,252201579132747776,828662331436171264,1984,2624⟩
def InwardFinite65to128Tree224 : InwardFiniteTree := (.splitQ 324259173170675712 .leaf .leaf)
theorem InwardFinite65to128Pass224 : InwardFinite65to128Tree224.checkFold InwardFinite65to128Box224=true := by decide +kernel
theorem InwardFinite65to128Cert224 : InwardFinite65to128Box224.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree224 InwardFinite65to128Pass224

def InwardFinite65to128Box226 : InwardFiniteBox := ⟨85,86,252201579132747776,450359962737049600,2624,5504⟩
def InwardFinite65to128Tree226 : InwardFiniteTree := (.splitA 3712 (.splitQ 324259173170675712 (.splitA 3136 .leaf .leaf) (.splitA 3136 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 4352 (.splitQ 378302368699121664 (.splitQ 324259173170675712 .leaf .leaf) .leaf) (.splitQ 378302368699121664 (.splitQ 324259173170675712 .leaf .leaf) (.splitA 4864 .leaf .leaf))))
theorem InwardFinite65to128Pass226 : InwardFinite65to128Tree226.checkFold InwardFinite65to128Box226=true := by decide +kernel
theorem InwardFinite65to128Cert226 : InwardFinite65to128Box226.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree226 InwardFinite65to128Pass226

def InwardFinite65to128Box227 : InwardFiniteBox := ⟨85,86,450359962737049600,828662331436171264,2624,5504⟩
def InwardFinite65to128Tree227 : InwardFiniteTree := (.splitA 4352 (.splitN 85 (.splitQ 504403158265495552 (.splitA 3392 .leaf .leaf) (.splitA 3008 .leaf (.splitQ 612489549322387456 (.splitA 3904 .leaf .leaf) .leaf))) (.splitQ 576460752303423488 (.splitA 3776 (.splitA 3200 .leaf .leaf) .leaf) (.splitA 3776 .leaf .leaf))) (.splitQ 576460752303423488 (.splitA 4864 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf (.splitN 85 .leaf .leaf))) (.splitQ 684547143360315392 (.splitN 85 (.splitA 4864 .leaf .leaf) (.splitA 4864 .leaf .leaf)) (.splitQ 792633534417207296 (.splitN 85 .leaf (.splitA 5120 .leaf .leaf)) .skip))))
theorem InwardFinite65to128Pass227 : InwardFinite65to128Tree227.checkFold InwardFinite65to128Box227=true := by decide +kernel
theorem InwardFinite65to128Cert227 : InwardFinite65to128Box227.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree227 InwardFinite65to128Pass227

def InwardFinite65to128Box229 : InwardFiniteBox := ⟨87,88,252201579132747776,324259173170675712,1984,5504⟩
def InwardFinite65to128Tree229 : InwardFiniteTree := (.splitA 3328 (.splitA 2624 .leaf .leaf) (.splitA 4032 .leaf (.splitA 4736 .leaf .leaf)))
theorem InwardFinite65to128Pass229 : InwardFinite65to128Tree229.checkFold InwardFinite65to128Box229=true := by decide +kernel
theorem InwardFinite65to128Cert229 : InwardFinite65to128Box229.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree229 InwardFinite65to128Pass229

def InwardFinite65to128Box231 : InwardFiniteBox := ⟨87,88,324259173170675712,828662331436171264,1984,2624⟩
def InwardFinite65to128Tree231 : InwardFiniteTree := (.splitQ 414331165718085632 .leaf .leaf)
theorem InwardFinite65to128Pass231 : InwardFinite65to128Tree231.checkFold InwardFinite65to128Box231=true := by decide +kernel
theorem InwardFinite65to128Cert231 : InwardFinite65to128Box231.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree231 InwardFinite65to128Pass231

def InwardFinite65to128Box233 : InwardFiniteBox := ⟨87,88,324259173170675712,504403158265495552,2624,5504⟩
def InwardFinite65to128Tree233 : InwardFiniteTree := (.splitA 4352 (.splitA 3392 (.splitQ 414331165718085632 (.splitA 3008 .leaf .leaf) (.splitA 3008 .leaf .leaf)) (.splitQ 414331165718085632 (.splitA 3776 .leaf .leaf) (.splitA 3968 (.splitN 87 .leaf .leaf) .leaf))) (.splitQ 414331165718085632 (.splitA 4864 .leaf .leaf) (.splitA 4864 .leaf .leaf)))
theorem InwardFinite65to128Pass233 : InwardFinite65to128Tree233.checkFold InwardFinite65to128Box233=true := by decide +kernel
theorem InwardFinite65to128Cert233 : InwardFinite65to128Box233.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree233 InwardFinite65to128Pass233

def InwardFinite65to128Box234 : InwardFiniteBox := ⟨87,88,504403158265495552,828662331436171264,2624,5504⟩
def InwardFinite65to128Tree234 : InwardFiniteTree := (.splitA 4352 (.splitN 87 (.splitQ 612489549322387456 (.splitA 3776 .leaf .leaf) (.splitA 3776 .leaf .leaf)) (.splitQ 612489549322387456 (.splitA 3776 .leaf .leaf) (.splitA 3776 .leaf .leaf))) (.splitQ 612489549322387456 (.splitA 4864 (.splitQ 558446353793941504 .leaf .leaf) (.splitQ 558446353793941504 .leaf .leaf)) (.splitQ 720575940379279360 (.splitN 87 (.splitA 4864 .leaf .leaf) (.splitA 4864 .leaf .leaf)) (.splitN 87 .leaf (.splitA 5120 .leaf .leaf)))))
theorem InwardFinite65to128Pass234 : InwardFinite65to128Tree234.checkFold InwardFinite65to128Box234=true := by decide +kernel
theorem InwardFinite65to128Cert234 : InwardFinite65to128Box234.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree234 InwardFinite65to128Pass234

def InwardFinite65to128Box236 : InwardFiniteBox := ⟨85,88,252201579132747776,576460752303423488,5504,7424⟩
def InwardFinite65to128Tree236 : InwardFiniteTree := (.splitQ 396316767208603648 (.splitQ 342273571680157696 (.splitA 6400 .leaf .leaf) (.splitA 6400 .leaf .leaf)) (.splitQ 486388759756013568 (.splitA 6400 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)) (.splitA 6400 (.splitN 86 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)) (.splitQ 540431955284459520 (.splitN 86 .leaf .leaf) (.splitN 86 .leaf .leaf)))))
theorem InwardFinite65to128Pass236 : InwardFinite65to128Tree236.checkFold InwardFinite65to128Box236=true := by decide +kernel
theorem InwardFinite65to128Cert236 : InwardFinite65to128Box236.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree236 InwardFinite65to128Pass236

def InwardFinite65to128Box238 : InwardFiniteBox := ⟨85,86,576460752303423488,828662331436171264,5504,7424⟩
def InwardFinite65to128Tree238 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 6400 (.splitN 85 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 6912 .leaf .leaf) (.splitN 85 .leaf .leaf))) (.splitQ 792633534417207296 (.splitA 6400 (.splitN 85 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 85 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf (.splitA 6912 .leaf .leaf)))) .skip))
theorem InwardFinite65to128Pass238 : InwardFinite65to128Tree238.checkFold InwardFinite65to128Box238=true := by decide +kernel
theorem InwardFinite65to128Cert238 : InwardFinite65to128Box238.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree238 InwardFinite65to128Pass238

def InwardFinite65to128Box239 : InwardFiniteBox := ⟨87,88,576460752303423488,828662331436171264,5504,7424⟩
def InwardFinite65to128Tree239 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 6400 (.splitQ 648518346341351424 (.splitA 5888 .leaf .leaf) .leaf) (.splitQ 648518346341351424 (.splitA 6912 .leaf .leaf) .leaf)) (.splitA 6400 (.splitQ 756604737398243328 (.splitN 87 .leaf .leaf) (.splitN 87 .leaf .leaf)) (.splitQ 756604737398243328 (.splitN 87 (.splitA 6912 .leaf .leaf) (.splitA 6912 .leaf .leaf)) (.splitN 87 .leaf .leaf))))
theorem InwardFinite65to128Pass239 : InwardFinite65to128Tree239.checkFold InwardFinite65to128Box239=true := by decide +kernel
theorem InwardFinite65to128Cert239 : InwardFinite65to128Box239.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree239 InwardFinite65to128Pass239

def InwardFinite65to128Box241 : InwardFiniteBox := ⟨85,88,252201579132747776,576460752303423488,7424,12032⟩
def InwardFinite65to128Tree241 : InwardFiniteTree := (.splitQ 396316767208603648 (.splitA 9216 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 342273571680157696 (.splitQ 306244774661193728 .leaf .leaf) .leaf)) (.splitA 9216 (.splitQ 486388759756013568 (.splitQ 450359962737049600 .leaf .leaf) (.splitA 8064 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf))) (.splitQ 486388759756013568 (.splitA 10496 .leaf .leaf) (.splitA 10496 (.splitQ 540431955284459520 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass241 : InwardFinite65to128Tree241.checkFold InwardFinite65to128Box241=true := by decide +kernel
theorem InwardFinite65to128Cert241 : InwardFinite65to128Box241.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree241 InwardFinite65to128Pass241

def InwardFinite65to128Box243 : InwardFiniteBox := ⟨85,88,576460752303423488,828662331436171264,7424,9216⟩
def InwardFinite65to128Tree243 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitN 86 (.splitQ 648518346341351424 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf))) (.splitN 86 (.splitQ 792633534417207296 (.splitA 8448 (.splitN 85 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) .leaf)) .skip) (.splitQ 756604737398243328 (.splitA 8064 (.splitN 87 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 8448 (.splitN 87 .leaf .leaf) (.splitN 87 .leaf .leaf)))))
theorem InwardFinite65to128Pass243 : InwardFinite65to128Tree243.checkFold InwardFinite65to128Box243=true := by decide +kernel
theorem InwardFinite65to128Cert243 : InwardFinite65to128Box243.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree243 InwardFinite65to128Pass243

def InwardFinite65to128Box244 : InwardFiniteBox := ⟨85,88,576460752303423488,828662331436171264,9216,12032⟩
def InwardFinite65to128Tree244 : InwardFiniteTree := (.splitQ 684547143360315392 (.splitA 10496 (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 86 .leaf .leaf)) (.splitQ 648518346341351424 (.splitQ 612489549322387456 .leaf .leaf) .leaf)) (.splitQ 756604737398243328 (.splitA 10496 (.splitN 86 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 86 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf))) (.splitN 86 (.splitQ 792633534417207296 (.splitA 10496 .leaf .leaf) .skip) (.splitA 10496 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)))))
theorem InwardFinite65to128Pass244 : InwardFinite65to128Tree244.checkFold InwardFinite65to128Box244=true := by decide +kernel
theorem InwardFinite65to128Cert244 : InwardFinite65to128Box244.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree244 InwardFinite65to128Pass244

def InwardFinite65to128Box245 : InwardFiniteBox := ⟨85,88,828662331436171264,1152921504606846976,1984,12032⟩
def InwardFinite65to128Tree245 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass245 : InwardFinite65to128Tree245.checkFold InwardFinite65to128Box245=true := by decide +kernel
theorem InwardFinite65to128Cert245 : InwardFinite65to128Box245.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree245 InwardFinite65to128Pass245

def InwardFinite65to128Box247 : InwardFiniteBox := ⟨89,96,16,1152921504606846976,0,51⟩
def InwardFinite65to128Tree247 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass247 : InwardFinite65to128Tree247.checkFold InwardFinite65to128Box247=true := by decide +kernel
theorem InwardFinite65to128Cert247 : InwardFinite65to128Box247.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree247 InwardFinite65to128Pass247

def InwardFinite65to128Box249 : InwardFiniteBox := ⟨89,96,16,1152921504606846976,51,200⟩
def InwardFinite65to128Tree249 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass249 : InwardFinite65to128Tree249.checkFold InwardFinite65to128Box249=true := by decide +kernel
theorem InwardFinite65to128Cert249 : InwardFinite65to128Box249.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree249 InwardFinite65to128Pass249

def InwardFinite65to128Box251 : InwardFiniteBox := ⟨89,96,16,1152921504606846976,200,528⟩
def InwardFinite65to128Tree251 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass251 : InwardFinite65to128Tree251.checkFold InwardFinite65to128Box251=true := by decide +kernel
theorem InwardFinite65to128Cert251 : InwardFinite65to128Box251.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree251 InwardFinite65to128Pass251

def InwardFinite65to128Box253 : InwardFiniteBox := ⟨89,96,16,262144,528,12032⟩
def InwardFinite65to128Tree253 : InwardFiniteTree := (.splitA 2560 .leaf .leaf)
theorem InwardFinite65to128Pass253 : InwardFinite65to128Tree253.checkFold InwardFinite65to128Box253=true := by decide +kernel
theorem InwardFinite65to128Cert253 : InwardFinite65to128Box253.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree253 InwardFinite65to128Pass253

end SharpKL
