import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box401 : InwardFiniteBox := ⟨97,104,540431955284459520,828662331436171264,8448,12032⟩
def InwardFinite65to128Tree401 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitQ 648518346341351424 (.splitA 10240 (.splitQ 612489549322387456 (.splitA 9216 .leaf .leaf) .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 10240 (.splitN 100 (.splitA 9216 .leaf .leaf) .leaf) (.splitN 100 .leaf .leaf))) (.splitA 10240 (.splitN 100 (.splitQ 792633534417207296 (.splitA 9216 (.splitN 98 .leaf .leaf) .leaf) (.splitA 9216 .leaf .leaf)) (.splitA 9216 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf))) (.splitN 100 (.splitQ 792633534417207296 (.splitA 11008 .leaf .leaf) .leaf) (.splitQ 792633534417207296 .leaf .leaf))))
theorem InwardFinite65to128Pass401 : InwardFinite65to128Tree401.checkFold InwardFinite65to128Box401=true := by decide +kernel
theorem InwardFinite65to128Cert401 : InwardFinite65to128Box401.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree401 InwardFinite65to128Pass401

def InwardFinite65to128Box403 : InwardFiniteBox := ⟨97,104,828662331436171264,972777519512027136,6656,8448⟩
def InwardFinite65to128Tree403 : InwardFiniteTree := (.splitN 100 (.splitQ 936748722493063168 (.splitN 98 (.splitQ 900719925474099200 (.splitA 7424 (.splitN 97 .leaf .leaf) (.splitN 97 .leaf .leaf)) .skip) (.splitA 7424 (.splitN 99 (.splitQ 900719925474099200 .leaf .skip) (.splitQ 864691128455135232 .leaf .leaf)) (.splitQ 900719925474099200 (.splitQ 864691128455135232 .leaf .leaf) .leaf))) .skip) (.splitN 102 (.splitQ 936748722493063168 (.splitA 7424 (.splitQ 900719925474099200 (.splitN 101 .leaf .leaf) .leaf) (.splitQ 900719925474099200 (.splitQ 864691128455135232 .leaf .leaf) .leaf)) .skip) (.splitQ 900719925474099200 (.splitA 7424 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf)) (.splitA 7424 (.splitN 103 .leaf .leaf) (.splitN 103 .leaf .leaf)))))
theorem InwardFinite65to128Pass403 : InwardFinite65to128Tree403.checkFold InwardFinite65to128Box403=true := by decide +kernel
theorem InwardFinite65to128Cert403 : InwardFinite65to128Box403.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree403 InwardFinite65to128Pass403

def InwardFinite65to128Box404 : InwardFiniteBox := ⟨97,104,828662331436171264,972777519512027136,8448,12032⟩
def InwardFinite65to128Tree404 : InwardFiniteTree := (.splitN 100 (.splitQ 936748722493063168 (.splitA 10240 (.splitN 98 (.splitQ 900719925474099200 (.splitA 9216 .leaf .leaf) .skip) (.splitA 9216 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf))) (.splitQ 900719925474099200 (.splitN 98 (.splitA 11008 .leaf .leaf) (.splitA 11008 .leaf .leaf)) (.splitN 99 .skip .leaf))) .skip) (.splitA 10240 (.splitQ 900719925474099200 (.splitA 9216 (.splitN 102 .leaf .leaf) (.splitN 102 .leaf .leaf)) (.splitN 102 (.splitQ 936748722493063168 (.splitA 9216 .leaf .leaf) .skip) (.splitA 9216 .leaf .leaf))) (.splitQ 900719925474099200 (.splitA 11008 .leaf .leaf) (.splitN 102 (.splitQ 936748722493063168 .leaf .skip) (.splitA 11008 .leaf .leaf)))))
theorem InwardFinite65to128Pass404 : InwardFinite65to128Tree404.checkFold InwardFinite65to128Box404=true := by decide +kernel
theorem InwardFinite65to128Cert404 : InwardFinite65to128Box404.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree404 InwardFinite65to128Pass404

def InwardFinite65to128Box405 : InwardFiniteBox := ⟨97,104,972777519512027136,1152921504606846976,6656,12032⟩
def InwardFinite65to128Tree405 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass405 : InwardFinite65to128Tree405.checkFold InwardFinite65to128Box405=true := by decide +kernel
theorem InwardFinite65to128Cert405 : InwardFinite65to128Box405.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree405 InwardFinite65to128Pass405

def InwardFinite65to128Box407 : InwardFiniteBox := ⟨105,112,16,1152921504606846976,51,200⟩
def InwardFinite65to128Tree407 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass407 : InwardFinite65to128Tree407.checkFold InwardFinite65to128Box407=true := by decide +kernel
theorem InwardFinite65to128Cert407 : InwardFinite65to128Box407.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree407 InwardFinite65to128Pass407

def InwardFinite65to128Box409 : InwardFiniteBox := ⟨105,112,16,1152921504606846976,200,528⟩
def InwardFinite65to128Tree409 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass409 : InwardFinite65to128Tree409.checkFold InwardFinite65to128Box409=true := by decide +kernel
theorem InwardFinite65to128Cert409 : InwardFinite65to128Box409.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree409 InwardFinite65to128Pass409

def InwardFinite65to128Box412 : InwardFiniteBox := ⟨105,112,16,262144,528,5504⟩
def InwardFinite65to128Tree412 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass412 : InwardFinite65to128Tree412.checkFold InwardFinite65to128Box412=true := by decide +kernel
theorem InwardFinite65to128Cert412 : InwardFinite65to128Box412.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree412 InwardFinite65to128Pass412

def InwardFinite65to128Box414 : InwardFiniteBox := ⟨105,112,262144,402653184,528,5504⟩
def InwardFinite65to128Tree414 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass414 : InwardFinite65to128Tree414.checkFold InwardFinite65to128Box414=true := by decide +kernel
theorem InwardFinite65to128Cert414 : InwardFinite65to128Box414.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree414 InwardFinite65to128Pass414

def InwardFinite65to128Box416 : InwardFiniteBox := ⟨105,112,402653184,94489280512,528,5504⟩
def InwardFinite65to128Tree416 : InwardFiniteTree := (.splitA 1728 .leaf .leaf)
theorem InwardFinite65to128Pass416 : InwardFinite65to128Tree416.checkFold InwardFinite65to128Box416=true := by decide +kernel
theorem InwardFinite65to128Cert416 : InwardFinite65to128Box416.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree416 InwardFinite65to128Pass416

def InwardFinite65to128Box418 : InwardFiniteBox := ⟨105,112,94489280512,1152921504606846976,528,944⟩
def InwardFinite65to128Tree418 : InwardFiniteTree := (.splitQ 5497558138880 .leaf (.splitQ 2533274790395904 .leaf (.splitN 108 (.splitQ 11821949021847552 .leaf .leaf) (.splitQ 11821949021847552 .leaf .leaf))))
theorem InwardFinite65to128Pass418 : InwardFinite65to128Tree418.checkFold InwardFinite65to128Box418=true := by decide +kernel
theorem InwardFinite65to128Cert418 : InwardFinite65to128Box418.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree418 InwardFinite65to128Pass418

def InwardFinite65to128Box420 : InwardFiniteBox := ⟨105,112,94489280512,19140298416324608,944,5504⟩
def InwardFinite65to128Tree420 : InwardFiniteTree := (.splitA 2240 (.splitA 1504 (.splitA 1184 .leaf .leaf) .leaf) (.splitA 3520 .leaf .leaf))
theorem InwardFinite65to128Pass420 : InwardFinite65to128Tree420.checkFold InwardFinite65to128Box420=true := by decide +kernel
theorem InwardFinite65to128Cert420 : InwardFinite65to128Box420.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree420 InwardFinite65to128Pass420

def InwardFinite65to128Box423 : InwardFiniteBox := ⟨105,108,19140298416324608,1152921504606846976,944,1504⟩
def InwardFinite65to128Tree423 : InwardFiniteTree := (.splitQ 144115188075855872 (.splitA 1184 .leaf (.splitQ 90071992547409920 .leaf .leaf)) (.splitN 106 .leaf .leaf))
theorem InwardFinite65to128Pass423 : InwardFinite65to128Tree423.checkFold InwardFinite65to128Box423=true := by decide +kernel
theorem InwardFinite65to128Cert423 : InwardFinite65to128Box423.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree423 InwardFinite65to128Pass423

def InwardFinite65to128Box425 : InwardFiniteBox := ⟨105,108,19140298416324608,144115188075855872,1504,5504⟩
def InwardFinite65to128Tree425 : InwardFiniteTree := (.splitA 2880 (.splitA 1984 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 (.splitA 2368 .leaf .leaf) .leaf)) (.splitA 3840 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 .leaf .leaf)))
theorem InwardFinite65to128Pass425 : InwardFinite65to128Tree425.checkFold InwardFinite65to128Box425=true := by decide +kernel
theorem InwardFinite65to128Cert425 : InwardFinite65to128Box425.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree425 InwardFinite65to128Pass425

def InwardFinite65to128Box427 : InwardFiniteBox := ⟨105,108,144115188075855872,252201579132747776,1504,5504⟩
def InwardFinite65to128Tree427 : InwardFiniteTree := (.splitA 2880 (.splitA 1984 (.splitA 1728 .leaf .leaf) (.splitA 2368 .leaf .leaf)) (.splitA 3840 (.splitA 3328 .leaf .leaf) (.splitA 4480 .leaf .leaf)))
theorem InwardFinite65to128Pass427 : InwardFinite65to128Tree427.checkFold InwardFinite65to128Box427=true := by decide +kernel
theorem InwardFinite65to128Cert427 : InwardFinite65to128Box427.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree427 InwardFinite65to128Pass427

def InwardFinite65to128Box429 : InwardFiniteBox := ⟨105,108,252201579132747776,1152921504606846976,1504,1984⟩
def InwardFinite65to128Tree429 : InwardFiniteTree := (.splitQ 378302368699121664 (.splitN 106 .leaf .leaf) (.splitN 106 .leaf .leaf))
theorem InwardFinite65to128Pass429 : InwardFinite65to128Tree429.checkFold InwardFinite65to128Box429=true := by decide +kernel
theorem InwardFinite65to128Cert429 : InwardFinite65to128Box429.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree429 InwardFinite65to128Pass429

def InwardFinite65to128Box432 : InwardFiniteBox := ⟨105,108,252201579132747776,540431955284459520,1984,3328⟩
def InwardFinite65to128Tree432 : InwardFiniteTree := (.splitA 2624 (.splitQ 378302368699121664 (.splitA 2240 (.splitN 106 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitN 106 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf))) (.splitQ 378302368699121664 (.splitA 2944 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitN 106 (.splitQ 450359962737049600 .leaf (.splitA 2944 .leaf .leaf)) (.splitA 2944 (.splitQ 450359962737049600 .leaf .leaf) (.splitQ 450359962737049600 .leaf .leaf)))))
theorem InwardFinite65to128Pass432 : InwardFinite65to128Tree432.checkFold InwardFinite65to128Box432=true := by decide +kernel
theorem InwardFinite65to128Cert432 : InwardFinite65to128Box432.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree432 InwardFinite65to128Pass432

def InwardFinite65to128Box433 : InwardFiniteBox := ⟨105,108,252201579132747776,540431955284459520,3328,5504⟩
def InwardFinite65to128Tree433 : InwardFiniteTree := (.splitA 4032 (.splitQ 378302368699121664 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 486388759756013568 (.splitA 3648 .leaf .leaf) (.splitA 3648 .leaf .leaf))) (.splitQ 378302368699121664 (.splitA 4736 .leaf .leaf) (.splitA 4736 (.splitQ 486388759756013568 (.splitQ 432345564227567616 .leaf .leaf) .leaf) (.splitQ 486388759756013568 .leaf .leaf))))
theorem InwardFinite65to128Pass433 : InwardFinite65to128Tree433.checkFold InwardFinite65to128Box433=true := by decide +kernel
theorem InwardFinite65to128Cert433 : InwardFinite65to128Box433.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree433 InwardFinite65to128Pass433

def InwardFinite65to128Box437 : InwardFiniteBox := ⟨105,106,540431955284459520,972777519512027136,1984,4032⟩
def InwardFinite65to128Tree437 : InwardFiniteTree := (.splitA 3456 (.splitQ 612489549322387456 (.splitA 2688 .leaf (.splitA 3072 .leaf .leaf)) (.splitN 105 (.splitA 2304 .leaf (.splitQ 684547143360315392 (.splitA 2880 .leaf .leaf) (.splitQ 756604737398243328 .leaf .leaf))) (.splitA 2304 .leaf (.splitQ 684547143360315392 (.splitA 2880 .leaf .leaf) (.splitQ 756604737398243328 .leaf .leaf))))) (.splitQ 720575940379279360 (.splitQ 648518346341351424 (.splitA 3712 .leaf .leaf) .leaf) (.splitQ 828662331436171264 (.splitN 105 .leaf .leaf) (.splitN 105 .leaf .leaf))))
theorem InwardFinite65to128Pass437 : InwardFinite65to128Tree437.checkFold InwardFinite65to128Box437=true := by decide +kernel
theorem InwardFinite65to128Cert437 : InwardFinite65to128Box437.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree437 InwardFinite65to128Pass437

end SharpKL
