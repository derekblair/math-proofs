import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box799 : InwardFiniteBox := ⟨225,228,486388759756013568,720575940379279360,816,2048⟩
def InwardFinite129to256Tree799 : InwardFiniteTree := (.splitA 1312 (.splitA 992 .leaf (.splitA 1120 .leaf .leaf)) (.splitA 1664 (.splitA 1472 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass799 : InwardFinite129to256Tree799.checkFold InwardFinite129to256Box799=true := by decide +kernel
theorem InwardFinite129to256Cert799 : InwardFinite129to256Box799.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree799 InwardFinite129to256Pass799

def InwardFinite129to256Box801 : InwardFiniteBox := ⟨225,228,720575940379279360,972777519512027136,816,2048⟩
def InwardFinite129to256Tree801 : InwardFiniteTree := (.splitA 1312 (.splitA 1120 (.splitA 1008 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitA 1664 (.splitA 1472 .leaf .leaf) (.splitA 1856 .leaf .leaf)))
theorem InwardFinite129to256Pass801 : InwardFinite129to256Tree801.checkFold InwardFinite129to256Box801=true := by decide +kernel
theorem InwardFinite129to256Cert801 : InwardFinite129to256Box801.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree801 InwardFinite129to256Pass801

def InwardFinite129to256Box803 : InwardFiniteBox := ⟨225,228,972777519512027136,2305843009213693952,816,992⟩
def InwardFinite129to256Tree803 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass803 : InwardFinite129to256Tree803.checkFold InwardFinite129to256Box803=true := by decide +kernel
theorem InwardFinite129to256Cert803 : InwardFinite129to256Box803.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree803 InwardFinite129to256Pass803

def InwardFinite129to256Box805 : InwardFiniteBox := ⟨225,228,972777519512027136,1152921504606846976,992,2048⟩
def InwardFinite129to256Tree805 : InwardFiniteTree := (.splitA 1504 (.splitA 1216 .leaf (.splitA 1344 .leaf .leaf)) (.splitA 1760 .leaf .leaf))
theorem InwardFinite129to256Pass805 : InwardFinite129to256Tree805.checkFold InwardFinite129to256Box805=true := by decide +kernel
theorem InwardFinite129to256Cert805 : InwardFinite129to256Box805.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree805 InwardFinite129to256Pass805

def InwardFinite129to256Box806 : InwardFiniteBox := ⟨225,228,1152921504606846976,2305843009213693952,992,2048⟩
def InwardFinite129to256Tree806 : InwardFiniteTree := (.splitN 226 (.splitQ 1441151880758558720 (.splitA 1504 (.splitA 1344 .leaf .leaf) (.splitA 1760 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitQ 2089670227099910144 (.splitA 1760 (.splitA 1536 (.splitN 225 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitQ 1729382256910270464 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf))) .skip)) (.splitQ 1441151880758558720 (.splitA 1504 (.splitA 1344 .leaf .leaf) (.splitA 1760 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitQ 2089670227099910144 (.splitA 1760 (.splitA 1536 (.splitN 227 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitQ 1729382256910270464 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf))) .skip)))
theorem InwardFinite129to256Pass806 : InwardFinite129to256Tree806.checkFold InwardFinite129to256Box806=true := by decide +kernel
theorem InwardFinite129to256Cert806 : InwardFinite129to256Box806.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree806 InwardFinite129to256Pass806

def InwardFinite129to256Box808 : InwardFiniteBox := ⟨229,232,486388759756013568,720575940379279360,816,2048⟩
def InwardFinite129to256Tree808 : InwardFiniteTree := (.splitA 1312 (.splitA 992 .leaf (.splitA 1120 .leaf .leaf)) (.splitA 1664 (.splitA 1472 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass808 : InwardFinite129to256Tree808.checkFold InwardFinite129to256Box808=true := by decide +kernel
theorem InwardFinite129to256Cert808 : InwardFinite129to256Box808.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree808 InwardFinite129to256Pass808

def InwardFinite129to256Box810 : InwardFiniteBox := ⟨229,232,720575940379279360,972777519512027136,816,2048⟩
def InwardFinite129to256Tree810 : InwardFiniteTree := (.splitA 1312 (.splitA 1120 (.splitA 1008 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitA 1664 (.splitA 1472 .leaf .leaf) (.splitA 1856 .leaf .leaf)))
theorem InwardFinite129to256Pass810 : InwardFinite129to256Tree810.checkFold InwardFinite129to256Box810=true := by decide +kernel
theorem InwardFinite129to256Cert810 : InwardFinite129to256Box810.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree810 InwardFinite129to256Pass810

def InwardFinite129to256Box812 : InwardFiniteBox := ⟨229,232,972777519512027136,2305843009213693952,816,992⟩
def InwardFinite129to256Tree812 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass812 : InwardFinite129to256Tree812.checkFold InwardFinite129to256Box812=true := by decide +kernel
theorem InwardFinite129to256Cert812 : InwardFinite129to256Box812.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree812 InwardFinite129to256Pass812

def InwardFinite129to256Box814 : InwardFiniteBox := ⟨229,232,972777519512027136,1152921504606846976,992,2048⟩
def InwardFinite129to256Tree814 : InwardFiniteTree := (.splitA 1504 (.splitA 1216 .leaf (.splitA 1344 .leaf .leaf)) (.splitA 1760 .leaf .leaf))
theorem InwardFinite129to256Pass814 : InwardFinite129to256Tree814.checkFold InwardFinite129to256Box814=true := by decide +kernel
theorem InwardFinite129to256Cert814 : InwardFinite129to256Box814.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree814 InwardFinite129to256Pass814

def InwardFinite129to256Box816 : InwardFiniteBox := ⟨229,230,1152921504606846976,2305843009213693952,992,2048⟩
def InwardFinite129to256Tree816 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitA 1504 (.splitA 1344 .leaf .leaf) (.splitA 1760 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitQ 2089670227099910144 (.splitA 1760 (.splitA 1536 (.splitQ 1585267068834414592 (.splitA 1376 .leaf .leaf) .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitQ 1729382256910270464 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass816 : InwardFinite129to256Tree816.checkFold InwardFinite129to256Box816=true := by decide +kernel
theorem InwardFinite129to256Cert816 : InwardFinite129to256Box816.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree816 InwardFinite129to256Pass816

def InwardFinite129to256Box817 : InwardFiniteBox := ⟨231,232,1152921504606846976,2305843009213693952,992,2048⟩
def InwardFinite129to256Tree817 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitA 1504 (.splitA 1344 .leaf .leaf) (.splitA 1760 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitA 1760 (.splitA 1152 .leaf (.splitQ 1657324662872342528 (.splitA 1440 .leaf .leaf) (.splitA 1600 .leaf (.splitQ 1945555039024054272 .leaf .leaf)))) (.splitQ 1873497444986126336 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .skip))))
theorem InwardFinite129to256Pass817 : InwardFinite129to256Tree817.checkFold InwardFinite129to256Box817=true := by decide +kernel
theorem InwardFinite129to256Cert817 : InwardFinite129to256Box817.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree817 InwardFinite129to256Pass817

def InwardFinite129to256Box819 : InwardFiniteBox := ⟨225,232,486388759756013568,1585267068834414592,2048,3072⟩
def InwardFinite129to256Tree819 : InwardFiniteTree := (.splitQ 1116892707587883008 (.splitQ 756604737398243328 (.splitA 2560 (.splitQ 648518346341351424 .leaf .leaf) .leaf) (.splitA 2560 (.splitQ 936748722493063168 .leaf (.splitA 2304 .leaf .leaf)) (.splitQ 936748722493063168 .leaf .leaf))) (.splitA 2560 (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 2304 (.splitN 228 .leaf .leaf) .leaf) (.splitN 228 (.splitA 2304 .leaf .leaf) (.splitA 2304 .leaf .leaf))) (.splitN 228 (.splitA 2304 .leaf .leaf) (.splitA 2304 .leaf .leaf))) (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 2816 .leaf .leaf) (.splitA 2816 .leaf .leaf)) (.splitN 228 (.splitA 2816 .leaf .leaf) (.splitA 2816 .leaf .leaf)))))
theorem InwardFinite129to256Pass819 : InwardFinite129to256Tree819.checkFold InwardFinite129to256Box819=true := by decide +kernel
theorem InwardFinite129to256Cert819 : InwardFinite129to256Box819.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree819 InwardFinite129to256Pass819

def InwardFinite129to256Box821 : InwardFiniteBox := ⟨225,228,1585267068834414592,2305843009213693952,2048,3072⟩
def InwardFinite129to256Tree821 : InwardFiniteTree := (.splitQ 2089670227099910144 (.splitA 2560 (.splitQ 1801439850948198400 (.splitA 2304 (.splitN 226 .leaf .leaf) (.splitN 226 .leaf .leaf)) (.splitN 226 (.splitA 2304 (.splitQ 1945555039024054272 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf)) (.splitA 2304 (.splitQ 1945555039024054272 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf)))) (.splitQ 1801439850948198400 (.splitA 2816 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitN 226 (.splitQ 1945555039024054272 (.splitA 2816 .leaf .leaf) (.splitA 2816 .leaf .leaf)) (.splitQ 1945555039024054272 (.splitA 2816 .leaf .leaf) (.splitA 2816 .leaf .leaf))))) .skip)
theorem InwardFinite129to256Pass821 : InwardFinite129to256Tree821.checkFold InwardFinite129to256Box821=true := by decide +kernel
theorem InwardFinite129to256Cert821 : InwardFinite129to256Box821.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree821 InwardFinite129to256Pass821

def InwardFinite129to256Box822 : InwardFiniteBox := ⟨229,232,1585267068834414592,2305843009213693952,2048,3072⟩
def InwardFinite129to256Tree822 : InwardFiniteTree := (.splitQ 1945555039024054272 (.splitA 2560 (.splitQ 1801439850948198400 (.splitA 2304 (.splitN 230 .leaf .leaf) (.splitN 230 .leaf .leaf)) (.splitA 2304 (.splitN 230 .leaf .leaf) (.splitN 230 .leaf .leaf))) (.splitQ 1801439850948198400 (.splitA 2816 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitA 2816 (.splitN 230 .leaf .leaf) (.splitN 230 .leaf .leaf)))) (.splitQ 2161727821137838080 (.splitA 2560 (.splitN 230 (.splitQ 2089670227099910144 (.splitA 2304 .leaf .leaf) .skip) (.splitA 2304 .leaf .leaf)) (.splitN 230 (.splitQ 2089670227099910144 (.splitA 2816 .leaf .leaf) .skip) (.splitA 2816 (.splitQ 2017612633061982208 .leaf .leaf) .leaf))) .skip))
theorem InwardFinite129to256Pass822 : InwardFinite129to256Tree822.checkFold InwardFinite129to256Box822=true := by decide +kernel
theorem InwardFinite129to256Cert822 : InwardFinite129to256Box822.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree822 InwardFinite129to256Pass822

def InwardFinite129to256Box824 : InwardFiniteBox := ⟨233,240,16,2305843009213693952,136,296⟩
def InwardFinite129to256Tree824 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass824 : InwardFinite129to256Tree824.checkFold InwardFinite129to256Box824=true := by decide +kernel
theorem InwardFinite129to256Cert824 : InwardFinite129to256Box824.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree824 InwardFinite129to256Pass824

def InwardFinite129to256Box826 : InwardFiniteBox := ⟨233,240,16,327680,296,3072⟩
def InwardFinite129to256Tree826 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass826 : InwardFinite129to256Tree826.checkFold InwardFinite129to256Box826=true := by decide +kernel
theorem InwardFinite129to256Cert826 : InwardFinite129to256Box826.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree826 InwardFinite129to256Pass826

def InwardFinite129to256Box828 : InwardFiniteBox := ⟨233,240,327680,520093696,296,3072⟩
def InwardFinite129to256Tree828 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass828 : InwardFinite129to256Tree828.checkFold InwardFinite129to256Box828=true := by decide +kernel
theorem InwardFinite129to256Cert828 : InwardFinite129to256Box828.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree828 InwardFinite129to256Pass828

def InwardFinite129to256Box830 : InwardFiniteBox := ⟨233,240,520093696,133143986176,296,3072⟩
def InwardFinite129to256Tree830 : InwardFiniteTree := (.splitA 928 .leaf .leaf)
theorem InwardFinite129to256Pass830 : InwardFinite129to256Tree830.checkFold InwardFinite129to256Box830=true := by decide +kernel
theorem InwardFinite129to256Cert830 : InwardFinite129to256Box830.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree830 InwardFinite129to256Pass830

end SharpKL
