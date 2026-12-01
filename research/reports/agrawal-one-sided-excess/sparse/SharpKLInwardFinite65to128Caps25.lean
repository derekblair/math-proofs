import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box902 : InwardFiniteBox := ⟨93,128,864691128455135232,936748722493063168,39936,71680⟩
def InwardFinite65to128Tree902 : InwardFiniteTree := (.splitA 54272 (.splitN 101 (.splitN 95 .skip (.splitQ 900719925474099200 (.splitA 47104 .leaf .leaf) (.splitN 99 .skip .leaf))) (.splitA 47104 (.splitQ 900719925474099200 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)) (.splitQ 900719925474099200 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)))) (.splitN 101 (.splitN 95 .skip (.splitQ 900719925474099200 (.splitA 61440 .leaf .leaf) (.splitN 99 .skip .leaf))) (.splitQ 900719925474099200 (.splitA 61440 .leaf (.splitN 115 .leaf .leaf)) (.splitA 61440 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)))))
theorem InwardFinite65to128Pass902 : InwardFinite65to128Tree902.checkFold InwardFinite65to128Box902=true := by decide +kernel
theorem InwardFinite65to128Cert902 : InwardFinite65to128Box902.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree902 InwardFinite65to128Pass902

def InwardFinite65to128Box905 : InwardFiniteBox := ⟨93,128,756604737398243328,864691128455135232,71680,100352⟩
def InwardFinite65to128Tree905 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitA 86016 (.splitN 101 .leaf (.splitA 77824 .leaf .leaf)) (.splitN 101 .leaf .leaf)) (.splitA 86016 (.splitN 101 .leaf (.splitN 115 .leaf .leaf)) (.splitN 101 .leaf (.splitN 115 .leaf .leaf)))) (.splitA 86016 (.splitN 101 .leaf (.splitN 115 .leaf .leaf)) (.splitN 101 .leaf (.splitN 115 .leaf .leaf))))
theorem InwardFinite65to128Pass905 : InwardFinite65to128Tree905.checkFold InwardFinite65to128Box905=true := by decide +kernel
theorem InwardFinite65to128Cert905 : InwardFinite65to128Box905.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree905 InwardFinite65to128Pass905

def InwardFinite65to128Box906 : InwardFiniteBox := ⟨93,128,756604737398243328,864691128455135232,100352,131072⟩
def InwardFinite65to128Tree906 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitA 114688 (.splitN 101 .leaf .leaf) (.splitN 101 .leaf .leaf)) (.splitA 114688 (.splitN 101 .leaf (.splitN 115 .leaf .leaf)) (.splitN 101 .leaf (.splitN 115 .leaf .leaf)))) (.splitN 101 (.splitA 114688 .leaf .leaf) (.splitA 114688 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf))))
theorem InwardFinite65to128Pass906 : InwardFinite65to128Tree906.checkFold InwardFinite65to128Box906=true := by decide +kernel
theorem InwardFinite65to128Cert906 : InwardFinite65to128Box906.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree906 InwardFinite65to128Pass906

def InwardFinite65to128Box907 : InwardFiniteBox := ⟨93,128,864691128455135232,936748722493063168,71680,131072⟩
def InwardFinite65to128Tree907 : InwardFiniteTree := (.splitA 100352 (.splitQ 900719925474099200 (.splitN 101 (.splitN 95 .skip (.splitA 86016 .leaf .leaf)) (.splitA 86016 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf))) (.splitN 101 (.splitN 99 .skip (.splitA 86016 .leaf .leaf)) (.splitA 86016 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)))) (.splitQ 900719925474099200 (.splitN 101 (.splitN 95 .skip (.splitA 114688 .leaf .leaf)) (.splitA 114688 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf))) (.splitN 101 (.splitN 99 .skip .leaf) (.splitA 114688 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)))))
theorem InwardFinite65to128Pass907 : InwardFinite65to128Tree907.checkFold InwardFinite65to128Box907=true := by decide +kernel
theorem InwardFinite65to128Cert907 : InwardFinite65to128Box907.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree907 InwardFinite65to128Pass907

def InwardFinite65to128Box909 : InwardFiniteBox := ⟨93,101,936748722493063168,1152921504606846976,39936,131072⟩
def InwardFinite65to128Tree909 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass909 : InwardFinite65to128Tree909.checkFold InwardFinite65to128Box909=true := by decide +kernel
theorem InwardFinite65to128Cert909 : InwardFinite65to128Box909.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree909 InwardFinite65to128Pass909

def InwardFinite65to128Box912 : InwardFiniteBox := ⟨102,128,936748722493063168,1044835113549955072,39936,71680⟩
def InwardFinite65to128Tree912 : InwardFiniteTree := (.splitA 54272 (.splitQ 1008806316530991104 (.splitA 47104 (.splitN 108 (.splitN 103 .skip (.splitQ 972777519512027136 .leaf .leaf)) (.splitQ 972777519512027136 .leaf .leaf)) (.splitQ 972777519512027136 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf))) (.splitN 108 .skip (.splitA 47104 (.splitN 118 .leaf .leaf) .leaf))) (.splitQ 1008806316530991104 (.splitQ 972777519512027136 (.splitA 61440 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)) (.splitN 115 (.splitN 105 .skip (.splitA 61440 .leaf .leaf)) (.splitA 61440 .leaf .leaf))) (.splitN 108 .skip (.splitA 61440 .leaf (.splitN 118 .leaf .leaf)))))
theorem InwardFinite65to128Pass912 : InwardFinite65to128Tree912.checkFold InwardFinite65to128Box912=true := by decide +kernel
theorem InwardFinite65to128Cert912 : InwardFinite65to128Box912.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree912 InwardFinite65to128Pass912

def InwardFinite65to128Box913 : InwardFiniteBox := ⟨102,128,1044835113549955072,1152921504606846976,39936,71680⟩
def InwardFinite65to128Tree913 : InwardFiniteTree := (.splitN 115 .skip (.splitA 54272 (.splitQ 1116892707587883008 (.splitA 47104 (.splitQ 1080863910568919040 .leaf .leaf) (.splitQ 1080863910568919040 .leaf .leaf)) (.splitN 122 .skip .leaf)) (.splitQ 1116892707587883008 (.splitQ 1080863910568919040 (.splitA 61440 .leaf .leaf) (.splitN 119 .skip .leaf)) (.splitN 122 .skip .leaf))))
theorem InwardFinite65to128Pass913 : InwardFinite65to128Tree913.checkFold InwardFinite65to128Box913=true := by decide +kernel
theorem InwardFinite65to128Cert913 : InwardFinite65to128Box913.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree913 InwardFinite65to128Pass913

def InwardFinite65to128Box915 : InwardFiniteBox := ⟨102,128,936748722493063168,1044835113549955072,71680,131072⟩
def InwardFinite65to128Tree915 : InwardFiniteTree := (.splitA 100352 (.splitQ 1008806316530991104 (.splitQ 972777519512027136 (.splitA 86016 (.splitN 115 (.splitA 77824 .leaf .leaf) .leaf) (.splitN 115 .leaf .leaf)) (.splitA 86016 (.splitN 115 (.splitN 105 .skip .leaf) .leaf) (.splitN 115 (.splitN 105 .skip .leaf) .leaf))) (.splitN 108 .skip (.splitA 86016 (.splitN 118 .leaf .leaf) (.splitN 118 .leaf .leaf)))) (.splitQ 1008806316530991104 (.splitQ 972777519512027136 (.splitA 114688 (.splitN 115 .leaf .leaf) (.splitN 115 .leaf .leaf)) (.splitA 114688 (.splitN 115 .leaf .leaf) (.splitN 115 (.splitN 105 .skip .leaf) .leaf))) (.splitN 108 .skip (.splitA 114688 (.splitN 118 .leaf .leaf) (.splitN 118 .leaf .leaf)))))
theorem InwardFinite65to128Pass915 : InwardFinite65to128Tree915.checkFold InwardFinite65to128Box915=true := by decide +kernel
theorem InwardFinite65to128Cert915 : InwardFinite65to128Box915.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree915 InwardFinite65to128Pass915

def InwardFinite65to128Box916 : InwardFiniteBox := ⟨102,128,1044835113549955072,1152921504606846976,71680,131072⟩
def InwardFinite65to128Tree916 : InwardFiniteTree := (.splitN 115 .skip (.splitA 100352 (.splitQ 1116892707587883008 (.splitQ 1080863910568919040 (.splitA 86016 .leaf .leaf) (.splitN 119 .skip (.splitA 86016 .leaf .leaf))) (.splitN 122 .skip (.splitA 86016 .leaf .leaf))) (.splitQ 1116892707587883008 (.splitQ 1080863910568919040 (.splitA 114688 .leaf .leaf) (.splitN 119 .skip (.splitA 114688 .leaf .leaf))) (.splitN 122 .skip .leaf))))
theorem InwardFinite65to128Pass916 : InwardFinite65to128Tree916.checkFold InwardFinite65to128Box916=true := by decide +kernel
theorem InwardFinite65to128Cert916 : InwardFinite65to128Box916.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree916 InwardFinite65to128Pass916

end SharpKL
