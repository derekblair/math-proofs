import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box775 : InwardFiniteBox := ⟨257,384,1062849512059437056,1233986297899515904,39936,131072⟩
def InwardFinite257to384Tree775 : InwardFiniteTree := (.splitA 71680 (.splitQ 1143914305352105984 (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 1098878309078401024 .leaf .leaf)) (.splitA 54272 (.splitQ 1188950301625810944 .leaf .leaf) (.splitQ 1188950301625810944 .leaf .leaf))) (.splitQ 1143914305352105984 (.splitA 100352 (.splitQ 1098878309078401024 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 1098878309078401024 .leaf (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 1188950301625810944 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 1188950301625810944 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite257to384Pass775 : InwardFinite257to384Tree775.checkFold InwardFinite257to384Box775=true := by decide +kernel
theorem InwardFinite257to384Cert775 : InwardFinite257to384Box775.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree775 InwardFinite257to384Pass775

def InwardFinite257to384Box776 : InwardFiniteBox := ⟨257,384,1233986297899515904,1405123083739594752,39936,131072⟩
def InwardFinite257to384Tree776 : InwardFiniteTree := (.splitA 71680 (.splitA 54272 (.splitQ 1315051091192184832 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitQ 1360087087465889792 .leaf .leaf) (.splitQ 1360087087465889792 .leaf .leaf))) (.splitQ 1315051091192184832 (.splitQ 1270015094918479872 .leaf .leaf) (.splitQ 1360087087465889792 .leaf (.splitA 61440 .leaf .leaf)))) (.splitQ 1315051091192184832 (.splitA 100352 (.splitA 86016 (.splitQ 1270015094918479872 .leaf .leaf) (.splitQ 1270015094918479872 .leaf .leaf)) (.splitQ 1270015094918479872 .leaf (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 1360087087465889792 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 1360087087465889792 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite257to384Pass776 : InwardFinite257to384Tree776.checkFold InwardFinite257to384Box776=true := by decide +kernel
theorem InwardFinite257to384Cert776 : InwardFinite257to384Box776.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree776 InwardFinite257to384Pass776

def InwardFinite257to384Box779 : InwardFiniteBox := ⟨257,384,1405123083739594752,1747396655419752448,39936,71680⟩
def InwardFinite257to384Tree779 : InwardFiniteTree := (.splitQ 1576259869579673600 (.splitA 54272 (.splitQ 1486187877032263680 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitQ 1531223873305968640 .leaf .leaf) (.splitQ 1531223873305968640 .leaf .leaf))) (.splitQ 1486187877032263680 (.splitQ 1441151880758558720 .leaf (.splitA 61440 .leaf .leaf)) (.splitQ 1531223873305968640 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)))) (.splitA 54272 (.splitQ 1657324662872342528 (.splitA 47104 (.splitQ 1612288666598637568 .leaf .leaf) (.splitQ 1612288666598637568 .leaf .leaf)) (.splitA 47104 (.splitQ 1702360659146047488 .leaf .leaf) (.splitQ 1702360659146047488 .leaf .leaf))) (.splitQ 1657324662872342528 (.splitQ 1612288666598637568 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)) (.splitQ 1702360659146047488 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)))))
theorem InwardFinite257to384Pass779 : InwardFinite257to384Tree779.checkFold InwardFinite257to384Box779=true := by decide +kernel
theorem InwardFinite257to384Cert779 : InwardFinite257to384Box779.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree779 InwardFinite257to384Pass779

def InwardFinite257to384Box780 : InwardFiniteBox := ⟨257,384,1405123083739594752,1747396655419752448,71680,131072⟩
def InwardFinite257to384Tree780 : InwardFiniteTree := (.splitQ 1576259869579673600 (.splitQ 1486187877032263680 (.splitA 100352 (.splitA 86016 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 1531223873305968640 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 1531223873305968640 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))) (.splitQ 1657324662872342528 (.splitA 100352 (.splitA 86016 (.splitQ 1612288666598637568 .leaf .leaf) (.splitQ 1612288666598637568 .leaf .leaf)) (.splitQ 1612288666598637568 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 1702360659146047488 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 1702360659146047488 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite257to384Pass780 : InwardFinite257to384Tree780.checkFold InwardFinite257to384Box780=true := by decide +kernel
theorem InwardFinite257to384Cert780 : InwardFinite257to384Box780.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree780 InwardFinite257to384Pass780

def InwardFinite257to384Box783 : InwardFiniteBox := ⟨257,384,1747396655419752448,1918533441259831296,39936,71680⟩
def InwardFinite257to384Tree783 : InwardFiniteTree := (.splitA 54272 (.splitQ 1828461448712421376 (.splitA 47104 (.splitQ 1783425452438716416 .leaf .leaf) (.splitQ 1783425452438716416 .leaf .leaf)) (.splitA 47104 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf))) (.splitQ 1828461448712421376 (.splitA 61440 (.splitQ 1783425452438716416 .leaf .leaf) (.splitQ 1783425452438716416 .leaf .leaf)) (.splitQ 1873497444986126336 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf))))
theorem InwardFinite257to384Pass783 : InwardFinite257to384Tree783.checkFold InwardFinite257to384Box783=true := by decide +kernel
theorem InwardFinite257to384Cert783 : InwardFinite257to384Box783.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree783 InwardFinite257to384Pass783

def InwardFinite257to384Box784 : InwardFiniteBox := ⟨257,384,1918533441259831296,2089670227099910144,39936,71680⟩
def InwardFinite257to384Tree784 : InwardFiniteTree := (.splitA 54272 (.splitQ 1999598234552500224 (.splitA 47104 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)) (.splitA 47104 (.splitN 288 .leaf (.splitQ 2044634230826205184 .leaf .leaf)) (.splitQ 2044634230826205184 .leaf .leaf))) (.splitQ 1999598234552500224 (.splitA 61440 (.splitQ 1954562238278795264 .leaf .leaf) (.splitQ 1954562238278795264 .leaf .leaf)) (.splitQ 2044634230826205184 (.splitA 61440 .leaf (.splitN 288 .leaf .leaf)) (.splitA 61440 .leaf (.splitN 288 .leaf .leaf)))))
theorem InwardFinite257to384Pass784 : InwardFinite257to384Tree784.checkFold InwardFinite257to384Box784=true := by decide +kernel
theorem InwardFinite257to384Cert784 : InwardFinite257to384Box784.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree784 InwardFinite257to384Pass784

end SharpKL
