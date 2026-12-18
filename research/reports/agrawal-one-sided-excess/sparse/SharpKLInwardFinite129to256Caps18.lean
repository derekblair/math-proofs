import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box653 : InwardFiniteBox := ⟨209,216,133143986176,2305843009213693952,296,504⟩
def InwardFinite129to256Tree653 : InwardFiniteTree := (.splitQ 34902897112121344 (.splitA 400 .leaf .leaf) (.splitN 212 .leaf .leaf))
theorem InwardFinite129to256Pass653 : InwardFinite129to256Tree653.checkFold InwardFinite129to256Box653=true := by decide +kernel
theorem InwardFinite129to256Cert653 : InwardFinite129to256Box653.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree653 InwardFinite129to256Pass653

def InwardFinite129to256Box655 : InwardFiniteBox := ⟨209,216,133143986176,34902897112121344,504,3072⟩
def InwardFinite129to256Tree655 : InwardFiniteTree := (.splitA 1248 (.splitA 816 (.splitQ 1618481116086272 .leaf .leaf) .leaf) (.splitA 1888 .leaf .leaf))
theorem InwardFinite129to256Pass655 : InwardFinite129to256Tree655.checkFold InwardFinite129to256Box655=true := by decide +kernel
theorem InwardFinite129to256Cert655 : InwardFinite129to256Box655.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree655 InwardFinite129to256Pass655

def InwardFinite129to256Box657 : InwardFiniteBox := ⟨209,216,34902897112121344,279223176896970752,504,3072⟩
def InwardFinite129to256Tree657 : InwardFiniteTree := (.splitA 1248 (.splitA 816 (.splitA 656 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 .leaf .leaf)) (.splitQ 171136785840078848 (.splitA 976 .leaf .leaf) (.splitA 976 .leaf .leaf))) (.splitA 1888 (.splitQ 171136785840078848 (.splitA 1568 .leaf .leaf) .leaf) (.splitQ 171136785840078848 (.splitA 2368 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass657 : InwardFinite129to256Tree657.checkFold InwardFinite129to256Box657=true := by decide +kernel
theorem InwardFinite129to256Cert657 : InwardFinite129to256Box657.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree657 InwardFinite129to256Pass657

def InwardFinite129to256Box659 : InwardFiniteBox := ⟨209,216,279223176896970752,2305843009213693952,504,816⟩
def InwardFinite129to256Tree659 : InwardFiniteTree := (.splitN 212 (.splitQ 1369094286720630784 (.splitN 210 .leaf (.splitQ 432345564227567616 .leaf .leaf)) .leaf) (.splitQ 1369094286720630784 (.splitQ 432345564227567616 (.splitA 656 .leaf .leaf) (.splitN 214 .leaf .leaf)) .leaf))
theorem InwardFinite129to256Pass659 : InwardFinite129to256Tree659.checkFold InwardFinite129to256Box659=true := by decide +kernel
theorem InwardFinite129to256Cert659 : InwardFinite129to256Box659.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree659 InwardFinite129to256Pass659

def InwardFinite129to256Box662 : InwardFiniteBox := ⟨209,216,279223176896970752,828662331436171264,816,1568⟩
def InwardFinite129to256Tree662 : InwardFiniteTree := (.splitA 1088 (.splitQ 486388759756013568 (.splitA 928 (.splitN 212 .leaf .leaf) (.splitN 212 .leaf .leaf)) (.splitN 212 (.splitA 992 (.splitQ 612489549322387456 .leaf .leaf) .leaf) (.splitA 992 (.splitQ 612489549322387456 .leaf .leaf) .leaf))) (.splitQ 612489549322387456 (.splitA 1312 (.splitQ 432345564227567616 .leaf (.splitN 212 .leaf .leaf)) (.splitQ 432345564227567616 .leaf (.splitQ 540431955284459520 .leaf .leaf))) (.splitA 1312 (.splitN 212 (.splitA 1184 .leaf .leaf) (.splitA 1184 .leaf .leaf)) (.splitN 212 (.splitA 1440 .leaf .leaf) (.splitA 1440 .leaf .leaf)))))
theorem InwardFinite129to256Pass662 : InwardFinite129to256Tree662.checkFold InwardFinite129to256Box662=true := by decide +kernel
theorem InwardFinite129to256Cert662 : InwardFinite129to256Box662.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree662 InwardFinite129to256Pass662

def InwardFinite129to256Box663 : InwardFiniteBox := ⟨209,216,279223176896970752,828662331436171264,1568,3072⟩
def InwardFinite129to256Tree663 : InwardFiniteTree := (.splitA 2048 (.splitQ 612489549322387456 (.splitQ 432345564227567616 .leaf (.splitA 1792 .leaf .leaf)) (.splitA 1792 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 .leaf .leaf))) (.splitQ 612489549322387456 (.splitQ 432345564227567616 (.splitA 2560 .leaf .leaf) (.splitA 2560 .leaf .leaf)) (.splitA 2560 (.splitA 2304 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass663 : InwardFinite129to256Tree663.checkFold InwardFinite129to256Box663=true := by decide +kernel
theorem InwardFinite129to256Cert663 : InwardFinite129to256Box663.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree663 InwardFinite129to256Pass663

def InwardFinite129to256Box666 : InwardFiniteBox := ⟨209,212,828662331436171264,2305843009213693952,816,1088⟩
def InwardFinite129to256Tree666 : InwardFiniteTree := (.splitN 210 .leaf .leaf)
theorem InwardFinite129to256Pass666 : InwardFinite129to256Tree666.checkFold InwardFinite129to256Box666=true := by decide +kernel
theorem InwardFinite129to256Cert666 : InwardFinite129to256Box666.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree666 InwardFinite129to256Pass666

def InwardFinite129to256Box669 : InwardFiniteBox := ⟨209,212,828662331436171264,1044835113549955072,1088,2304⟩
def InwardFinite129to256Tree669 : InwardFiniteTree := (.splitA 1632 (.splitA 1344 (.splitN 210 .leaf .leaf) (.splitA 1472 .leaf .leaf)) (.splitA 1888 (.splitQ 936748722493063168 .leaf .leaf) (.splitA 2112 .leaf .leaf)))
theorem InwardFinite129to256Pass669 : InwardFinite129to256Tree669.checkFold InwardFinite129to256Box669=true := by decide +kernel
theorem InwardFinite129to256Cert669 : InwardFinite129to256Box669.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree669 InwardFinite129to256Pass669

def InwardFinite129to256Box672 : InwardFiniteBox := ⟨209,212,1044835113549955072,1945555039024054272,1088,1888⟩
def InwardFinite129to256Tree672 : InwardFiniteTree := (.splitN 210 (.splitQ 1441151880758558720 (.splitA 1472 (.splitA 1280 .leaf .leaf) (.splitQ 1297036692682702848 (.splitA 1664 .leaf .leaf) .leaf)) (.splitA 1664 .leaf (.splitQ 1657324662872342528 .leaf .leaf))) (.splitQ 1441151880758558720 (.splitA 1472 (.splitA 1280 .leaf .leaf) (.splitQ 1297036692682702848 (.splitA 1664 .leaf .leaf) .leaf)) (.splitA 1664 (.splitN 211 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf))))
theorem InwardFinite129to256Pass672 : InwardFinite129to256Tree672.checkFold InwardFinite129to256Box672=true := by decide +kernel
theorem InwardFinite129to256Cert672 : InwardFinite129to256Box672.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree672 InwardFinite129to256Pass672

def InwardFinite129to256Box673 : InwardFiniteBox := ⟨209,212,1044835113549955072,1945555039024054272,1888,2304⟩
def InwardFinite129to256Tree673 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 2112 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 2112 (.splitN 210 .leaf .leaf) .leaf)) (.splitQ 1657324662872342528 (.splitN 210 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitN 210 (.splitA 2112 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf))))
theorem InwardFinite129to256Pass673 : InwardFinite129to256Tree673.checkFold InwardFinite129to256Box673=true := by decide +kernel
theorem InwardFinite129to256Cert673 : InwardFinite129to256Box673.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree673 InwardFinite129to256Pass673

def InwardFinite129to256Box674 : InwardFiniteBox := ⟨209,212,1945555039024054272,2305843009213693952,1088,2304⟩
def InwardFinite129to256Tree674 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass674 : InwardFinite129to256Tree674.checkFold InwardFinite129to256Box674=true := by decide +kernel
theorem InwardFinite129to256Cert674 : InwardFinite129to256Box674.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree674 InwardFinite129to256Pass674

def InwardFinite129to256Box676 : InwardFiniteBox := ⟨209,212,828662331436171264,1369094286720630784,2304,3072⟩
def InwardFinite129to256Tree676 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 2688 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitA 2688 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf)))
theorem InwardFinite129to256Pass676 : InwardFinite129to256Tree676.checkFold InwardFinite129to256Box676=true := by decide +kernel
theorem InwardFinite129to256Cert676 : InwardFinite129to256Box676.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree676 InwardFinite129to256Pass676

def InwardFinite129to256Box677 : InwardFiniteBox := ⟨209,212,1369094286720630784,2305843009213693952,2304,3072⟩
def InwardFinite129to256Tree677 : InwardFiniteTree := (.splitQ 2017612633061982208 (.splitQ 1657324662872342528 (.splitA 2688 (.splitQ 1513209474796486656 (.splitN 210 .leaf .leaf) (.splitN 210 .leaf .leaf)) (.splitQ 1513209474796486656 (.splitA 2880 .leaf .leaf) (.splitN 210 .leaf .leaf))) (.splitA 2688 (.splitN 210 (.splitQ 1801439850948198400 (.splitA 2496 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .skip)) (.splitQ 1801439850948198400 (.splitA 2496 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .skip))) (.splitQ 1801439850948198400 (.splitN 210 .leaf .leaf) (.splitQ 1945555039024054272 (.splitN 210 (.splitA 2880 .leaf .leaf) (.splitA 2880 .leaf .leaf)) .skip)))) .skip)
theorem InwardFinite129to256Pass677 : InwardFinite129to256Tree677.checkFold InwardFinite129to256Box677=true := by decide +kernel
theorem InwardFinite129to256Cert677 : InwardFinite129to256Box677.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree677 InwardFinite129to256Pass677

def InwardFinite129to256Box679 : InwardFiniteBox := ⟨213,216,828662331436171264,2305843009213693952,816,1088⟩
def InwardFinite129to256Tree679 : InwardFiniteTree := (.splitN 214 .leaf .leaf)
theorem InwardFinite129to256Pass679 : InwardFinite129to256Tree679.checkFold InwardFinite129to256Box679=true := by decide +kernel
theorem InwardFinite129to256Cert679 : InwardFinite129to256Box679.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree679 InwardFinite129to256Pass679

def InwardFinite129to256Box682 : InwardFiniteBox := ⟨213,216,828662331436171264,1044835113549955072,1088,2304⟩
def InwardFinite129to256Tree682 : InwardFiniteTree := (.splitA 1632 (.splitA 1344 (.splitN 214 .leaf .leaf) (.splitA 1472 .leaf .leaf)) (.splitA 1888 (.splitQ 936748722493063168 .leaf .leaf) (.splitA 2112 .leaf .leaf)))
theorem InwardFinite129to256Pass682 : InwardFinite129to256Tree682.checkFold InwardFinite129to256Box682=true := by decide +kernel
theorem InwardFinite129to256Cert682 : InwardFinite129to256Box682.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree682 InwardFinite129to256Pass682

def InwardFinite129to256Box684 : InwardFiniteBox := ⟨213,214,1044835113549955072,2305843009213693952,1088,2304⟩
def InwardFinite129to256Tree684 : InwardFiniteTree := (.splitQ 1945555039024054272 (.splitA 1888 (.splitQ 1441151880758558720 (.splitA 1472 (.splitA 1280 .leaf .leaf) (.splitQ 1297036692682702848 (.splitA 1664 .leaf .leaf) (.splitA 1664 .leaf .leaf))) (.splitA 1664 (.splitN 213 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf))) (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitQ 1657324662872342528 (.splitA 2112 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf)))) .skip)
theorem InwardFinite129to256Pass684 : InwardFinite129to256Tree684.checkFold InwardFinite129to256Box684=true := by decide +kernel
theorem InwardFinite129to256Cert684 : InwardFinite129to256Box684.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree684 InwardFinite129to256Pass684

def InwardFinite129to256Box685 : InwardFiniteBox := ⟨215,216,1044835113549955072,2305843009213693952,1088,2304⟩
def InwardFinite129to256Tree685 : InwardFiniteTree := (.splitQ 1224979098644774912 (.splitA 1632 (.splitA 1344 .leaf .leaf) (.splitA 1888 .leaf .leaf)) (.splitQ 2017612633061982208 (.splitA 1888 (.splitA 1664 (.splitQ 1369094286720630784 (.splitA 1376 .leaf .leaf) (.splitQ 1513209474796486656 (.splitA 1376 .leaf .leaf) .leaf)) (.splitQ 1585267068834414592 (.splitQ 1369094286720630784 .leaf .leaf) .leaf)) (.splitQ 1585267068834414592 (.splitQ 1441151880758558720 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf)))) .skip))
theorem InwardFinite129to256Pass685 : InwardFinite129to256Tree685.checkFold InwardFinite129to256Box685=true := by decide +kernel
theorem InwardFinite129to256Cert685 : InwardFinite129to256Box685.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree685 InwardFinite129to256Pass685

def InwardFinite129to256Box686 : InwardFiniteBox := ⟨213,216,828662331436171264,2305843009213693952,2304,3072⟩
def InwardFinite129to256Tree686 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitQ 1152921504606846976 (.splitA 2688 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitA 2688 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitQ 2017612633061982208 (.splitQ 1657324662872342528 (.splitA 2688 (.splitQ 1513209474796486656 (.splitA 2496 .leaf .leaf) (.splitN 214 .leaf .leaf)) (.splitQ 1513209474796486656 .leaf (.splitN 214 .leaf .leaf))) (.splitA 2688 (.splitN 214 (.splitQ 1801439850948198400 (.splitA 2496 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .skip)) (.splitQ 1801439850948198400 .leaf (.splitA 2496 .leaf .leaf))) (.splitQ 1873497444986126336 (.splitN 214 (.splitQ 1801439850948198400 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf)) (.splitN 214 .leaf .leaf)))) .skip))
theorem InwardFinite129to256Pass686 : InwardFinite129to256Tree686.checkFold InwardFinite129to256Box686=true := by decide +kernel
theorem InwardFinite129to256Cert686 : InwardFinite129to256Box686.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree686 InwardFinite129to256Pass686

end SharpKL
