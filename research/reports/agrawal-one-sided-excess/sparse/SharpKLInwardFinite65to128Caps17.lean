import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box614 : InwardFiniteBox := ⟨125,128,540431955284459520,1152921504606846976,3072,4032⟩
def InwardFinite65to128Tree614 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitQ 720575940379279360 (.splitA 3520 (.splitQ 648518346341351424 (.splitN 126 .leaf .leaf) (.splitN 126 .leaf .leaf)) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 3520 (.splitN 126 .leaf .leaf) (.splitN 126 .leaf .leaf))) (.splitN 126 (.splitQ 972777519512027136 (.splitA 3520 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitA 3520 (.splitN 125 .leaf .leaf) (.splitQ 1044835113549955072 .leaf (.splitN 125 .leaf .leaf)))) (.splitQ 972777519512027136 (.splitA 3520 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) (.splitA 3520 (.splitN 127 .leaf .leaf) (.splitQ 1044835113549955072 .leaf (.splitN 127 .leaf .leaf))))))
theorem InwardFinite65to128Pass614 : InwardFinite65to128Tree614.checkFold InwardFinite65to128Box614=true := by decide +kernel
theorem InwardFinite65to128Cert614 : InwardFinite65to128Box614.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree614 InwardFinite65to128Pass614

def InwardFinite65to128Box617 : InwardFiniteBox := ⟨121,128,16,262144,4032,7040⟩
def InwardFinite65to128Tree617 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass617 : InwardFinite65to128Tree617.checkFold InwardFinite65to128Box617=true := by decide +kernel
theorem InwardFinite65to128Cert617 : InwardFinite65to128Box617.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree617 InwardFinite65to128Pass617

def InwardFinite65to128Box619 : InwardFiniteBox := ⟨121,128,262144,844424930131968,4032,7040⟩
def InwardFinite65to128Tree619 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass619 : InwardFinite65to128Tree619.checkFold InwardFinite65to128Box619=true := by decide +kernel
theorem InwardFinite65to128Cert619 : InwardFinite65to128Box619.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree619 InwardFinite65to128Pass619

def InwardFinite65to128Box621 : InwardFiniteBox := ⟨121,128,844424930131968,198158383604301824,4032,7040⟩
def InwardFinite65to128Tree621 : InwardFiniteTree := (.splitQ 49539595901075456 (.splitQ 16888498602639360 .leaf .leaf) (.splitA 5504 (.splitQ 135107988821114880 .leaf .leaf) (.splitQ 135107988821114880 .leaf .leaf)))
theorem InwardFinite65to128Pass621 : InwardFinite65to128Tree621.checkFold InwardFinite65to128Box621=true := by decide +kernel
theorem InwardFinite65to128Cert621 : InwardFinite65to128Box621.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree621 InwardFinite65to128Pass621

def InwardFinite65to128Box623 : InwardFiniteBox := ⟨121,128,198158383604301824,756604737398243328,4032,7040⟩
def InwardFinite65to128Tree623 : InwardFiniteTree := (.splitQ 522417556774977536 (.splitQ 414331165718085632 (.splitA 5504 (.splitQ 324259173170675712 (.splitA 4736 .leaf .leaf) (.splitA 4736 .leaf .leaf)) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 5504 (.splitA 4736 .leaf .leaf) .leaf)) (.splitA 5504 (.splitA 4736 (.splitQ 684547143360315392 (.splitQ 612489549322387456 (.splitN 124 .leaf .leaf) (.splitN 124 .leaf .leaf)) (.splitN 124 (.splitA 4352 .leaf .leaf) .leaf)) (.splitQ 684547143360315392 (.splitQ 612489549322387456 .leaf (.splitN 124 .leaf .leaf)) (.splitN 124 .leaf .leaf))) (.splitQ 684547143360315392 (.splitQ 612489549322387456 (.splitA 6272 .leaf .leaf) (.splitA 6272 .leaf .leaf)) (.splitA 6272 .leaf .leaf))))
theorem InwardFinite65to128Pass623 : InwardFinite65to128Tree623.checkFold InwardFinite65to128Box623=true := by decide +kernel
theorem InwardFinite65to128Cert623 : InwardFinite65to128Box623.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree623 InwardFinite65to128Pass623

def InwardFinite65to128Box627 : InwardFiniteBox := ⟨121,124,756604737398243328,936748722493063168,4032,5504⟩
def InwardFinite65to128Tree627 : InwardFiniteTree := (.splitA 4736 (.splitQ 864691128455135232 (.splitN 122 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitN 122 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf))) (.splitQ 864691128455135232 (.splitN 122 (.splitA 5120 .leaf .leaf) .leaf) (.splitN 122 .leaf .leaf)))
theorem InwardFinite65to128Pass627 : InwardFinite65to128Tree627.checkFold InwardFinite65to128Box627=true := by decide +kernel
theorem InwardFinite65to128Cert627 : InwardFinite65to128Box627.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree627 InwardFinite65to128Pass627

def InwardFinite65to128Box628 : InwardFiniteBox := ⟨121,124,936748722493063168,1152921504606846976,4032,5504⟩
def InwardFinite65to128Tree628 : InwardFiniteTree := (.splitN 122 (.splitA 4736 (.splitQ 1044835113549955072 (.splitN 121 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitQ 1116892707587883008 (.splitN 121 .leaf .leaf) .skip)) (.splitQ 1044835113549955072 (.splitA 5120 (.splitN 121 .leaf .leaf) .leaf) (.splitQ 1116892707587883008 (.splitN 121 .leaf .leaf) .skip))) (.splitA 4736 (.splitQ 1044835113549955072 (.splitA 4352 .leaf (.splitN 123 .leaf .leaf)) (.splitN 123 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitA 5120 .leaf .leaf) (.splitN 123 (.splitQ 1116892707587883008 .leaf .skip) (.splitA 5120 .leaf .leaf)))))
theorem InwardFinite65to128Pass628 : InwardFinite65to128Tree628.checkFold InwardFinite65to128Box628=true := by decide +kernel
theorem InwardFinite65to128Cert628 : InwardFinite65to128Box628.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree628 InwardFinite65to128Pass628

def InwardFinite65to128Box629 : InwardFiniteBox := ⟨125,128,756604737398243328,1152921504606846976,4032,5504⟩
def InwardFinite65to128Tree629 : InwardFiniteTree := (.splitQ 936748722493063168 (.splitA 4736 (.splitQ 864691128455135232 (.splitN 126 (.splitA 4352 .leaf .leaf) (.splitA 4352 .leaf .leaf)) (.splitN 126 .leaf .leaf)) (.splitQ 864691128455135232 (.splitQ 828662331436171264 .leaf .leaf) (.splitN 126 .leaf .leaf))) (.splitA 4736 (.splitN 126 (.splitQ 1044835113549955072 (.splitA 4352 .leaf .leaf) (.splitN 125 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitA 4352 .leaf .leaf) (.splitN 127 .leaf (.splitA 4352 .leaf .leaf)))) (.splitQ 1044835113549955072 (.splitN 126 (.splitA 5120 .leaf .leaf) (.splitA 5120 .leaf .leaf)) (.splitN 126 (.splitA 5120 (.splitN 125 .leaf .leaf) (.splitN 125 .leaf .leaf)) (.splitA 5120 (.splitN 127 .leaf .leaf) .leaf)))))
theorem InwardFinite65to128Pass629 : InwardFinite65to128Tree629.checkFold InwardFinite65to128Box629=true := by decide +kernel
theorem InwardFinite65to128Cert629 : InwardFinite65to128Box629.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree629 InwardFinite65to128Pass629

def InwardFinite65to128Box631 : InwardFiniteBox := ⟨121,128,756604737398243328,936748722493063168,5504,7040⟩
def InwardFinite65to128Tree631 : InwardFiniteTree := (.splitN 124 (.splitQ 864691128455135232 (.splitA 6272 (.splitQ 828662331436171264 .leaf .leaf) .leaf) (.splitA 6272 (.splitN 122 .leaf .leaf) .leaf)) (.splitQ 864691128455135232 (.splitA 6272 .leaf .leaf) (.splitA 6272 .leaf .leaf)))
theorem InwardFinite65to128Pass631 : InwardFinite65to128Tree631.checkFold InwardFinite65to128Box631=true := by decide +kernel
theorem InwardFinite65to128Cert631 : InwardFinite65to128Box631.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree631 InwardFinite65to128Pass631

def InwardFinite65to128Box632 : InwardFiniteBox := ⟨121,128,936748722493063168,1152921504606846976,5504,7040⟩
def InwardFinite65to128Tree632 : InwardFiniteTree := (.splitN 124 (.splitQ 1044835113549955072 (.splitA 6272 (.splitN 122 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitN 122 (.splitQ 1008806316530991104 .leaf .leaf) .leaf)) (.splitN 122 (.splitQ 1116892707587883008 (.splitA 6272 (.splitN 121 .leaf .leaf) .leaf) .skip) (.splitA 6272 (.splitN 123 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)))) (.splitQ 1044835113549955072 (.splitA 6272 (.splitN 126 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitQ 1008806316530991104 .leaf .leaf)) (.splitA 6272 (.splitN 126 (.splitA 5888 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)) (.splitN 126 (.splitQ 1116892707587883008 .leaf .leaf) (.splitQ 1116892707587883008 .leaf .leaf)))))
theorem InwardFinite65to128Pass632 : InwardFinite65to128Tree632.checkFold InwardFinite65to128Box632=true := by decide +kernel
theorem InwardFinite65to128Cert632 : InwardFinite65to128Box632.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree632 InwardFinite65to128Pass632

def InwardFinite65to128Box634 : InwardFiniteBox := ⟨121,128,16,262144,7040,12032⟩
def InwardFinite65to128Tree634 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass634 : InwardFinite65to128Tree634.checkFold InwardFinite65to128Box634=true := by decide +kernel
theorem InwardFinite65to128Cert634 : InwardFinite65to128Box634.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree634 InwardFinite65to128Pass634

def InwardFinite65to128Box636 : InwardFiniteBox := ⟨121,128,262144,402653184,7040,12032⟩
def InwardFinite65to128Tree636 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass636 : InwardFinite65to128Tree636.checkFold InwardFinite65to128Box636=true := by decide +kernel
theorem InwardFinite65to128Cert636 : InwardFinite65to128Box636.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree636 InwardFinite65to128Pass636

def InwardFinite65to128Box638 : InwardFiniteBox := ⟨121,128,402653184,5066549580791808,7040,12032⟩
def InwardFinite65to128Tree638 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass638 : InwardFinite65to128Tree638.checkFold InwardFinite65to128Box638=true := by decide +kernel
theorem InwardFinite65to128Cert638 : InwardFinite65to128Box638.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree638 InwardFinite65to128Pass638

def InwardFinite65to128Box640 : InwardFiniteBox := ⟨121,128,5066549580791808,288230376151711744,7040,12032⟩
def InwardFinite65to128Tree640 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitQ 49539595901075456 (.splitQ 28147497671065600 .leaf .leaf) (.splitA 8960 .leaf .leaf)) (.splitQ 180143985094819840 (.splitA 8960 .leaf .leaf) (.splitA 8960 .leaf (.splitQ 234187180623265792 .leaf .leaf))))
theorem InwardFinite65to128Pass640 : InwardFinite65to128Tree640.checkFold InwardFinite65to128Box640=true := by decide +kernel
theorem InwardFinite65to128Cert640 : InwardFinite65to128Box640.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree640 InwardFinite65to128Pass640

def InwardFinite65to128Box642 : InwardFiniteBox := ⟨121,128,288230376151711744,864691128455135232,7040,12032⟩
def InwardFinite65to128Tree642 : InwardFiniteTree := (.splitQ 648518346341351424 (.splitQ 450359962737049600 (.splitA 8960 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 8960 (.splitQ 558446353793941504 .leaf .leaf) (.splitQ 558446353793941504 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf)))) (.splitA 8960 (.splitQ 756604737398243328 (.splitA 7808 .leaf .leaf) (.splitA 7808 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 10496 .leaf .leaf) (.splitA 10496 (.splitQ 828662331436171264 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass642 : InwardFinite65to128Tree642.checkFold InwardFinite65to128Box642=true := by decide +kernel
theorem InwardFinite65to128Cert642 : InwardFinite65to128Box642.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree642 InwardFinite65to128Pass642

def InwardFinite65to128Box644 : InwardFiniteBox := ⟨121,128,864691128455135232,1152921504606846976,7040,8960⟩
def InwardFinite65to128Tree644 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitA 7808 (.splitN 124 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitQ 936748722493063168 (.splitN 124 .leaf .leaf) (.splitN 124 .leaf .leaf))) (.splitN 124 (.splitA 7808 (.splitQ 1080863910568919040 (.splitN 122 .leaf .leaf) (.splitN 122 .leaf .leaf)) (.splitQ 1080863910568919040 (.splitN 122 .leaf .leaf) (.splitN 122 .leaf .leaf))) (.splitA 7808 (.splitQ 1080863910568919040 .leaf (.splitN 126 .leaf .leaf)) (.splitQ 1080863910568919040 .leaf (.splitN 126 .leaf .leaf)))))
theorem InwardFinite65to128Pass644 : InwardFinite65to128Tree644.checkFold InwardFinite65to128Box644=true := by decide +kernel
theorem InwardFinite65to128Cert644 : InwardFinite65to128Box644.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree644 InwardFinite65to128Pass644

def InwardFinite65to128Box645 : InwardFiniteBox := ⟨121,128,864691128455135232,1152921504606846976,8960,12032⟩
def InwardFinite65to128Tree645 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitA 10496 (.splitQ 936748722493063168 .leaf (.splitN 124 .leaf .leaf)) (.splitQ 936748722493063168 .leaf .leaf)) (.splitA 10496 (.splitN 124 (.splitQ 1080863910568919040 (.splitA 9728 .leaf .leaf) (.splitA 9728 .leaf .leaf)) (.splitQ 1080863910568919040 .leaf (.splitA 9728 .leaf .leaf))) (.splitQ 1080863910568919040 (.splitN 124 .leaf .leaf) (.splitN 124 .leaf .leaf))))
theorem InwardFinite65to128Pass645 : InwardFinite65to128Tree645.checkFold InwardFinite65to128Box645=true := by decide +kernel
theorem InwardFinite65to128Cert645 : InwardFinite65to128Box645.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree645 InwardFinite65to128Pass645

def InwardFinite65to128Box651 : InwardFiniteBox := ⟨65,72,16,262144,12032,39936⟩
def InwardFinite65to128Tree651 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass651 : InwardFinite65to128Tree651.checkFold InwardFinite65to128Box651=true := by decide +kernel
theorem InwardFinite65to128Cert651 : InwardFinite65to128Box651.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree651 InwardFinite65to128Pass651

end SharpKL
