import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box725 : InwardFiniteBox := ⟨81,88,612489549322387456,756604737398243328,22016,39936⟩
def InwardFinite65to128Tree725 : InwardFiniteTree := (.splitA 29184 (.splitQ 684547143360315392 (.splitA 25600 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 25600 (.splitQ 720575940379279360 .leaf (.splitN 84 .leaf .leaf)) (.splitQ 720575940379279360 .leaf .leaf))) (.splitQ 684547143360315392 (.splitQ 648518346341351424 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf)) (.splitQ 720575940379279360 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf))))
theorem InwardFinite65to128Pass725 : InwardFinite65to128Tree725.checkFold InwardFinite65to128Box725=true := by decide +kernel
theorem InwardFinite65to128Cert725 : InwardFinite65to128Box725.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree725 InwardFinite65to128Pass725

def InwardFinite65to128Box726 : InwardFiniteBox := ⟨81,88,756604737398243328,936748722493063168,22016,39936⟩
def InwardFinite65to128Tree726 : InwardFiniteTree := (.splitQ 828662331436171264 (.splitN 82 .skip (.splitA 29184 (.splitA 25600 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitQ 792633534417207296 (.splitA 32768 .leaf .leaf) (.splitN 86 .skip .leaf)))) .skip)
theorem InwardFinite65to128Pass726 : InwardFinite65to128Tree726.checkFold InwardFinite65to128Box726=true := by decide +kernel
theorem InwardFinite65to128Cert726 : InwardFinite65to128Box726.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree726 InwardFinite65to128Pass726

def InwardFinite65to128Box727 : InwardFiniteBox := ⟨81,88,936748722493063168,1152921504606846976,12032,39936⟩
def InwardFinite65to128Tree727 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass727 : InwardFinite65to128Tree727.checkFold InwardFinite65to128Box727=true := by decide +kernel
theorem InwardFinite65to128Cert727 : InwardFinite65to128Box727.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree727 InwardFinite65to128Pass727

def InwardFinite65to128Box730 : InwardFiniteBox := ⟨89,96,402653184,5066549580791808,12032,22016⟩
def InwardFinite65to128Tree730 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass730 : InwardFinite65to128Tree730.checkFold InwardFinite65to128Box730=true := by decide +kernel
theorem InwardFinite65to128Cert730 : InwardFinite65to128Box730.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree730 InwardFinite65to128Pass730

def InwardFinite65to128Box732 : InwardFiniteBox := ⟨89,96,5066549580791808,288230376151711744,12032,22016⟩
def InwardFinite65to128Tree732 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitQ 49539595901075456 (.splitQ 28147497671065600 (.splitA 15616 .leaf .leaf) .leaf) (.splitA 15616 .leaf (.splitQ 69805794224242688 .leaf .leaf))) (.splitQ 180143985094819840 (.splitA 15616 .leaf (.splitQ 135107988821114880 .leaf .leaf)) (.splitA 15616 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf))))
theorem InwardFinite65to128Pass732 : InwardFinite65to128Tree732.checkFold InwardFinite65to128Box732=true := by decide +kernel
theorem InwardFinite65to128Cert732 : InwardFinite65to128Box732.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree732 InwardFinite65to128Pass732

def InwardFinite65to128Box735 : InwardFiniteBox := ⟨89,96,288230376151711744,648518346341351424,12032,22016⟩
def InwardFinite65to128Tree735 : InwardFiniteTree := (.splitQ 450359962737049600 (.splitA 15616 (.splitQ 360287970189639680 .leaf (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 360287970189639680 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 558446353793941504 (.splitQ 504403158265495552 .leaf (.splitA 13824 .leaf .leaf)) (.splitA 13824 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitQ 558446353793941504 (.splitQ 504403158265495552 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf)) (.splitA 18432 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)))))
theorem InwardFinite65to128Pass735 : InwardFinite65to128Tree735.checkFold InwardFinite65to128Box735=true := by decide +kernel
theorem InwardFinite65to128Cert735 : InwardFinite65to128Box735.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree735 InwardFinite65to128Pass735

def InwardFinite65to128Box737 : InwardFiniteBox := ⟨89,96,648518346341351424,864691128455135232,12032,15616⟩
def InwardFinite65to128Tree737 : InwardFiniteTree := (.splitQ 792633534417207296 (.splitQ 720575940379279360 (.splitA 13824 (.splitN 92 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf)) (.splitN 92 (.splitA 13824 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 .leaf .leaf)) (.splitA 13824 (.splitQ 756604737398243328 .leaf .leaf) .leaf))) (.splitN 92 (.splitA 13824 (.splitN 90 (.splitQ 828662331436171264 .leaf .skip) (.splitQ 828662331436171264 .leaf .leaf)) (.splitQ 828662331436171264 .leaf .leaf)) (.splitA 13824 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf))))
theorem InwardFinite65to128Pass737 : InwardFinite65to128Tree737.checkFold InwardFinite65to128Box737=true := by decide +kernel
theorem InwardFinite65to128Cert737 : InwardFinite65to128Box737.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree737 InwardFinite65to128Pass737

def InwardFinite65to128Box738 : InwardFiniteBox := ⟨89,96,648518346341351424,864691128455135232,15616,22016⟩
def InwardFinite65to128Tree738 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitA 18432 (.splitQ 720575940379279360 (.splitQ 684547143360315392 .leaf .leaf) .leaf) (.splitQ 720575940379279360 (.splitQ 684547143360315392 .leaf .leaf) .leaf)) (.splitA 18432 (.splitQ 828662331436171264 (.splitN 92 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitN 90 .skip (.splitN 93 .leaf .leaf))) (.splitQ 828662331436171264 (.splitQ 792633534417207296 .leaf (.splitN 92 .leaf .leaf)) (.splitN 90 .skip .leaf))))
theorem InwardFinite65to128Pass738 : InwardFinite65to128Tree738.checkFold InwardFinite65to128Box738=true := by decide +kernel
theorem InwardFinite65to128Cert738 : InwardFinite65to128Box738.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree738 InwardFinite65to128Pass738

def InwardFinite65to128Box739 : InwardFiniteBox := ⟨89,96,864691128455135232,1152921504606846976,12032,22016⟩
def InwardFinite65to128Tree739 : InwardFiniteTree := (.splitQ 936748722493063168 (.splitN 94 .skip (.splitQ 900719925474099200 (.splitN 95 .skip (.splitA 15616 .leaf (.splitA 18432 .leaf .leaf))) .skip)) .skip)
theorem InwardFinite65to128Pass739 : InwardFinite65to128Tree739.checkFold InwardFinite65to128Box739=true := by decide +kernel
theorem InwardFinite65to128Cert739 : InwardFinite65to128Box739.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree739 InwardFinite65to128Pass739

def InwardFinite65to128Box741 : InwardFiniteBox := ⟨89,96,402653184,5066549580791808,22016,39936⟩
def InwardFinite65to128Tree741 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass741 : InwardFinite65to128Tree741.checkFold InwardFinite65to128Box741=true := by decide +kernel
theorem InwardFinite65to128Cert741 : InwardFinite65to128Box741.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree741 InwardFinite65to128Pass741

def InwardFinite65to128Box743 : InwardFiniteBox := ⟨89,96,5066549580791808,288230376151711744,22016,39936⟩
def InwardFinite65to128Tree743 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitQ 49539595901075456 (.splitQ 28147497671065600 (.splitQ 17451448556060672 (.splitA 29184 .leaf .leaf) .leaf) (.splitA 29184 .leaf .leaf)) (.splitA 29184 (.splitQ 69805794224242688 .leaf .leaf) (.splitQ 69805794224242688 .leaf .leaf))) (.splitQ 180143985094819840 (.splitA 29184 (.splitQ 135107988821114880 .leaf .leaf) (.splitQ 135107988821114880 .leaf .leaf)) (.splitQ 234187180623265792 (.splitA 29184 .leaf (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 261208778387488768 .leaf .leaf)))))
theorem InwardFinite65to128Pass743 : InwardFinite65to128Tree743.checkFold InwardFinite65to128Box743=true := by decide +kernel
theorem InwardFinite65to128Cert743 : InwardFinite65to128Box743.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree743 InwardFinite65to128Pass743

def InwardFinite65to128Box746 : InwardFiniteBox := ⟨89,96,288230376151711744,648518346341351424,22016,39936⟩
def InwardFinite65to128Tree746 : InwardFiniteTree := (.splitQ 450359962737049600 (.splitQ 360287970189639680 (.splitA 29184 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 29184 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 (.splitA 35840 .leaf .leaf) .leaf))) (.splitQ 558446353793941504 (.splitA 29184 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 (.splitA 35840 .leaf .leaf) (.splitA 32768 .leaf .leaf))) (.splitA 29184 (.splitQ 612489549322387456 (.splitA 25600 .leaf .leaf) .leaf) (.splitQ 612489549322387456 (.splitA 32768 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass746 : InwardFinite65to128Tree746.checkFold InwardFinite65to128Box746=true := by decide +kernel
theorem InwardFinite65to128Cert746 : InwardFinite65to128Box746.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree746 InwardFinite65to128Pass746

def InwardFinite65to128Box747 : InwardFiniteBox := ⟨89,96,648518346341351424,864691128455135232,22016,39936⟩
def InwardFinite65to128Tree747 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitA 29184 (.splitQ 720575940379279360 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 720575940379279360 (.splitQ 684547143360315392 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf)) (.splitA 32768 .leaf .leaf))) (.splitA 29184 (.splitQ 828662331436171264 (.splitA 25600 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf .leaf)) (.splitN 90 .skip (.splitA 25600 .leaf .leaf))) (.splitQ 828662331436171264 (.splitQ 792633534417207296 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf)) (.splitN 90 .skip (.splitA 32768 .leaf .leaf)))))
theorem InwardFinite65to128Pass747 : InwardFinite65to128Tree747.checkFold InwardFinite65to128Box747=true := by decide +kernel
theorem InwardFinite65to128Cert747 : InwardFinite65to128Box747.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree747 InwardFinite65to128Pass747

def InwardFinite65to128Box748 : InwardFiniteBox := ⟨89,96,864691128455135232,1152921504606846976,22016,39936⟩
def InwardFinite65to128Tree748 : InwardFiniteTree := (.splitQ 936748722493063168 (.splitN 94 .skip (.splitQ 900719925474099200 (.splitN 95 .skip (.splitA 29184 .leaf .leaf)) .skip)) .skip)
theorem InwardFinite65to128Pass748 : InwardFinite65to128Tree748.checkFold InwardFinite65to128Box748=true := by decide +kernel
theorem InwardFinite65to128Cert748 : InwardFinite65to128Box748.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree748 InwardFinite65to128Pass748

def InwardFinite65to128Box752 : InwardFiniteBox := ⟨97,104,16,262144,12032,22016⟩
def InwardFinite65to128Tree752 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass752 : InwardFinite65to128Tree752.checkFold InwardFinite65to128Box752=true := by decide +kernel
theorem InwardFinite65to128Cert752 : InwardFinite65to128Box752.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree752 InwardFinite65to128Pass752

def InwardFinite65to128Box754 : InwardFiniteBox := ⟨97,104,262144,402653184,12032,22016⟩
def InwardFinite65to128Tree754 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass754 : InwardFinite65to128Tree754.checkFold InwardFinite65to128Box754=true := by decide +kernel
theorem InwardFinite65to128Cert754 : InwardFinite65to128Box754.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree754 InwardFinite65to128Pass754

def InwardFinite65to128Box756 : InwardFiniteBox := ⟨97,104,402653184,5066549580791808,12032,22016⟩
def InwardFinite65to128Tree756 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass756 : InwardFinite65to128Tree756.checkFold InwardFinite65to128Box756=true := by decide +kernel
theorem InwardFinite65to128Cert756 : InwardFinite65to128Box756.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree756 InwardFinite65to128Pass756

def InwardFinite65to128Box758 : InwardFiniteBox := ⟨97,104,5066549580791808,288230376151711744,12032,22016⟩
def InwardFinite65to128Tree758 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitQ 49539595901075456 (.splitQ 28147497671065600 (.splitA 15616 .leaf .leaf) .leaf) (.splitA 15616 .leaf (.splitQ 69805794224242688 .leaf .leaf))) (.splitQ 180143985094819840 (.splitA 15616 .leaf (.splitQ 135107988821114880 .leaf .leaf)) (.splitA 15616 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf))))
theorem InwardFinite65to128Pass758 : InwardFinite65to128Tree758.checkFold InwardFinite65to128Box758=true := by decide +kernel
theorem InwardFinite65to128Cert758 : InwardFinite65to128Box758.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree758 InwardFinite65to128Pass758

end SharpKL
