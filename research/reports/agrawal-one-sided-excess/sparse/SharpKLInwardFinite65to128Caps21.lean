import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box761 : InwardFiniteBox := ⟨97,104,288230376151711744,648518346341351424,12032,22016⟩
def InwardFinite65to128Tree761 : InwardFiniteTree := (.splitQ 450359962737049600 (.splitA 15616 (.splitQ 360287970189639680 .leaf (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 360287970189639680 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitQ 558446353793941504 (.splitA 15616 (.splitQ 504403158265495552 .leaf .leaf) (.splitQ 504403158265495552 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitA 13824 .leaf .leaf) (.splitA 18432 .leaf .leaf))))
theorem InwardFinite65to128Pass761 : InwardFinite65to128Tree761.checkFold InwardFinite65to128Box761=true := by decide +kernel
theorem InwardFinite65to128Cert761 : InwardFinite65to128Box761.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree761 InwardFinite65to128Pass761

def InwardFinite65to128Box762 : InwardFiniteBox := ⟨97,104,648518346341351424,864691128455135232,12032,22016⟩
def InwardFinite65to128Tree762 : InwardFiniteTree := (.splitA 15616 (.splitQ 756604737398243328 (.splitA 13824 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 13824 (.splitQ 828662331436171264 (.splitN 100 .leaf .leaf) (.splitN 100 .leaf .leaf)) (.splitQ 828662331436171264 (.splitQ 792633534417207296 .leaf .leaf) .leaf))) (.splitQ 756604737398243328 (.splitA 18432 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitA 18432 (.splitQ 828662331436171264 (.splitQ 792633534417207296 .leaf .leaf) .leaf) (.splitQ 828662331436171264 (.splitQ 792633534417207296 .leaf .leaf) .leaf))))
theorem InwardFinite65to128Pass762 : InwardFinite65to128Tree762.checkFold InwardFinite65to128Box762=true := by decide +kernel
theorem InwardFinite65to128Cert762 : InwardFinite65to128Box762.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree762 InwardFinite65to128Pass762

def InwardFinite65to128Box763 : InwardFiniteBox := ⟨97,104,864691128455135232,1152921504606846976,12032,22016⟩
def InwardFinite65to128Tree763 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitQ 972777519512027136 (.splitA 15616 (.splitN 100 (.splitQ 936748722493063168 (.splitA 13824 (.splitN 98 .leaf .leaf) (.splitQ 900719925474099200 .leaf .leaf)) .skip) (.splitA 13824 (.splitQ 936748722493063168 (.splitQ 900719925474099200 .leaf .leaf) .leaf) (.splitQ 936748722493063168 .leaf .leaf))) (.splitA 18432 (.splitQ 936748722493063168 (.splitN 100 (.splitQ 900719925474099200 .leaf .leaf) .leaf) (.splitN 102 .skip .leaf)) (.splitQ 936748722493063168 (.splitQ 900719925474099200 .leaf (.splitN 98 .skip .leaf)) (.splitN 102 .skip .leaf)))) .skip) .skip)
theorem InwardFinite65to128Pass763 : InwardFinite65to128Tree763.checkFold InwardFinite65to128Box763=true := by decide +kernel
theorem InwardFinite65to128Cert763 : InwardFinite65to128Box763.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree763 InwardFinite65to128Pass763

def InwardFinite65to128Box765 : InwardFiniteBox := ⟨105,128,16,262144,12032,22016⟩
def InwardFinite65to128Tree765 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass765 : InwardFinite65to128Tree765.checkFold InwardFinite65to128Box765=true := by decide +kernel
theorem InwardFinite65to128Cert765 : InwardFinite65to128Box765.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree765 InwardFinite65to128Pass765

def InwardFinite65to128Box767 : InwardFiniteBox := ⟨105,128,262144,402653184,12032,22016⟩
def InwardFinite65to128Tree767 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass767 : InwardFinite65to128Tree767.checkFold InwardFinite65to128Box767=true := by decide +kernel
theorem InwardFinite65to128Cert767 : InwardFinite65to128Box767.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree767 InwardFinite65to128Pass767

def InwardFinite65to128Box769 : InwardFiniteBox := ⟨105,128,402653184,5066549580791808,12032,22016⟩
def InwardFinite65to128Tree769 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass769 : InwardFinite65to128Tree769.checkFold InwardFinite65to128Box769=true := by decide +kernel
theorem InwardFinite65to128Cert769 : InwardFinite65to128Box769.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree769 InwardFinite65to128Pass769

def InwardFinite65to128Box771 : InwardFiniteBox := ⟨105,128,5066549580791808,288230376151711744,12032,22016⟩
def InwardFinite65to128Tree771 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitQ 49539595901075456 (.splitQ 28147497671065600 (.splitA 15616 .leaf .leaf) .leaf) (.splitA 15616 .leaf (.splitQ 69805794224242688 .leaf .leaf))) (.splitQ 180143985094819840 (.splitA 15616 .leaf (.splitQ 135107988821114880 .leaf .leaf)) (.splitA 15616 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf))))
theorem InwardFinite65to128Pass771 : InwardFinite65to128Tree771.checkFold InwardFinite65to128Box771=true := by decide +kernel
theorem InwardFinite65to128Cert771 : InwardFinite65to128Box771.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree771 InwardFinite65to128Pass771

def InwardFinite65to128Box774 : InwardFiniteBox := ⟨105,128,288230376151711744,648518346341351424,12032,22016⟩
def InwardFinite65to128Tree774 : InwardFiniteTree := (.splitQ 450359962737049600 (.splitA 15616 (.splitQ 360287970189639680 .leaf (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 360287970189639680 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 558446353793941504 (.splitQ 504403158265495552 .leaf .leaf) (.splitA 13824 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitQ 558446353793941504 (.splitQ 504403158265495552 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf)) (.splitA 18432 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)))))
theorem InwardFinite65to128Pass774 : InwardFinite65to128Tree774.checkFold InwardFinite65to128Box774=true := by decide +kernel
theorem InwardFinite65to128Cert774 : InwardFinite65to128Box774.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree774 InwardFinite65to128Pass774

def InwardFinite65to128Box775 : InwardFiniteBox := ⟨105,128,648518346341351424,864691128455135232,12032,22016⟩
def InwardFinite65to128Tree775 : InwardFiniteTree := (.splitA 15616 (.splitQ 792633534417207296 (.splitQ 720575940379279360 (.splitN 116 (.splitA 13824 .leaf .leaf) .leaf) (.splitN 116 (.splitA 13824 (.splitN 110 .leaf .leaf) .leaf) (.splitA 13824 .leaf .leaf))) (.splitN 116 (.splitA 13824 (.splitN 110 .leaf .leaf) (.splitN 110 .leaf .leaf)) (.splitA 13824 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 18432 (.splitQ 720575940379279360 (.splitQ 684547143360315392 .leaf .leaf) .leaf) (.splitQ 720575940379279360 (.splitQ 684547143360315392 .leaf .leaf) .leaf)) (.splitA 18432 (.splitN 116 (.splitQ 828662331436171264 (.splitQ 792633534417207296 .leaf .leaf) .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitQ 828662331436171264 (.splitN 116 (.splitQ 792633534417207296 .leaf .leaf) .leaf) (.splitN 116 .leaf .leaf)))))
theorem InwardFinite65to128Pass775 : InwardFinite65to128Tree775.checkFold InwardFinite65to128Box775=true := by decide +kernel
theorem InwardFinite65to128Cert775 : InwardFinite65to128Box775.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree775 InwardFinite65to128Pass775

def InwardFinite65to128Box779 : InwardFiniteBox := ⟨105,116,864691128455135232,1080863910568919040,12032,15616⟩
def InwardFinite65to128Tree779 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitN 110 (.splitQ 936748722493063168 (.splitA 13824 (.splitQ 900719925474099200 .leaf .leaf) .leaf) (.splitA 13824 (.splitN 107 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf))) (.splitQ 936748722493063168 (.splitA 13824 .leaf .leaf) (.splitA 13824 (.splitQ 972777519512027136 .leaf .leaf) .leaf))) (.splitN 110 .skip (.splitA 13824 (.splitN 113 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite65to128Pass779 : InwardFinite65to128Tree779.checkFold InwardFinite65to128Box779=true := by decide +kernel
theorem InwardFinite65to128Cert779 : InwardFinite65to128Box779.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree779 InwardFinite65to128Pass779

def InwardFinite65to128Box780 : InwardFiniteBox := ⟨105,116,864691128455135232,1080863910568919040,15616,22016⟩
def InwardFinite65to128Tree780 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitA 18432 (.splitQ 936748722493063168 (.splitN 110 .leaf .leaf) (.splitN 110 (.splitQ 972777519512027136 .leaf .leaf) .leaf)) (.splitQ 936748722493063168 (.splitQ 900719925474099200 .leaf .leaf) (.splitN 110 (.splitQ 972777519512027136 .leaf .leaf) .leaf))) (.splitN 110 .skip (.splitA 18432 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite65to128Pass780 : InwardFinite65to128Tree780.checkFold InwardFinite65to128Box780=true := by decide +kernel
theorem InwardFinite65to128Cert780 : InwardFinite65to128Box780.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree780 InwardFinite65to128Pass780

def InwardFinite65to128Box781 : InwardFiniteBox := ⟨105,116,1080863910568919040,1152921504606846976,12032,22016⟩
def InwardFinite65to128Tree781 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass781 : InwardFinite65to128Tree781.checkFold InwardFinite65to128Box781=true := by decide +kernel
theorem InwardFinite65to128Cert781 : InwardFinite65to128Box781.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree781 InwardFinite65to128Pass781

def InwardFinite65to128Box782 : InwardFiniteBox := ⟨117,128,864691128455135232,1152921504606846976,12032,22016⟩
def InwardFinite65to128Tree782 : InwardFiniteTree := (.splitA 15616 (.splitQ 1008806316530991104 (.splitQ 936748722493063168 (.splitA 13824 .leaf .leaf) (.splitA 13824 (.splitN 122 .leaf .leaf) .leaf)) (.splitN 122 (.splitQ 1116892707587883008 (.splitA 13824 (.splitQ 1080863910568919040 .leaf .leaf) (.splitQ 1080863910568919040 .leaf .leaf)) .skip) (.splitQ 1080863910568919040 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)))) (.splitQ 1008806316530991104 (.splitQ 936748722493063168 (.splitA 18432 .leaf .leaf) (.splitA 18432 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf))) (.splitA 18432 (.splitQ 1080863910568919040 (.splitN 122 .leaf .leaf) (.splitN 119 .skip (.splitQ 1116892707587883008 .leaf .leaf))) (.splitQ 1080863910568919040 (.splitQ 1044835113549955072 .leaf .leaf) (.splitN 119 .skip (.splitQ 1116892707587883008 .leaf .leaf))))))
theorem InwardFinite65to128Pass782 : InwardFinite65to128Tree782.checkFold InwardFinite65to128Box782=true := by decide +kernel
theorem InwardFinite65to128Cert782 : InwardFinite65to128Box782.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree782 InwardFinite65to128Pass782

def InwardFinite65to128Box784 : InwardFiniteBox := ⟨97,128,16,262144,22016,39936⟩
def InwardFinite65to128Tree784 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass784 : InwardFinite65to128Tree784.checkFold InwardFinite65to128Box784=true := by decide +kernel
theorem InwardFinite65to128Cert784 : InwardFinite65to128Box784.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree784 InwardFinite65to128Pass784

def InwardFinite65to128Box786 : InwardFiniteBox := ⟨97,128,262144,402653184,22016,39936⟩
def InwardFinite65to128Tree786 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass786 : InwardFinite65to128Tree786.checkFold InwardFinite65to128Box786=true := by decide +kernel
theorem InwardFinite65to128Cert786 : InwardFinite65to128Box786.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree786 InwardFinite65to128Pass786

def InwardFinite65to128Box788 : InwardFiniteBox := ⟨97,128,402653184,5066549580791808,22016,39936⟩
def InwardFinite65to128Tree788 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass788 : InwardFinite65to128Tree788.checkFold InwardFinite65to128Box788=true := by decide +kernel
theorem InwardFinite65to128Cert788 : InwardFinite65to128Box788.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree788 InwardFinite65to128Pass788

def InwardFinite65to128Box790 : InwardFiniteBox := ⟨97,128,5066549580791808,288230376151711744,22016,39936⟩
def InwardFinite65to128Tree790 : InwardFiniteTree := (.splitQ 108086391056891904 (.splitQ 49539595901075456 (.splitQ 28147497671065600 (.splitQ 17451448556060672 (.splitA 29184 .leaf .leaf) .leaf) (.splitA 29184 .leaf .leaf)) (.splitA 29184 (.splitQ 69805794224242688 .leaf .leaf) (.splitQ 69805794224242688 .leaf .leaf))) (.splitQ 180143985094819840 (.splitA 29184 (.splitQ 135107988821114880 .leaf .leaf) (.splitQ 135107988821114880 .leaf .leaf)) (.splitQ 234187180623265792 (.splitA 29184 .leaf (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 29184 .leaf (.splitQ 261208778387488768 .leaf .leaf)))))
theorem InwardFinite65to128Pass790 : InwardFinite65to128Tree790.checkFold InwardFinite65to128Box790=true := by decide +kernel
theorem InwardFinite65to128Cert790 : InwardFinite65to128Box790.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree790 InwardFinite65to128Pass790

def InwardFinite65to128Box793 : InwardFiniteBox := ⟨97,128,288230376151711744,648518346341351424,22016,39936⟩
def InwardFinite65to128Tree793 : InwardFiniteTree := (.splitQ 450359962737049600 (.splitQ 360287970189639680 (.splitA 29184 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 29184 (.splitQ 414331165718085632 (.splitA 25600 .leaf .leaf) .leaf) (.splitQ 414331165718085632 (.splitA 35840 .leaf .leaf) .leaf))) (.splitQ 558446353793941504 (.splitA 29184 (.splitQ 504403158265495552 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 504403158265495552 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitQ 540431955284459520 .leaf .leaf)))) (.splitA 29184 (.splitQ 612489549322387456 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 612489549322387456 (.splitA 32768 .leaf (.splitQ 576460752303423488 .leaf .leaf)) (.splitA 32768 .leaf .leaf)))))
theorem InwardFinite65to128Pass793 : InwardFinite65to128Tree793.checkFold InwardFinite65to128Box793=true := by decide +kernel
theorem InwardFinite65to128Cert793 : InwardFinite65to128Box793.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree793 InwardFinite65to128Pass793

end SharpKL
