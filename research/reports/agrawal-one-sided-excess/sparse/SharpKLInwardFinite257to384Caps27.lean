import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box706 : InwardFiniteBox := ⟨257,320,1062849512059437056,1405123083739594752,12032,39936⟩
def InwardFinite257to384Tree706 : InwardFiniteTree := (.splitA 22016 (.splitQ 1233986297899515904 (.splitA 15616 (.splitQ 1143914305352105984 .leaf .leaf) (.splitQ 1143914305352105984 .leaf (.splitA 18432 .leaf .leaf))) (.splitA 15616 (.splitQ 1315051091192184832 .leaf .leaf) (.splitQ 1315051091192184832 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf)))) (.splitQ 1233986297899515904 (.splitA 29184 (.splitQ 1143914305352105984 .leaf .leaf) (.splitQ 1143914305352105984 (.splitA 35840 .leaf .leaf) (.splitQ 1188950301625810944 .leaf .leaf))) (.splitA 29184 (.splitQ 1315051091192184832 .leaf (.splitA 25600 .leaf .leaf)) (.splitQ 1315051091192184832 (.splitA 35840 .leaf .leaf) (.splitA 35840 .leaf .leaf)))))
theorem InwardFinite257to384Pass706 : InwardFinite257to384Tree706.checkFold InwardFinite257to384Box706=true := by decide +kernel
theorem InwardFinite257to384Cert706 : InwardFinite257to384Box706.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree706 InwardFinite257to384Pass706

def InwardFinite257to384Box708 : InwardFiniteBox := ⟨257,320,1405123083739594752,2089670227099910144,12032,22016⟩
def InwardFinite257to384Tree708 : InwardFiniteTree := (.splitQ 1747396655419752448 (.splitQ 1576259869579673600 (.splitA 15616 (.splitQ 1486187877032263680 .leaf .leaf) (.splitA 18432 (.splitQ 1486187877032263680 .leaf .leaf) (.splitQ 1486187877032263680 .leaf .leaf))) (.splitA 15616 (.splitQ 1657324662872342528 .leaf (.splitA 13824 .leaf .leaf)) (.splitA 18432 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)))) (.splitA 15616 (.splitQ 1918533441259831296 (.splitQ 1828461448712421376 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitA 13824 (.splitQ 1999598234552500224 .leaf .leaf) (.splitQ 1999598234552500224 .leaf .leaf))) (.splitQ 1918533441259831296 (.splitA 18432 (.splitQ 1828461448712421376 .leaf .leaf) (.splitQ 1828461448712421376 .leaf .leaf)) (.splitA 18432 (.splitQ 1999598234552500224 .leaf .leaf) (.splitQ 1999598234552500224 .leaf .leaf)))))
theorem InwardFinite257to384Pass708 : InwardFinite257to384Tree708.checkFold InwardFinite257to384Box708=true := by decide +kernel
theorem InwardFinite257to384Cert708 : InwardFinite257to384Box708.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree708 InwardFinite257to384Pass708

def InwardFinite257to384Box710 : InwardFiniteBox := ⟨257,320,1405123083739594752,1747396655419752448,22016,39936⟩
def InwardFinite257to384Tree710 : InwardFiniteTree := (.splitQ 1576259869579673600 (.splitA 29184 (.splitQ 1486187877032263680 .leaf (.splitA 25600 .leaf .leaf)) (.splitQ 1486187877032263680 (.splitA 35840 .leaf .leaf) (.splitA 35840 .leaf .leaf))) (.splitA 29184 (.splitQ 1657324662872342528 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 1657324662872342528 (.splitA 32768 .leaf .leaf) (.splitA 35840 .leaf .leaf))))
theorem InwardFinite257to384Pass710 : InwardFinite257to384Tree710.checkFold InwardFinite257to384Box710=true := by decide +kernel
theorem InwardFinite257to384Cert710 : InwardFinite257to384Box710.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree710 InwardFinite257to384Pass710

def InwardFinite257to384Box711 : InwardFiniteBox := ⟨257,320,1747396655419752448,2089670227099910144,22016,39936⟩
def InwardFinite257to384Tree711 : InwardFiniteTree := (.splitQ 1918533441259831296 (.splitA 29184 (.splitQ 1828461448712421376 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 1828461448712421376 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf (.splitQ 1873497444986126336 .leaf .leaf)))) (.splitA 29184 (.splitQ 1999598234552500224 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf)) (.splitQ 1999598234552500224 (.splitA 32768 .leaf (.splitQ 1954562238278795264 .leaf .leaf)) (.splitA 32768 .leaf (.splitQ 2044634230826205184 .leaf .leaf)))))
theorem InwardFinite257to384Pass711 : InwardFinite257to384Tree711.checkFold InwardFinite257to384Box711=true := by decide +kernel
theorem InwardFinite257to384Cert711 : InwardFinite257to384Box711.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree711 InwardFinite257to384Pass711

def InwardFinite257to384Box714 : InwardFiniteBox := ⟨257,288,2089670227099910144,3458764513820540928,12032,22016⟩
def InwardFinite257to384Tree714 : InwardFiniteTree := (.splitQ 2774217370460225536 (.splitQ 2603080584620146688 (.splitQ 2341871806232657920 (.splitA 15616 (.splitQ 2215771016666284032 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 2215771016666284032 (.splitA 18432 .leaf .leaf) (.splitA 18432 (.splitQ 2278821411449470976 .leaf .leaf) (.splitQ 2278821411449470976 .leaf .leaf)))) (.splitA 15616 (.splitQ 2467972595799031808 (.splitA 13824 (.splitN 272 .leaf .leaf) .leaf) (.splitN 272 .skip (.splitA 13824 .leaf .leaf))) (.splitQ 2467972595799031808 (.splitA 18432 (.splitN 272 .leaf .leaf) (.splitQ 2404922201015844864 .leaf .leaf)) (.splitN 272 .skip (.splitA 18432 .leaf .leaf))))) .skip) .skip)
theorem InwardFinite257to384Pass714 : InwardFinite257to384Tree714.checkFold InwardFinite257to384Box714=true := by decide +kernel
theorem InwardFinite257to384Cert714 : InwardFinite257to384Box714.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree714 InwardFinite257to384Pass714

def InwardFinite257to384Box715 : InwardFiniteBox := ⟨289,320,2089670227099910144,3458764513820540928,12032,22016⟩
def InwardFinite257to384Tree715 : InwardFiniteTree := (.splitQ 2431943798780067840 (.splitA 15616 (.splitQ 2260807012939988992 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 2260807012939988992 (.splitA 18432 .leaf (.splitQ 2170735020392579072 .leaf .leaf)) (.splitA 18432 (.splitQ 2341871806232657920 .leaf .leaf) (.splitQ 2341871806232657920 .leaf .leaf)))) (.splitQ 2945354156300304384 (.splitQ 2684145377912815616 (.splitA 15616 (.splitQ 2558044588346441728 (.splitA 13824 .leaf .leaf) (.splitA 13824 .leaf .leaf)) (.splitQ 2558044588346441728 (.splitA 18432 .leaf .leaf) (.splitA 18432 .leaf .leaf))) (.splitN 296 .skip (.splitA 15616 (.splitA 13824 (.splitQ 2810246167479189504 .leaf .leaf) (.splitQ 2810246167479189504 .leaf .leaf)) (.splitA 18432 (.splitQ 2810246167479189504 .leaf .leaf) (.splitQ 2810246167479189504 .leaf .leaf))))) .skip))
theorem InwardFinite257to384Pass715 : InwardFinite257to384Tree715.checkFold InwardFinite257to384Box715=true := by decide +kernel
theorem InwardFinite257to384Cert715 : InwardFinite257to384Box715.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree715 InwardFinite257to384Pass715

def InwardFinite257to384Box717 : InwardFiniteBox := ⟨257,320,2089670227099910144,2431943798780067840,22016,39936⟩
def InwardFinite257to384Tree717 : InwardFiniteTree := (.splitQ 2260807012939988992 (.splitA 29184 (.splitQ 2170735020392579072 (.splitA 25600 .leaf .leaf) (.splitA 25600 (.splitN 288 .leaf .leaf) .leaf)) (.splitQ 2170735020392579072 (.splitA 32768 .leaf (.splitQ 2125699024118874112 .leaf .leaf)) (.splitA 32768 .leaf (.splitQ 2215771016666284032 .leaf .leaf)))) (.splitA 29184 (.splitQ 2341871806232657920 (.splitA 25600 (.splitN 288 .leaf .leaf) .leaf) (.splitA 25600 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf))) (.splitQ 2341871806232657920 (.splitA 32768 .leaf (.splitN 288 .leaf .leaf)) (.splitA 32768 (.splitN 288 .leaf .leaf) (.splitN 288 (.splitQ 2386907802506362880 .leaf .leaf) .leaf)))))
theorem InwardFinite257to384Pass717 : InwardFinite257to384Tree717.checkFold InwardFinite257to384Box717=true := by decide +kernel
theorem InwardFinite257to384Cert717 : InwardFinite257to384Box717.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree717 InwardFinite257to384Pass717

def InwardFinite257to384Box719 : InwardFiniteBox := ⟨257,320,2431943798780067840,2684145377912815616,22016,39936⟩
def InwardFinite257to384Tree719 : InwardFiniteTree := (.splitA 29184 (.splitN 288 (.splitN 264 .skip (.splitQ 2621094983129628672 (.splitQ 2522015791327477760 (.splitA 25600 .leaf .leaf) (.splitN 276 .skip .leaf)) .skip)) (.splitQ 2558044588346441728 (.splitA 25600 .leaf .leaf) (.splitA 25600 .leaf .leaf))) (.splitQ 2558044588346441728 (.splitN 272 .leaf (.splitQ 2494994193563254784 (.splitA 32768 .leaf .leaf) (.splitA 32768 .leaf .leaf))) (.splitN 272 .skip (.splitQ 2621094983129628672 (.splitA 32768 .leaf .leaf) (.splitN 284 .skip (.splitA 32768 .leaf .leaf))))))
theorem InwardFinite257to384Pass719 : InwardFinite257to384Tree719.checkFold InwardFinite257to384Box719=true := by decide +kernel
theorem InwardFinite257to384Cert719 : InwardFinite257to384Box719.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree719 InwardFinite257to384Pass719

end SharpKL
