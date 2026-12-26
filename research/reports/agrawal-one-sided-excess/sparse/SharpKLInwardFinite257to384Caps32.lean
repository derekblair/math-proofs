import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box786 : InwardFiniteBox := ⟨257,384,1747396655419752448,1918533441259831296,71680,131072⟩
def InwardFinite257to384Tree786 : InwardFiniteTree := (.splitQ 1828461448712421376 (.splitA 100352 (.splitA 86016 (.splitQ 1783425452438716416 .leaf .leaf) (.splitQ 1783425452438716416 .leaf .leaf)) (.splitQ 1783425452438716416 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 1873497444986126336 (.splitA 86016 (.splitN 288 .leaf .leaf) .leaf) (.splitA 86016 (.splitN 288 .leaf .leaf) .leaf)) (.splitQ 1873497444986126336 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite257to384Pass786 : InwardFinite257to384Tree786.checkFold InwardFinite257to384Box786=true := by decide +kernel
theorem InwardFinite257to384Cert786 : InwardFinite257to384Box786.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree786 InwardFinite257to384Pass786

def InwardFinite257to384Box787 : InwardFiniteBox := ⟨257,384,1918533441259831296,2089670227099910144,71680,131072⟩
def InwardFinite257to384Tree787 : InwardFiniteTree := (.splitA 100352 (.splitQ 1999598234552500224 (.splitA 86016 (.splitQ 1954562238278795264 .leaf (.splitN 288 .leaf .leaf)) (.splitQ 1954562238278795264 .leaf (.splitN 288 .leaf .leaf))) (.splitA 86016 (.splitQ 2044634230826205184 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)) (.splitQ 2044634230826205184 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)))) (.splitQ 1999598234552500224 (.splitQ 1954562238278795264 (.splitA 114688 .leaf .leaf) (.splitA 114688 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf))) (.splitQ 2044634230826205184 (.splitA 114688 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)) (.splitA 114688 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)))))
theorem InwardFinite257to384Pass787 : InwardFinite257to384Tree787.checkFold InwardFinite257to384Box787=true := by decide +kernel
theorem InwardFinite257to384Cert787 : InwardFinite257to384Box787.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree787 InwardFinite257to384Pass787

def InwardFinite257to384Box792 : InwardFiniteBox := ⟨257,384,2089670227099910144,2260807012939988992,39936,71680⟩
def InwardFinite257to384Tree792 : InwardFiniteTree := (.splitA 54272 (.splitQ 2170735020392579072 (.splitA 47104 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)) (.splitN 288 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2215771016666284032 .leaf .leaf)))) (.splitQ 2170735020392579072 (.splitN 288 (.splitQ 2125699024118874112 .leaf .leaf) (.splitA 61440 .leaf (.splitQ 2125699024118874112 .leaf .leaf))) (.splitN 288 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2215771016666284032 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)))))
theorem InwardFinite257to384Pass792 : InwardFinite257to384Tree792.checkFold InwardFinite257to384Box792=true := by decide +kernel
theorem InwardFinite257to384Cert792 : InwardFinite257to384Box792.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree792 InwardFinite257to384Pass792

def InwardFinite257to384Box793 : InwardFiniteBox := ⟨257,384,2260807012939988992,2431943798780067840,39936,71680⟩
def InwardFinite257to384Tree793 : InwardFiniteTree := (.splitA 54272 (.splitQ 2341871806232657920 (.splitN 288 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitQ 2296835809958952960 .leaf .leaf) (.splitQ 2296835809958952960 .leaf .leaf))) (.splitN 288 (.splitA 47104 .leaf .leaf) (.splitA 47104 (.splitQ 2386907802506362880 .leaf .leaf) (.splitQ 2386907802506362880 .leaf .leaf)))) (.splitQ 2341871806232657920 (.splitN 288 (.splitQ 2296835809958952960 .leaf .leaf) (.splitA 61440 (.splitQ 2296835809958952960 .leaf .leaf) (.splitQ 2296835809958952960 .leaf .leaf))) (.splitN 288 (.splitQ 2386907802506362880 .leaf (.splitN 264 .skip .leaf)) (.splitQ 2386907802506362880 (.splitA 61440 .leaf .leaf) (.splitA 61440 .leaf .leaf)))))
theorem InwardFinite257to384Pass793 : InwardFinite257to384Tree793.checkFold InwardFinite257to384Box793=true := by decide +kernel
theorem InwardFinite257to384Cert793 : InwardFinite257to384Box793.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree793 InwardFinite257to384Pass793

def InwardFinite257to384Box795 : InwardFiniteBox := ⟨257,384,2089670227099910144,2260807012939988992,71680,131072⟩
def InwardFinite257to384Tree795 : InwardFiniteTree := (.splitA 100352 (.splitQ 2170735020392579072 (.splitA 86016 (.splitQ 2125699024118874112 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)) (.splitQ 2125699024118874112 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf))) (.splitA 86016 (.splitQ 2215771016666284032 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)) (.splitQ 2215771016666284032 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)))) (.splitQ 2170735020392579072 (.splitQ 2125699024118874112 (.splitA 114688 .leaf .leaf) (.splitA 114688 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf))) (.splitQ 2215771016666284032 (.splitN 288 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)) (.splitN 288 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite257to384Pass795 : InwardFinite257to384Tree795.checkFold InwardFinite257to384Box795=true := by decide +kernel
theorem InwardFinite257to384Cert795 : InwardFinite257to384Box795.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree795 InwardFinite257to384Pass795

def InwardFinite257to384Box796 : InwardFiniteBox := ⟨257,384,2260807012939988992,2431943798780067840,71680,131072⟩
def InwardFinite257to384Tree796 : InwardFiniteTree := (.splitA 100352 (.splitQ 2341871806232657920 (.splitA 86016 (.splitN 288 (.splitQ 2296835809958952960 .leaf .leaf) (.splitQ 2296835809958952960 .leaf .leaf)) (.splitN 288 (.splitQ 2296835809958952960 .leaf .leaf) (.splitQ 2296835809958952960 .leaf .leaf))) (.splitA 86016 (.splitN 288 (.splitQ 2386907802506362880 .leaf .leaf) (.splitQ 2386907802506362880 .leaf .leaf)) (.splitQ 2386907802506362880 (.splitN 288 .leaf .leaf) (.splitN 288 .leaf .leaf)))) (.splitQ 2341871806232657920 (.splitQ 2296835809958952960 (.splitN 288 .leaf (.splitA 114688 .leaf .leaf)) (.splitN 288 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))) (.splitQ 2386907802506362880 (.splitN 288 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)) (.splitN 288 (.splitN 264 .skip .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite257to384Pass796 : InwardFinite257to384Tree796.checkFold InwardFinite257to384Box796=true := by decide +kernel
theorem InwardFinite257to384Cert796 : InwardFinite257to384Box796.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree796 InwardFinite257to384Pass796

end SharpKL
