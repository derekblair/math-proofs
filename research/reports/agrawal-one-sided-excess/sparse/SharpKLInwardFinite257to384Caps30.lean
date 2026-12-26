import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box763 : InwardFiniteBox := ⟨257,384,34902897112121344,103582791429521408,39936,131072⟩
def InwardFinite257to384Tree763 : InwardFiniteTree := (.splitA 71680 (.splitQ 60798594969501696 (.splitA 54272 .leaf .leaf) (.splitA 54272 (.splitQ 76561193665298432 .leaf .leaf) (.splitQ 76561193665298432 .leaf .leaf))) (.splitQ 60798594969501696 (.splitQ 47287796087390208 (.splitA 100352 .leaf .leaf) (.splitA 100352 .leaf .leaf)) (.splitQ 76561193665298432 (.splitA 100352 .leaf .leaf) (.splitA 100352 (.splitQ 90071992547409920 .leaf .leaf) (.splitQ 90071992547409920 .leaf .leaf)))))
theorem InwardFinite257to384Pass763 : InwardFinite257to384Tree763.checkFold InwardFinite257to384Box763=true := by decide +kernel
theorem InwardFinite257to384Cert763 : InwardFinite257to384Box763.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree763 InwardFinite257to384Pass763

def InwardFinite257to384Box764 : InwardFiniteBox := ⟨257,384,103582791429521408,279223176896970752,39936,131072⟩
def InwardFinite257to384Tree764 : InwardFiniteTree := (.splitQ 171136785840078848 (.splitA 71680 (.splitQ 130604389193744384 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf)) (.splitQ 130604389193744384 (.splitA 100352 .leaf (.splitQ 117093590311632896 .leaf .leaf)) (.splitA 100352 (.splitQ 153122387330596864 .leaf .leaf) (.splitQ 153122387330596864 .leaf .leaf)))) (.splitA 71680 (.splitQ 225179981368524800 (.splitA 54272 (.splitQ 198158383604301824 .leaf .leaf) (.splitQ 198158383604301824 .leaf .leaf)) (.splitA 54272 (.splitQ 252201579132747776 .leaf .leaf) (.splitQ 252201579132747776 .leaf .leaf))) (.splitQ 225179981368524800 (.splitA 100352 (.splitQ 198158383604301824 .leaf .leaf) (.splitQ 198158383604301824 .leaf .leaf)) (.splitA 100352 (.splitQ 252201579132747776 .leaf .leaf) (.splitQ 252201579132747776 .leaf .leaf)))))
theorem InwardFinite257to384Pass764 : InwardFinite257to384Tree764.checkFold InwardFinite257to384Box764=true := by decide +kernel
theorem InwardFinite257to384Cert764 : InwardFinite257to384Box764.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree764 InwardFinite257to384Pass764

def InwardFinite257to384Box766 : InwardFiniteBox := ⟨257,384,279223176896970752,495395959010754560,39936,131072⟩
def InwardFinite257to384Tree766 : InwardFiniteTree := (.splitQ 387309567953862656 (.splitA 71680 (.splitQ 333266372425416704 (.splitA 54272 .leaf (.splitQ 306244774661193728 .leaf .leaf)) (.splitA 54272 .leaf (.splitQ 360287970189639680 .leaf .leaf))) (.splitQ 333266372425416704 (.splitA 100352 (.splitQ 306244774661193728 .leaf .leaf) (.splitQ 306244774661193728 .leaf .leaf)) (.splitA 100352 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)))) (.splitA 71680 (.splitQ 441352763482308608 (.splitA 54272 .leaf .leaf) (.splitA 54272 .leaf .leaf)) (.splitQ 441352763482308608 (.splitA 100352 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitA 100352 (.splitQ 468374361246531584 .leaf .leaf) (.splitQ 468374361246531584 .leaf .leaf)))))
theorem InwardFinite257to384Pass766 : InwardFinite257to384Tree766.checkFold InwardFinite257to384Box766=true := by decide +kernel
theorem InwardFinite257to384Cert766 : InwardFinite257to384Box766.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree766 InwardFinite257to384Pass766

def InwardFinite257to384Box767 : InwardFiniteBox := ⟨257,384,495395959010754560,720575940379279360,39936,131072⟩
def InwardFinite257to384Tree767 : InwardFiniteTree := (.splitA 71680 (.splitQ 603482350067646464 (.splitA 54272 (.splitQ 549439154539200512 .leaf .leaf) (.splitQ 549439154539200512 .leaf .leaf)) (.splitA 54272 (.splitQ 657525545596092416 .leaf (.splitA 47104 .leaf .leaf)) (.splitQ 657525545596092416 .leaf (.splitQ 684547143360315392 .leaf .leaf)))) (.splitQ 603482350067646464 (.splitQ 549439154539200512 (.splitA 100352 (.splitQ 522417556774977536 .leaf .leaf) (.splitQ 522417556774977536 .leaf .leaf)) (.splitA 100352 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf))) (.splitQ 657525545596092416 (.splitA 100352 (.splitA 86016 .leaf .leaf) (.splitQ 630503947831869440 .leaf .leaf)) (.splitA 100352 (.splitQ 684547143360315392 .leaf .leaf) (.splitQ 684547143360315392 .leaf .leaf)))))
theorem InwardFinite257to384Pass767 : InwardFinite257to384Tree767.checkFold InwardFinite257to384Box767=true := by decide +kernel
theorem InwardFinite257to384Cert767 : InwardFinite257to384Box767.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree767 InwardFinite257to384Pass767

def InwardFinite257to384Box772 : InwardFiniteBox := ⟨257,384,720575940379279360,891712726219358208,39936,131072⟩
def InwardFinite257to384Tree772 : InwardFiniteTree := (.splitA 71680 (.splitQ 801640733671948288 (.splitA 54272 (.splitQ 756604737398243328 .leaf .leaf) (.splitQ 756604737398243328 .leaf .leaf)) (.splitA 54272 (.splitQ 846676729945653248 .leaf .leaf) (.splitQ 846676729945653248 .leaf .leaf))) (.splitQ 801640733671948288 (.splitA 100352 (.splitQ 756604737398243328 .leaf (.splitA 86016 .leaf .leaf)) (.splitQ 756604737398243328 .leaf (.splitQ 783626335162466304 .leaf .leaf))) (.splitA 100352 (.splitQ 846676729945653248 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 846676729945653248 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite257to384Pass772 : InwardFinite257to384Tree772.checkFold InwardFinite257to384Box772=true := by decide +kernel
theorem InwardFinite257to384Cert772 : InwardFinite257to384Box772.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree772 InwardFinite257to384Pass772

def InwardFinite257to384Box773 : InwardFiniteBox := ⟨257,384,891712726219358208,1062849512059437056,39936,131072⟩
def InwardFinite257to384Tree773 : InwardFiniteTree := (.splitA 71680 (.splitQ 972777519512027136 (.splitA 54272 (.splitA 47104 .leaf .leaf) (.splitQ 927741523238322176 .leaf .leaf)) (.splitA 54272 (.splitQ 1017813515785732096 .leaf .leaf) (.splitQ 1017813515785732096 .leaf .leaf))) (.splitQ 972777519512027136 (.splitA 100352 (.splitQ 927741523238322176 .leaf (.splitA 86016 .leaf .leaf)) (.splitQ 927741523238322176 .leaf (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 1017813515785732096 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 1017813515785732096 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)))))
theorem InwardFinite257to384Pass773 : InwardFinite257to384Tree773.checkFold InwardFinite257to384Box773=true := by decide +kernel
theorem InwardFinite257to384Cert773 : InwardFinite257to384Box773.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree773 InwardFinite257to384Pass773

end SharpKL
