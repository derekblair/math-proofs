import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box401 : InwardFiniteBox := ⟨177,184,133143986176,8521215115264,528,5504⟩
def InwardFinite129to256Tree401 : InwardFiniteTree := (.splitA 1728 .leaf .leaf)
theorem InwardFinite129to256Pass401 : InwardFinite129to256Tree401.checkFold InwardFinite129to256Box401=true := by decide +kernel
theorem InwardFinite129to256Cert401 : InwardFinite129to256Box401.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree401 InwardFinite129to256Pass401

def InwardFinite129to256Box403 : InwardFiniteBox := ⟨177,184,8521215115264,103582791429521408,528,5504⟩
def InwardFinite129to256Tree403 : InwardFiniteTree := (.splitA 1728 (.splitA 944 (.splitA 736 (.splitQ 9570149208162304 .leaf (.splitA 624 .leaf .leaf)) (.splitQ 9570149208162304 .leaf .leaf)) (.splitA 1280 (.splitQ 9570149208162304 .leaf .leaf) (.splitQ 9570149208162304 .leaf .leaf))) (.splitA 3072 (.splitQ 9570149208162304 .leaf (.splitA 2240 .leaf .leaf)) (.splitQ 9570149208162304 .leaf (.splitQ 56294995342131200 .leaf .leaf))))
theorem InwardFinite129to256Pass403 : InwardFinite129to256Tree403.checkFold InwardFinite129to256Box403=true := by decide +kernel
theorem InwardFinite129to256Cert403 : InwardFinite129to256Box403.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree403 InwardFinite129to256Pass403

def InwardFinite129to256Box405 : InwardFiniteBox := ⟨177,184,103582791429521408,2305843009213693952,528,944⟩
def InwardFinite129to256Tree405 : InwardFiniteTree := (.splitN 180 (.splitQ 225179981368524800 (.splitA 736 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 178 .leaf (.splitQ 828662331436171264 (.splitA 624 .leaf (.splitQ 432345564227567616 .leaf .leaf)) .leaf)) .leaf)) (.splitQ 225179981368524800 (.splitA 736 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 182 (.splitQ 828662331436171264 (.splitA 624 .leaf (.splitQ 432345564227567616 .leaf .leaf)) .leaf) (.splitQ 342273571680157696 .leaf .leaf)) .leaf)))
theorem InwardFinite129to256Pass405 : InwardFinite129to256Tree405.checkFold InwardFinite129to256Box405=true := by decide +kernel
theorem InwardFinite129to256Cert405 : InwardFinite129to256Box405.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree405 InwardFinite129to256Pass405

def InwardFinite129to256Box407 : InwardFiniteBox := ⟨177,184,103582791429521408,486388759756013568,944,5504⟩
def InwardFinite129to256Tree407 : InwardFiniteTree := (.splitA 2240 (.splitA 1504 (.splitA 1184 (.splitQ 324259173170675712 (.splitQ 243194379878006784 (.splitQ 198158383604301824 .leaf .leaf) .leaf) (.splitN 180 .leaf .leaf)) (.splitQ 324259173170675712 (.splitQ 243194379878006784 .leaf .leaf) (.splitN 180 (.splitA 1344 .leaf .leaf) (.splitA 1344 .leaf .leaf)))) (.splitQ 324259173170675712 (.splitA 1824 (.splitQ 243194379878006784 .leaf .leaf) (.splitQ 243194379878006784 .leaf .leaf)) (.splitA 1824 (.splitQ 432345564227567616 .leaf .leaf) .leaf))) (.splitA 3520 (.splitQ 324259173170675712 (.splitA 2880 (.splitQ 243194379878006784 .leaf .leaf) .leaf) (.splitA 2880 .leaf .leaf)) (.splitQ 324259173170675712 (.splitQ 180143985094819840 .leaf (.splitA 4224 .leaf .leaf)) (.splitA 4224 .leaf .leaf))))
theorem InwardFinite129to256Pass407 : InwardFinite129to256Tree407.checkFold InwardFinite129to256Box407=true := by decide +kernel
theorem InwardFinite129to256Cert407 : InwardFinite129to256Box407.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree407 InwardFinite129to256Pass407

def InwardFinite129to256Box410 : InwardFiniteBox := ⟨177,180,486388759756013568,2305843009213693952,944,1504⟩
def InwardFinite129to256Tree410 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 1184 .leaf (.splitA 1344 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitN 178 (.splitQ 1369094286720630784 (.splitQ 828662331436171264 .leaf .leaf) .leaf) (.splitQ 900719925474099200 (.splitA 1344 .leaf .leaf) .leaf)) .skip))
theorem InwardFinite129to256Pass410 : InwardFinite129to256Tree410.checkFold InwardFinite129to256Box410=true := by decide +kernel
theorem InwardFinite129to256Cert410 : InwardFinite129to256Box410.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree410 InwardFinite129to256Pass410

def InwardFinite129to256Box413 : InwardFiniteBox := ⟨177,180,486388759756013568,1044835113549955072,1504,2880⟩
def InwardFinite129to256Tree413 : InwardFiniteTree := (.splitA 1984 (.splitQ 720575940379279360 (.splitA 1728 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 1728 (.splitQ 864691128455135232 .leaf (.splitN 178 .leaf .leaf)) (.splitQ 864691128455135232 .leaf (.splitN 178 .leaf .leaf)))) (.splitQ 720575940379279360 (.splitA 2368 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 2368 (.splitQ 864691128455135232 (.splitA 2112 .leaf .leaf) (.splitN 178 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf))) (.splitQ 864691128455135232 (.splitA 2624 .leaf .leaf) (.splitA 2624 (.splitQ 972777519512027136 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass413 : InwardFinite129to256Tree413.checkFold InwardFinite129to256Box413=true := by decide +kernel
theorem InwardFinite129to256Cert413 : InwardFinite129to256Box413.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree413 InwardFinite129to256Pass413

def InwardFinite129to256Box414 : InwardFiniteBox := ⟨177,180,486388759756013568,1044835113549955072,2880,5504⟩
def InwardFinite129to256Tree414 : InwardFiniteTree := (.splitA 3840 (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 864691128455135232 (.splitA 3328 .leaf .leaf) (.splitA 3328 (.splitQ 972777519512027136 .leaf .leaf) .leaf))) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 864691128455135232 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf))))
theorem InwardFinite129to256Pass414 : InwardFinite129to256Tree414.checkFold InwardFinite129to256Box414=true := by decide +kernel
theorem InwardFinite129to256Cert414 : InwardFinite129to256Box414.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree414 InwardFinite129to256Pass414

def InwardFinite129to256Box420 : InwardFiniteBox := ⟨177,180,1044835113549955072,1657324662872342528,1504,2496⟩
def InwardFinite129to256Tree420 : InwardFiniteTree := (.splitN 178 (.splitA 2112 (.splitQ 1297036692682702848 (.splitA 1920 (.splitA 1792 .leaf .leaf) .leaf) (.splitN 177 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf))) (.splitA 2112 (.splitQ 1297036692682702848 (.splitA 1920 (.splitA 1792 .leaf .leaf) .leaf) (.splitN 179 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf))))
theorem InwardFinite129to256Pass420 : InwardFinite129to256Tree420.checkFold InwardFinite129to256Box420=true := by decide +kernel
theorem InwardFinite129to256Cert420 : InwardFinite129to256Box420.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree420 InwardFinite129to256Pass420

def InwardFinite129to256Box421 : InwardFiniteBox := ⟨177,180,1044835113549955072,1657324662872342528,2496,3072⟩
def InwardFinite129to256Tree421 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 2752 (.splitQ 1152921504606846976 .leaf (.splitN 178 .leaf .leaf)) (.splitQ 1152921504606846976 .leaf (.splitN 178 .leaf .leaf))) (.splitN 178 (.splitQ 1441151880758558720 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf (.splitQ 1513209474796486656 .leaf .leaf))) (.splitQ 1441151880758558720 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf (.splitQ 1513209474796486656 .leaf .leaf)))))
theorem InwardFinite129to256Pass421 : InwardFinite129to256Tree421.checkFold InwardFinite129to256Box421=true := by decide +kernel
theorem InwardFinite129to256Cert421 : InwardFinite129to256Box421.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree421 InwardFinite129to256Pass421

def InwardFinite129to256Box422 : InwardFiniteBox := ⟨177,180,1044835113549955072,1657324662872342528,3072,3840⟩
def InwardFinite129to256Tree422 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 3456 (.splitQ 1152921504606846976 .leaf (.splitN 178 .leaf .leaf)) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitQ 1513209474796486656 (.splitA 3456 (.splitN 178 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitN 178 .leaf .leaf) (.splitN 178 .leaf .leaf))) (.splitN 178 (.splitA 3456 (.splitN 177 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitA 3456 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)))))
theorem InwardFinite129to256Pass422 : InwardFinite129to256Tree422.checkFold InwardFinite129to256Box422=true := by decide +kernel
theorem InwardFinite129to256Cert422 : InwardFinite129to256Box422.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree422 InwardFinite129to256Pass422

def InwardFinite129to256Box423 : InwardFiniteBox := ⟨177,180,1044835113549955072,1657324662872342528,3840,5504⟩
def InwardFinite129to256Tree423 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 4480 (.splitQ 1152921504606846976 .leaf (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1152921504606846976 .leaf (.splitA 4992 .leaf .leaf))) (.splitA 4480 (.splitQ 1369094286720630784 .leaf (.splitN 178 .leaf .leaf)) (.splitA 4992 .leaf .leaf))) (.splitA 4480 (.splitN 178 (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 .leaf .leaf) .leaf) (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 .leaf .leaf) .leaf)) (.splitA 4992 (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 .leaf .leaf) (.splitN 178 .leaf .leaf)) (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass423 : InwardFinite129to256Tree423.checkFold InwardFinite129to256Box423=true := by decide +kernel
theorem InwardFinite129to256Cert423 : InwardFinite129to256Box423.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree423 InwardFinite129to256Pass423

def InwardFinite129to256Box424 : InwardFiniteBox := ⟨177,180,1657324662872342528,1945555039024054272,1504,5504⟩
def InwardFinite129to256Tree424 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass424 : InwardFinite129to256Tree424.checkFold InwardFinite129to256Box424=true := by decide +kernel
theorem InwardFinite129to256Cert424 : InwardFinite129to256Box424.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree424 InwardFinite129to256Pass424

def InwardFinite129to256Box425 : InwardFiniteBox := ⟨177,180,1945555039024054272,2305843009213693952,1504,5504⟩
def InwardFinite129to256Tree425 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass425 : InwardFinite129to256Tree425.checkFold InwardFinite129to256Box425=true := by decide +kernel
theorem InwardFinite129to256Cert425 : InwardFinite129to256Box425.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree425 InwardFinite129to256Pass425

def InwardFinite129to256Box427 : InwardFiniteBox := ⟨181,184,486388759756013568,2305843009213693952,944,1504⟩
def InwardFinite129to256Tree427 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 1184 (.splitN 182 .leaf .leaf) (.splitA 1344 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitN 182 (.splitQ 900719925474099200 (.splitA 1344 .leaf .leaf) .leaf) (.splitQ 900719925474099200 (.splitA 1344 .leaf .leaf) .leaf)) .skip))
theorem InwardFinite129to256Pass427 : InwardFinite129to256Tree427.checkFold InwardFinite129to256Box427=true := by decide +kernel
theorem InwardFinite129to256Cert427 : InwardFinite129to256Box427.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree427 InwardFinite129to256Pass427

def InwardFinite129to256Box430 : InwardFiniteBox := ⟨181,184,486388759756013568,1044835113549955072,1504,2880⟩
def InwardFinite129to256Tree430 : InwardFiniteTree := (.splitA 1984 (.splitQ 720575940379279360 (.splitA 1728 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 1728 (.splitQ 864691128455135232 .leaf (.splitN 182 .leaf .leaf)) (.splitQ 864691128455135232 .leaf (.splitN 182 .leaf .leaf)))) (.splitQ 720575940379279360 (.splitA 2368 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 2368 (.splitQ 864691128455135232 (.splitA 2112 .leaf .leaf) (.splitN 182 (.splitQ 972777519512027136 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf))) (.splitQ 864691128455135232 .leaf (.splitA 2624 .leaf .leaf)))))
theorem InwardFinite129to256Pass430 : InwardFinite129to256Tree430.checkFold InwardFinite129to256Box430=true := by decide +kernel
theorem InwardFinite129to256Cert430 : InwardFinite129to256Box430.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree430 InwardFinite129to256Pass430

def InwardFinite129to256Box431 : InwardFiniteBox := ⟨181,184,486388759756013568,1044835113549955072,2880,5504⟩
def InwardFinite129to256Tree431 : InwardFiniteTree := (.splitA 3840 (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 864691128455135232 (.splitA 3328 .leaf .leaf) (.splitA 3328 .leaf .leaf))) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 864691128455135232 (.splitA 4480 .leaf .leaf) (.splitA 4480 .leaf .leaf))))
theorem InwardFinite129to256Pass431 : InwardFinite129to256Tree431.checkFold InwardFinite129to256Box431=true := by decide +kernel
theorem InwardFinite129to256Cert431 : InwardFinite129to256Box431.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree431 InwardFinite129to256Pass431

def InwardFinite129to256Box436 : InwardFiniteBox := ⟨181,182,1044835113549955072,1945555039024054272,1504,3072⟩
def InwardFinite129to256Tree436 : InwardFiniteTree := (.splitQ 1657324662872342528 (.splitA 2496 (.splitA 2112 (.splitQ 1297036692682702848 (.splitA 1792 .leaf (.splitQ 1152921504606846976 .leaf .leaf)) (.splitN 181 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf (.splitA 2752 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 2752 .leaf .leaf) (.splitA 2752 (.splitN 181 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf))))) .skip)
theorem InwardFinite129to256Pass436 : InwardFinite129to256Tree436.checkFold InwardFinite129to256Box436=true := by decide +kernel
theorem InwardFinite129to256Cert436 : InwardFinite129to256Box436.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree436 InwardFinite129to256Pass436

def InwardFinite129to256Box437 : InwardFiniteBox := ⟨183,184,1044835113549955072,1945555039024054272,1504,3072⟩
def InwardFinite129to256Tree437 : InwardFiniteTree := (.splitA 2496 (.splitQ 1441151880758558720 (.splitA 2112 (.splitA 1920 (.splitQ 1152921504606846976 .leaf (.splitA 1792 .leaf .leaf)) (.splitQ 1297036692682702848 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf .leaf) .leaf)) (.splitQ 1801439850948198400 (.splitA 2112 .leaf (.splitQ 1585267068834414592 .leaf .leaf)) .skip)) (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 2752 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 2752 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitQ 1585267068834414592 (.splitA 2752 .leaf .leaf) (.splitQ 1729382256910270464 (.splitA 2752 .leaf .leaf) .skip)) .skip)))
theorem InwardFinite129to256Pass437 : InwardFinite129to256Tree437.checkFold InwardFinite129to256Box437=true := by decide +kernel
theorem InwardFinite129to256Cert437 : InwardFinite129to256Box437.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree437 InwardFinite129to256Pass437

end SharpKL
