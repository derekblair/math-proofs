import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box510 : InwardFiniteBox := ⟨193,200,327680,520093696,424,4032⟩
def InwardFinite129to256Tree510 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass510 : InwardFinite129to256Tree510.checkFold InwardFinite129to256Box510=true := by decide +kernel
theorem InwardFinite129to256Cert510 : InwardFinite129to256Box510.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree510 InwardFinite129to256Pass510

def InwardFinite129to256Box512 : InwardFiniteBox := ⟨193,200,520093696,133143986176,424,4032⟩
def InwardFinite129to256Tree512 : InwardFiniteTree := (.splitA 1344 .leaf .leaf)
theorem InwardFinite129to256Pass512 : InwardFinite129to256Tree512.checkFold InwardFinite129to256Box512=true := by decide +kernel
theorem InwardFinite129to256Cert512 : InwardFinite129to256Box512.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree512 InwardFinite129to256Pass512

def InwardFinite129to256Box514 : InwardFiniteBox := ⟨193,200,133143986176,8521215115264,424,4032⟩
def InwardFinite129to256Tree514 : InwardFiniteTree := (.splitA 1344 .leaf .leaf)
theorem InwardFinite129to256Pass514 : InwardFinite129to256Tree514.checkFold InwardFinite129to256Box514=true := by decide +kernel
theorem InwardFinite129to256Cert514 : InwardFinite129to256Box514.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree514 InwardFinite129to256Pass514

def InwardFinite129to256Box516 : InwardFiniteBox := ⟨193,200,8521215115264,103582791429521408,424,4032⟩
def InwardFinite129to256Tree516 : InwardFiniteTree := (.splitA 1344 (.splitA 752 (.splitQ 9570149208162304 .leaf (.splitA 544 .leaf (.splitA 640 .leaf .leaf))) (.splitA 960 (.splitQ 9570149208162304 .leaf .leaf) (.splitQ 9570149208162304 .leaf .leaf))) (.splitA 2304 (.splitQ 9570149208162304 .leaf (.splitA 1760 .leaf .leaf)) (.splitQ 9570149208162304 .leaf (.splitA 3136 .leaf .leaf))))
theorem InwardFinite129to256Pass516 : InwardFinite129to256Tree516.checkFold InwardFinite129to256Box516=true := by decide +kernel
theorem InwardFinite129to256Cert516 : InwardFinite129to256Box516.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree516 InwardFinite129to256Pass516

def InwardFinite129to256Box518 : InwardFiniteBox := ⟨193,200,103582791429521408,2305843009213693952,424,752⟩
def InwardFinite129to256Tree518 : InwardFiniteTree := (.splitN 196 (.splitQ 1044835113549955072 (.splitQ 180143985094819840 .leaf (.splitN 194 .leaf .leaf)) .leaf) (.splitQ 1044835113549955072 (.splitQ 180143985094819840 .leaf (.splitN 198 .leaf .leaf)) .leaf))
theorem InwardFinite129to256Pass518 : InwardFinite129to256Tree518.checkFold InwardFinite129to256Box518=true := by decide +kernel
theorem InwardFinite129to256Cert518 : InwardFinite129to256Box518.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree518 InwardFinite129to256Pass518

def InwardFinite129to256Box520 : InwardFiniteBox := ⟨193,200,103582791429521408,486388759756013568,752,4032⟩
def InwardFinite129to256Tree520 : InwardFiniteTree := (.splitA 1760 (.splitA 1120 (.splitQ 324259173170675712 (.splitA 912 (.splitQ 243194379878006784 .leaf .leaf) (.splitQ 243194379878006784 .leaf .leaf)) (.splitA 912 (.splitN 196 .leaf .leaf) (.splitN 196 .leaf .leaf))) (.splitQ 324259173170675712 (.splitA 1440 (.splitQ 243194379878006784 .leaf .leaf) .leaf) (.splitA 1440 (.splitA 1280 .leaf .leaf) .leaf))) (.splitA 2752 (.splitQ 324259173170675712 (.splitA 2112 .leaf (.splitQ 243194379878006784 .leaf .leaf)) (.splitA 2112 .leaf .leaf)) (.splitQ 324259173170675712 (.splitQ 180143985094819840 .leaf .leaf) (.splitA 3392 .leaf .leaf))))
theorem InwardFinite129to256Pass520 : InwardFinite129to256Tree520.checkFold InwardFinite129to256Box520=true := by decide +kernel
theorem InwardFinite129to256Cert520 : InwardFinite129to256Box520.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree520 InwardFinite129to256Pass520

def InwardFinite129to256Box523 : InwardFiniteBox := ⟨193,196,486388759756013568,2305843009213693952,752,1120⟩
def InwardFinite129to256Tree523 : InwardFiniteTree := (.splitN 194 (.splitQ 1585267068834414592 (.splitQ 612489549322387456 .leaf .leaf) .leaf) (.splitQ 1585267068834414592 (.splitQ 612489549322387456 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass523 : InwardFinite129to256Tree523.checkFold InwardFinite129to256Box523=true := by decide +kernel
theorem InwardFinite129to256Cert523 : InwardFinite129to256Box523.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree523 InwardFinite129to256Pass523

def InwardFinite129to256Box525 : InwardFiniteBox := ⟨193,196,486388759756013568,720575940379279360,1120,4032⟩
def InwardFinite129to256Tree525 : InwardFiniteTree := (.splitA 2112 (.splitA 1600 (.splitA 1344 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 1824 .leaf .leaf)) (.splitA 3072 (.splitA 2560 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)))
theorem InwardFinite129to256Pass525 : InwardFinite129to256Tree525.checkFold InwardFinite129to256Box525=true := by decide +kernel
theorem InwardFinite129to256Cert525 : InwardFinite129to256Box525.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree525 InwardFinite129to256Pass525

def InwardFinite129to256Box530 : InwardFiniteBox := ⟨193,196,720575940379279360,1080863910568919040,1120,2304⟩
def InwardFinite129to256Tree530 : InwardFiniteTree := (.splitA 1632 (.splitA 1376 (.splitN 194 .leaf .leaf) (.splitQ 900719925474099200 (.splitA 1504 .leaf .leaf) (.splitN 194 .leaf .leaf))) (.splitA 1888 (.splitQ 900719925474099200 .leaf (.splitN 194 .leaf .leaf)) (.splitQ 900719925474099200 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf))))
theorem InwardFinite129to256Pass530 : InwardFinite129to256Tree530.checkFold InwardFinite129to256Box530=true := by decide +kernel
theorem InwardFinite129to256Cert530 : InwardFinite129to256Box530.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree530 InwardFinite129to256Pass530

def InwardFinite129to256Box531 : InwardFiniteBox := ⟨193,196,1080863910568919040,1801439850948198400,1120,2304⟩
def InwardFinite129to256Tree531 : InwardFiniteTree := (.splitN 194 (.splitA 1888 (.splitA 1312 .leaf (.splitQ 1369094286720630784 (.splitA 1600 .leaf (.splitQ 1224979098644774912 .leaf .leaf)) (.splitN 193 .leaf .leaf))) (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 .leaf (.splitA 2112 .leaf .leaf)) (.splitQ 1585267068834414592 (.splitA 2112 .leaf .leaf) .leaf))) (.splitA 1888 (.splitA 1696 (.splitQ 1369094286720630784 (.splitA 1536 .leaf .leaf) .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 .leaf (.splitA 2112 .leaf .leaf)) (.splitQ 1585267068834414592 (.splitA 2112 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass531 : InwardFinite129to256Tree531.checkFold InwardFinite129to256Box531=true := by decide +kernel
theorem InwardFinite129to256Cert531 : InwardFinite129to256Box531.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree531 InwardFinite129to256Pass531

def InwardFinite129to256Box532 : InwardFiniteBox := ⟨193,196,720575940379279360,1801439850948198400,2304,3072⟩
def InwardFinite129to256Tree532 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitQ 1116892707587883008 (.splitQ 900719925474099200 (.splitA 2688 .leaf .leaf) (.splitA 2688 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf))) (.splitA 2688 (.splitQ 1224979098644774912 (.splitA 2496 .leaf .leaf) (.splitN 194 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitN 194 .leaf .leaf)))) (.splitQ 1585267068834414592 (.splitA 2688 (.splitN 194 (.splitA 2496 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitN 194 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf))) (.splitN 194 (.splitA 2688 (.splitN 193 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitA 2688 (.splitN 195 .leaf .leaf) (.splitQ 1657324662872342528 .leaf (.splitA 2880 .leaf .leaf))))))
theorem InwardFinite129to256Pass532 : InwardFinite129to256Tree532.checkFold InwardFinite129to256Box532=true := by decide +kernel
theorem InwardFinite129to256Cert532 : InwardFinite129to256Box532.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree532 InwardFinite129to256Pass532

def InwardFinite129to256Box533 : InwardFiniteBox := ⟨193,196,720575940379279360,1801439850948198400,3072,4032⟩
def InwardFinite129to256Tree533 : InwardFiniteTree := (.splitQ 1369094286720630784 (.splitQ 1116892707587883008 (.splitQ 900719925474099200 (.splitA 3520 .leaf .leaf) (.splitA 3520 .leaf .leaf)) (.splitA 3520 (.splitQ 1224979098644774912 .leaf (.splitA 3264 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf))) (.splitQ 1585267068834414592 (.splitA 3520 (.splitQ 1513209474796486656 (.splitN 194 .leaf .leaf) (.splitN 194 .leaf .leaf)) (.splitQ 1513209474796486656 (.splitQ 1441151880758558720 .leaf .leaf) .leaf)) (.splitA 3520 (.splitN 194 (.splitQ 1657324662872342528 .leaf (.splitA 3264 .leaf .leaf)) (.splitQ 1657324662872342528 .leaf (.splitA 3264 .leaf .leaf))) (.splitN 194 (.splitQ 1729382256910270464 (.splitQ 1657324662872342528 .leaf .leaf) .leaf) (.splitQ 1729382256910270464 (.splitA 3776 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass533 : InwardFinite129to256Tree533.checkFold InwardFinite129to256Box533=true := by decide +kernel
theorem InwardFinite129to256Cert533 : InwardFinite129to256Box533.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree533 InwardFinite129to256Pass533

def InwardFinite129to256Box534 : InwardFiniteBox := ⟨193,196,1801439850948198400,2305843009213693952,1120,4032⟩
def InwardFinite129to256Tree534 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass534 : InwardFinite129to256Tree534.checkFold InwardFinite129to256Box534=true := by decide +kernel
theorem InwardFinite129to256Cert534 : InwardFinite129to256Box534.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree534 InwardFinite129to256Pass534

def InwardFinite129to256Box536 : InwardFiniteBox := ⟨197,200,486388759756013568,2305843009213693952,752,1120⟩
def InwardFinite129to256Tree536 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 992 .leaf .leaf) (.splitN 198 .leaf .leaf))
theorem InwardFinite129to256Pass536 : InwardFinite129to256Tree536.checkFold InwardFinite129to256Box536=true := by decide +kernel
theorem InwardFinite129to256Cert536 : InwardFinite129to256Box536.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree536 InwardFinite129to256Pass536

def InwardFinite129to256Box538 : InwardFiniteBox := ⟨197,200,486388759756013568,1044835113549955072,1120,4032⟩
def InwardFinite129to256Tree538 : InwardFiniteTree := (.splitA 2112 (.splitA 1600 (.splitQ 720575940379279360 (.splitA 1344 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 1344 (.splitN 198 .leaf .leaf) (.splitQ 864691128455135232 .leaf (.splitN 198 .leaf .leaf)))) (.splitQ 720575940379279360 (.splitA 1824 .leaf .leaf) (.splitA 1824 (.splitQ 864691128455135232 .leaf (.splitN 198 .leaf .leaf)) (.splitQ 864691128455135232 .leaf (.splitQ 972777519512027136 .leaf .leaf))))) (.splitA 3072 (.splitQ 720575940379279360 (.splitA 2560 .leaf .leaf) (.splitA 2560 (.splitQ 864691128455135232 .leaf (.splitA 2304 .leaf .leaf)) (.splitQ 864691128455135232 .leaf .leaf))) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 864691128455135232 .leaf (.splitA 3520 .leaf .leaf)))))
theorem InwardFinite129to256Pass538 : InwardFinite129to256Tree538.checkFold InwardFinite129to256Box538=true := by decide +kernel
theorem InwardFinite129to256Cert538 : InwardFinite129to256Box538.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree538 InwardFinite129to256Pass538

def InwardFinite129to256Box543 : InwardFiniteBox := ⟨197,198,1044835113549955072,1945555039024054272,1120,2304⟩
def InwardFinite129to256Tree543 : InwardFiniteTree := (.splitA 1888 (.splitQ 1152921504606846976 (.splitA 1504 .leaf .leaf) (.splitQ 1297036692682702848 (.splitA 1504 .leaf .leaf) (.splitN 197 (.splitA 1312 .leaf (.splitQ 1441151880758558720 .leaf .leaf)) (.splitA 1312 .leaf (.splitQ 1441151880758558720 .leaf .leaf))))) (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitQ 1585267068834414592 .leaf .leaf) .skip)))
theorem InwardFinite129to256Pass543 : InwardFinite129to256Tree543.checkFold InwardFinite129to256Box543=true := by decide +kernel
theorem InwardFinite129to256Cert543 : InwardFinite129to256Box543.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree543 InwardFinite129to256Pass543

def InwardFinite129to256Box544 : InwardFiniteBox := ⟨199,200,1044835113549955072,1945555039024054272,1120,2304⟩
def InwardFinite129to256Tree544 : InwardFiniteTree := (.splitA 1888 (.splitQ 1152921504606846976 (.splitA 1504 .leaf .leaf) (.splitQ 1297036692682702848 (.splitA 1504 .leaf .leaf) (.splitN 199 (.splitA 1312 .leaf (.splitQ 1441151880758558720 .leaf .leaf)) (.splitA 1312 .leaf (.splitQ 1441151880758558720 .leaf .leaf))))) (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitQ 1657324662872342528 (.splitA 2112 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass544 : InwardFinite129to256Tree544.checkFold InwardFinite129to256Box544=true := by decide +kernel
theorem InwardFinite129to256Cert544 : InwardFinite129to256Box544.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree544 InwardFinite129to256Pass544

def InwardFinite129to256Box545 : InwardFiniteBox := ⟨197,200,1044835113549955072,1945555039024054272,2304,3072⟩
def InwardFinite129to256Tree545 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 2688 (.splitQ 1152921504606846976 .leaf (.splitA 2496 .leaf .leaf)) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 2688 (.splitN 198 .leaf .leaf) (.splitN 198 .leaf .leaf))) (.splitQ 1657324662872342528 (.splitA 2688 (.splitN 198 (.splitA 2496 .leaf .leaf) (.splitA 2496 .leaf .leaf)) (.splitN 198 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf))) (.splitQ 1873497444986126336 (.splitN 198 (.splitQ 1801439850948198400 (.splitA 2688 .leaf (.splitA 2880 .leaf .leaf)) .skip) (.splitA 2688 (.splitN 199 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf))) .skip)))
theorem InwardFinite129to256Pass545 : InwardFinite129to256Tree545.checkFold InwardFinite129to256Box545=true := by decide +kernel
theorem InwardFinite129to256Cert545 : InwardFinite129to256Box545.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree545 InwardFinite129to256Pass545

end SharpKL
