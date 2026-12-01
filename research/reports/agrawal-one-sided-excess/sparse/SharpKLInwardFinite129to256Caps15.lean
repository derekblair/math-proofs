import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box546 : InwardFiniteBox := ⟨197,200,1044835113549955072,1945555039024054272,3072,4032⟩
def InwardFinite129to256Tree546 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 3520 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 3520 (.splitA 3264 .leaf .leaf) .leaf)) (.splitQ 1657324662872342528 (.splitA 3520 (.splitQ 1585267068834414592 (.splitN 198 .leaf .leaf) (.splitN 198 .leaf .leaf)) (.splitQ 1585267068834414592 (.splitA 3776 .leaf .leaf) .leaf)) (.splitQ 1873497444986126336 (.splitA 3520 (.splitN 198 (.splitQ 1801439850948198400 (.splitA 3264 .leaf .leaf) .skip) (.splitQ 1729382256910270464 .leaf (.splitA 3264 .leaf .leaf))) (.splitN 198 (.splitQ 1801439850948198400 (.splitA 3776 .leaf .leaf) .skip) (.splitQ 1801439850948198400 (.splitA 3776 .leaf .leaf) .leaf))) .skip)))
theorem InwardFinite129to256Pass546 : InwardFinite129to256Tree546.checkFold InwardFinite129to256Box546=true := by decide +kernel
theorem InwardFinite129to256Cert546 : InwardFinite129to256Box546.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree546 InwardFinite129to256Pass546

def InwardFinite129to256Box547 : InwardFiniteBox := ⟨197,200,1945555039024054272,2305843009213693952,1120,4032⟩
def InwardFinite129to256Tree547 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass547 : InwardFinite129to256Tree547.checkFold InwardFinite129to256Box547=true := by decide +kernel
theorem InwardFinite129to256Cert547 : InwardFinite129to256Box547.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree547 InwardFinite129to256Pass547

def InwardFinite129to256Box549 : InwardFiniteBox := ⟨201,208,16,327680,200,4032⟩
def InwardFinite129to256Tree549 : InwardFiniteTree := (.splitA 896 .leaf .leaf)
theorem InwardFinite129to256Pass549 : InwardFinite129to256Tree549.checkFold InwardFinite129to256Box549=true := by decide +kernel
theorem InwardFinite129to256Cert549 : InwardFinite129to256Box549.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree549 InwardFinite129to256Pass549

def InwardFinite129to256Box551 : InwardFiniteBox := ⟨201,208,327680,2305843009213693952,200,424⟩
def InwardFinite129to256Tree551 : InwardFiniteTree := (.splitQ 520093696 .leaf (.splitQ 133143986176 .leaf (.splitQ 8521215115264 .leaf (.splitQ 4362862139015168 .leaf .leaf))))
theorem InwardFinite129to256Pass551 : InwardFinite129to256Tree551.checkFold InwardFinite129to256Box551=true := by decide +kernel
theorem InwardFinite129to256Cert551 : InwardFinite129to256Box551.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree551 InwardFinite129to256Pass551

def InwardFinite129to256Box553 : InwardFiniteBox := ⟨201,208,327680,520093696,424,4032⟩
def InwardFinite129to256Tree553 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass553 : InwardFinite129to256Tree553.checkFold InwardFinite129to256Box553=true := by decide +kernel
theorem InwardFinite129to256Cert553 : InwardFinite129to256Box553.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree553 InwardFinite129to256Pass553

def InwardFinite129to256Box555 : InwardFiniteBox := ⟨201,208,520093696,133143986176,424,4032⟩
def InwardFinite129to256Tree555 : InwardFiniteTree := (.splitA 1344 .leaf .leaf)
theorem InwardFinite129to256Pass555 : InwardFinite129to256Tree555.checkFold InwardFinite129to256Box555=true := by decide +kernel
theorem InwardFinite129to256Cert555 : InwardFinite129to256Box555.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree555 InwardFinite129to256Pass555

def InwardFinite129to256Box557 : InwardFiniteBox := ⟨201,208,133143986176,8521215115264,424,4032⟩
def InwardFinite129to256Tree557 : InwardFiniteTree := (.splitA 1344 .leaf .leaf)
theorem InwardFinite129to256Pass557 : InwardFinite129to256Tree557.checkFold InwardFinite129to256Box557=true := by decide +kernel
theorem InwardFinite129to256Cert557 : InwardFinite129to256Box557.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree557 InwardFinite129to256Pass557

def InwardFinite129to256Box559 : InwardFiniteBox := ⟨201,208,8521215115264,103582791429521408,424,4032⟩
def InwardFinite129to256Tree559 : InwardFiniteTree := (.splitA 1344 (.splitA 752 (.splitA 544 (.splitQ 9570149208162304 .leaf .leaf) (.splitQ 9570149208162304 .leaf (.splitA 640 .leaf .leaf))) (.splitA 960 (.splitQ 9570149208162304 .leaf .leaf) (.splitQ 9570149208162304 .leaf .leaf))) (.splitA 2304 (.splitQ 9570149208162304 .leaf (.splitA 1760 .leaf .leaf)) (.splitQ 9570149208162304 .leaf (.splitA 3136 .leaf .leaf))))
theorem InwardFinite129to256Pass559 : InwardFinite129to256Tree559.checkFold InwardFinite129to256Box559=true := by decide +kernel
theorem InwardFinite129to256Cert559 : InwardFinite129to256Box559.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree559 InwardFinite129to256Pass559

def InwardFinite129to256Box561 : InwardFiniteBox := ⟨201,208,103582791429521408,2305843009213693952,424,752⟩
def InwardFinite129to256Tree561 : InwardFiniteTree := (.splitN 204 (.splitQ 225179981368524800 (.splitA 640 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 202 .leaf .leaf) .leaf)) (.splitQ 225179981368524800 (.splitA 640 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 206 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass561 : InwardFinite129to256Tree561.checkFold InwardFinite129to256Box561=true := by decide +kernel
theorem InwardFinite129to256Cert561 : InwardFinite129to256Box561.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree561 InwardFinite129to256Pass561

def InwardFinite129to256Box563 : InwardFiniteBox := ⟨201,208,103582791429521408,486388759756013568,752,4032⟩
def InwardFinite129to256Tree563 : InwardFiniteTree := (.splitA 1760 (.splitA 1120 (.splitQ 324259173170675712 (.splitA 912 (.splitQ 243194379878006784 .leaf .leaf) (.splitQ 243194379878006784 .leaf .leaf)) (.splitA 912 (.splitN 204 .leaf .leaf) (.splitN 204 .leaf .leaf))) (.splitQ 324259173170675712 (.splitA 1440 (.splitQ 243194379878006784 .leaf .leaf) .leaf) (.splitA 1440 (.splitA 1280 .leaf .leaf) .leaf))) (.splitA 2752 (.splitQ 324259173170675712 (.splitA 2112 .leaf .leaf) (.splitA 2112 .leaf .leaf)) (.splitQ 324259173170675712 (.splitQ 180143985094819840 .leaf .leaf) (.splitA 3392 .leaf .leaf))))
theorem InwardFinite129to256Pass563 : InwardFinite129to256Tree563.checkFold InwardFinite129to256Box563=true := by decide +kernel
theorem InwardFinite129to256Cert563 : InwardFinite129to256Box563.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree563 InwardFinite129to256Pass563

def InwardFinite129to256Box567 : InwardFiniteBox := ⟨201,204,486388759756013568,2305843009213693952,752,992⟩
def InwardFinite129to256Tree567 : InwardFiniteTree := (.splitQ 720575940379279360 .leaf .leaf)
theorem InwardFinite129to256Pass567 : InwardFinite129to256Tree567.checkFold InwardFinite129to256Box567=true := by decide +kernel
theorem InwardFinite129to256Cert567 : InwardFinite129to256Box567.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree567 InwardFinite129to256Pass567

def InwardFinite129to256Box569 : InwardFiniteBox := ⟨201,204,486388759756013568,720575940379279360,992,2752⟩
def InwardFinite129to256Tree569 : InwardFiniteTree := (.splitA 1664 (.splitA 1312 (.splitA 1120 .leaf .leaf) (.splitA 1472 .leaf .leaf)) (.splitA 2016 (.splitQ 612489549322387456 .leaf .leaf) (.splitA 2368 .leaf .leaf)))
theorem InwardFinite129to256Pass569 : InwardFinite129to256Tree569.checkFold InwardFinite129to256Box569=true := by decide +kernel
theorem InwardFinite129to256Cert569 : InwardFinite129to256Box569.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree569 InwardFinite129to256Pass569

def InwardFinite129to256Box571 : InwardFiniteBox := ⟨201,204,720575940379279360,972777519512027136,992,2752⟩
def InwardFinite129to256Tree571 : InwardFiniteTree := (.splitA 1664 (.splitA 1312 (.splitN 202 .leaf .leaf) (.splitA 1472 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf))) (.splitA 2016 (.splitA 1824 .leaf .leaf) (.splitA 2368 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf))))
theorem InwardFinite129to256Pass571 : InwardFinite129to256Tree571.checkFold InwardFinite129to256Box571=true := by decide +kernel
theorem InwardFinite129to256Cert571 : InwardFinite129to256Box571.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree571 InwardFinite129to256Pass571

def InwardFinite129to256Box574 : InwardFiniteBox := ⟨201,204,972777519512027136,1873497444986126336,992,2016⟩
def InwardFinite129to256Tree574 : InwardFiniteTree := (.splitN 202 (.splitA 1728 (.splitQ 1080863910568919040 (.splitA 1344 .leaf .leaf) (.splitA 1152 .leaf (.splitQ 1224979098644774912 (.splitA 1440 .leaf .leaf) (.splitQ 1369094286720630784 (.splitA 1440 .leaf .leaf) .leaf)))) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1585267068834414592 (.splitQ 1441151880758558720 .leaf .leaf) .leaf))) (.splitA 1728 (.splitQ 1297036692682702848 (.splitA 1344 .leaf (.splitA 1536 .leaf .leaf)) (.splitA 1152 .leaf (.splitN 203 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1585267068834414592 (.splitQ 1441151880758558720 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass574 : InwardFinite129to256Tree574.checkFold InwardFinite129to256Box574=true := by decide +kernel
theorem InwardFinite129to256Cert574 : InwardFinite129to256Box574.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree574 InwardFinite129to256Pass574

def InwardFinite129to256Box575 : InwardFiniteBox := ⟨201,204,972777519512027136,1873497444986126336,2016,2752⟩
def InwardFinite129to256Tree575 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 2368 (.splitQ 1152921504606846976 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf)) (.splitQ 1152921504606846976 .leaf (.splitA 2560 .leaf .leaf))) (.splitQ 1585267068834414592 (.splitA 2368 (.splitN 202 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitN 202 .leaf .leaf) (.splitN 202 .leaf .leaf))) (.splitN 202 (.splitA 2368 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 (.splitA 2560 .leaf .leaf) .leaf)) (.splitA 2368 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 (.splitA 2560 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass575 : InwardFinite129to256Tree575.checkFold InwardFinite129to256Box575=true := by decide +kernel
theorem InwardFinite129to256Cert575 : InwardFinite129to256Box575.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree575 InwardFinite129to256Pass575

def InwardFinite129to256Box576 : InwardFiniteBox := ⟨201,204,1873497444986126336,2305843009213693952,992,2752⟩
def InwardFinite129to256Tree576 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass576 : InwardFinite129to256Tree576.checkFold InwardFinite129to256Box576=true := by decide +kernel
theorem InwardFinite129to256Cert576 : InwardFinite129to256Box576.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree576 InwardFinite129to256Pass576

def InwardFinite129to256Box578 : InwardFiniteBox := ⟨201,204,486388759756013568,1044835113549955072,2752,4032⟩
def InwardFinite129to256Tree578 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 3392 .leaf .leaf) (.splitA 3392 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf)))
theorem InwardFinite129to256Pass578 : InwardFinite129to256Tree578.checkFold InwardFinite129to256Box578=true := by decide +kernel
theorem InwardFinite129to256Cert578 : InwardFinite129to256Box578.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree578 InwardFinite129to256Pass578

def InwardFinite129to256Box581 : InwardFiniteBox := ⟨201,204,1044835113549955072,1441151880758558720,2752,4032⟩
def InwardFinite129to256Tree581 : InwardFiniteTree := (.splitA 3392 (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf (.splitA 3072 .leaf .leaf)) (.splitA 3072 .leaf .leaf)) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf .leaf) (.splitA 3712 .leaf .leaf)))
theorem InwardFinite129to256Pass581 : InwardFinite129to256Tree581.checkFold InwardFinite129to256Box581=true := by decide +kernel
theorem InwardFinite129to256Cert581 : InwardFinite129to256Box581.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree581 InwardFinite129to256Pass581

end SharpKL
