import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box438 : InwardFiniteBox := ⟨181,184,1044835113549955072,1945555039024054272,3072,3840⟩
def InwardFinite129to256Tree438 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 3456 (.splitQ 1152921504606846976 .leaf (.splitN 182 .leaf .leaf)) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 3456 (.splitN 182 .leaf .leaf) (.splitN 182 .leaf .leaf))) (.splitQ 1801439850948198400 (.splitN 182 (.splitQ 1657324662872342528 (.splitA 3456 (.splitQ 1513209474796486656 .leaf (.splitQ 1585267068834414592 .leaf .leaf)) (.splitQ 1585267068834414592 .leaf .leaf)) .skip) (.splitQ 1585267068834414592 (.splitA 3456 (.splitQ 1513209474796486656 .leaf .leaf) .leaf) (.splitQ 1729382256910270464 (.splitA 3456 (.splitN 183 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) .skip))) .skip))
theorem InwardFinite129to256Pass438 : InwardFinite129to256Tree438.checkFold InwardFinite129to256Box438=true := by decide +kernel
theorem InwardFinite129to256Cert438 : InwardFinite129to256Box438.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree438 InwardFinite129to256Pass438

def InwardFinite129to256Box439 : InwardFiniteBox := ⟨181,184,1044835113549955072,1945555039024054272,3840,5504⟩
def InwardFinite129to256Tree439 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitQ 1297036692682702848 (.splitA 4480 (.splitQ 1152921504606846976 .leaf .leaf) (.splitQ 1152921504606846976 .leaf (.splitA 4992 .leaf .leaf))) (.splitA 4480 (.splitQ 1369094286720630784 .leaf .leaf) (.splitA 4992 .leaf .leaf))) (.splitQ 1801439850948198400 (.splitA 4480 (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 (.splitN 182 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)) (.splitN 182 .leaf .leaf)) (.splitN 183 .skip .leaf)) (.splitQ 1657324662872342528 (.splitQ 1585267068834414592 (.splitA 4992 (.splitQ 1513209474796486656 .leaf .leaf) .leaf) (.splitA 4992 .leaf .leaf)) (.splitN 183 .skip (.splitQ 1729382256910270464 .leaf .skip)))) .skip))
theorem InwardFinite129to256Pass439 : InwardFinite129to256Tree439.checkFold InwardFinite129to256Box439=true := by decide +kernel
theorem InwardFinite129to256Cert439 : InwardFinite129to256Box439.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree439 InwardFinite129to256Pass439

def InwardFinite129to256Box440 : InwardFiniteBox := ⟨181,184,1945555039024054272,2305843009213693952,1504,5504⟩
def InwardFinite129to256Tree440 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass440 : InwardFinite129to256Tree440.checkFold InwardFinite129to256Box440=true := by decide +kernel
theorem InwardFinite129to256Cert440 : InwardFinite129to256Box440.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree440 InwardFinite129to256Pass440

def InwardFinite129to256Box442 : InwardFiniteBox := ⟨185,192,133143986176,8521215115264,528,5504⟩
def InwardFinite129to256Tree442 : InwardFiniteTree := (.splitA 1728 .leaf .leaf)
theorem InwardFinite129to256Pass442 : InwardFinite129to256Tree442.checkFold InwardFinite129to256Box442=true := by decide +kernel
theorem InwardFinite129to256Cert442 : InwardFinite129to256Box442.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree442 InwardFinite129to256Pass442

def InwardFinite129to256Box444 : InwardFiniteBox := ⟨185,192,8521215115264,103582791429521408,528,5504⟩
def InwardFinite129to256Tree444 : InwardFiniteTree := (.splitA 1728 (.splitA 944 (.splitA 736 (.splitQ 9570149208162304 .leaf (.splitA 624 .leaf .leaf)) (.splitQ 9570149208162304 .leaf .leaf)) (.splitA 1280 (.splitQ 9570149208162304 .leaf .leaf) (.splitQ 9570149208162304 .leaf .leaf))) (.splitA 3072 (.splitQ 9570149208162304 .leaf (.splitA 2240 .leaf .leaf)) (.splitQ 9570149208162304 .leaf (.splitQ 56294995342131200 .leaf .leaf))))
theorem InwardFinite129to256Pass444 : InwardFinite129to256Tree444.checkFold InwardFinite129to256Box444=true := by decide +kernel
theorem InwardFinite129to256Cert444 : InwardFinite129to256Box444.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree444 InwardFinite129to256Pass444

def InwardFinite129to256Box446 : InwardFiniteBox := ⟨185,192,103582791429521408,2305843009213693952,528,944⟩
def InwardFinite129to256Tree446 : InwardFiniteTree := (.splitN 188 (.splitQ 225179981368524800 (.splitA 736 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 186 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 342273571680157696 .leaf .leaf)) .leaf)) (.splitQ 225179981368524800 (.splitA 736 .leaf .leaf) (.splitQ 1297036692682702848 (.splitN 190 (.splitQ 342273571680157696 .leaf .leaf) (.splitQ 342273571680157696 .leaf .leaf)) .leaf)))
theorem InwardFinite129to256Pass446 : InwardFinite129to256Tree446.checkFold InwardFinite129to256Box446=true := by decide +kernel
theorem InwardFinite129to256Cert446 : InwardFinite129to256Box446.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree446 InwardFinite129to256Pass446

def InwardFinite129to256Box448 : InwardFiniteBox := ⟨185,192,103582791429521408,486388759756013568,944,5504⟩
def InwardFinite129to256Tree448 : InwardFiniteTree := (.splitA 2240 (.splitA 1504 (.splitA 1184 (.splitQ 324259173170675712 (.splitQ 243194379878006784 .leaf .leaf) (.splitN 188 .leaf .leaf)) (.splitQ 324259173170675712 (.splitQ 243194379878006784 .leaf .leaf) (.splitA 1344 .leaf .leaf))) (.splitQ 324259173170675712 (.splitA 1824 (.splitQ 243194379878006784 .leaf .leaf) .leaf) (.splitA 1824 (.splitQ 432345564227567616 .leaf .leaf) .leaf))) (.splitA 3520 (.splitQ 324259173170675712 (.splitA 2880 (.splitQ 243194379878006784 .leaf .leaf) .leaf) (.splitA 2880 .leaf .leaf)) (.splitQ 324259173170675712 (.splitQ 180143985094819840 .leaf (.splitA 4224 .leaf .leaf)) (.splitA 4224 .leaf .leaf))))
theorem InwardFinite129to256Pass448 : InwardFinite129to256Tree448.checkFold InwardFinite129to256Box448=true := by decide +kernel
theorem InwardFinite129to256Cert448 : InwardFinite129to256Box448.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree448 InwardFinite129to256Pass448

def InwardFinite129to256Box452 : InwardFiniteBox := ⟨185,188,486388759756013568,720575940379279360,944,3520⟩
def InwardFinite129to256Tree452 : InwardFiniteTree := (.splitA 1824 (.splitA 1344 (.splitA 1216 (.splitN 186 .leaf .leaf) .leaf) (.splitA 1568 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitA 2560 (.splitA 2048 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 3008 .leaf .leaf)))
theorem InwardFinite129to256Pass452 : InwardFinite129to256Tree452.checkFold InwardFinite129to256Box452=true := by decide +kernel
theorem InwardFinite129to256Cert452 : InwardFinite129to256Box452.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree452 InwardFinite129to256Pass452

def InwardFinite129to256Box456 : InwardFiniteBox := ⟨185,186,720575940379279360,1801439850948198400,944,2560⟩
def InwardFinite129to256Tree456 : InwardFiniteTree := (.splitA 1216 .leaf (.splitQ 1080863910568919040 (.splitA 2016 (.splitA 1600 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 (.splitA 1792 .leaf .leaf) (.splitA 1792 .leaf .leaf))) (.splitQ 900719925474099200 (.splitA 2240 .leaf .leaf) (.splitA 2240 .leaf .leaf))) (.splitA 2016 (.splitN 185 (.splitA 1408 .leaf (.splitQ 1369094286720630784 (.splitA 1696 .leaf .leaf) .leaf)) (.splitA 1408 .leaf (.splitQ 1369094286720630784 (.splitA 1696 .leaf .leaf) .leaf))) (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 2240 .leaf .leaf) (.splitA 2240 .leaf .leaf)) (.splitQ 1585267068834414592 (.splitA 2368 (.splitN 185 .leaf .leaf) .leaf) (.splitQ 1729382256910270464 .leaf .skip))))))
theorem InwardFinite129to256Pass456 : InwardFinite129to256Tree456.checkFold InwardFinite129to256Box456=true := by decide +kernel
theorem InwardFinite129to256Cert456 : InwardFinite129to256Box456.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree456 InwardFinite129to256Pass456

def InwardFinite129to256Box457 : InwardFiniteBox := ⟨187,188,720575940379279360,1801439850948198400,944,2560⟩
def InwardFinite129to256Tree457 : InwardFiniteTree := (.splitA 1216 .leaf (.splitQ 1080863910568919040 (.splitA 2016 (.splitA 1600 (.splitQ 900719925474099200 .leaf .leaf) (.splitQ 900719925474099200 (.splitA 1792 .leaf .leaf) (.splitA 1792 .leaf .leaf))) (.splitQ 900719925474099200 (.splitA 2240 .leaf .leaf) (.splitA 2240 .leaf .leaf))) (.splitA 2016 (.splitN 187 (.splitA 1408 .leaf (.splitQ 1369094286720630784 (.splitA 1696 .leaf .leaf) .leaf)) (.splitA 1408 .leaf (.splitQ 1369094286720630784 (.splitA 1696 .leaf .leaf) .leaf))) (.splitQ 1369094286720630784 (.splitQ 1224979098644774912 (.splitA 2240 .leaf .leaf) (.splitA 2240 .leaf .leaf)) (.splitQ 1585267068834414592 (.splitA 2368 (.splitN 187 .leaf .leaf) .leaf) (.splitQ 1729382256910270464 .leaf .skip))))))
theorem InwardFinite129to256Pass457 : InwardFinite129to256Tree457.checkFold InwardFinite129to256Box457=true := by decide +kernel
theorem InwardFinite129to256Cert457 : InwardFinite129to256Box457.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree457 InwardFinite129to256Pass457

def InwardFinite129to256Box459 : InwardFiniteBox := ⟨185,188,720575940379279360,1369094286720630784,2560,3520⟩
def InwardFinite129to256Tree459 : InwardFiniteTree := (.splitQ 1116892707587883008 (.splitQ 900719925474099200 (.splitA 3008 .leaf .leaf) (.splitA 3008 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf))) (.splitA 3008 (.splitQ 1224979098644774912 (.splitA 2752 .leaf .leaf) (.splitN 186 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf))) (.splitQ 1224979098644774912 .leaf (.splitA 3264 .leaf .leaf))))
theorem InwardFinite129to256Pass459 : InwardFinite129to256Tree459.checkFold InwardFinite129to256Box459=true := by decide +kernel
theorem InwardFinite129to256Cert459 : InwardFinite129to256Box459.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree459 InwardFinite129to256Pass459

def InwardFinite129to256Box460 : InwardFiniteBox := ⟨185,188,1369094286720630784,1801439850948198400,2560,3520⟩
def InwardFinite129to256Tree460 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitA 3008 (.splitN 186 (.splitQ 1513209474796486656 (.splitA 2752 .leaf .leaf) .leaf) (.splitQ 1513209474796486656 (.splitA 2752 .leaf .leaf) .leaf)) (.splitN 186 (.splitQ 1513209474796486656 (.splitA 3264 .leaf .leaf) .leaf) (.splitQ 1513209474796486656 (.splitA 3264 .leaf .leaf) .leaf))) (.splitQ 1729382256910270464 (.splitA 3008 (.splitN 186 (.splitN 185 .leaf .leaf) (.splitN 187 .leaf .leaf)) (.splitN 186 (.splitA 3264 .leaf .leaf) (.splitA 3264 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass460 : InwardFinite129to256Tree460.checkFold InwardFinite129to256Box460=true := by decide +kernel
theorem InwardFinite129to256Cert460 : InwardFinite129to256Box460.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree460 InwardFinite129to256Pass460

def InwardFinite129to256Box461 : InwardFiniteBox := ⟨185,188,1801439850948198400,2305843009213693952,944,3520⟩
def InwardFinite129to256Tree461 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass461 : InwardFinite129to256Tree461.checkFold InwardFinite129to256Box461=true := by decide +kernel
theorem InwardFinite129to256Cert461 : InwardFinite129to256Box461.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree461 InwardFinite129to256Pass461

def InwardFinite129to256Box463 : InwardFiniteBox := ⟨189,192,486388759756013568,720575940379279360,944,3520⟩
def InwardFinite129to256Tree463 : InwardFiniteTree := (.splitA 1824 (.splitA 1344 (.splitA 1216 (.splitN 190 .leaf .leaf) .leaf) (.splitA 1568 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf))) (.splitA 2560 (.splitA 2048 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 3008 .leaf .leaf)))
theorem InwardFinite129to256Pass463 : InwardFinite129to256Tree463.checkFold InwardFinite129to256Box463=true := by decide +kernel
theorem InwardFinite129to256Cert463 : InwardFinite129to256Box463.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree463 InwardFinite129to256Pass463

def InwardFinite129to256Box467 : InwardFiniteBox := ⟨189,192,720575940379279360,1801439850948198400,944,1920⟩
def InwardFinite129to256Tree467 : InwardFiniteTree := (.splitN 190 (.splitQ 900719925474099200 (.splitA 1376 .leaf (.splitA 1632 .leaf .leaf)) (.splitA 1120 .leaf (.splitQ 1044835113549955072 (.splitA 1504 .leaf .leaf) (.splitQ 1152921504606846976 (.splitA 1504 .leaf .leaf) (.splitA 1312 .leaf (.splitQ 1297036692682702848 (.splitA 1600 .leaf .leaf) (.splitN 189 .leaf .leaf))))))) (.splitQ 900719925474099200 (.splitA 1376 .leaf (.splitA 1632 .leaf .leaf)) (.splitA 1120 .leaf (.splitQ 1044835113549955072 (.splitA 1504 .leaf (.splitA 1696 .leaf .leaf)) (.splitQ 1152921504606846976 (.splitA 1504 .leaf .leaf) (.splitA 1312 .leaf (.splitQ 1297036692682702848 (.splitA 1600 .leaf .leaf) (.splitN 191 .leaf .leaf))))))))
theorem InwardFinite129to256Pass467 : InwardFinite129to256Tree467.checkFold InwardFinite129to256Box467=true := by decide +kernel
theorem InwardFinite129to256Cert467 : InwardFinite129to256Box467.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree467 InwardFinite129to256Pass467

def InwardFinite129to256Box468 : InwardFiniteBox := ⟨189,192,720575940379279360,1801439850948198400,1920,2560⟩
def InwardFinite129to256Tree468 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitQ 900719925474099200 (.splitA 2176 .leaf .leaf) (.splitA 2176 (.splitN 190 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf))) (.splitQ 1369094286720630784 (.splitA 2176 (.splitN 190 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 (.splitN 190 .leaf .leaf) (.splitN 190 .leaf .leaf))) (.splitN 190 (.splitQ 1585267068834414592 (.splitA 2176 .leaf (.splitA 2368 .leaf .leaf)) (.splitQ 1729382256910270464 (.splitA 2368 .leaf .leaf) .skip)) (.splitQ 1585267068834414592 (.splitA 2176 .leaf (.splitA 2368 .leaf .leaf)) (.splitA 2368 .leaf .leaf)))))
theorem InwardFinite129to256Pass468 : InwardFinite129to256Tree468.checkFold InwardFinite129to256Box468=true := by decide +kernel
theorem InwardFinite129to256Cert468 : InwardFinite129to256Box468.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree468 InwardFinite129to256Pass468

def InwardFinite129to256Box470 : InwardFiniteBox := ⟨189,192,720575940379279360,1369094286720630784,2560,3520⟩
def InwardFinite129to256Tree470 : InwardFiniteTree := (.splitQ 1116892707587883008 (.splitQ 900719925474099200 (.splitA 3008 .leaf .leaf) (.splitA 3008 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf))) (.splitA 3008 (.splitQ 1224979098644774912 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf (.splitA 3264 .leaf .leaf))))
theorem InwardFinite129to256Pass470 : InwardFinite129to256Tree470.checkFold InwardFinite129to256Box470=true := by decide +kernel
theorem InwardFinite129to256Cert470 : InwardFinite129to256Box470.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree470 InwardFinite129to256Pass470

def InwardFinite129to256Box471 : InwardFiniteBox := ⟨189,192,1369094286720630784,1801439850948198400,2560,3520⟩
def InwardFinite129to256Tree471 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitA 3008 (.splitN 190 (.splitQ 1513209474796486656 (.splitA 2752 .leaf .leaf) .leaf) (.splitQ 1513209474796486656 (.splitA 2752 .leaf .leaf) .leaf)) (.splitN 190 (.splitQ 1513209474796486656 (.splitA 3264 .leaf .leaf) .leaf) (.splitQ 1513209474796486656 (.splitA 3264 .leaf .leaf) .leaf))) (.splitA 3008 (.splitN 190 (.splitQ 1729382256910270464 (.splitA 2752 .leaf .leaf) .skip) (.splitN 191 .leaf (.splitQ 1657324662872342528 .leaf .leaf))) (.splitN 190 (.splitQ 1729382256910270464 (.splitA 3264 .leaf .leaf) .skip) (.splitA 3264 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)))))
theorem InwardFinite129to256Pass471 : InwardFinite129to256Tree471.checkFold InwardFinite129to256Box471=true := by decide +kernel
theorem InwardFinite129to256Cert471 : InwardFinite129to256Box471.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree471 InwardFinite129to256Pass471

end SharpKL
