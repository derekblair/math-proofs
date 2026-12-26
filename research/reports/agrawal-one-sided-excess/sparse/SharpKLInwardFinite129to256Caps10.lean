import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box368 : InwardFiniteBox := ⟨173,176,900719925474099200,1801439850948198400,1152,2368⟩
def InwardFinite129to256Tree368 : InwardFiniteTree := (.splitN 174 (.splitA 1408 .leaf (.splitQ 1044835113549955072 (.splitA 1984 (.splitA 1696 .leaf .leaf) .leaf) (.splitQ 1585267068834414592 (.splitA 1984 (.splitQ 1224979098644774912 (.splitA 1696 .leaf .leaf) .leaf) (.splitQ 1224979098644774912 (.splitA 2240 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf))) .skip))) (.splitA 1408 .leaf (.splitQ 1044835113549955072 (.splitA 1984 (.splitA 1696 .leaf .leaf) .leaf) (.splitQ 1152921504606846976 (.splitA 1984 .leaf .leaf) (.splitN 175 (.splitQ 1585267068834414592 (.splitA 1984 .leaf (.splitQ 1369094286720630784 .leaf .leaf)) .skip) (.splitA 1600 .leaf (.splitQ 1297036692682702848 (.splitA 2048 .leaf .leaf) (.splitQ 1657324662872342528 (.splitA 2048 .leaf .leaf) .skip))))))))
theorem InwardFinite129to256Pass368 : InwardFinite129to256Tree368.checkFold InwardFinite129to256Box368=true := by decide +kernel
theorem InwardFinite129to256Cert368 : InwardFinite129to256Box368.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree368 InwardFinite129to256Pass368

def InwardFinite129to256Box369 : InwardFiniteBox := ⟨173,176,720575940379279360,1801439850948198400,2368,3136⟩
def InwardFinite129to256Tree369 : InwardFiniteTree := (.splitQ 1080863910568919040 (.splitQ 900719925474099200 (.splitA 2752 (.splitQ 828662331436171264 .leaf .leaf) .leaf) (.splitA 2752 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf))) (.splitQ 1369094286720630784 (.splitA 2752 (.splitQ 1224979098644774912 (.splitN 174 .leaf .leaf) (.splitN 174 .leaf .leaf)) (.splitQ 1224979098644774912 (.splitN 174 .leaf .leaf) (.splitN 174 (.splitQ 1297036692682702848 .leaf .leaf) .leaf))) (.splitQ 1657324662872342528 (.splitN 174 (.splitQ 1585267068834414592 (.splitA 2752 (.splitN 173 .leaf .leaf) (.splitQ 1441151880758558720 .leaf (.splitN 173 .leaf .leaf))) .skip) (.splitA 2752 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 (.splitQ 1441151880758558720 .leaf .leaf) .leaf))) .skip)))
theorem InwardFinite129to256Pass369 : InwardFinite129to256Tree369.checkFold InwardFinite129to256Box369=true := by decide +kernel
theorem InwardFinite129to256Cert369 : InwardFinite129to256Box369.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree369 InwardFinite129to256Pass369

def InwardFinite129to256Box371 : InwardFiniteBox := ⟨173,176,720575940379279360,1369094286720630784,3136,4096⟩
def InwardFinite129to256Tree371 : InwardFiniteTree := (.splitQ 1116892707587883008 (.splitQ 900719925474099200 (.splitA 3584 .leaf .leaf) (.splitA 3584 (.splitQ 1008806316530991104 .leaf .leaf) (.splitQ 1008806316530991104 .leaf .leaf))) (.splitA 3584 (.splitQ 1224979098644774912 (.splitA 3328 .leaf .leaf) (.splitN 174 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitQ 1224979098644774912 .leaf (.splitN 174 .leaf .leaf))))
theorem InwardFinite129to256Pass371 : InwardFinite129to256Tree371.checkFold InwardFinite129to256Box371=true := by decide +kernel
theorem InwardFinite129to256Cert371 : InwardFinite129to256Box371.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree371 InwardFinite129to256Pass371

def InwardFinite129to256Box372 : InwardFiniteBox := ⟨173,176,1369094286720630784,1801439850948198400,3136,4096⟩
def InwardFinite129to256Tree372 : InwardFiniteTree := (.splitQ 1657324662872342528 (.splitA 3584 (.splitN 174 (.splitQ 1585267068834414592 (.splitQ 1441151880758558720 .leaf (.splitQ 1513209474796486656 .leaf .leaf)) .skip) (.splitQ 1513209474796486656 (.splitQ 1441151880758558720 .leaf .leaf) (.splitN 175 .leaf .leaf))) (.splitQ 1513209474796486656 (.splitN 174 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitN 174 (.splitQ 1585267068834414592 .leaf .skip) (.splitQ 1585267068834414592 .leaf .leaf)))) .skip)
theorem InwardFinite129to256Pass372 : InwardFinite129to256Tree372.checkFold InwardFinite129to256Box372=true := by decide +kernel
theorem InwardFinite129to256Cert372 : InwardFinite129to256Box372.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree372 InwardFinite129to256Pass372

def InwardFinite129to256Box373 : InwardFiniteBox := ⟨173,176,1801439850948198400,2305843009213693952,1152,4096⟩
def InwardFinite129to256Tree373 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass373 : InwardFinite129to256Tree373.checkFold InwardFinite129to256Box373=true := by decide +kernel
theorem InwardFinite129to256Cert373 : InwardFinite129to256Box373.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree373 InwardFinite129to256Pass373

def InwardFinite129to256Box375 : InwardFiniteBox := ⟨173,176,486388759756013568,1044835113549955072,4096,6656⟩
def InwardFinite129to256Tree375 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitA 5376 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 5376 (.splitQ 864691128455135232 .leaf (.splitA 4736 .leaf .leaf)) (.splitQ 864691128455135232 .leaf .leaf)))
theorem InwardFinite129to256Pass375 : InwardFinite129to256Tree375.checkFold InwardFinite129to256Box375=true := by decide +kernel
theorem InwardFinite129to256Cert375 : InwardFinite129to256Box375.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree375 InwardFinite129to256Pass375

def InwardFinite129to256Box379 : InwardFiniteBox := ⟨173,176,1044835113549955072,1441151880758558720,4096,6656⟩
def InwardFinite129to256Tree379 : InwardFiniteTree := (.splitA 5376 (.splitQ 1297036692682702848 (.splitA 4736 (.splitQ 1152921504606846976 .leaf (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1152921504606846976 .leaf .leaf)) (.splitA 4736 (.splitQ 1369094286720630784 .leaf (.splitA 4352 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitQ 1152921504606846976 .leaf (.splitA 6016 .leaf .leaf)) (.splitA 6016 .leaf .leaf)))
theorem InwardFinite129to256Pass379 : InwardFinite129to256Tree379.checkFold InwardFinite129to256Box379=true := by decide +kernel
theorem InwardFinite129to256Cert379 : InwardFinite129to256Box379.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree379 InwardFinite129to256Pass379

def InwardFinite129to256Box380 : InwardFiniteBox := ⟨173,176,1441151880758558720,1657324662872342528,4096,6656⟩
def InwardFinite129to256Tree380 : InwardFiniteTree := (.splitA 5376 (.splitA 4736 (.splitN 174 (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 .leaf .leaf) .skip) (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 .leaf .leaf) .leaf)) (.splitQ 1585267068834414592 (.splitQ 1513209474796486656 .leaf (.splitN 174 .leaf .leaf)) (.splitN 175 .skip .leaf))) (.splitQ 1585267068834414592 (.splitA 6016 (.splitQ 1513209474796486656 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)) (.splitN 175 .skip .leaf)))
theorem InwardFinite129to256Pass380 : InwardFinite129to256Tree380.checkFold InwardFinite129to256Box380=true := by decide +kernel
theorem InwardFinite129to256Cert380 : InwardFinite129to256Box380.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree380 InwardFinite129to256Pass380

def InwardFinite129to256Box381 : InwardFiniteBox := ⟨173,176,1657324662872342528,1945555039024054272,4096,6656⟩
def InwardFinite129to256Tree381 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass381 : InwardFinite129to256Tree381.checkFold InwardFinite129to256Box381=true := by decide +kernel
theorem InwardFinite129to256Cert381 : InwardFinite129to256Box381.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree381 InwardFinite129to256Pass381

def InwardFinite129to256Box382 : InwardFiniteBox := ⟨173,176,1945555039024054272,2305843009213693952,4096,6656⟩
def InwardFinite129to256Tree382 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass382 : InwardFinite129to256Tree382.checkFold InwardFinite129to256Box382=true := by decide +kernel
theorem InwardFinite129to256Cert382 : InwardFinite129to256Box382.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree382 InwardFinite129to256Pass382

def InwardFinite129to256Box384 : InwardFiniteBox := ⟨169,176,279223176896970752,1369094286720630784,6656,12032⟩
def InwardFinite129to256Tree384 : InwardFiniteTree := (.splitQ 936748722493063168 (.splitQ 504403158265495552 (.splitQ 378302368699121664 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitA 10240 .leaf .leaf))) (.splitQ 684547143360315392 (.splitA 8448 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 8448 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 .leaf (.splitA 10240 .leaf .leaf))))) (.splitQ 1152921504606846976 (.splitA 8448 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 (.splitA 10240 .leaf .leaf) (.splitA 10240 .leaf .leaf))) (.splitA 8448 (.splitQ 1297036692682702848 (.splitA 7424 .leaf .leaf) (.splitA 7424 .leaf .leaf)) (.splitA 10240 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf)))))
theorem InwardFinite129to256Pass384 : InwardFinite129to256Tree384.checkFold InwardFinite129to256Box384=true := by decide +kernel
theorem InwardFinite129to256Cert384 : InwardFinite129to256Box384.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree384 InwardFinite129to256Pass384

def InwardFinite129to256Box385 : InwardFiniteBox := ⟨169,176,1369094286720630784,2305843009213693952,6656,12032⟩
def InwardFinite129to256Tree385 : InwardFiniteTree := (.splitQ 1801439850948198400 (.splitQ 1657324662872342528 (.splitA 8448 (.splitQ 1513209474796486656 (.splitA 7424 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitA 7424 (.splitN 172 (.splitQ 1585267068834414592 .leaf .skip) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitN 172 (.splitQ 1585267068834414592 .leaf .skip) (.splitQ 1585267068834414592 .leaf .leaf)))) (.splitQ 1513209474796486656 (.splitA 10240 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitA 10240 (.splitQ 1585267068834414592 (.splitA 9216 .leaf .leaf) (.splitN 174 .skip .leaf)) (.splitQ 1585267068834414592 .leaf .leaf)))) .skip) .skip)
theorem InwardFinite129to256Pass385 : InwardFinite129to256Tree385.checkFold InwardFinite129to256Box385=true := by decide +kernel
theorem InwardFinite129to256Cert385 : InwardFinite129to256Box385.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree385 InwardFinite129to256Pass385

def InwardFinite129to256Box387 : InwardFiniteBox := ⟨177,192,16,2305843009213693952,0,51⟩
def InwardFinite129to256Tree387 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass387 : InwardFinite129to256Tree387.checkFold InwardFinite129to256Box387=true := by decide +kernel
theorem InwardFinite129to256Cert387 : InwardFinite129to256Box387.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree387 InwardFinite129to256Pass387

def InwardFinite129to256Box389 : InwardFiniteBox := ⟨177,192,16,2305843009213693952,51,200⟩
def InwardFinite129to256Tree389 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass389 : InwardFinite129to256Tree389.checkFold InwardFinite129to256Box389=true := by decide +kernel
theorem InwardFinite129to256Cert389 : InwardFinite129to256Box389.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree389 InwardFinite129to256Pass389

def InwardFinite129to256Box391 : InwardFiniteBox := ⟨177,192,16,2305843009213693952,200,528⟩
def InwardFinite129to256Tree391 : InwardFiniteTree := (.splitN 184 (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitQ 133143986176 .leaf (.splitN 180 (.splitQ 545357767376896 .leaf .leaf) (.splitQ 545357767376896 .leaf .leaf))))) (.splitQ 327680 .leaf (.splitQ 520093696 .leaf (.splitQ 133143986176 .leaf (.splitQ 8521215115264 .leaf (.splitN 188 (.splitQ 4362862139015168 .leaf .leaf) (.splitQ 4362862139015168 .leaf .leaf)))))))
theorem InwardFinite129to256Pass391 : InwardFinite129to256Tree391.checkFold InwardFinite129to256Box391=true := by decide +kernel
theorem InwardFinite129to256Cert391 : InwardFinite129to256Box391.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree391 InwardFinite129to256Pass391

def InwardFinite129to256Box394 : InwardFiniteBox := ⟨177,192,16,327680,528,5504⟩
def InwardFinite129to256Tree394 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass394 : InwardFinite129to256Tree394.checkFold InwardFinite129to256Box394=true := by decide +kernel
theorem InwardFinite129to256Cert394 : InwardFinite129to256Box394.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree394 InwardFinite129to256Pass394

def InwardFinite129to256Box396 : InwardFiniteBox := ⟨177,192,327680,520093696,528,5504⟩
def InwardFinite129to256Tree396 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass396 : InwardFinite129to256Tree396.checkFold InwardFinite129to256Box396=true := by decide +kernel
theorem InwardFinite129to256Cert396 : InwardFinite129to256Box396.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree396 InwardFinite129to256Pass396

def InwardFinite129to256Box398 : InwardFiniteBox := ⟨177,192,520093696,133143986176,528,5504⟩
def InwardFinite129to256Tree398 : InwardFiniteTree := (.splitA 1728 .leaf .leaf)
theorem InwardFinite129to256Pass398 : InwardFinite129to256Tree398.checkFold InwardFinite129to256Box398=true := by decide +kernel
theorem InwardFinite129to256Cert398 : InwardFinite129to256Box398.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree398 InwardFinite129to256Pass398

end SharpKL
