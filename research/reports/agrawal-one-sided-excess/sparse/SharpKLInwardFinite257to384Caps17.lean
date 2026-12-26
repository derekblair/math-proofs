import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box487 : InwardFiniteBox := ⟨345,352,2684145377912815616,3458764513820540928,1216,1888⟩
def InwardFinite257to384Tree487 : InwardFiniteTree := (.splitQ 3260606130216239104 (.splitA 1536 (.splitN 348 (.splitN 346 (.splitA 1376 .leaf (.splitQ 2828260565988671488 .leaf .leaf)) (.splitA 1376 .leaf (.splitQ 2972375754064527360 .leaf .leaf))) (.splitN 350 (.splitA 1376 .leaf (.splitQ 2972375754064527360 .leaf .leaf)) (.splitA 1376 (.splitQ 2972375754064527360 .leaf .leaf) (.splitQ 2972375754064527360 .leaf .leaf)))) (.splitN 348 (.splitA 1696 (.splitQ 2972375754064527360 (.splitN 346 .leaf .leaf) .leaf) (.splitQ 2972375754064527360 (.splitQ 2828260565988671488 .leaf .leaf) (.splitQ 3188548536178311168 (.splitN 346 .leaf .leaf) .skip))) (.splitQ 2972375754064527360 (.splitA 1696 (.splitN 350 .leaf .leaf) (.splitQ 2828260565988671488 .leaf .leaf)) (.splitQ 3188548536178311168 (.splitA 1696 (.splitN 350 .leaf .leaf) (.splitN 350 .leaf .leaf)) .skip)))) .skip)
theorem InwardFinite257to384Pass487 : InwardFinite257to384Tree487.checkFold InwardFinite257to384Box487=true := by decide +kernel
theorem InwardFinite257to384Cert487 : InwardFinite257to384Box487.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree487 InwardFinite257to384Pass487

def InwardFinite257to384Box490 : InwardFiniteBox := ⟨353,368,16,3458764513820540928,0,31⟩
def InwardFinite257to384Tree490 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass490 : InwardFinite257to384Tree490.checkFold InwardFinite257to384Box490=true := by decide +kernel
theorem InwardFinite257to384Cert490 : InwardFinite257to384Box490.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree490 InwardFinite257to384Pass490

def InwardFinite257to384Box492 : InwardFiniteBox := ⟨353,368,16,3458764513820540928,31,90⟩
def InwardFinite257to384Tree492 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass492 : InwardFinite257to384Tree492.checkFold InwardFinite257to384Box492=true := by decide +kernel
theorem InwardFinite257to384Cert492 : InwardFinite257to384Box492.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree492 InwardFinite257to384Pass492

def InwardFinite257to384Box494 : InwardFiniteBox := ⟨353,368,16,3458764513820540928,90,192⟩
def InwardFinite257to384Tree494 : InwardFiniteTree := (.splitQ 8388608 .leaf (.splitN 360 .leaf .leaf))
theorem InwardFinite257to384Pass494 : InwardFinite257to384Tree494.checkFold InwardFinite257to384Box494=true := by decide +kernel
theorem InwardFinite257to384Cert494 : InwardFinite257to384Box494.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree494 InwardFinite257to384Pass494

def InwardFinite257to384Box496 : InwardFiniteBox := ⟨353,368,16,8388608,192,1888⟩
def InwardFinite257to384Tree496 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass496 : InwardFinite257to384Tree496.checkFold InwardFinite257to384Box496=true := by decide +kernel
theorem InwardFinite257to384Cert496 : InwardFinite257to384Box496.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree496 InwardFinite257to384Pass496

def InwardFinite257to384Box498 : InwardFiniteBox := ⟨353,368,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree498 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass498 : InwardFinite257to384Tree498.checkFold InwardFinite257to384Box498=true := by decide +kernel
theorem InwardFinite257to384Cert498 : InwardFinite257to384Box498.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree498 InwardFinite257to384Pass498

def InwardFinite257to384Box500 : InwardFiniteBox := ⟨353,368,171798691840,272678883688448,192,1888⟩
def InwardFinite257to384Tree500 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass500 : InwardFinite257to384Tree500.checkFold InwardFinite257to384Box500=true := by decide +kernel
theorem InwardFinite257to384Cert500 : InwardFinite257to384Box500.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree500 InwardFinite257to384Pass500

def InwardFinite257to384Box503 : InwardFiniteBox := ⟨353,360,272678883688448,3458764513820540928,192,336⟩
def InwardFinite257to384Tree503 : InwardFiniteTree := (.splitQ 69805794224242688 (.splitA 244 .leaf .leaf) (.splitQ 2585066186110664704 (.splitN 356 .leaf .leaf) .leaf))
theorem InwardFinite257to384Pass503 : InwardFinite257to384Tree503.checkFold InwardFinite257to384Box503=true := by decide +kernel
theorem InwardFinite257to384Cert503 : InwardFinite257to384Box503.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree503 InwardFinite257to384Pass503

def InwardFinite257to384Box505 : InwardFiniteBox := ⟨353,360,272678883688448,69805794224242688,336,1888⟩
def InwardFinite257to384Tree505 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite257to384Pass505 : InwardFinite257to384Tree505.checkFold InwardFinite257to384Box505=true := by decide +kernel
theorem InwardFinite257to384Cert505 : InwardFinite257to384Box505.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree505 InwardFinite257to384Pass505

def InwardFinite257to384Box508 : InwardFiniteBox := ⟨353,360,69805794224242688,855683929200394240,336,1216⟩
def InwardFinite257to384Tree508 : InwardFiniteTree := (.splitA 640 (.splitA 512 (.splitQ 423338364972826624 (.splitA 424 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 207165582859042816 .leaf .leaf)) (.splitA 424 .leaf (.splitN 356 .leaf .leaf))) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))) (.splitA 880 (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 752 (.splitQ 639511147086610432 .leaf .leaf) .leaf)) (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitQ 639511147086610432 .leaf .leaf))))
theorem InwardFinite257to384Pass508 : InwardFinite257to384Tree508.checkFold InwardFinite257to384Box508=true := by decide +kernel
theorem InwardFinite257to384Cert508 : InwardFinite257to384Box508.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree508 InwardFinite257to384Pass508

def InwardFinite257to384Box511 : InwardFiniteBox := ⟨353,356,855683929200394240,3458764513820540928,336,456⟩
def InwardFinite257to384Tree511 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass511 : InwardFinite257to384Tree511.checkFold InwardFinite257to384Box511=true := by decide +kernel
theorem InwardFinite257to384Cert511 : InwardFinite257to384Box511.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree511 InwardFinite257to384Pass511

def InwardFinite257to384Box513 : InwardFiniteBox := ⟨353,356,855683929200394240,3458764513820540928,456,576⟩
def InwardFinite257to384Tree513 : InwardFiniteTree := (.splitQ 1504202275541745664 .leaf .leaf)
theorem InwardFinite257to384Pass513 : InwardFinite257to384Tree513.checkFold InwardFinite257to384Box513=true := by decide +kernel
theorem InwardFinite257to384Cert513 : InwardFinite257to384Box513.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree513 InwardFinite257to384Pass513

def InwardFinite257to384Box515 : InwardFiniteBox := ⟨353,356,855683929200394240,1504202275541745664,576,1216⟩
def InwardFinite257to384Tree515 : InwardFiniteTree := (.splitA 848 (.splitA 704 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 .leaf .leaf)) (.splitQ 1179943102371069952 (.splitA 976 .leaf .leaf) (.splitA 976 .leaf (.splitA 1056 .leaf .leaf))))
theorem InwardFinite257to384Pass515 : InwardFinite257to384Tree515.checkFold InwardFinite257to384Box515=true := by decide +kernel
theorem InwardFinite257to384Cert515 : InwardFinite257to384Box515.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree515 InwardFinite257to384Pass515

def InwardFinite257to384Box516 : InwardFiniteBox := ⟨353,356,1504202275541745664,3458764513820540928,576,1216⟩
def InwardFinite257to384Tree516 : InwardFiniteTree := (.splitQ 1990591035297759232 (.splitA 848 (.splitA 704 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitA 1056 (.splitQ 1747396655419752448 (.splitA 944 .leaf .leaf) (.splitA 944 .leaf .leaf)) (.splitQ 1747396655419752448 .leaf .leaf))) (.splitA 976 (.splitN 354 (.splitA 672 .leaf (.splitQ 2350879005487398912 (.splitA 816 .leaf .leaf) .leaf)) (.splitA 672 .leaf (.splitQ 2350879005487398912 (.splitA 816 .leaf .leaf) .leaf))) (.splitQ 2350879005487398912 (.splitA 1120 (.splitQ 2170735020392579072 .leaf .leaf) .leaf) (.splitQ 2621094983129628672 (.splitA 1120 .leaf .leaf) (.splitQ 3242591731706757120 (.splitN 354 (.splitQ 2927339757790822400 .leaf .leaf) (.splitQ 2927339757790822400 .leaf .leaf)) .skip)))))
theorem InwardFinite257to384Pass516 : InwardFinite257to384Tree516.checkFold InwardFinite257to384Box516=true := by decide +kernel
theorem InwardFinite257to384Cert516 : InwardFinite257to384Box516.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree516 InwardFinite257to384Pass516

def InwardFinite257to384Box518 : InwardFiniteBox := ⟨357,360,855683929200394240,3458764513820540928,336,456⟩
def InwardFinite257to384Tree518 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass518 : InwardFinite257to384Tree518.checkFold InwardFinite257to384Box518=true := by decide +kernel
theorem InwardFinite257to384Cert518 : InwardFinite257to384Box518.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree518 InwardFinite257to384Pass518

def InwardFinite257to384Box520 : InwardFiniteBox := ⟨357,360,855683929200394240,1504202275541745664,456,1216⟩
def InwardFinite257to384Tree520 : InwardFiniteTree := (.splitA 752 (.splitA 656 (.splitA 592 (.splitQ 1179943102371069952 .leaf .leaf) .leaf) (.splitQ 1179943102371069952 .leaf .leaf)) (.splitA 928 (.splitQ 1179943102371069952 .leaf .leaf) (.splitQ 1179943102371069952 (.splitA 1024 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass520 : InwardFinite257to384Tree520.checkFold InwardFinite257to384Box520=true := by decide +kernel
theorem InwardFinite257to384Cert520 : InwardFinite257to384Box520.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree520 InwardFinite257to384Pass520

def InwardFinite257to384Box521 : InwardFiniteBox := ⟨357,360,1504202275541745664,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree521 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1990591035297759232 (.splitA 848 (.splitA 704 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitA 1056 (.splitA 944 .leaf (.splitQ 1747396655419752448 .leaf .leaf)) (.splitQ 1747396655419752448 .leaf .leaf))) (.splitA 976 (.splitN 358 (.splitA 672 .leaf (.splitQ 2350879005487398912 (.splitA 816 .leaf .leaf) .leaf)) (.splitA 672 .leaf (.splitQ 2350879005487398912 (.splitA 816 .leaf .leaf) .leaf))) (.splitQ 2720174174931779584 (.splitQ 2350879005487398912 (.splitA 1120 (.splitQ 2170735020392579072 .leaf .leaf) .leaf) (.splitA 1120 (.splitN 358 .leaf .leaf) .leaf)) (.splitQ 3269613329470980096 (.splitN 358 .leaf (.splitA 1120 .leaf .leaf)) .skip)))))
theorem InwardFinite257to384Pass521 : InwardFinite257to384Tree521.checkFold InwardFinite257to384Box521=true := by decide +kernel
theorem InwardFinite257to384Cert521 : InwardFinite257to384Box521.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree521 InwardFinite257to384Pass521

def InwardFinite257to384Box523 : InwardFiniteBox := ⟨353,360,69805794224242688,1720375057655529472,1216,1888⟩
def InwardFinite257to384Tree523 : InwardFiniteTree := (.splitQ 855683929200394240 (.splitQ 423338364972826624 (.splitQ 207165582859042816 .leaf .leaf) (.splitA 1536 .leaf .leaf)) (.splitQ 1288029493427961856 (.splitA 1536 (.splitQ 1071856711314178048 .leaf .leaf) .leaf) (.splitA 1536 (.splitA 1376 (.splitQ 1504202275541745664 .leaf .leaf) .leaf) (.splitQ 1504202275541745664 .leaf .leaf))))
theorem InwardFinite257to384Pass523 : InwardFinite257to384Tree523.checkFold InwardFinite257to384Box523=true := by decide +kernel
theorem InwardFinite257to384Cert523 : InwardFinite257to384Box523.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree523 InwardFinite257to384Pass523

end SharpKL
