import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box832 : InwardFiniteBox := ⟨233,240,133143986176,8521215115264,296,3072⟩
def InwardFinite129to256Tree832 : InwardFiniteTree := (.splitA 928 .leaf .leaf)
theorem InwardFinite129to256Pass832 : InwardFinite129to256Tree832.checkFold InwardFinite129to256Box832=true := by decide +kernel
theorem InwardFinite129to256Cert832 : InwardFinite129to256Box832.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree832 InwardFinite129to256Pass832

def InwardFinite129to256Box834 : InwardFiniteBox := ⟨233,240,8521215115264,2305843009213693952,296,504⟩
def InwardFinite129to256Tree834 : InwardFiniteTree := (.splitQ 4362862139015168 .leaf (.splitQ 103582791429521408 (.splitA 400 .leaf .leaf) (.splitN 236 .leaf .leaf)))
theorem InwardFinite129to256Pass834 : InwardFinite129to256Tree834.checkFold InwardFinite129to256Box834=true := by decide +kernel
theorem InwardFinite129to256Cert834 : InwardFinite129to256Box834.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree834 InwardFinite129to256Pass834

def InwardFinite129to256Box836 : InwardFiniteBox := ⟨233,240,8521215115264,103582791429521408,504,3072⟩
def InwardFinite129to256Tree836 : InwardFiniteTree := (.splitA 1248 (.splitA 816 (.splitQ 9570149208162304 .leaf (.splitA 656 .leaf .leaf)) (.splitQ 9570149208162304 .leaf .leaf)) (.splitA 1888 (.splitQ 9570149208162304 .leaf .leaf) (.splitQ 9570149208162304 .leaf .leaf)))
theorem InwardFinite129to256Pass836 : InwardFinite129to256Tree836.checkFold InwardFinite129to256Box836=true := by decide +kernel
theorem InwardFinite129to256Cert836 : InwardFinite129to256Box836.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree836 InwardFinite129to256Pass836

def InwardFinite129to256Box839 : InwardFiniteBox := ⟨233,240,103582791429521408,486388759756013568,504,1888⟩
def InwardFinite129to256Tree839 : InwardFiniteTree := (.splitA 976 (.splitA 736 (.splitQ 225179981368524800 (.splitA 608 .leaf .leaf) (.splitN 236 (.splitA 608 .leaf .leaf) (.splitA 608 .leaf .leaf))) (.splitQ 324259173170675712 (.splitQ 243194379878006784 .leaf .leaf) (.splitA 848 .leaf .leaf))) (.splitA 1408 (.splitQ 324259173170675712 (.splitA 1152 .leaf .leaf) (.splitA 1152 .leaf .leaf)) (.splitQ 324259173170675712 .leaf .leaf)))
theorem InwardFinite129to256Pass839 : InwardFinite129to256Tree839.checkFold InwardFinite129to256Box839=true := by decide +kernel
theorem InwardFinite129to256Cert839 : InwardFinite129to256Box839.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree839 InwardFinite129to256Pass839

def InwardFinite129to256Box842 : InwardFiniteBox := ⟨233,236,486388759756013568,2305843009213693952,504,736⟩
def InwardFinite129to256Tree842 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass842 : InwardFinite129to256Tree842.checkFold InwardFinite129to256Box842=true := by decide +kernel
theorem InwardFinite129to256Cert842 : InwardFinite129to256Box842.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree842 InwardFinite129to256Pass842

def InwardFinite129to256Box844 : InwardFiniteBox := ⟨233,236,486388759756013568,720575940379279360,736,1888⟩
def InwardFinite129to256Tree844 : InwardFiniteTree := (.splitA 1152 (.splitA 912 .leaf (.splitA 1056 .leaf .leaf)) (.splitA 1504 (.splitA 1312 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass844 : InwardFinite129to256Tree844.checkFold InwardFinite129to256Box844=true := by decide +kernel
theorem InwardFinite129to256Cert844 : InwardFinite129to256Box844.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree844 InwardFinite129to256Pass844

def InwardFinite129to256Box846 : InwardFiniteBox := ⟨233,236,720575940379279360,972777519512027136,736,1888⟩
def InwardFinite129to256Tree846 : InwardFiniteTree := (.splitA 1152 (.splitA 992 (.splitA 864 .leaf .leaf) .leaf) (.splitA 1504 (.splitA 1312 .leaf .leaf) (.splitA 1696 .leaf .leaf)))
theorem InwardFinite129to256Pass846 : InwardFinite129to256Tree846.checkFold InwardFinite129to256Box846=true := by decide +kernel
theorem InwardFinite129to256Cert846 : InwardFinite129to256Box846.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree846 InwardFinite129to256Pass846

def InwardFinite129to256Box848 : InwardFiniteBox := ⟨233,236,972777519512027136,2305843009213693952,736,912⟩
def InwardFinite129to256Tree848 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass848 : InwardFinite129to256Tree848.checkFold InwardFinite129to256Box848=true := by decide +kernel
theorem InwardFinite129to256Cert848 : InwardFinite129to256Box848.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree848 InwardFinite129to256Pass848

def InwardFinite129to256Box850 : InwardFiniteBox := ⟨233,234,972777519512027136,2305843009213693952,912,1888⟩
def InwardFinite129to256Tree850 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 1344 (.splitA 1184 .leaf .leaf) (.splitA 1600 .leaf .leaf)) (.splitA 1056 .leaf (.splitQ 1441151880758558720 (.splitA 1472 (.splitA 1248 .leaf .leaf) (.splitA 1664 .leaf .leaf)) (.splitA 1664 (.splitQ 1657324662872342528 (.splitA 1344 .leaf .leaf) (.splitN 233 .leaf .leaf)) (.splitQ 1873497444986126336 (.splitQ 1657324662872342528 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass850 : InwardFinite129to256Tree850.checkFold InwardFinite129to256Box850=true := by decide +kernel
theorem InwardFinite129to256Cert850 : InwardFinite129to256Box850.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree850 InwardFinite129to256Pass850

def InwardFinite129to256Box851 : InwardFiniteBox := ⟨235,236,972777519512027136,2305843009213693952,912,1888⟩
def InwardFinite129to256Tree851 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 1344 (.splitA 1184 .leaf .leaf) (.splitA 1600 .leaf .leaf)) (.splitA 1056 .leaf (.splitQ 1441151880758558720 (.splitA 1472 (.splitA 1248 .leaf .leaf) (.splitA 1664 .leaf .leaf)) (.splitA 1664 (.splitQ 1657324662872342528 (.splitA 1344 .leaf .leaf) (.splitA 1504 .leaf (.splitQ 1945555039024054272 .leaf .leaf))) (.splitQ 1873497444986126336 (.splitQ 1657324662872342528 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass851 : InwardFinite129to256Tree851.checkFold InwardFinite129to256Box851=true := by decide +kernel
theorem InwardFinite129to256Cert851 : InwardFinite129to256Box851.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree851 InwardFinite129to256Pass851

def InwardFinite129to256Box853 : InwardFiniteBox := ⟨237,240,486388759756013568,2305843009213693952,504,736⟩
def InwardFinite129to256Tree853 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass853 : InwardFinite129to256Tree853.checkFold InwardFinite129to256Box853=true := by decide +kernel
theorem InwardFinite129to256Cert853 : InwardFinite129to256Box853.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree853 InwardFinite129to256Pass853

def InwardFinite129to256Box855 : InwardFiniteBox := ⟨237,240,486388759756013568,720575940379279360,736,1888⟩
def InwardFinite129to256Tree855 : InwardFiniteTree := (.splitA 1152 (.splitA 912 .leaf (.splitA 1056 .leaf .leaf)) (.splitA 1504 (.splitA 1312 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass855 : InwardFinite129to256Tree855.checkFold InwardFinite129to256Box855=true := by decide +kernel
theorem InwardFinite129to256Cert855 : InwardFinite129to256Box855.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree855 InwardFinite129to256Pass855

def InwardFinite129to256Box857 : InwardFiniteBox := ⟨237,240,720575940379279360,972777519512027136,736,1888⟩
def InwardFinite129to256Tree857 : InwardFiniteTree := (.splitA 1152 (.splitA 992 (.splitA 864 .leaf .leaf) .leaf) (.splitA 1504 (.splitA 1312 .leaf .leaf) (.splitA 1696 .leaf .leaf)))
theorem InwardFinite129to256Pass857 : InwardFinite129to256Tree857.checkFold InwardFinite129to256Box857=true := by decide +kernel
theorem InwardFinite129to256Cert857 : InwardFinite129to256Box857.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree857 InwardFinite129to256Pass857

def InwardFinite129to256Box859 : InwardFiniteBox := ⟨237,240,972777519512027136,2305843009213693952,736,912⟩
def InwardFinite129to256Tree859 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass859 : InwardFinite129to256Tree859.checkFold InwardFinite129to256Box859=true := by decide +kernel
theorem InwardFinite129to256Cert859 : InwardFinite129to256Box859.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree859 InwardFinite129to256Pass859

def InwardFinite129to256Box861 : InwardFiniteBox := ⟨237,240,972777519512027136,1152921504606846976,912,1888⟩
def InwardFinite129to256Tree861 : InwardFiniteTree := (.splitA 1344 (.splitA 1184 (.splitA 1088 .leaf .leaf) .leaf) (.splitA 1600 .leaf .leaf))
theorem InwardFinite129to256Pass861 : InwardFinite129to256Tree861.checkFold InwardFinite129to256Box861=true := by decide +kernel
theorem InwardFinite129to256Cert861 : InwardFinite129to256Box861.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree861 InwardFinite129to256Pass861

def InwardFinite129to256Box863 : InwardFiniteBox := ⟨237,238,1152921504606846976,2305843009213693952,912,1888⟩
def InwardFinite129to256Tree863 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitA 1344 (.splitA 1184 .leaf .leaf) (.splitA 1600 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitA 1600 (.splitA 1008 .leaf (.splitQ 1657324662872342528 (.splitA 1280 .leaf .leaf) (.splitA 1120 .leaf (.splitQ 1801439850948198400 .leaf .leaf)))) (.splitQ 1873497444986126336 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .skip))))
theorem InwardFinite129to256Pass863 : InwardFinite129to256Tree863.checkFold InwardFinite129to256Box863=true := by decide +kernel
theorem InwardFinite129to256Cert863 : InwardFinite129to256Box863.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree863 InwardFinite129to256Pass863

def InwardFinite129to256Box864 : InwardFiniteBox := ⟨239,240,1152921504606846976,2305843009213693952,912,1888⟩
def InwardFinite129to256Tree864 : InwardFiniteTree := (.splitQ 1441151880758558720 (.splitA 1344 (.splitA 1184 .leaf .leaf) (.splitA 1600 (.splitQ 1297036692682702848 .leaf .leaf) (.splitQ 1297036692682702848 .leaf .leaf))) (.splitA 1600 (.splitA 1008 .leaf (.splitQ 1657324662872342528 (.splitA 1280 .leaf .leaf) (.splitA 1440 .leaf (.splitQ 1945555039024054272 .leaf .leaf)))) (.splitQ 1873497444986126336 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf))))
theorem InwardFinite129to256Pass864 : InwardFinite129to256Tree864.checkFold InwardFinite129to256Box864=true := by decide +kernel
theorem InwardFinite129to256Cert864 : InwardFinite129to256Box864.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree864 InwardFinite129to256Pass864

def InwardFinite129to256Box866 : InwardFiniteBox := ⟨233,240,103582791429521408,1044835113549955072,1888,3072⟩
def InwardFinite129to256Tree866 : InwardFiniteTree := (.splitQ 558446353793941504 (.splitQ 378302368699121664 (.splitQ 261208778387488768 (.splitA 2368 .leaf .leaf) .leaf) (.splitA 2368 .leaf .leaf)) (.splitA 2368 (.splitQ 792633534417207296 .leaf (.splitA 2048 .leaf .leaf)) (.splitQ 792633534417207296 .leaf (.splitA 2688 .leaf .leaf))))
theorem InwardFinite129to256Pass866 : InwardFinite129to256Tree866.checkFold InwardFinite129to256Box866=true := by decide +kernel
theorem InwardFinite129to256Cert866 : InwardFinite129to256Box866.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree866 InwardFinite129to256Pass866

end SharpKL
