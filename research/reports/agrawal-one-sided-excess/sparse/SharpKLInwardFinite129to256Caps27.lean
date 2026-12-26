import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box975 : InwardFiniteBox := ⟨253,256,486388759756013568,1044835113549955072,720,1888⟩
def InwardFinite129to256Tree975 : InwardFiniteTree := (.splitA 1152 (.splitA 992 (.splitQ 720575940379279360 (.splitA 848 .leaf .leaf) (.splitA 848 .leaf .leaf)) (.splitQ 720575940379279360 .leaf (.splitQ 864691128455135232 .leaf .leaf))) (.splitA 1504 (.splitQ 720575940379279360 (.splitA 1312 .leaf .leaf) (.splitA 1312 .leaf .leaf)) (.splitQ 720575940379279360 .leaf (.splitQ 864691128455135232 .leaf .leaf))))
theorem InwardFinite129to256Pass975 : InwardFinite129to256Tree975.checkFold InwardFinite129to256Box975=true := by decide +kernel
theorem InwardFinite129to256Cert975 : InwardFinite129to256Box975.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree975 InwardFinite129to256Pass975

def InwardFinite129to256Box977 : InwardFiniteBox := ⟨253,256,1044835113549955072,2305843009213693952,720,1504⟩
def InwardFinite129to256Tree977 : InwardFiniteTree := (.splitN 254 (.splitQ 1224979098644774912 (.splitA 1216 (.splitA 1008 .leaf .leaf) .leaf) (.splitA 848 .leaf (.splitQ 1441151880758558720 (.splitA 1280 (.splitA 1120 .leaf .leaf) .leaf) (.splitA 944 .leaf (.splitQ 1657324662872342528 (.splitA 1184 .leaf .leaf) (.splitA 1344 .leaf (.splitQ 1945555039024054272 .leaf .leaf))))))) (.splitQ 1224979098644774912 (.splitA 1216 (.splitA 1008 .leaf .leaf) .leaf) (.splitA 848 .leaf (.splitQ 1441151880758558720 (.splitA 1280 (.splitA 1120 .leaf .leaf) .leaf) (.splitA 1280 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1873497444986126336 (.splitQ 1657324662872342528 .leaf .leaf) .leaf))))))
theorem InwardFinite129to256Pass977 : InwardFinite129to256Tree977.checkFold InwardFinite129to256Box977=true := by decide +kernel
theorem InwardFinite129to256Cert977 : InwardFinite129to256Box977.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree977 InwardFinite129to256Pass977

def InwardFinite129to256Box978 : InwardFiniteBox := ⟨253,256,1044835113549955072,2305843009213693952,1504,1888⟩
def InwardFinite129to256Tree978 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitQ 1369094286720630784 (.splitA 1696 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 1696 .leaf .leaf)) (.splitQ 1945555039024054272 (.splitA 1696 (.splitN 254 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitN 254 .leaf .leaf) .leaf)) (.splitN 254 (.splitQ 2089670227099910144 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf))))
theorem InwardFinite129to256Pass978 : InwardFinite129to256Tree978.checkFold InwardFinite129to256Box978=true := by decide +kernel
theorem InwardFinite129to256Cert978 : InwardFinite129to256Box978.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree978 InwardFinite129to256Pass978

def InwardFinite129to256Box982 : InwardFiniteBox := ⟨241,256,16,123145302310912,1888,3072⟩
def InwardFinite129to256Tree982 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass982 : InwardFinite129to256Tree982.checkFold InwardFinite129to256Box982=true := by decide +kernel
theorem InwardFinite129to256Cert982 : InwardFinite129to256Box982.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree982 InwardFinite129to256Pass982

def InwardFinite129to256Box984 : InwardFiniteBox := ⟨241,256,123145302310912,207165582859042816,1888,3072⟩
def InwardFinite129to256Tree984 : InwardFiniteTree := (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf))
theorem InwardFinite129to256Pass984 : InwardFinite129to256Tree984.checkFold InwardFinite129to256Box984=true := by decide +kernel
theorem InwardFinite129to256Cert984 : InwardFinite129to256Box984.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree984 InwardFinite129to256Pass984

def InwardFinite129to256Box986 : InwardFiniteBox := ⟨241,256,207165582859042816,1224979098644774912,1888,3072⟩
def InwardFinite129to256Tree986 : InwardFiniteTree := (.splitQ 792633534417207296 (.splitQ 540431955284459520 (.splitA 2368 (.splitQ 324259173170675712 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitA 2368 (.splitQ 648518346341351424 .leaf .leaf) (.splitA 2688 .leaf .leaf))) (.splitA 2368 (.splitQ 1080863910568919040 (.splitA 2048 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitN 248 (.splitA 2048 .leaf .leaf) (.splitA 2048 .leaf .leaf))) (.splitQ 1080863910568919040 (.splitA 2688 (.splitQ 936748722493063168 .leaf .leaf) .leaf) (.splitA 2688 .leaf .leaf))))
theorem InwardFinite129to256Pass986 : InwardFinite129to256Tree986.checkFold InwardFinite129to256Box986=true := by decide +kernel
theorem InwardFinite129to256Cert986 : InwardFinite129to256Box986.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree986 InwardFinite129to256Pass986

def InwardFinite129to256Box989 : InwardFiniteBox := ⟨241,248,1224979098644774912,1729382256910270464,1888,3072⟩
def InwardFinite129to256Tree989 : InwardFiniteTree := (.splitA 2368 (.splitQ 1441151880758558720 (.splitA 2048 (.splitN 244 .leaf .leaf) (.splitN 244 .leaf .leaf)) (.splitN 244 (.splitA 2176 (.splitQ 1585267068834414592 .leaf (.splitN 242 .leaf .leaf)) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitA 2048 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1585267068834414592 .leaf (.splitA 2176 .leaf .leaf))))) (.splitQ 1441151880758558720 (.splitA 2688 (.splitQ 1369094286720630784 .leaf .leaf) .leaf) (.splitA 2688 (.splitN 244 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitQ 1585267068834414592 .leaf (.splitN 244 .leaf .leaf)))))
theorem InwardFinite129to256Pass989 : InwardFinite129to256Tree989.checkFold InwardFinite129to256Box989=true := by decide +kernel
theorem InwardFinite129to256Cert989 : InwardFinite129to256Box989.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree989 InwardFinite129to256Pass989

def InwardFinite129to256Box991 : InwardFiniteBox := ⟨241,248,1729382256910270464,2305843009213693952,1888,2368⟩
def InwardFinite129to256Tree991 : InwardFiniteTree := (.splitN 244 (.splitQ 2017612633061982208 (.splitN 242 (.splitA 2176 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf)) (.splitA 2176 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf))) (.splitQ 2233785415175766016 (.splitN 242 (.splitA 2176 .leaf .leaf) (.splitA 2176 .leaf .leaf)) .skip)) (.splitQ 2017612633061982208 (.splitA 2176 (.splitN 246 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf)) (.splitQ 1873497444986126336 .leaf .leaf)) (.splitN 246 (.splitQ 2233785415175766016 (.splitA 2176 .leaf .leaf) .skip) (.splitA 2176 (.splitQ 2161727821137838080 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)))))
theorem InwardFinite129to256Pass991 : InwardFinite129to256Tree991.checkFold InwardFinite129to256Box991=true := by decide +kernel
theorem InwardFinite129to256Cert991 : InwardFinite129to256Box991.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree991 InwardFinite129to256Pass991

def InwardFinite129to256Box993 : InwardFiniteBox := ⟨241,244,1729382256910270464,2305843009213693952,2368,3072⟩
def InwardFinite129to256Tree993 : InwardFiniteTree := (.splitQ 2017612633061982208 (.splitA 2688 (.splitQ 1873497444986126336 (.splitN 242 .leaf .leaf) (.splitN 242 .leaf .leaf)) (.splitQ 1873497444986126336 .leaf (.splitN 242 .leaf .leaf))) (.splitQ 2233785415175766016 (.splitA 2688 (.splitN 242 (.splitQ 2089670227099910144 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf)) (.splitN 242 (.splitA 2880 .leaf .leaf) (.splitA 2880 .leaf .leaf))) .skip))
theorem InwardFinite129to256Pass993 : InwardFinite129to256Tree993.checkFold InwardFinite129to256Box993=true := by decide +kernel
theorem InwardFinite129to256Cert993 : InwardFinite129to256Box993.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree993 InwardFinite129to256Pass993

def InwardFinite129to256Box994 : InwardFiniteBox := ⟨245,248,1729382256910270464,2305843009213693952,2368,3072⟩
def InwardFinite129to256Tree994 : InwardFiniteTree := (.splitQ 2017612633061982208 (.splitA 2688 (.splitQ 1873497444986126336 .leaf (.splitN 246 .leaf .leaf)) (.splitQ 1873497444986126336 .leaf (.splitA 2880 .leaf .leaf))) (.splitA 2688 (.splitN 246 (.splitQ 2233785415175766016 (.splitQ 2161727821137838080 .leaf .leaf) .skip) (.splitQ 2161727821137838080 .leaf .leaf)) (.splitQ 2161727821137838080 (.splitN 246 .leaf .leaf) (.splitN 246 .leaf .leaf))))
theorem InwardFinite129to256Pass994 : InwardFinite129to256Tree994.checkFold InwardFinite129to256Box994=true := by decide +kernel
theorem InwardFinite129to256Cert994 : InwardFinite129to256Box994.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree994 InwardFinite129to256Pass994

def InwardFinite129to256Box996 : InwardFiniteBox := ⟨249,256,1224979098644774912,1729382256910270464,1888,3072⟩
def InwardFinite129to256Tree996 : InwardFiniteTree := (.splitA 2368 (.splitQ 1441151880758558720 (.splitA 2048 (.splitN 252 .leaf .leaf) (.splitA 2176 .leaf .leaf)) (.splitN 252 (.splitA 2048 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)) (.splitA 2048 (.splitQ 1585267068834414592 .leaf .leaf) (.splitQ 1585267068834414592 .leaf .leaf)))) (.splitQ 1441151880758558720 (.splitA 2688 .leaf .leaf) (.splitA 2688 (.splitQ 1585267068834414592 .leaf (.splitN 252 .leaf .leaf)) (.splitQ 1585267068834414592 .leaf .leaf))))
theorem InwardFinite129to256Pass996 : InwardFinite129to256Tree996.checkFold InwardFinite129to256Box996=true := by decide +kernel
theorem InwardFinite129to256Cert996 : InwardFinite129to256Box996.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree996 InwardFinite129to256Pass996

def InwardFinite129to256Box998 : InwardFiniteBox := ⟨249,256,1729382256910270464,2305843009213693952,1888,2368⟩
def InwardFinite129to256Tree998 : InwardFiniteTree := (.splitN 252 (.splitQ 2017612633061982208 (.splitA 2176 (.splitN 250 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf)) (.splitQ 1873497444986126336 .leaf .leaf)) (.splitN 250 (.splitA 2176 (.splitQ 2161727821137838080 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)) (.splitA 2176 (.splitQ 2161727821137838080 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)))) (.splitQ 2017612633061982208 (.splitA 2176 (.splitQ 1873497444986126336 (.splitN 254 .leaf .leaf) (.splitN 254 .leaf .leaf)) (.splitQ 1873497444986126336 .leaf .leaf)) (.splitN 254 (.splitA 2176 (.splitQ 2161727821137838080 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)) (.splitA 2176 (.splitQ 2161727821137838080 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)))))
theorem InwardFinite129to256Pass998 : InwardFinite129to256Tree998.checkFold InwardFinite129to256Box998=true := by decide +kernel
theorem InwardFinite129to256Cert998 : InwardFinite129to256Box998.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree998 InwardFinite129to256Pass998

def InwardFinite129to256Box999 : InwardFiniteBox := ⟨249,256,1729382256910270464,2305843009213693952,2368,3072⟩
def InwardFinite129to256Tree999 : InwardFiniteTree := (.splitQ 2017612633061982208 (.splitA 2688 (.splitN 252 (.splitQ 1873497444986126336 .leaf (.splitN 250 .leaf .leaf)) (.splitQ 1873497444986126336 .leaf (.splitN 254 .leaf .leaf))) (.splitN 252 (.splitQ 1873497444986126336 .leaf .leaf) (.splitQ 1873497444986126336 .leaf .leaf))) (.splitN 252 (.splitA 2688 (.splitN 250 (.splitQ 2161727821137838080 .leaf .leaf) (.splitQ 2161727821137838080 .leaf .leaf)) (.splitQ 2161727821137838080 (.splitN 250 .leaf .leaf) (.splitN 250 .leaf .leaf))) (.splitA 2688 (.splitQ 2161727821137838080 (.splitN 254 .leaf .leaf) (.splitN 254 .leaf .leaf)) (.splitQ 2161727821137838080 (.splitA 2880 .leaf .leaf) (.splitN 254 .leaf .leaf)))))
theorem InwardFinite129to256Pass999 : InwardFinite129to256Tree999.checkFold InwardFinite129to256Box999=true := by decide +kernel
theorem InwardFinite129to256Cert999 : InwardFinite129to256Box999.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree999 InwardFinite129to256Pass999

def InwardFinite129to256Box1001 : InwardFiniteBox := ⟨241,256,16,123145302310912,3072,4736⟩
def InwardFinite129to256Tree1001 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass1001 : InwardFinite129to256Tree1001.checkFold InwardFinite129to256Box1001=true := by decide +kernel
theorem InwardFinite129to256Cert1001 : InwardFinite129to256Box1001.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1001 InwardFinite129to256Pass1001

def InwardFinite129to256Box1003 : InwardFiniteBox := ⟨241,256,123145302310912,207165582859042816,3072,4736⟩
def InwardFinite129to256Tree1003 : InwardFiniteTree := (.splitQ 31525197391593472 .leaf (.splitQ 126100789566373888 .leaf .leaf))
theorem InwardFinite129to256Pass1003 : InwardFinite129to256Tree1003.checkFold InwardFinite129to256Box1003=true := by decide +kernel
theorem InwardFinite129to256Cert1003 : InwardFinite129to256Box1003.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1003 InwardFinite129to256Pass1003

def InwardFinite129to256Box1005 : InwardFiniteBox := ⟨241,256,207165582859042816,1224979098644774912,3072,4736⟩
def InwardFinite129to256Tree1005 : InwardFiniteTree := (.splitQ 792633534417207296 (.splitQ 540431955284459520 (.splitQ 324259173170675712 .leaf (.splitA 3712 .leaf .leaf)) (.splitA 3712 .leaf .leaf)) (.splitA 3712 (.splitQ 972777519512027136 .leaf (.splitQ 1116892707587883008 .leaf .leaf)) (.splitQ 972777519512027136 .leaf (.splitQ 1116892707587883008 .leaf .leaf))))
theorem InwardFinite129to256Pass1005 : InwardFinite129to256Tree1005.checkFold InwardFinite129to256Box1005=true := by decide +kernel
theorem InwardFinite129to256Cert1005 : InwardFinite129to256Box1005.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1005 InwardFinite129to256Pass1005

def InwardFinite129to256Box1008 : InwardFiniteBox := ⟨241,256,1224979098644774912,1801439850948198400,3072,4736⟩
def InwardFinite129to256Tree1008 : InwardFiniteTree := (.splitA 3712 (.splitQ 1513209474796486656 (.splitQ 1369094286720630784 .leaf (.splitA 3392 .leaf .leaf)) (.splitN 248 (.splitQ 1657324662872342528 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf)) (.splitQ 1657324662872342528 .leaf (.splitA 3392 .leaf .leaf)))) (.splitQ 1513209474796486656 (.splitQ 1369094286720630784 .leaf (.splitA 4032 .leaf .leaf)) (.splitQ 1657324662872342528 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf (.splitN 248 .leaf .leaf)))))
theorem InwardFinite129to256Pass1008 : InwardFinite129to256Tree1008.checkFold InwardFinite129to256Box1008=true := by decide +kernel
theorem InwardFinite129to256Cert1008 : InwardFinite129to256Box1008.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1008 InwardFinite129to256Pass1008

def InwardFinite129to256Box1009 : InwardFiniteBox := ⟨241,256,1801439850948198400,2017612633061982208,3072,4736⟩
def InwardFinite129to256Tree1009 : InwardFiniteTree := (.splitA 3712 (.splitN 248 (.splitN 244 (.splitA 3392 (.splitQ 1945555039024054272 .leaf .leaf) .leaf) (.splitA 3392 (.splitQ 1945555039024054272 .leaf .leaf) .leaf)) (.splitA 3392 (.splitN 252 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf))) (.splitN 248 (.splitA 4032 (.splitQ 1945555039024054272 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf)) (.splitA 4032 .leaf (.splitQ 1945555039024054272 .leaf .leaf))))
theorem InwardFinite129to256Pass1009 : InwardFinite129to256Tree1009.checkFold InwardFinite129to256Box1009=true := by decide +kernel
theorem InwardFinite129to256Cert1009 : InwardFinite129to256Box1009.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1009 InwardFinite129to256Pass1009

end SharpKL
