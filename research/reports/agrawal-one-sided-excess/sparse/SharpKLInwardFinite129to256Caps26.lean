import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box940 : InwardFiniteBox := ⟨245,248,486388759756013568,1044835113549955072,720,1888⟩
def InwardFinite129to256Tree940 : InwardFiniteTree := (.splitA 1152 (.splitA 992 (.splitQ 720575940379279360 (.splitA 848 .leaf .leaf) (.splitA 848 .leaf .leaf)) (.splitQ 720575940379279360 .leaf (.splitQ 864691128455135232 .leaf .leaf))) (.splitA 1504 (.splitQ 720575940379279360 (.splitA 1312 .leaf .leaf) (.splitA 1312 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf))) (.splitQ 720575940379279360 .leaf (.splitQ 864691128455135232 .leaf .leaf))))
theorem InwardFinite129to256Pass940 : InwardFinite129to256Tree940.checkFold InwardFinite129to256Box940=true := by decide +kernel
theorem InwardFinite129to256Cert940 : InwardFinite129to256Box940.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree940 InwardFinite129to256Pass940

def InwardFinite129to256Box942 : InwardFiniteBox := ⟨245,248,1044835113549955072,2305843009213693952,720,1504⟩
def InwardFinite129to256Tree942 : InwardFiniteTree := (.splitN 246 (.splitA 848 .leaf (.splitQ 1224979098644774912 (.splitA 1088 .leaf (.splitA 1280 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 1280 (.splitA 1120 .leaf .leaf) .leaf) (.splitA 944 .leaf (.splitQ 1657324662872342528 (.splitA 1184 .leaf .leaf) (.splitA 1024 .leaf (.splitQ 1801439850948198400 .leaf .leaf))))))) (.splitA 848 .leaf (.splitQ 1224979098644774912 (.splitA 1088 .leaf (.splitA 1280 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 1280 (.splitA 1120 .leaf .leaf) .leaf) (.splitA 944 .leaf (.splitQ 1657324662872342528 (.splitA 1184 .leaf .leaf) (.splitA 1344 .leaf (.splitQ 1945555039024054272 .leaf .leaf))))))))
theorem InwardFinite129to256Pass942 : InwardFinite129to256Tree942.checkFold InwardFinite129to256Box942=true := by decide +kernel
theorem InwardFinite129to256Cert942 : InwardFinite129to256Box942.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree942 InwardFinite129to256Pass942

def InwardFinite129to256Box943 : InwardFiniteBox := ⟨245,248,1044835113549955072,2305843009213693952,1504,1888⟩
def InwardFinite129to256Tree943 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitQ 1369094286720630784 (.splitA 1696 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 1696 (.splitN 246 .leaf .leaf) .leaf)) (.splitQ 1945555039024054272 (.splitN 246 (.splitA 1696 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitA 1696 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1801439850948198400 .leaf .leaf))) (.splitN 246 (.splitQ 2089670227099910144 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf))))
theorem InwardFinite129to256Pass943 : InwardFinite129to256Tree943.checkFold InwardFinite129to256Box943=true := by decide +kernel
theorem InwardFinite129to256Cert943 : InwardFinite129to256Box943.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree943 InwardFinite129to256Pass943

def InwardFinite129to256Box945 : InwardFiniteBox := ⟨249,256,16,2305843009213693952,90,192⟩
def InwardFinite129to256Tree945 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass945 : InwardFinite129to256Tree945.checkFold InwardFinite129to256Box945=true := by decide +kernel
theorem InwardFinite129to256Cert945 : InwardFinite129to256Box945.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree945 InwardFinite129to256Pass945

def InwardFinite129to256Box947 : InwardFiniteBox := ⟨249,256,16,327680,192,1888⟩
def InwardFinite129to256Tree947 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass947 : InwardFinite129to256Tree947.checkFold InwardFinite129to256Box947=true := by decide +kernel
theorem InwardFinite129to256Cert947 : InwardFinite129to256Box947.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree947 InwardFinite129to256Pass947

def InwardFinite129to256Box949 : InwardFiniteBox := ⟨249,256,327680,520093696,192,1888⟩
def InwardFinite129to256Tree949 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass949 : InwardFinite129to256Tree949.checkFold InwardFinite129to256Box949=true := by decide +kernel
theorem InwardFinite129to256Cert949 : InwardFinite129to256Box949.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree949 InwardFinite129to256Pass949

def InwardFinite129to256Box951 : InwardFiniteBox := ⟨249,256,520093696,133143986176,192,1888⟩
def InwardFinite129to256Tree951 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite129to256Pass951 : InwardFinite129to256Tree951.checkFold InwardFinite129to256Box951=true := by decide +kernel
theorem InwardFinite129to256Cert951 : InwardFinite129to256Box951.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree951 InwardFinite129to256Pass951

def InwardFinite129to256Box953 : InwardFiniteBox := ⟨249,256,133143986176,2305843009213693952,192,336⟩
def InwardFinite129to256Tree953 : InwardFiniteTree := (.splitQ 8521215115264 .leaf (.splitQ 4362862139015168 .leaf .leaf))
theorem InwardFinite129to256Pass953 : InwardFinite129to256Tree953.checkFold InwardFinite129to256Box953=true := by decide +kernel
theorem InwardFinite129to256Cert953 : InwardFinite129to256Box953.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree953 InwardFinite129to256Pass953

def InwardFinite129to256Box955 : InwardFiniteBox := ⟨249,256,133143986176,34902897112121344,336,1888⟩
def InwardFinite129to256Tree955 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite129to256Pass955 : InwardFinite129to256Tree955.checkFold InwardFinite129to256Box955=true := by decide +kernel
theorem InwardFinite129to256Cert955 : InwardFinite129to256Box955.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree955 InwardFinite129to256Pass955

def InwardFinite129to256Box957 : InwardFiniteBox := ⟨249,256,34902897112121344,2305843009213693952,336,496⟩
def InwardFinite129to256Tree957 : InwardFiniteTree := (.splitN 252 (.splitQ 103582791429521408 .leaf .leaf) (.splitQ 103582791429521408 .leaf .leaf))
theorem InwardFinite129to256Pass957 : InwardFinite129to256Tree957.checkFold InwardFinite129to256Box957=true := by decide +kernel
theorem InwardFinite129to256Cert957 : InwardFinite129to256Box957.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree957 InwardFinite129to256Pass957

def InwardFinite129to256Box959 : InwardFiniteBox := ⟨249,256,34902897112121344,279223176896970752,496,1888⟩
def InwardFinite129to256Tree959 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 171136785840078848 (.splitA 592 .leaf .leaf) (.splitA 592 .leaf .leaf)) (.splitQ 171136785840078848 .leaf .leaf)) (.splitA 1376 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 .leaf .leaf)))
theorem InwardFinite129to256Pass959 : InwardFinite129to256Tree959.checkFold InwardFinite129to256Box959=true := by decide +kernel
theorem InwardFinite129to256Cert959 : InwardFinite129to256Box959.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree959 InwardFinite129to256Pass959

def InwardFinite129to256Box962 : InwardFiniteBox := ⟨249,252,279223176896970752,486388759756013568,496,1888⟩
def InwardFinite129to256Tree962 : InwardFiniteTree := (.splitA 960 (.splitA 720 .leaf .leaf) (.splitA 1376 (.splitA 1120 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass962 : InwardFinite129to256Tree962.checkFold InwardFinite129to256Box962=true := by decide +kernel
theorem InwardFinite129to256Cert962 : InwardFinite129to256Box962.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree962 InwardFinite129to256Pass962

def InwardFinite129to256Box964 : InwardFiniteBox := ⟨249,252,486388759756013568,2305843009213693952,496,720⟩
def InwardFinite129to256Tree964 : InwardFiniteTree := (.splitQ 720575940379279360 .leaf .leaf)
theorem InwardFinite129to256Pass964 : InwardFinite129to256Tree964.checkFold InwardFinite129to256Box964=true := by decide +kernel
theorem InwardFinite129to256Cert964 : InwardFinite129to256Box964.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree964 InwardFinite129to256Pass964

def InwardFinite129to256Box966 : InwardFiniteBox := ⟨249,252,486388759756013568,1044835113549955072,720,1888⟩
def InwardFinite129to256Tree966 : InwardFiniteTree := (.splitA 1152 (.splitA 992 (.splitQ 720575940379279360 (.splitA 848 .leaf .leaf) (.splitA 848 .leaf .leaf)) (.splitQ 720575940379279360 .leaf (.splitQ 864691128455135232 .leaf .leaf))) (.splitA 1504 (.splitQ 720575940379279360 (.splitA 1312 .leaf .leaf) (.splitA 1312 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 864691128455135232 .leaf .leaf))) (.splitQ 720575940379279360 .leaf (.splitQ 864691128455135232 .leaf .leaf))))
theorem InwardFinite129to256Pass966 : InwardFinite129to256Tree966.checkFold InwardFinite129to256Box966=true := by decide +kernel
theorem InwardFinite129to256Cert966 : InwardFinite129to256Box966.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree966 InwardFinite129to256Pass966

def InwardFinite129to256Box968 : InwardFiniteBox := ⟨249,252,1044835113549955072,2305843009213693952,720,1504⟩
def InwardFinite129to256Tree968 : InwardFiniteTree := (.splitN 250 (.splitA 848 .leaf (.splitQ 1224979098644774912 (.splitA 1088 .leaf (.splitA 1280 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 1280 (.splitA 1120 .leaf .leaf) .leaf) (.splitA 944 .leaf (.splitQ 1657324662872342528 (.splitA 1184 .leaf .leaf) (.splitA 1344 .leaf (.splitQ 1945555039024054272 .leaf .leaf))))))) (.splitQ 1224979098644774912 (.splitA 1216 (.splitA 1008 .leaf .leaf) .leaf) (.splitA 848 .leaf (.splitQ 1441151880758558720 (.splitA 1280 (.splitA 1120 .leaf .leaf) .leaf) (.splitA 944 .leaf (.splitQ 1657324662872342528 (.splitA 1184 .leaf .leaf) (.splitA 1344 .leaf (.splitQ 1945555039024054272 .leaf .leaf))))))))
theorem InwardFinite129to256Pass968 : InwardFinite129to256Tree968.checkFold InwardFinite129to256Box968=true := by decide +kernel
theorem InwardFinite129to256Cert968 : InwardFinite129to256Box968.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree968 InwardFinite129to256Pass968

def InwardFinite129to256Box969 : InwardFiniteBox := ⟨249,252,1044835113549955072,2305843009213693952,1504,1888⟩
def InwardFinite129to256Tree969 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitQ 1369094286720630784 (.splitA 1696 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 1696 (.splitN 250 .leaf .leaf) .leaf)) (.splitQ 1945555039024054272 (.splitA 1696 (.splitN 250 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1729382256910270464 .leaf .leaf)) (.splitQ 1801439850948198400 (.splitN 250 .leaf .leaf) .leaf)) (.splitN 250 (.splitQ 2089670227099910144 .leaf .leaf) (.splitQ 2089670227099910144 .leaf .leaf))))
theorem InwardFinite129to256Pass969 : InwardFinite129to256Tree969.checkFold InwardFinite129to256Box969=true := by decide +kernel
theorem InwardFinite129to256Cert969 : InwardFinite129to256Box969.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree969 InwardFinite129to256Pass969

def InwardFinite129to256Box971 : InwardFiniteBox := ⟨253,256,279223176896970752,486388759756013568,496,1888⟩
def InwardFinite129to256Tree971 : InwardFiniteTree := (.splitA 960 (.splitA 720 .leaf .leaf) (.splitA 1376 (.splitA 1120 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass971 : InwardFinite129to256Tree971.checkFold InwardFinite129to256Box971=true := by decide +kernel
theorem InwardFinite129to256Cert971 : InwardFinite129to256Box971.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree971 InwardFinite129to256Pass971

def InwardFinite129to256Box973 : InwardFiniteBox := ⟨253,256,486388759756013568,2305843009213693952,496,720⟩
def InwardFinite129to256Tree973 : InwardFiniteTree := (.splitQ 720575940379279360 .leaf .leaf)
theorem InwardFinite129to256Pass973 : InwardFinite129to256Tree973.checkFold InwardFinite129to256Box973=true := by decide +kernel
theorem InwardFinite129to256Cert973 : InwardFinite129to256Box973.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree973 InwardFinite129to256Pass973

end SharpKL
