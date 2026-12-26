import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box297 : InwardFiniteBox := ⟨161,164,486388759756013568,1116892707587883008,3136,4096⟩
def InwardFinite129to256Tree297 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitQ 648518346341351424 (.splitA 3584 .leaf .leaf) .leaf) (.splitQ 936748722493063168 (.splitA 3584 (.splitQ 864691128455135232 .leaf .leaf) .leaf) (.splitA 3584 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite129to256Pass297 : InwardFinite129to256Tree297.checkFold InwardFinite129to256Box297=true := by decide +kernel
theorem InwardFinite129to256Cert297 : InwardFinite129to256Box297.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree297 InwardFinite129to256Pass297

def InwardFinite129to256Box298 : InwardFiniteBox := ⟨161,164,1116892707587883008,1585267068834414592,3136,4096⟩
def InwardFinite129to256Tree298 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 3584 (.splitN 162 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 (.splitN 162 .leaf .leaf) (.splitN 162 .leaf .leaf))) (.splitQ 1513209474796486656 (.splitN 162 (.splitA 3584 (.splitQ 1369094286720630784 .leaf (.splitN 161 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf (.splitQ 1441151880758558720 .leaf .leaf))) (.splitA 3584 (.splitQ 1369094286720630784 .leaf (.splitN 163 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf (.splitQ 1441151880758558720 .leaf .leaf)))) .skip))
theorem InwardFinite129to256Pass298 : InwardFinite129to256Tree298.checkFold InwardFinite129to256Box298=true := by decide +kernel
theorem InwardFinite129to256Cert298 : InwardFinite129to256Box298.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree298 InwardFinite129to256Pass298

def InwardFinite129to256Box300 : InwardFiniteBox := ⟨161,164,486388759756013568,1116892707587883008,4096,6656⟩
def InwardFinite129to256Tree300 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitA 5376 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 5376 (.splitQ 936748722493063168 (.splitA 4736 .leaf .leaf) (.splitA 4736 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))) (.splitQ 936748722493063168 (.splitQ 864691128455135232 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite129to256Pass300 : InwardFinite129to256Tree300.checkFold InwardFinite129to256Box300=true := by decide +kernel
theorem InwardFinite129to256Cert300 : InwardFinite129to256Box300.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree300 InwardFinite129to256Pass300

def InwardFinite129to256Box301 : InwardFiniteBox := ⟨161,164,1116892707587883008,1585267068834414592,4096,6656⟩
def InwardFinite129to256Tree301 : InwardFiniteTree := (.splitA 5376 (.splitQ 1297036692682702848 (.splitA 4736 (.splitQ 1224979098644774912 (.splitA 4352 .leaf .leaf) (.splitN 162 .leaf .leaf)) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1513209474796486656 (.splitA 4736 (.splitN 162 (.splitQ 1369094286720630784 .leaf (.splitQ 1441151880758558720 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitQ 1369094286720630784 .leaf .leaf) .leaf)) (.splitQ 1441151880758558720 (.splitQ 1369094286720630784 .leaf (.splitN 162 .leaf .leaf)) (.splitN 162 .leaf .leaf))) .skip)) (.splitQ 1297036692682702848 (.splitQ 1224979098644774912 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 1513209474796486656 (.splitQ 1441151880758558720 (.splitA 6016 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitA 6016 (.splitN 162 .leaf .leaf) .leaf)) .skip)))
theorem InwardFinite129to256Pass301 : InwardFinite129to256Tree301.checkFold InwardFinite129to256Box301=true := by decide +kernel
theorem InwardFinite129to256Cert301 : InwardFinite129to256Box301.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree301 InwardFinite129to256Pass301

def InwardFinite129to256Box302 : InwardFiniteBox := ⟨161,164,1585267068834414592,2305843009213693952,1152,6656⟩
def InwardFinite129to256Tree302 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass302 : InwardFinite129to256Tree302.checkFold InwardFinite129to256Box302=true := by decide +kernel
theorem InwardFinite129to256Cert302 : InwardFinite129to256Box302.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree302 InwardFinite129to256Pass302

def InwardFinite129to256Box304 : InwardFiniteBox := ⟨165,168,279223176896970752,486388759756013568,1152,6656⟩
def InwardFinite129to256Tree304 : InwardFiniteTree := (.splitA 2816 (.splitA 1792 (.splitA 1472 (.splitA 1312 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf)) (.splitA 2176 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 4096 (.splitA 3456 .leaf .leaf) (.splitA 5376 (.splitQ 378302368699121664 .leaf .leaf) (.splitQ 378302368699121664 .leaf .leaf))))
theorem InwardFinite129to256Pass304 : InwardFinite129to256Tree304.checkFold InwardFinite129to256Box304=true := by decide +kernel
theorem InwardFinite129to256Cert304 : InwardFinite129to256Box304.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree304 InwardFinite129to256Pass304

def InwardFinite129to256Box310 : InwardFiniteBox := ⟨165,168,486388759756013568,864691128455135232,1152,2368⟩
def InwardFinite129to256Tree310 : InwardFiniteTree := (.splitA 1664 (.splitA 1408 (.splitN 166 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) .leaf)) (.splitA 2048 (.splitQ 720575940379279360 (.splitQ 612489549322387456 (.splitA 1856 .leaf .leaf) (.splitA 1856 .leaf .leaf)) (.splitA 1856 .leaf .leaf)) (.splitQ 720575940379279360 (.splitQ 612489549322387456 .leaf .leaf) (.splitN 166 .leaf .leaf))))
theorem InwardFinite129to256Pass310 : InwardFinite129to256Tree310.checkFold InwardFinite129to256Box310=true := by decide +kernel
theorem InwardFinite129to256Cert310 : InwardFinite129to256Box310.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree310 InwardFinite129to256Pass310

def InwardFinite129to256Box311 : InwardFiniteBox := ⟨165,168,864691128455135232,1585267068834414592,1152,2368⟩
def InwardFinite129to256Tree311 : InwardFiniteTree := (.splitN 166 (.splitA 1408 .leaf (.splitQ 1116892707587883008 (.splitA 1984 (.splitA 1696 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitN 165 (.splitA 1600 .leaf (.splitA 2048 .leaf .leaf)) (.splitA 1984 .leaf (.splitQ 1297036692682702848 .leaf .leaf))))) (.splitA 1408 .leaf (.splitQ 1116892707587883008 (.splitA 1984 (.splitA 1696 .leaf .leaf) (.splitQ 972777519512027136 .leaf .leaf)) (.splitA 1984 .leaf (.splitQ 1297036692682702848 .leaf .leaf)))))
theorem InwardFinite129to256Pass311 : InwardFinite129to256Tree311.checkFold InwardFinite129to256Box311=true := by decide +kernel
theorem InwardFinite129to256Cert311 : InwardFinite129to256Box311.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree311 InwardFinite129to256Pass311

def InwardFinite129to256Box313 : InwardFiniteBox := ⟨165,168,486388759756013568,864691128455135232,2368,3136⟩
def InwardFinite129to256Tree313 : InwardFiniteTree := (.splitQ 720575940379279360 (.splitQ 612489549322387456 (.splitA 2752 .leaf .leaf) (.splitA 2752 .leaf .leaf)) (.splitA 2752 (.splitA 2560 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass313 : InwardFinite129to256Tree313.checkFold InwardFinite129to256Box313=true := by decide +kernel
theorem InwardFinite129to256Cert313 : InwardFinite129to256Box313.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree313 InwardFinite129to256Pass313

def InwardFinite129to256Box314 : InwardFiniteBox := ⟨165,168,864691128455135232,1585267068834414592,2368,3136⟩
def InwardFinite129to256Tree314 : InwardFiniteTree := (.splitQ 1116892707587883008 (.splitA 2752 (.splitQ 972777519512027136 (.splitN 166 .leaf .leaf) (.splitN 166 .leaf .leaf)) (.splitQ 972777519512027136 .leaf (.splitN 166 .leaf .leaf))) (.splitQ 1297036692682702848 (.splitA 2752 (.splitN 166 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitN 166 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf))) (.splitN 166 (.splitQ 1513209474796486656 (.splitA 2752 (.splitN 165 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) .skip) (.splitA 2752 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 (.splitN 167 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass314 : InwardFinite129to256Tree314.checkFold InwardFinite129to256Box314=true := by decide +kernel
theorem InwardFinite129to256Cert314 : InwardFinite129to256Box314.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree314 InwardFinite129to256Pass314

def InwardFinite129to256Box316 : InwardFiniteBox := ⟨165,168,486388759756013568,1116892707587883008,3136,4096⟩
def InwardFinite129to256Tree316 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 936748722493063168 (.splitA 3584 (.splitQ 864691128455135232 .leaf .leaf) .leaf) (.splitA 3584 (.splitQ 1044835113549955072 .leaf .leaf) (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite129to256Pass316 : InwardFinite129to256Tree316.checkFold InwardFinite129to256Box316=true := by decide +kernel
theorem InwardFinite129to256Cert316 : InwardFinite129to256Box316.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree316 InwardFinite129to256Pass316

def InwardFinite129to256Box317 : InwardFiniteBox := ⟨165,168,1116892707587883008,1585267068834414592,3136,4096⟩
def InwardFinite129to256Tree317 : InwardFiniteTree := (.splitQ 1297036692682702848 (.splitA 3584 (.splitN 166 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1224979098644774912 (.splitN 166 .leaf .leaf) (.splitN 166 .leaf .leaf))) (.splitN 166 (.splitQ 1513209474796486656 (.splitA 3584 (.splitQ 1369094286720630784 .leaf (.splitQ 1441151880758558720 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitQ 1369094286720630784 .leaf .leaf) .leaf)) .skip) (.splitQ 1441151880758558720 (.splitA 3584 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitA 3584 (.splitN 167 .leaf .leaf) (.splitQ 1513209474796486656 .leaf .leaf)))))
theorem InwardFinite129to256Pass317 : InwardFinite129to256Tree317.checkFold InwardFinite129to256Box317=true := by decide +kernel
theorem InwardFinite129to256Cert317 : InwardFinite129to256Box317.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree317 InwardFinite129to256Pass317

def InwardFinite129to256Box319 : InwardFiniteBox := ⟨165,168,486388759756013568,1116892707587883008,4096,6656⟩
def InwardFinite129to256Tree319 : InwardFiniteTree := (.splitQ 756604737398243328 (.splitA 5376 (.splitQ 648518346341351424 .leaf .leaf) (.splitQ 648518346341351424 .leaf .leaf)) (.splitA 5376 (.splitQ 936748722493063168 (.splitA 4736 .leaf .leaf) (.splitA 4736 (.splitQ 1044835113549955072 .leaf .leaf) .leaf)) (.splitQ 936748722493063168 .leaf (.splitQ 1044835113549955072 .leaf .leaf))))
theorem InwardFinite129to256Pass319 : InwardFinite129to256Tree319.checkFold InwardFinite129to256Box319=true := by decide +kernel
theorem InwardFinite129to256Cert319 : InwardFinite129to256Box319.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree319 InwardFinite129to256Pass319

def InwardFinite129to256Box320 : InwardFiniteBox := ⟨165,168,1116892707587883008,1585267068834414592,4096,6656⟩
def InwardFinite129to256Tree320 : InwardFiniteTree := (.splitA 5376 (.splitQ 1297036692682702848 (.splitA 4736 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitQ 1441151880758558720 (.splitA 4736 (.splitN 166 (.splitQ 1369094286720630784 .leaf .leaf) (.splitQ 1369094286720630784 .leaf .leaf)) (.splitQ 1369094286720630784 .leaf (.splitN 166 .leaf .leaf))) (.splitA 4736 (.splitN 166 (.splitQ 1513209474796486656 .leaf .skip) (.splitQ 1513209474796486656 .leaf .leaf)) (.splitN 166 (.splitQ 1513209474796486656 .leaf .skip) (.splitQ 1513209474796486656 .leaf .leaf))))) (.splitQ 1297036692682702848 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1441151880758558720 (.splitA 6016 (.splitQ 1369094286720630784 .leaf .leaf) .leaf) (.splitA 6016 (.splitQ 1513209474796486656 .leaf (.splitN 167 .skip .leaf)) (.splitQ 1513209474796486656 .leaf .leaf)))))
theorem InwardFinite129to256Pass320 : InwardFinite129to256Tree320.checkFold InwardFinite129to256Box320=true := by decide +kernel
theorem InwardFinite129to256Cert320 : InwardFinite129to256Box320.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree320 InwardFinite129to256Pass320

def InwardFinite129to256Box321 : InwardFiniteBox := ⟨165,168,1585267068834414592,2305843009213693952,1152,6656⟩
def InwardFinite129to256Tree321 : InwardFiniteTree := .skip
theorem InwardFinite129to256Pass321 : InwardFinite129to256Tree321.checkFold InwardFinite129to256Box321=true := by decide +kernel
theorem InwardFinite129to256Cert321 : InwardFinite129to256Box321.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree321 InwardFinite129to256Pass321

def InwardFinite129to256Box324 : InwardFiniteBox := ⟨161,168,279223176896970752,936748722493063168,6656,12032⟩
def InwardFinite129to256Tree324 : InwardFiniteTree := (.splitQ 504403158265495552 (.splitQ 378302368699121664 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf (.splitA 10240 .leaf .leaf))) (.splitQ 684547143360315392 (.splitA 8448 (.splitQ 612489549322387456 .leaf .leaf) (.splitQ 612489549322387456 .leaf .leaf)) (.splitA 8448 (.splitQ 792633534417207296 .leaf .leaf) (.splitQ 792633534417207296 (.splitA 10240 .leaf .leaf) (.splitA 10240 .leaf .leaf)))))
theorem InwardFinite129to256Pass324 : InwardFinite129to256Tree324.checkFold InwardFinite129to256Box324=true := by decide +kernel
theorem InwardFinite129to256Cert324 : InwardFinite129to256Box324.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree324 InwardFinite129to256Pass324

def InwardFinite129to256Box325 : InwardFiniteBox := ⟨161,168,936748722493063168,1369094286720630784,6656,12032⟩
def InwardFinite129to256Tree325 : InwardFiniteTree := (.splitQ 1152921504606846976 (.splitA 8448 (.splitQ 1044835113549955072 .leaf (.splitA 7424 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitA 10240 .leaf .leaf) (.splitA 10240 .leaf .leaf))) (.splitA 8448 (.splitQ 1297036692682702848 (.splitA 7424 (.splitQ 1224979098644774912 .leaf .leaf) (.splitQ 1224979098644774912 .leaf .leaf)) (.splitA 7424 .leaf .leaf)) (.splitA 10240 (.splitQ 1297036692682702848 (.splitQ 1224979098644774912 .leaf .leaf) .leaf) (.splitQ 1297036692682702848 .leaf .leaf))))
theorem InwardFinite129to256Pass325 : InwardFinite129to256Tree325.checkFold InwardFinite129to256Box325=true := by decide +kernel
theorem InwardFinite129to256Cert325 : InwardFinite129to256Box325.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree325 InwardFinite129to256Pass325

def InwardFinite129to256Box326 : InwardFiniteBox := ⟨161,168,1369094286720630784,2305843009213693952,6656,12032⟩
def InwardFinite129to256Tree326 : InwardFiniteTree := (.splitQ 1585267068834414592 (.splitA 8448 (.splitQ 1513209474796486656 (.splitA 7424 (.splitN 164 (.splitQ 1441151880758558720 .leaf .leaf) (.splitQ 1441151880758558720 .leaf .leaf)) (.splitQ 1441151880758558720 .leaf (.splitN 164 .leaf .leaf))) (.splitN 166 .skip (.splitN 167 .skip .leaf))) (.splitA 10240 (.splitQ 1513209474796486656 (.splitQ 1441151880758558720 .leaf (.splitA 9216 .leaf .leaf)) (.splitN 166 .skip .leaf)) (.splitQ 1513209474796486656 (.splitQ 1441151880758558720 .leaf .leaf) .leaf))) .skip)
theorem InwardFinite129to256Pass326 : InwardFinite129to256Tree326.checkFold InwardFinite129to256Box326=true := by decide +kernel
theorem InwardFinite129to256Cert326 : InwardFinite129to256Box326.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree326 InwardFinite129to256Pass326

end SharpKL
