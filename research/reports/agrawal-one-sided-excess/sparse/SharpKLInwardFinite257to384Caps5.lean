import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box179 : InwardFiniteBox := ⟨273,288,720575940379279360,2089670227099910144,3072,4736⟩
def InwardFinite257to384Tree179 : InwardFiniteTree := (.splitQ 1405123083739594752 (.splitQ 1062849512059437056 (.splitA 3712 .leaf (.splitQ 891712726219358208 .leaf .leaf)) (.splitA 3712 (.splitQ 1233986297899515904 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf))) (.splitQ 1747396655419752448 (.splitA 3712 (.splitQ 1576259869579673600 .leaf .leaf) (.splitQ 1576259869579673600 .leaf .leaf)) (.splitA 3712 (.splitQ 1918533441259831296 (.splitA 3392 .leaf .leaf) (.splitN 280 (.splitA 3392 .leaf .leaf) .leaf)) (.splitQ 1918533441259831296 (.splitA 4032 .leaf .leaf) (.splitA 4032 .leaf .leaf)))))
theorem InwardFinite257to384Pass179 : InwardFinite257to384Tree179.checkFold InwardFinite257to384Box179=true := by decide +kernel
theorem InwardFinite257to384Cert179 : InwardFinite257to384Box179.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree179 InwardFinite257to384Pass179

def InwardFinite257to384Box183 : InwardFiniteBox := ⟨273,280,2089670227099910144,2603080584620146688,3072,4736⟩
def InwardFinite257to384Tree183 : InwardFiniteTree := (.splitA 3712 (.splitQ 2341871806232657920 (.splitA 3392 (.splitQ 2215771016666284032 .leaf (.splitN 276 .leaf .leaf)) (.splitQ 2215771016666284032 .leaf .leaf)) (.splitQ 2531022990582218752 (.splitN 276 (.splitA 3392 .leaf .leaf) (.splitA 3392 .leaf .leaf)) .skip)) (.splitQ 2341871806232657920 (.splitA 4032 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2215771016666284032 .leaf .leaf)) (.splitQ 2531022990582218752 (.splitA 4032 (.splitN 276 .leaf .leaf) (.splitN 276 .leaf .leaf)) .skip)))
theorem InwardFinite257to384Pass183 : InwardFinite257to384Tree183.checkFold InwardFinite257to384Box183=true := by decide +kernel
theorem InwardFinite257to384Cert183 : InwardFinite257to384Box183.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree183 InwardFinite257to384Pass183

def InwardFinite257to384Box184 : InwardFiniteBox := ⟨281,288,2089670227099910144,2603080584620146688,3072,4736⟩
def InwardFinite257to384Tree184 : InwardFiniteTree := (.splitA 3712 (.splitQ 2341871806232657920 (.splitA 3392 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2215771016666284032 .leaf .leaf)) (.splitN 284 (.splitA 3392 (.splitQ 2467972595799031808 .leaf .leaf) .leaf) (.splitA 3392 (.splitQ 2467972595799031808 .leaf .leaf) .leaf))) (.splitQ 2341871806232657920 (.splitA 4032 .leaf (.splitQ 2215771016666284032 .leaf .leaf)) (.splitA 4032 (.splitQ 2467972595799031808 .leaf .leaf) (.splitQ 2467972595799031808 .leaf (.splitA 4352 .leaf .leaf)))))
theorem InwardFinite257to384Pass184 : InwardFinite257to384Tree184.checkFold InwardFinite257to384Box184=true := by decide +kernel
theorem InwardFinite257to384Cert184 : InwardFinite257to384Box184.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree184 InwardFinite257to384Pass184

def InwardFinite257to384Box185 : InwardFiniteBox := ⟨273,288,2603080584620146688,2774217370460225536,3072,4736⟩
def InwardFinite257to384Tree185 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass185 : InwardFinite257to384Tree185.checkFold InwardFinite257to384Box185=true := by decide +kernel
theorem InwardFinite257to384Cert185 : InwardFinite257to384Box185.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree185 InwardFinite257to384Pass185

def InwardFinite257to384Box186 : InwardFiniteBox := ⟨273,288,2774217370460225536,3458764513820540928,3072,4736⟩
def InwardFinite257to384Tree186 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass186 : InwardFinite257to384Tree186.checkFold InwardFinite257to384Box186=true := by decide +kernel
theorem InwardFinite257to384Cert186 : InwardFinite257to384Box186.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree186 InwardFinite257to384Pass186

def InwardFinite257to384Box188 : InwardFiniteBox := ⟨257,288,16,720575940379279360,4736,12032⟩
def InwardFinite257to384Tree188 : InwardFiniteTree := (.splitQ 327680 .leaf (.splitQ 1477743627730944 .leaf (.splitQ 333266372425416704 (.splitQ 94575592174780416 (.splitQ 32651097298436096 (.splitA 7424 .leaf (.splitQ 15199648742375424 .leaf .leaf)) (.splitA 7424 .leaf (.splitQ 56294995342131200 .leaf .leaf))) (.splitA 7424 (.splitQ 189151184349560832 .leaf (.splitA 6016 .leaf .leaf)) (.splitQ 189151184349560832 (.splitA 9216 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf)))) (.splitA 7424 (.splitQ 522417556774977536 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitQ 522417556774977536 (.splitQ 423338364972826624 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf)) (.splitA 9216 .leaf (.splitQ 621496748577128448 .leaf .leaf)))))))
theorem InwardFinite257to384Pass188 : InwardFinite257to384Tree188.checkFold InwardFinite257to384Box188=true := by decide +kernel
theorem InwardFinite257to384Cert188 : InwardFinite257to384Box188.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree188 InwardFinite257to384Pass188

def InwardFinite257to384Box191 : InwardFiniteBox := ⟨257,288,720575940379279360,1405123083739594752,4736,12032⟩
def InwardFinite257to384Tree191 : InwardFiniteTree := (.splitA 7424 (.splitQ 1062849512059437056 (.splitQ 891712726219358208 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf .leaf)) (.splitA 6016 (.splitQ 1233986297899515904 .leaf .leaf) (.splitQ 1233986297899515904 .leaf .leaf))) (.splitQ 1062849512059437056 (.splitQ 891712726219358208 (.splitA 9216 .leaf .leaf) (.splitA 9216 .leaf .leaf)) (.splitQ 1233986297899515904 (.splitA 9216 .leaf (.splitQ 1143914305352105984 .leaf .leaf)) (.splitA 9216 .leaf (.splitQ 1315051091192184832 .leaf .leaf)))))
theorem InwardFinite257to384Pass191 : InwardFinite257to384Tree191.checkFold InwardFinite257to384Box191=true := by decide +kernel
theorem InwardFinite257to384Cert191 : InwardFinite257to384Box191.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree191 InwardFinite257to384Pass191

def InwardFinite257to384Box192 : InwardFiniteBox := ⟨257,288,1405123083739594752,2089670227099910144,4736,12032⟩
def InwardFinite257to384Tree192 : InwardFiniteTree := (.splitA 7424 (.splitQ 1747396655419752448 (.splitA 6016 (.splitQ 1576259869579673600 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf)) (.splitQ 1576259869579673600 .leaf (.splitA 6656 .leaf .leaf))) (.splitA 6016 (.splitQ 1918533441259831296 (.splitA 5376 (.splitN 272 .leaf .leaf) .leaf) (.splitN 272 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf))) (.splitQ 1918533441259831296 (.splitA 6656 .leaf .leaf) (.splitA 6656 .leaf .leaf)))) (.splitQ 1747396655419752448 (.splitQ 1576259869579673600 (.splitA 9216 .leaf (.splitA 10496 .leaf .leaf)) (.splitA 9216 .leaf (.splitA 10496 .leaf .leaf))) (.splitA 9216 (.splitQ 1918533441259831296 (.splitQ 1828461448712421376 .leaf .leaf) (.splitQ 1999598234552500224 .leaf .leaf)) (.splitQ 1918533441259831296 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf)))))
theorem InwardFinite257to384Pass192 : InwardFinite257to384Tree192.checkFold InwardFinite257to384Box192=true := by decide +kernel
theorem InwardFinite257to384Cert192 : InwardFinite257to384Box192.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree192 InwardFinite257to384Pass192

def InwardFinite257to384Box195 : InwardFiniteBox := ⟨257,272,2089670227099910144,3458764513820540928,4736,7424⟩
def InwardFinite257to384Tree195 : InwardFiniteTree := (.splitQ 2774217370460225536 (.splitQ 2603080584620146688 (.splitQ 2467972595799031808 (.splitA 6016 (.splitN 264 (.splitQ 2278821411449470976 (.splitA 5376 .leaf .leaf) (.splitQ 2413929400270585856 (.splitA 5376 .leaf .leaf) .skip)) (.splitQ 2278821411449470976 (.splitA 5376 .leaf .leaf) (.splitA 5376 .leaf .leaf))) (.splitQ 2278821411449470976 (.splitA 6656 .leaf .leaf) (.splitN 264 .leaf (.splitA 6656 .leaf .leaf)))) .skip) .skip) .skip)
theorem InwardFinite257to384Pass195 : InwardFinite257to384Tree195.checkFold InwardFinite257to384Box195=true := by decide +kernel
theorem InwardFinite257to384Cert195 : InwardFinite257to384Box195.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree195 InwardFinite257to384Pass195

def InwardFinite257to384Box196 : InwardFiniteBox := ⟨273,288,2089670227099910144,3458764513820540928,4736,7424⟩
def InwardFinite257to384Tree196 : InwardFiniteTree := (.splitQ 2774217370460225536 (.splitQ 2603080584620146688 (.splitA 6016 (.splitQ 2341871806232657920 (.splitA 5376 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2215771016666284032 .leaf .leaf)) (.splitN 280 (.splitQ 2531022990582218752 (.splitA 5376 .leaf .leaf) .skip) (.splitA 5376 (.splitQ 2467972595799031808 .leaf .leaf) .leaf))) (.splitQ 2341871806232657920 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2467972595799031808 (.splitA 6656 .leaf .leaf) (.splitN 280 .leaf .leaf)))) .skip) .skip)
theorem InwardFinite257to384Pass196 : InwardFinite257to384Tree196.checkFold InwardFinite257to384Box196=true := by decide +kernel
theorem InwardFinite257to384Cert196 : InwardFinite257to384Box196.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree196 InwardFinite257to384Pass196

def InwardFinite257to384Box197 : InwardFiniteBox := ⟨257,288,2089670227099910144,3458764513820540928,7424,12032⟩
def InwardFinite257to384Tree197 : InwardFiniteTree := (.splitQ 2774217370460225536 (.splitQ 2603080584620146688 (.splitA 9216 (.splitQ 2341871806232657920 (.splitQ 2215771016666284032 (.splitA 8064 .leaf .leaf) (.splitN 272 (.splitA 8064 .leaf .leaf) .leaf)) (.splitN 272 (.splitQ 2467972595799031808 (.splitN 264 .leaf .leaf) .skip) (.splitQ 2467972595799031808 .leaf (.splitA 8064 .leaf .leaf)))) (.splitQ 2341871806232657920 (.splitQ 2215771016666284032 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf)) (.splitN 272 (.splitQ 2467972595799031808 (.splitA 10496 .leaf .leaf) .skip) (.splitQ 2467972595799031808 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf))))) .skip) .skip)
theorem InwardFinite257to384Pass197 : InwardFinite257to384Tree197.checkFold InwardFinite257to384Box197=true := by decide +kernel
theorem InwardFinite257to384Cert197 : InwardFinite257to384Box197.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree197 InwardFinite257to384Pass197

def InwardFinite257to384Box201 : InwardFiniteBox := ⟨289,304,16,3458764513820540928,0,31⟩
def InwardFinite257to384Tree201 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass201 : InwardFinite257to384Tree201.checkFold InwardFinite257to384Box201=true := by decide +kernel
theorem InwardFinite257to384Cert201 : InwardFinite257to384Box201.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree201 InwardFinite257to384Pass201

def InwardFinite257to384Box203 : InwardFiniteBox := ⟨289,304,16,3458764513820540928,31,90⟩
def InwardFinite257to384Tree203 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass203 : InwardFinite257to384Tree203.checkFold InwardFinite257to384Box203=true := by decide +kernel
theorem InwardFinite257to384Cert203 : InwardFinite257to384Box203.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree203 InwardFinite257to384Pass203

def InwardFinite257to384Box205 : InwardFiniteBox := ⟨289,304,16,3458764513820540928,90,192⟩
def InwardFinite257to384Tree205 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass205 : InwardFinite257to384Tree205.checkFold InwardFinite257to384Box205=true := by decide +kernel
theorem InwardFinite257to384Cert205 : InwardFinite257to384Box205.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree205 InwardFinite257to384Pass205

def InwardFinite257to384Box207 : InwardFiniteBox := ⟨289,304,16,8388608,192,1888⟩
def InwardFinite257to384Tree207 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass207 : InwardFinite257to384Tree207.checkFold InwardFinite257to384Box207=true := by decide +kernel
theorem InwardFinite257to384Cert207 : InwardFinite257to384Box207.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree207 InwardFinite257to384Pass207

def InwardFinite257to384Box209 : InwardFiniteBox := ⟨289,304,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree209 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass209 : InwardFinite257to384Tree209.checkFold InwardFinite257to384Box209=true := by decide +kernel
theorem InwardFinite257to384Cert209 : InwardFinite257to384Box209.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree209 InwardFinite257to384Pass209

def InwardFinite257to384Box212 : InwardFiniteBox := ⟨289,296,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree212 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 2296835809958952960 (.splitQ 17451448556060672 .leaf (.splitQ 1648317463617601536 (.splitN 292 .leaf .leaf) .leaf)) .leaf))
theorem InwardFinite257to384Pass212 : InwardFinite257to384Tree212.checkFold InwardFinite257to384Box212=true := by decide +kernel
theorem InwardFinite257to384Cert212 : InwardFinite257to384Box212.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree212 InwardFinite257to384Pass212

def InwardFinite257to384Box214 : InwardFiniteBox := ⟨289,296,171798691840,272678883688448,336,1888⟩
def InwardFinite257to384Tree214 : InwardFiniteTree := (.splitA 800 .leaf .leaf)
theorem InwardFinite257to384Pass214 : InwardFinite257to384Tree214.checkFold InwardFinite257to384Box214=true := by decide +kernel
theorem InwardFinite257to384Cert214 : InwardFinite257to384Box214.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree214 InwardFinite257to384Pass214

end SharpKL
