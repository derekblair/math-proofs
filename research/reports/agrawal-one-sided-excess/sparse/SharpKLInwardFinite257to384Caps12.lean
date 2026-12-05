import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite257to384Box370 : InwardFiniteBox := ⟨289,320,2089670227099910144,3116490942140383232,4736,7424⟩
def InwardFinite257to384Tree370 : InwardFiniteTree := (.splitQ 2603080584620146688 (.splitA 6016 (.splitQ 2341871806232657920 (.splitA 5376 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2215771016666284032 .leaf .leaf)) (.splitN 304 (.splitA 5376 (.splitQ 2467972595799031808 .leaf .leaf) (.splitQ 2467972595799031808 .leaf .leaf)) (.splitA 5376 (.splitQ 2467972595799031808 .leaf .leaf) .leaf))) (.splitQ 2341871806232657920 (.splitQ 2215771016666284032 .leaf .leaf) (.splitQ 2467972595799031808 (.splitA 6656 .leaf .leaf) (.splitN 304 .leaf .leaf)))) (.splitN 304 (.splitQ 2855282163752894464 (.splitQ 2792231768969707520 (.splitA 6016 (.splitN 296 .leaf (.splitA 5376 .leaf .leaf)) (.splitA 6656 .leaf .leaf)) .skip) .skip) (.splitQ 2981382953319268352 (.splitA 6016 (.splitA 5376 (.splitN 312 .leaf .leaf) (.splitQ 2792231768969707520 .leaf .leaf)) (.splitQ 2792231768969707520 (.splitA 6656 .leaf .leaf) .leaf)) .skip)))
theorem InwardFinite257to384Pass370 : InwardFinite257to384Tree370.checkFold InwardFinite257to384Box370=true := by decide +kernel
theorem InwardFinite257to384Cert370 : InwardFinite257to384Box370.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree370 InwardFinite257to384Pass370

def InwardFinite257to384Box371 : InwardFiniteBox := ⟨289,320,3116490942140383232,3458764513820540928,4736,7424⟩
def InwardFinite257to384Tree371 : InwardFiniteTree := .skip
theorem InwardFinite257to384Pass371 : InwardFinite257to384Tree371.checkFold InwardFinite257to384Box371=true := by decide +kernel
theorem InwardFinite257to384Cert371 : InwardFinite257to384Box371.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree371 InwardFinite257to384Pass371

def InwardFinite257to384Box372 : InwardFiniteBox := ⟨289,320,2089670227099910144,3458764513820540928,7424,12032⟩
def InwardFinite257to384Tree372 : InwardFiniteTree := (.splitQ 2431943798780067840 (.splitA 9216 (.splitQ 2260807012939988992 (.splitQ 2170735020392579072 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitQ 2260807012939988992 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf))) (.splitQ 2945354156300304384 (.splitQ 2684145377912815616 (.splitA 9216 (.splitQ 2558044588346441728 (.splitA 8064 .leaf .leaf) (.splitA 8064 .leaf .leaf)) (.splitQ 2558044588346441728 (.splitA 10496 .leaf .leaf) (.splitA 10496 .leaf .leaf))) (.splitN 296 .skip (.splitA 9216 (.splitN 308 .leaf (.splitQ 2810246167479189504 .leaf .leaf)) (.splitA 10496 (.splitN 308 .leaf .leaf) (.splitQ 2810246167479189504 .leaf .leaf))))) .skip))
theorem InwardFinite257to384Pass372 : InwardFinite257to384Tree372.checkFold InwardFinite257to384Box372=true := by decide +kernel
theorem InwardFinite257to384Cert372 : InwardFinite257to384Box372.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree372 InwardFinite257to384Pass372

def InwardFinite257to384Box377 : InwardFiniteBox := ⟨321,336,16,3458764513820540928,0,31⟩
def InwardFinite257to384Tree377 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass377 : InwardFinite257to384Tree377.checkFold InwardFinite257to384Box377=true := by decide +kernel
theorem InwardFinite257to384Cert377 : InwardFinite257to384Box377.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree377 InwardFinite257to384Pass377

def InwardFinite257to384Box379 : InwardFiniteBox := ⟨321,336,16,3458764513820540928,31,90⟩
def InwardFinite257to384Tree379 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass379 : InwardFinite257to384Tree379.checkFold InwardFinite257to384Box379=true := by decide +kernel
theorem InwardFinite257to384Cert379 : InwardFinite257to384Box379.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree379 InwardFinite257to384Pass379

def InwardFinite257to384Box381 : InwardFiniteBox := ⟨321,336,16,3458764513820540928,90,192⟩
def InwardFinite257to384Tree381 : InwardFiniteTree := (.splitQ 8388608 .leaf (.splitN 328 .leaf .leaf))
theorem InwardFinite257to384Pass381 : InwardFinite257to384Tree381.checkFold InwardFinite257to384Box381=true := by decide +kernel
theorem InwardFinite257to384Cert381 : InwardFinite257to384Box381.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree381 InwardFinite257to384Pass381

def InwardFinite257to384Box383 : InwardFiniteBox := ⟨321,336,16,8388608,192,1888⟩
def InwardFinite257to384Tree383 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass383 : InwardFinite257to384Tree383.checkFold InwardFinite257to384Box383=true := by decide +kernel
theorem InwardFinite257to384Cert383 : InwardFinite257to384Box383.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree383 InwardFinite257to384Pass383

def InwardFinite257to384Box385 : InwardFiniteBox := ⟨321,336,8388608,171798691840,192,1888⟩
def InwardFinite257to384Tree385 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite257to384Pass385 : InwardFinite257to384Tree385.checkFold InwardFinite257to384Box385=true := by decide +kernel
theorem InwardFinite257to384Cert385 : InwardFinite257to384Box385.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree385 InwardFinite257to384Pass385

def InwardFinite257to384Box388 : InwardFiniteBox := ⟨321,328,171798691840,3458764513820540928,192,336⟩
def InwardFinite257to384Tree388 : InwardFiniteTree := (.splitQ 272678883688448 .leaf (.splitQ 69805794224242688 (.splitA 244 .leaf .leaf) (.splitQ 2585066186110664704 (.splitN 324 .leaf .leaf) .leaf)))
theorem InwardFinite257to384Pass388 : InwardFinite257to384Tree388.checkFold InwardFinite257to384Box388=true := by decide +kernel
theorem InwardFinite257to384Cert388 : InwardFinite257to384Box388.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree388 InwardFinite257to384Pass388

def InwardFinite257to384Box390 : InwardFiniteBox := ⟨321,328,171798691840,378302368699121664,336,1888⟩
def InwardFinite257to384Tree390 : InwardFiniteTree := (.splitA 800 (.splitA 496 (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitA 416 .leaf .leaf) (.splitA 416 .leaf .leaf))) (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitA 640 .leaf .leaf) (.splitA 640 .leaf .leaf)))) (.splitA 1216 (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 .leaf .leaf)) (.splitQ 11258999068426240 .leaf (.splitQ 180143985094819840 (.splitQ 90071992547409920 .leaf .leaf) .leaf))))
theorem InwardFinite257to384Pass390 : InwardFinite257to384Tree390.checkFold InwardFinite257to384Box390=true := by decide +kernel
theorem InwardFinite257to384Cert390 : InwardFinite257to384Box390.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree390 InwardFinite257to384Pass390

def InwardFinite257to384Box394 : InwardFiniteBox := ⟨321,324,378302368699121664,3458764513820540928,336,456⟩
def InwardFinite257to384Tree394 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass394 : InwardFinite257to384Tree394.checkFold InwardFinite257to384Box394=true := by decide +kernel
theorem InwardFinite257to384Cert394 : InwardFinite257to384Box394.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree394 InwardFinite257to384Pass394

def InwardFinite257to384Box396 : InwardFiniteBox := ⟨321,324,378302368699121664,1143914305352105984,456,1216⟩
def InwardFinite257to384Tree396 : InwardFiniteTree := (.splitA 752 (.splitA 656 (.splitQ 756604737398243328 (.splitA 528 .leaf .leaf) (.splitA 592 .leaf .leaf)) (.splitQ 756604737398243328 .leaf .leaf)) (.splitQ 756604737398243328 (.splitA 928 .leaf (.splitQ 567453553048682496 .leaf .leaf)) (.splitA 928 (.splitQ 945755921747804160 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass396 : InwardFinite257to384Tree396.checkFold InwardFinite257to384Box396=true := by decide +kernel
theorem InwardFinite257to384Cert396 : InwardFinite257to384Box396.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree396 InwardFinite257to384Pass396

def InwardFinite257to384Box397 : InwardFiniteBox := ⟨321,324,1143914305352105984,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree397 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1720375057655529472 (.splitA 976 (.splitA 768 (.splitN 322 .leaf .leaf) (.splitQ 1432144681503817728 (.splitA 864 .leaf .leaf) (.splitA 864 .leaf .leaf))) (.splitQ 1432144681503817728 (.splitA 1056 .leaf .leaf) (.splitA 1120 .leaf .leaf))) (.splitQ 3017411750338232320 (.splitN 322 (.splitA 704 .leaf (.splitQ 2044634230826205184 (.splitA 1008 .leaf .leaf) (.splitA 1008 .leaf (.splitQ 2287828610704211968 .leaf .leaf)))) (.splitA 704 .leaf (.splitQ 2044634230826205184 (.splitA 1008 .leaf .leaf) (.splitA 1008 .leaf (.splitQ 2287828610704211968 .leaf .leaf))))) .skip)))
theorem InwardFinite257to384Pass397 : InwardFinite257to384Tree397.checkFold InwardFinite257to384Box397=true := by decide +kernel
theorem InwardFinite257to384Cert397 : InwardFinite257to384Box397.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree397 InwardFinite257to384Pass397

def InwardFinite257to384Box399 : InwardFiniteBox := ⟨325,328,378302368699121664,3458764513820540928,336,456⟩
def InwardFinite257to384Tree399 : InwardFiniteTree := .leaf
theorem InwardFinite257to384Pass399 : InwardFinite257to384Tree399.checkFold InwardFinite257to384Box399=true := by decide +kernel
theorem InwardFinite257to384Cert399 : InwardFinite257to384Box399.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree399 InwardFinite257to384Pass399

def InwardFinite257to384Box401 : InwardFiniteBox := ⟨325,328,378302368699121664,1143914305352105984,456,1216⟩
def InwardFinite257to384Tree401 : InwardFiniteTree := (.splitA 752 (.splitA 656 (.splitQ 756604737398243328 (.splitA 528 .leaf .leaf) (.splitA 592 .leaf .leaf)) (.splitQ 756604737398243328 .leaf .leaf)) (.splitQ 756604737398243328 (.splitA 928 .leaf (.splitQ 567453553048682496 .leaf .leaf)) (.splitA 928 (.splitA 832 .leaf .leaf) (.splitA 1024 .leaf .leaf))))
theorem InwardFinite257to384Pass401 : InwardFinite257to384Tree401.checkFold InwardFinite257to384Box401=true := by decide +kernel
theorem InwardFinite257to384Cert401 : InwardFinite257to384Box401.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree401 InwardFinite257to384Pass401

def InwardFinite257to384Box402 : InwardFiniteBox := ⟨325,328,1143914305352105984,3458764513820540928,456,1216⟩
def InwardFinite257to384Tree402 : InwardFiniteTree := (.splitA 576 .leaf (.splitQ 1720375057655529472 (.splitA 848 (.splitA 704 .leaf (.splitQ 1432144681503817728 .leaf .leaf)) (.splitA 1056 (.splitQ 1432144681503817728 (.splitA 944 .leaf .leaf) (.splitA 944 .leaf .leaf)) (.splitQ 1432144681503817728 .leaf .leaf))) (.splitQ 3017411750338232320 (.splitN 326 (.splitA 704 .leaf (.splitQ 2044634230826205184 (.splitA 1008 (.splitA 848 .leaf .leaf) .leaf) (.splitA 1008 .leaf (.splitQ 2287828610704211968 .leaf (.splitQ 2467972595799031808 .leaf .leaf))))) (.splitA 704 .leaf (.splitQ 2044634230826205184 (.splitA 1008 (.splitA 848 .leaf .leaf) .leaf) (.splitA 1008 .leaf (.splitQ 2531022990582218752 (.splitQ 2287828610704211968 .leaf .leaf) .leaf))))) .skip)))
theorem InwardFinite257to384Pass402 : InwardFinite257to384Tree402.checkFold InwardFinite257to384Box402=true := by decide +kernel
theorem InwardFinite257to384Cert402 : InwardFinite257to384Box402.Certified :=
  inward_finite_tree_Fold_sound InwardFinite257to384Tree402 InwardFinite257to384Pass402

end SharpKL
