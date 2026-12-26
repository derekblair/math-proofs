import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite65to128Box472 : InwardFiniteBox := ⟨105,112,288230376151711744,648518346341351424,5504,12032⟩
def InwardFinite65to128Tree472 : InwardFiniteTree := (.splitA 7808 (.splitQ 522417556774977536 (.splitQ 396316767208603648 (.splitA 6656 .leaf .leaf) (.splitA 6656 (.splitQ 450359962737049600 .leaf (.splitA 6016 .leaf .leaf)) (.splitQ 450359962737049600 .leaf .leaf))) (.splitA 6656 (.splitN 108 (.splitQ 576460752303423488 .leaf (.splitA 6016 .leaf .leaf)) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 576460752303423488 .leaf (.splitN 108 .leaf .leaf)))) (.splitQ 450359962737049600 (.splitA 9728 (.splitQ 360287970189639680 .leaf .leaf) (.splitQ 360287970189639680 .leaf .leaf)) (.splitA 9728 (.splitQ 558446353793941504 (.splitQ 504403158265495552 .leaf .leaf) (.splitA 8448 .leaf .leaf)) (.splitQ 558446353793941504 (.splitQ 504403158265495552 .leaf .leaf) (.splitA 10752 .leaf .leaf)))))
theorem InwardFinite65to128Pass472 : InwardFinite65to128Tree472.checkFold InwardFinite65to128Box472=true := by decide +kernel
theorem InwardFinite65to128Cert472 : InwardFinite65to128Box472.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree472 InwardFinite65to128Pass472

def InwardFinite65to128Box475 : InwardFiniteBox := ⟨105,108,648518346341351424,864691128455135232,5504,7808⟩
def InwardFinite65to128Tree475 : InwardFiniteTree := (.splitA 6656 (.splitQ 756604737398243328 (.splitA 6016 (.splitN 106 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 106 (.splitA 6016 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitA 6016 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)))) (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) (.splitN 106 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf))))
theorem InwardFinite65to128Pass475 : InwardFinite65to128Tree475.checkFold InwardFinite65to128Box475=true := by decide +kernel
theorem InwardFinite65to128Cert475 : InwardFinite65to128Box475.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree475 InwardFinite65to128Pass475

def InwardFinite65to128Box476 : InwardFiniteBox := ⟨109,112,648518346341351424,864691128455135232,5504,7808⟩
def InwardFinite65to128Tree476 : InwardFiniteTree := (.splitA 6656 (.splitQ 756604737398243328 (.splitA 6016 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 720575940379279360 .leaf .leaf)) (.splitN 110 (.splitA 6016 (.splitQ 828662331436171264 .leaf .leaf) (.splitQ 828662331436171264 .leaf .leaf)) (.splitA 6016 .leaf .leaf))) (.splitQ 756604737398243328 (.splitQ 720575940379279360 .leaf .leaf) (.splitQ 828662331436171264 (.splitA 7168 .leaf .leaf) (.splitN 110 .leaf .leaf))))
theorem InwardFinite65to128Pass476 : InwardFinite65to128Tree476.checkFold InwardFinite65to128Box476=true := by decide +kernel
theorem InwardFinite65to128Cert476 : InwardFinite65to128Box476.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree476 InwardFinite65to128Pass476

def InwardFinite65to128Box477 : InwardFiniteBox := ⟨105,112,648518346341351424,864691128455135232,7808,12032⟩
def InwardFinite65to128Tree477 : InwardFiniteTree := (.splitA 9728 (.splitQ 792633534417207296 (.splitQ 720575940379279360 (.splitA 8448 .leaf .leaf) (.splitN 108 (.splitA 8448 .leaf .leaf) (.splitA 8448 .leaf .leaf))) (.splitN 108 (.splitA 8448 .leaf (.splitA 8960 .leaf .leaf)) (.splitA 8448 .leaf .leaf))) (.splitQ 756604737398243328 (.splitA 10752 (.splitQ 720575940379279360 .leaf .leaf) .leaf) (.splitA 10752 (.splitQ 828662331436171264 (.splitN 108 .leaf .leaf) .leaf) (.splitQ 828662331436171264 .leaf .leaf))))
theorem InwardFinite65to128Pass477 : InwardFinite65to128Tree477.checkFold InwardFinite65to128Box477=true := by decide +kernel
theorem InwardFinite65to128Cert477 : InwardFinite65to128Box477.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree477 InwardFinite65to128Pass477

def InwardFinite65to128Box481 : InwardFiniteBox := ⟨105,108,864691128455135232,1080863910568919040,5504,7808⟩
def InwardFinite65to128Tree481 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitA 6656 (.splitN 106 (.splitQ 972777519512027136 (.splitA 6016 (.splitN 105 .leaf .leaf) (.splitN 105 .leaf .leaf)) .skip) (.splitQ 936748722493063168 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf (.splitN 107 .leaf .leaf)))) (.splitN 106 (.splitQ 972777519512027136 (.splitA 7168 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) .skip) (.splitQ 936748722493063168 (.splitA 7168 .leaf .leaf) (.splitA 7168 .leaf .leaf)))) .skip)
theorem InwardFinite65to128Pass481 : InwardFinite65to128Tree481.checkFold InwardFinite65to128Box481=true := by decide +kernel
theorem InwardFinite65to128Cert481 : InwardFinite65to128Box481.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree481 InwardFinite65to128Pass481

def InwardFinite65to128Box482 : InwardFiniteBox := ⟨109,112,864691128455135232,1080863910568919040,5504,7808⟩
def InwardFinite65to128Tree482 : InwardFiniteTree := (.splitA 6656 (.splitN 110 (.splitQ 1008806316530991104 (.splitQ 936748722493063168 (.splitA 6016 .leaf .leaf) (.splitA 6016 .leaf (.splitN 109 .leaf .leaf))) .skip) (.splitQ 972777519512027136 (.splitA 6016 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitA 6016 .leaf (.splitN 111 .leaf .leaf)) .skip))) (.splitQ 972777519512027136 (.splitN 110 (.splitA 7168 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitA 7168 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf))) (.splitQ 1044835113549955072 (.splitN 110 (.splitQ 1008806316530991104 .leaf .skip) (.splitA 7168 .leaf .leaf)) .skip)))
theorem InwardFinite65to128Pass482 : InwardFinite65to128Tree482.checkFold InwardFinite65to128Box482=true := by decide +kernel
theorem InwardFinite65to128Cert482 : InwardFinite65to128Box482.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree482 InwardFinite65to128Pass482

def InwardFinite65to128Box484 : InwardFiniteBox := ⟨105,108,864691128455135232,1080863910568919040,7808,12032⟩
def InwardFinite65to128Tree484 : InwardFiniteTree := (.splitQ 1008806316530991104 (.splitA 9728 (.splitQ 936748722493063168 (.splitA 8448 (.splitN 106 .leaf .leaf) (.splitN 106 .leaf .leaf)) (.splitN 106 (.splitQ 972777519512027136 (.splitA 8448 .leaf .leaf) .skip) (.splitA 8448 .leaf (.splitA 8960 .leaf .leaf)))) (.splitQ 936748722493063168 (.splitA 10752 .leaf .leaf) (.splitA 10752 (.splitN 106 .leaf .leaf) (.splitN 106 .leaf .leaf)))) .skip)
theorem InwardFinite65to128Pass484 : InwardFinite65to128Tree484.checkFold InwardFinite65to128Box484=true := by decide +kernel
theorem InwardFinite65to128Cert484 : InwardFinite65to128Box484.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree484 InwardFinite65to128Pass484

def InwardFinite65to128Box485 : InwardFiniteBox := ⟨109,112,864691128455135232,1080863910568919040,7808,12032⟩
def InwardFinite65to128Tree485 : InwardFiniteTree := (.splitA 9728 (.splitQ 972777519512027136 (.splitA 8448 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 (.splitA 8960 .leaf .leaf) .leaf)) (.splitQ 1044835113549955072 (.splitN 110 (.splitQ 1008806316530991104 (.splitA 8448 .leaf .leaf) .skip) (.splitA 8448 .leaf .leaf)) .skip)) (.splitQ 972777519512027136 (.splitA 10752 (.splitQ 936748722493063168 .leaf .leaf) (.splitQ 936748722493063168 .leaf .leaf)) (.splitQ 1044835113549955072 (.splitA 10752 (.splitN 110 .leaf .leaf) (.splitN 110 .leaf .leaf)) .skip)))
theorem InwardFinite65to128Pass485 : InwardFinite65to128Tree485.checkFold InwardFinite65to128Box485=true := by decide +kernel
theorem InwardFinite65to128Cert485 : InwardFinite65to128Box485.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree485 InwardFinite65to128Pass485

def InwardFinite65to128Box486 : InwardFiniteBox := ⟨105,112,1080863910568919040,1152921504606846976,5504,12032⟩
def InwardFinite65to128Tree486 : InwardFiniteTree := .skip
theorem InwardFinite65to128Pass486 : InwardFinite65to128Tree486.checkFold InwardFinite65to128Box486=true := by decide +kernel
theorem InwardFinite65to128Cert486 : InwardFinite65to128Box486.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree486 InwardFinite65to128Pass486

def InwardFinite65to128Box488 : InwardFiniteBox := ⟨113,128,16,1152921504606846976,0,51⟩
def InwardFinite65to128Tree488 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass488 : InwardFinite65to128Tree488.checkFold InwardFinite65to128Box488=true := by decide +kernel
theorem InwardFinite65to128Cert488 : InwardFinite65to128Box488.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree488 InwardFinite65to128Pass488

def InwardFinite65to128Box491 : InwardFiniteBox := ⟨113,120,16,1152921504606846976,51,200⟩
def InwardFinite65to128Tree491 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass491 : InwardFinite65to128Tree491.checkFold InwardFinite65to128Box491=true := by decide +kernel
theorem InwardFinite65to128Cert491 : InwardFinite65to128Box491.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree491 InwardFinite65to128Pass491

def InwardFinite65to128Box493 : InwardFiniteBox := ⟨113,120,16,1152921504606846976,200,528⟩
def InwardFinite65to128Tree493 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass493 : InwardFinite65to128Tree493.checkFold InwardFinite65to128Box493=true := by decide +kernel
theorem InwardFinite65to128Cert493 : InwardFinite65to128Box493.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree493 InwardFinite65to128Pass493

def InwardFinite65to128Box496 : InwardFiniteBox := ⟨113,120,16,262144,528,5504⟩
def InwardFinite65to128Tree496 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass496 : InwardFinite65to128Tree496.checkFold InwardFinite65to128Box496=true := by decide +kernel
theorem InwardFinite65to128Cert496 : InwardFinite65to128Box496.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree496 InwardFinite65to128Pass496

def InwardFinite65to128Box498 : InwardFiniteBox := ⟨113,120,262144,402653184,528,5504⟩
def InwardFinite65to128Tree498 : InwardFiniteTree := .leaf
theorem InwardFinite65to128Pass498 : InwardFinite65to128Tree498.checkFold InwardFinite65to128Box498=true := by decide +kernel
theorem InwardFinite65to128Cert498 : InwardFinite65to128Box498.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree498 InwardFinite65to128Pass498

def InwardFinite65to128Box500 : InwardFiniteBox := ⟨113,120,402653184,94489280512,528,5504⟩
def InwardFinite65to128Tree500 : InwardFiniteTree := (.splitA 1728 .leaf .leaf)
theorem InwardFinite65to128Pass500 : InwardFinite65to128Tree500.checkFold InwardFinite65to128Box500=true := by decide +kernel
theorem InwardFinite65to128Cert500 : InwardFinite65to128Box500.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree500 InwardFinite65to128Pass500

def InwardFinite65to128Box502 : InwardFiniteBox := ⟨113,120,94489280512,5497558138880,528,5504⟩
def InwardFinite65to128Tree502 : InwardFiniteTree := (.splitA 1728 .leaf .leaf)
theorem InwardFinite65to128Pass502 : InwardFinite65to128Tree502.checkFold InwardFinite65to128Box502=true := by decide +kernel
theorem InwardFinite65to128Cert502 : InwardFinite65to128Box502.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree502 InwardFinite65to128Pass502

def InwardFinite65to128Box504 : InwardFiniteBox := ⟨113,120,5497558138880,1152921504606846976,528,944⟩
def InwardFinite65to128Tree504 : InwardFiniteTree := (.splitQ 2533274790395904 .leaf (.splitN 116 (.splitQ 11821949021847552 .leaf (.splitN 114 .leaf .leaf)) (.splitQ 11821949021847552 .leaf (.splitQ 34902897112121344 .leaf .leaf))))
theorem InwardFinite65to128Pass504 : InwardFinite65to128Tree504.checkFold InwardFinite65to128Box504=true := by decide +kernel
theorem InwardFinite65to128Cert504 : InwardFinite65to128Box504.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree504 InwardFinite65to128Pass504

def InwardFinite65to128Box506 : InwardFiniteBox := ⟨113,120,5497558138880,56294995342131200,944,5504⟩
def InwardFinite65to128Tree506 : InwardFiniteTree := (.splitA 2240 (.splitA 1504 (.splitQ 5348024557502464 .leaf (.splitA 1184 .leaf .leaf)) (.splitQ 5348024557502464 .leaf (.splitA 1824 .leaf .leaf))) (.splitA 3520 (.splitQ 5348024557502464 .leaf .leaf) (.splitQ 5348024557502464 .leaf .leaf)))
theorem InwardFinite65to128Pass506 : InwardFinite65to128Tree506.checkFold InwardFinite65to128Box506=true := by decide +kernel
theorem InwardFinite65to128Cert506 : InwardFinite65to128Box506.Certified :=
  inward_finite_tree_Fold_sound InwardFinite65to128Tree506 InwardFinite65to128Pass506

end SharpKL
