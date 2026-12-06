import SharpKLInwardFiniteCoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite33to64Box147 : InwardFiniteBox := ⟨33,40,60129542144,10696049115004928,22016,131072⟩
def InwardFinite33to64Tree147 : InwardFiniteTree := (.splitA 54272 (.splitA 32768 .leaf (.splitQ 1168231104512 .leaf (.splitQ 11544872091648 .leaf (.splitA 43008 .leaf .leaf)))) (.splitA 86016 (.splitQ 1168231104512 .leaf (.splitQ 11544872091648 .leaf (.splitQ 61572651155456 .leaf (.splitQ 219902325555200 .leaf (.splitQ 545357767376896 .leaf (.splitQ 5066549580791808 .leaf .leaf)))))) (.splitQ 1168231104512 .leaf (.splitQ 11544872091648 .leaf (.splitQ 61572651155456 .leaf (.splitQ 219902325555200 .leaf (.splitQ 545357767376896 .leaf (.splitA 108544 .leaf .leaf))))))))
theorem InwardFinite33to64Pass147 : InwardFinite33to64Tree147.check InwardFinite33to64Box147=true := by decide +kernel
theorem InwardFinite33to64Cert147 : InwardFinite33to64Box147.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree147 InwardFinite33to64Pass147

def InwardFinite33to64Box151 : InwardFiniteBox := ⟨33,40,10696049115004928,99079191802150912,22016,54272⟩
def InwardFinite33to64Tree151 : InwardFiniteTree := (.splitQ 56294995342131200 (.splitA 32768 (.splitQ 34902897112121344 (.splitQ 19140298416324608 .leaf .leaf) .leaf) (.splitQ 34902897112121344 (.splitQ 19140298416324608 .leaf (.splitA 43008 .leaf .leaf)) (.splitA 43008 .leaf .leaf))) (.splitA 32768 (.splitQ 81064793292668928 (.splitA 27136 .leaf .leaf) (.splitA 27136 .leaf .leaf)) (.splitA 43008 (.splitQ 81064793292668928 .leaf .leaf) (.splitQ 81064793292668928 .leaf .leaf))))
theorem InwardFinite33to64Pass151 : InwardFinite33to64Tree151.check InwardFinite33to64Box151=true := by decide +kernel
theorem InwardFinite33to64Cert151 : InwardFinite33to64Box151.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree151 InwardFinite33to64Pass151

def InwardFinite33to64Box153 : InwardFiniteBox := ⟨33,40,99079191802150912,216172782113783808,22016,32768⟩
def InwardFinite33to64Tree153 : InwardFiniteTree := (.splitQ 171136785840078848 (.splitQ 139611588448485376 (.splitA 27136 (.splitQ 117093590311632896 .leaf .leaf) (.splitQ 117093590311632896 .leaf .leaf)) (.splitA 27136 (.splitN 36 (.splitA 24576 .leaf .leaf) .leaf) (.splitQ 153122387330596864 .leaf .leaf))) (.splitA 27136 (.splitN 36 (.splitQ 198158383604301824 (.splitA 24576 .leaf .leaf) (.splitN 34 .leaf .leaf)) (.splitQ 198158383604301824 .leaf .leaf)) (.splitQ 198158383604301824 (.splitN 36 (.splitA 29696 .leaf .leaf) .leaf) (.splitN 36 .leaf .leaf))))
theorem InwardFinite33to64Pass153 : InwardFinite33to64Tree153.check InwardFinite33to64Box153=true := by decide +kernel
theorem InwardFinite33to64Cert153 : InwardFinite33to64Box153.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree153 InwardFinite33to64Pass153

def InwardFinite33to64Box154 : InwardFiniteBox := ⟨33,40,99079191802150912,216172782113783808,32768,54272⟩
def InwardFinite33to64Tree154 : InwardFiniteTree := (.splitQ 171136785840078848 (.splitQ 139611588448485376 (.splitA 43008 (.splitQ 117093590311632896 .leaf .leaf) (.splitQ 117093590311632896 .leaf .leaf)) (.splitA 43008 (.splitA 37888 (.splitQ 153122387330596864 .leaf .leaf) .leaf) (.splitQ 153122387330596864 .leaf .leaf))) (.splitA 43008 (.splitQ 198158383604301824 (.splitA 37888 (.splitN 36 .leaf .leaf) .leaf) (.splitN 36 (.splitA 37888 .leaf .leaf) .leaf)) (.splitQ 198158383604301824 (.splitA 48128 .leaf .leaf) (.splitA 48128 .leaf .leaf))))
theorem InwardFinite33to64Pass154 : InwardFinite33to64Tree154.check InwardFinite33to64Box154=true := by decide +kernel
theorem InwardFinite33to64Cert154 : InwardFinite33to64Box154.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree154 InwardFinite33to64Pass154

def InwardFinite33to64Box156 : InwardFiniteBox := ⟨33,40,10696049115004928,99079191802150912,54272,131072⟩
def InwardFinite33to64Tree156 : InwardFiniteTree := (.splitQ 56294995342131200 (.splitQ 34902897112121344 (.splitA 86016 (.splitQ 19140298416324608 .leaf (.splitQ 27021597764222976 .leaf .leaf)) (.splitQ 19140298416324608 .leaf (.splitQ 27021597764222976 .leaf .leaf))) (.splitA 86016 (.splitQ 45035996273704960 .leaf .leaf) (.splitQ 45035996273704960 .leaf (.splitA 108544 .leaf .leaf)))) (.splitA 86016 (.splitQ 81064793292668928 (.splitQ 69805794224242688 (.splitA 64512 .leaf .leaf) .leaf) (.splitA 64512 .leaf .leaf)) (.splitQ 81064793292668928 (.splitQ 69805794224242688 (.splitA 108544 .leaf .leaf) (.splitA 108544 .leaf .leaf)) (.splitA 108544 .leaf .leaf))))
theorem InwardFinite33to64Pass156 : InwardFinite33to64Tree156.check InwardFinite33to64Box156=true := by decide +kernel
theorem InwardFinite33to64Cert156 : InwardFinite33to64Box156.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree156 InwardFinite33to64Pass156

def InwardFinite33to64Box158 : InwardFiniteBox := ⟨33,40,99079191802150912,171136785840078848,54272,131072⟩
def InwardFinite33to64Tree158 : InwardFiniteTree := (.splitA 86016 (.splitQ 139611588448485376 (.splitQ 117093590311632896 (.splitA 64512 .leaf .leaf) (.splitA 64512 .leaf (.splitQ 130604389193744384 .leaf .leaf))) (.splitA 64512 (.splitQ 153122387330596864 .leaf .leaf) (.splitQ 153122387330596864 .leaf (.splitA 73728 .leaf .leaf)))) (.splitQ 139611588448485376 (.splitQ 117093590311632896 (.splitA 108544 .leaf .leaf) (.splitA 108544 (.splitQ 130604389193744384 .leaf .leaf) (.splitQ 130604389193744384 .leaf .leaf))) (.splitA 108544 (.splitQ 153122387330596864 .leaf .leaf) (.splitQ 153122387330596864 .leaf .leaf))))
theorem InwardFinite33to64Pass158 : InwardFinite33to64Tree158.check InwardFinite33to64Box158=true := by decide +kernel
theorem InwardFinite33to64Cert158 : InwardFinite33to64Box158.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree158 InwardFinite33to64Pass158

def InwardFinite33to64Box159 : InwardFiniteBox := ⟨33,40,171136785840078848,216172782113783808,54272,131072⟩
def InwardFinite33to64Tree159 : InwardFiniteTree := (.splitA 86016 (.splitQ 198158383604301824 (.splitA 64512 (.splitQ 189151184349560832 .leaf .leaf) (.splitA 73728 .leaf (.splitQ 189151184349560832 .leaf .leaf))) (.splitA 64512 .leaf (.splitA 73728 .leaf .leaf))) (.splitQ 198158383604301824 (.splitA 108544 (.splitQ 189151184349560832 .leaf .leaf) (.splitQ 189151184349560832 .leaf .leaf)) (.splitA 108544 (.splitQ 207165582859042816 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass159 : InwardFinite33to64Tree159.check InwardFinite33to64Box159=true := by decide +kernel
theorem InwardFinite33to64Cert159 : InwardFinite33to64Box159.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree159 InwardFinite33to64Pass159

def InwardFinite33to64Box166 : InwardFiniteBox := ⟨33,36,216172782113783808,270215977642229760,22016,32768⟩
def InwardFinite33to64Tree166 : InwardFiniteTree := (.splitA 27136 (.splitN 34 (.splitQ 243194379878006784 (.splitA 24576 .leaf .leaf) (.splitN 33 (.splitA 24576 .leaf .leaf) (.splitA 24576 .leaf .leaf))) (.splitQ 243194379878006784 (.splitA 24576 .leaf .leaf) (.splitA 24576 .leaf .leaf))) (.splitQ 252201579132747776 (.splitN 34 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitN 34 (.splitA 29696 .leaf .leaf) .leaf)))
theorem InwardFinite33to64Pass166 : InwardFinite33to64Tree166.check InwardFinite33to64Box166=true := by decide +kernel
theorem InwardFinite33to64Cert166 : InwardFinite33to64Box166.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree166 InwardFinite33to64Pass166

def InwardFinite33to64Box167 : InwardFiniteBox := ⟨33,36,270215977642229760,306244774661193728,22016,32768⟩
def InwardFinite33to64Tree167 : InwardFiniteTree := (.splitN 34 (.splitA 27136 (.splitN 33 (.splitA 24576 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 24576 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))) (.splitN 33 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))) (.splitA 27136 (.splitN 35 (.splitA 24576 (.splitQ 288230376151711744 .leaf .leaf) .leaf) (.splitA 24576 .leaf .leaf)) (.splitQ 288230376151711744 .leaf (.splitA 29696 .leaf .leaf))))
theorem InwardFinite33to64Pass167 : InwardFinite33to64Tree167.check InwardFinite33to64Box167=true := by decide +kernel
theorem InwardFinite33to64Cert167 : InwardFinite33to64Box167.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree167 InwardFinite33to64Pass167

def InwardFinite33to64Box168 : InwardFiniteBox := ⟨33,36,306244774661193728,360287970189639680,22016,32768⟩
def InwardFinite33to64Tree168 : InwardFiniteTree := (.splitN 33 .skip (.splitQ 342273571680157696 (.splitA 27136 (.splitN 34 (.splitQ 324259173170675712 (.splitA 24576 .leaf .leaf) .skip) (.splitN 35 (.splitQ 324259173170675712 (.splitA 24576 .leaf .leaf) .skip) (.splitA 24576 (.splitQ 324259173170675712 .leaf .leaf) .leaf))) (.splitN 34 (.splitQ 324259173170675712 .leaf .skip) (.splitN 35 (.splitQ 324259173170675712 .leaf .skip) (.splitQ 324259173170675712 .leaf .leaf)))) .skip))
theorem InwardFinite33to64Pass168 : InwardFinite33to64Tree168.check InwardFinite33to64Box168=true := by decide +kernel
theorem InwardFinite33to64Cert168 : InwardFinite33to64Box168.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree168 InwardFinite33to64Pass168

def InwardFinite33to64Box170 : InwardFiniteBox := ⟨33,36,216172782113783808,306244774661193728,32768,54272⟩
def InwardFinite33to64Tree170 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitA 43008 (.splitQ 243194379878006784 (.splitA 37888 (.splitN 34 .leaf .leaf) .leaf) (.splitA 37888 (.splitN 34 .leaf .leaf) (.splitN 34 .leaf .leaf))) (.splitQ 243194379878006784 (.splitA 48128 .leaf .leaf) (.splitA 48128 (.splitN 34 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf)))) (.splitA 43008 (.splitN 34 (.splitA 37888 (.splitQ 288230376151711744 .leaf (.splitN 33 .leaf .leaf)) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 37888 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))) (.splitN 34 (.splitQ 288230376151711744 .leaf (.splitA 48128 .leaf .leaf)) (.splitQ 288230376151711744 .leaf .leaf))))
theorem InwardFinite33to64Pass170 : InwardFinite33to64Tree170.check InwardFinite33to64Box170=true := by decide +kernel
theorem InwardFinite33to64Cert170 : InwardFinite33to64Box170.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree170 InwardFinite33to64Pass170

def InwardFinite33to64Box171 : InwardFiniteBox := ⟨33,36,306244774661193728,360287970189639680,32768,54272⟩
def InwardFinite33to64Tree171 : InwardFiniteTree := (.splitN 33 .skip (.splitQ 342273571680157696 (.splitA 43008 (.splitN 34 (.splitQ 324259173170675712 (.splitA 37888 .leaf .leaf) .skip) (.splitA 37888 (.splitQ 324259173170675712 .leaf (.splitN 35 .skip .leaf)) (.splitQ 324259173170675712 .leaf .leaf))) (.splitQ 324259173170675712 (.splitA 48128 .leaf .leaf) (.splitN 35 .skip .leaf))) .skip))
theorem InwardFinite33to64Pass171 : InwardFinite33to64Tree171.check InwardFinite33to64Box171=true := by decide +kernel
theorem InwardFinite33to64Cert171 : InwardFinite33to64Box171.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree171 InwardFinite33to64Pass171

def InwardFinite33to64Box174 : InwardFiniteBox := ⟨33,36,216172782113783808,306244774661193728,54272,86016⟩
def InwardFinite33to64Tree174 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 64512 (.splitQ 234187180623265792 .leaf .leaf) (.splitA 73728 .leaf .leaf)) (.splitA 64512 (.splitQ 261208778387488768 .leaf .leaf) (.splitA 73728 (.splitQ 261208778387488768 .leaf .leaf) (.splitQ 261208778387488768 .leaf .leaf)))) (.splitA 64512 (.splitQ 288230376151711744 (.splitN 34 .leaf .leaf) (.splitN 34 .leaf .leaf)) (.splitQ 288230376151711744 (.splitA 73728 .leaf .leaf) (.splitA 73728 .leaf .leaf))))
theorem InwardFinite33to64Pass174 : InwardFinite33to64Tree174.check InwardFinite33to64Box174=true := by decide +kernel
theorem InwardFinite33to64Cert174 : InwardFinite33to64Box174.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree174 InwardFinite33to64Pass174

def InwardFinite33to64Box175 : InwardFiniteBox := ⟨33,36,216172782113783808,306244774661193728,86016,131072⟩
def InwardFinite33to64Tree175 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitQ 243194379878006784 (.splitA 108544 (.splitQ 234187180623265792 .leaf .leaf) (.splitQ 234187180623265792 .leaf .leaf)) (.splitA 108544 (.splitQ 261208778387488768 (.splitA 96256 .leaf .leaf) .leaf) (.splitQ 261208778387488768 .leaf .leaf))) (.splitA 108544 (.splitQ 288230376151711744 (.splitA 96256 .leaf .leaf) (.splitA 96256 .leaf .leaf)) (.splitQ 288230376151711744 .leaf (.splitA 118784 .leaf .leaf))))
theorem InwardFinite33to64Pass175 : InwardFinite33to64Tree175.check InwardFinite33to64Box175=true := by decide +kernel
theorem InwardFinite33to64Cert175 : InwardFinite33to64Box175.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree175 InwardFinite33to64Pass175

def InwardFinite33to64Box176 : InwardFiniteBox := ⟨33,36,306244774661193728,360287970189639680,54272,131072⟩
def InwardFinite33to64Tree176 : InwardFiniteTree := (.splitQ 342273571680157696 (.splitA 86016 (.splitN 33 .skip (.splitA 64512 (.splitQ 324259173170675712 .leaf (.splitN 35 .skip .leaf)) (.splitQ 324259173170675712 (.splitA 73728 .leaf .leaf) (.splitN 35 .skip .leaf)))) (.splitN 33 .skip (.splitA 108544 (.splitQ 324259173170675712 (.splitA 96256 .leaf .leaf) (.splitN 35 .skip .leaf)) (.splitQ 324259173170675712 .leaf (.splitN 35 .skip .leaf))))) .skip)
theorem InwardFinite33to64Pass176 : InwardFinite33to64Tree176.check InwardFinite33to64Box176=true := by decide +kernel
theorem InwardFinite33to64Cert176 : InwardFinite33to64Box176.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree176 InwardFinite33to64Pass176

def InwardFinite33to64Box177 : InwardFiniteBox := ⟨33,36,360287970189639680,576460752303423488,22016,131072⟩
def InwardFinite33to64Tree177 : InwardFiniteTree := .skip
theorem InwardFinite33to64Pass177 : InwardFinite33to64Tree177.check InwardFinite33to64Box177=true := by decide +kernel
theorem InwardFinite33to64Cert177 : InwardFinite33to64Box177.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree177 InwardFinite33to64Pass177

def InwardFinite33to64Box182 : InwardFiniteBox := ⟨37,40,216172782113783808,306244774661193728,22016,32768⟩
def InwardFinite33to64Tree182 : InwardFiniteTree := (.splitQ 270215977642229760 (.splitA 27136 (.splitQ 243194379878006784 (.splitA 24576 .leaf .leaf) (.splitN 38 (.splitA 24576 .leaf .leaf) .leaf)) (.splitQ 243194379878006784 .leaf (.splitA 29696 .leaf .leaf))) (.splitA 27136 (.splitN 38 (.splitA 24576 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf)) (.splitA 24576 .leaf .leaf)) (.splitN 38 (.splitQ 288230376151711744 .leaf .leaf) (.splitQ 288230376151711744 .leaf .leaf))))
theorem InwardFinite33to64Pass182 : InwardFinite33to64Tree182.check InwardFinite33to64Box182=true := by decide +kernel
theorem InwardFinite33to64Cert182 : InwardFinite33to64Box182.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree182 InwardFinite33to64Pass182

def InwardFinite33to64Box183 : InwardFiniteBox := ⟨37,40,306244774661193728,360287970189639680,22016,32768⟩
def InwardFinite33to64Tree183 : InwardFiniteTree := (.splitN 38 (.splitA 27136 (.splitN 37 (.splitQ 342273571680157696 (.splitA 24576 .leaf .leaf) .skip) (.splitQ 324259173170675712 .leaf (.splitA 24576 .leaf .leaf))) (.splitQ 342273571680157696 (.splitQ 324259173170675712 (.splitA 29696 .leaf .leaf) (.splitN 37 .leaf .leaf)) (.splitN 37 .skip .leaf))) (.splitA 27136 (.splitQ 342273571680157696 (.splitA 24576 (.splitN 39 .leaf .leaf) (.splitQ 324259173170675712 .leaf .leaf)) (.splitN 39 .leaf .leaf)) (.splitQ 342273571680157696 (.splitQ 324259173170675712 .leaf .leaf) (.splitA 29696 .leaf .leaf))))
theorem InwardFinite33to64Pass183 : InwardFinite33to64Tree183.check InwardFinite33to64Box183=true := by decide +kernel
theorem InwardFinite33to64Cert183 : InwardFinite33to64Box183.Certified :=
  inward_finite_tree_sound InwardFinite33to64Tree183 InwardFinite33to64Pass183

end SharpKL
