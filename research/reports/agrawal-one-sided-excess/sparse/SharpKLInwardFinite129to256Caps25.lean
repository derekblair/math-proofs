import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box902 : InwardFiniteBox := ⟨225,240,1513209474796486656,2305843009213693952,8064,12032⟩
def InwardFinite129to256Tree902 : InwardFiniteTree := (.splitQ 1873497444986126336 (.splitQ 1729382256910270464 (.splitA 9984 (.splitQ 1657324662872342528 .leaf .leaf) (.splitQ 1657324662872342528 .leaf .leaf)) (.splitA 9984 (.splitA 8960 .leaf .leaf) .leaf)) (.splitQ 2089670227099910144 (.splitA 9984 (.splitQ 2017612633061982208 (.splitA 8960 .leaf .leaf) .leaf) (.splitQ 2017612633061982208 (.splitQ 1945555039024054272 .leaf .leaf) .leaf)) (.splitQ 2233785415175766016 (.splitN 228 .skip (.splitN 231 .skip (.splitA 9984 (.splitA 8960 .leaf .leaf) .leaf))) .skip)))
theorem InwardFinite129to256Pass902 : InwardFinite129to256Tree902.checkFold InwardFinite129to256Box902=true := by decide +kernel
theorem InwardFinite129to256Cert902 : InwardFinite129to256Box902.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree902 InwardFinite129to256Pass902

def InwardFinite129to256Box905 : InwardFiniteBox := ⟨241,256,16,2305843009213693952,0,31⟩
def InwardFinite129to256Tree905 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass905 : InwardFinite129to256Tree905.checkFold InwardFinite129to256Box905=true := by decide +kernel
theorem InwardFinite129to256Cert905 : InwardFinite129to256Box905.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree905 InwardFinite129to256Pass905

def InwardFinite129to256Box907 : InwardFiniteBox := ⟨241,256,16,2305843009213693952,31,90⟩
def InwardFinite129to256Tree907 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass907 : InwardFinite129to256Tree907.checkFold InwardFinite129to256Box907=true := by decide +kernel
theorem InwardFinite129to256Cert907 : InwardFinite129to256Box907.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree907 InwardFinite129to256Pass907

def InwardFinite129to256Box910 : InwardFiniteBox := ⟨241,248,16,2305843009213693952,90,192⟩
def InwardFinite129to256Tree910 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass910 : InwardFinite129to256Tree910.checkFold InwardFinite129to256Box910=true := by decide +kernel
theorem InwardFinite129to256Cert910 : InwardFinite129to256Box910.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree910 InwardFinite129to256Pass910

def InwardFinite129to256Box912 : InwardFiniteBox := ⟨241,248,16,327680,192,1888⟩
def InwardFinite129to256Tree912 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass912 : InwardFinite129to256Tree912.checkFold InwardFinite129to256Box912=true := by decide +kernel
theorem InwardFinite129to256Cert912 : InwardFinite129to256Box912.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree912 InwardFinite129to256Pass912

def InwardFinite129to256Box914 : InwardFiniteBox := ⟨241,248,327680,520093696,192,1888⟩
def InwardFinite129to256Tree914 : InwardFiniteTree := .leaf
theorem InwardFinite129to256Pass914 : InwardFinite129to256Tree914.checkFold InwardFinite129to256Box914=true := by decide +kernel
theorem InwardFinite129to256Cert914 : InwardFinite129to256Box914.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree914 InwardFinite129to256Pass914

def InwardFinite129to256Box916 : InwardFiniteBox := ⟨241,248,520093696,133143986176,192,1888⟩
def InwardFinite129to256Tree916 : InwardFiniteTree := (.splitA 592 .leaf .leaf)
theorem InwardFinite129to256Pass916 : InwardFinite129to256Tree916.checkFold InwardFinite129to256Box916=true := by decide +kernel
theorem InwardFinite129to256Cert916 : InwardFinite129to256Box916.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree916 InwardFinite129to256Pass916

def InwardFinite129to256Box918 : InwardFiniteBox := ⟨241,248,133143986176,2305843009213693952,192,336⟩
def InwardFinite129to256Tree918 : InwardFiniteTree := (.splitQ 8521215115264 .leaf (.splitQ 4362862139015168 .leaf .leaf))
theorem InwardFinite129to256Pass918 : InwardFinite129to256Tree918.checkFold InwardFinite129to256Box918=true := by decide +kernel
theorem InwardFinite129to256Cert918 : InwardFinite129to256Box918.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree918 InwardFinite129to256Pass918

def InwardFinite129to256Box920 : InwardFiniteBox := ⟨241,248,133143986176,34902897112121344,336,1888⟩
def InwardFinite129to256Tree920 : InwardFiniteTree := (.splitA 800 (.splitA 496 .leaf .leaf) (.splitA 1216 .leaf .leaf))
theorem InwardFinite129to256Pass920 : InwardFinite129to256Tree920.checkFold InwardFinite129to256Box920=true := by decide +kernel
theorem InwardFinite129to256Cert920 : InwardFinite129to256Box920.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree920 InwardFinite129to256Pass920

def InwardFinite129to256Box922 : InwardFiniteBox := ⟨241,248,34902897112121344,2305843009213693952,336,496⟩
def InwardFinite129to256Tree922 : InwardFiniteTree := (.splitN 244 (.splitQ 103582791429521408 .leaf .leaf) (.splitQ 103582791429521408 .leaf .leaf))
theorem InwardFinite129to256Pass922 : InwardFinite129to256Tree922.checkFold InwardFinite129to256Box922=true := by decide +kernel
theorem InwardFinite129to256Cert922 : InwardFinite129to256Box922.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree922 InwardFinite129to256Pass922

def InwardFinite129to256Box924 : InwardFiniteBox := ⟨241,248,34902897112121344,279223176896970752,496,1888⟩
def InwardFinite129to256Tree924 : InwardFiniteTree := (.splitA 960 (.splitA 720 (.splitQ 171136785840078848 (.splitA 592 .leaf .leaf) (.splitA 592 .leaf .leaf)) (.splitQ 171136785840078848 .leaf .leaf)) (.splitA 1376 (.splitQ 171136785840078848 .leaf .leaf) (.splitQ 171136785840078848 .leaf .leaf)))
theorem InwardFinite129to256Pass924 : InwardFinite129to256Tree924.checkFold InwardFinite129to256Box924=true := by decide +kernel
theorem InwardFinite129to256Cert924 : InwardFinite129to256Box924.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree924 InwardFinite129to256Pass924

def InwardFinite129to256Box927 : InwardFiniteBox := ⟨241,244,279223176896970752,2305843009213693952,496,720⟩
def InwardFinite129to256Tree927 : InwardFiniteTree := (.splitQ 486388759756013568 .leaf .leaf)
theorem InwardFinite129to256Pass927 : InwardFinite129to256Tree927.checkFold InwardFinite129to256Box927=true := by decide +kernel
theorem InwardFinite129to256Cert927 : InwardFinite129to256Box927.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree927 InwardFinite129to256Pass927

def InwardFinite129to256Box929 : InwardFiniteBox := ⟨241,244,279223176896970752,828662331436171264,720,1888⟩
def InwardFinite129to256Tree929 : InwardFiniteTree := (.splitA 1152 (.splitA 896 (.splitQ 486388759756013568 .leaf (.splitQ 612489549322387456 .leaf .leaf)) (.splitQ 612489549322387456 (.splitQ 432345564227567616 .leaf .leaf) (.splitA 992 .leaf .leaf))) (.splitA 1504 (.splitQ 612489549322387456 (.splitQ 432345564227567616 .leaf .leaf) (.splitA 1312 .leaf .leaf)) (.splitQ 612489549322387456 (.splitQ 432345564227567616 .leaf .leaf) .leaf)))
theorem InwardFinite129to256Pass929 : InwardFinite129to256Tree929.checkFold InwardFinite129to256Box929=true := by decide +kernel
theorem InwardFinite129to256Cert929 : InwardFinite129to256Box929.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree929 InwardFinite129to256Pass929

def InwardFinite129to256Box931 : InwardFiniteBox := ⟨241,244,828662331436171264,2305843009213693952,720,896⟩
def InwardFinite129to256Tree931 : InwardFiniteTree := (.splitQ 1044835113549955072 .leaf .leaf)
theorem InwardFinite129to256Pass931 : InwardFinite129to256Tree931.checkFold InwardFinite129to256Box931=true := by decide +kernel
theorem InwardFinite129to256Cert931 : InwardFinite129to256Box931.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree931 InwardFinite129to256Pass931

def InwardFinite129to256Box933 : InwardFiniteBox := ⟨241,244,828662331436171264,1369094286720630784,896,1888⟩
def InwardFinite129to256Tree933 : InwardFiniteTree := (.splitA 1312 (.splitA 1152 (.splitQ 1044835113549955072 (.splitA 1056 .leaf .leaf) (.splitN 242 .leaf .leaf)) (.splitQ 1152921504606846976 (.splitQ 972777519512027136 .leaf .leaf) .leaf)) (.splitA 1600 (.splitQ 1152921504606846976 (.splitQ 972777519512027136 .leaf (.splitA 1440 .leaf .leaf)) (.splitA 1440 .leaf .leaf)) (.splitQ 1152921504606846976 (.splitQ 972777519512027136 .leaf .leaf) (.splitA 1728 .leaf .leaf))))
theorem InwardFinite129to256Pass933 : InwardFinite129to256Tree933.checkFold InwardFinite129to256Box933=true := by decide +kernel
theorem InwardFinite129to256Cert933 : InwardFinite129to256Box933.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree933 InwardFinite129to256Pass933

def InwardFinite129to256Box934 : InwardFiniteBox := ⟨241,244,1369094286720630784,2305843009213693952,896,1888⟩
def InwardFinite129to256Tree934 : InwardFiniteTree := (.splitA 1600 (.splitN 242 (.splitA 992 .leaf (.splitQ 1585267068834414592 (.splitA 1280 .leaf .leaf) (.splitA 1440 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf)))) (.splitA 992 .leaf (.splitQ 1585267068834414592 (.splitA 1280 .leaf .leaf) (.splitA 1440 (.splitQ 1729382256910270464 .leaf .leaf) (.splitQ 1945555039024054272 .leaf .leaf))))) (.splitQ 1801439850948198400 (.splitQ 1585267068834414592 (.splitA 1728 .leaf .leaf) (.splitN 242 .leaf .leaf)) (.splitN 242 (.splitQ 2017612633061982208 .leaf .leaf) (.splitQ 2017612633061982208 .leaf .leaf))))
theorem InwardFinite129to256Pass934 : InwardFinite129to256Tree934.checkFold InwardFinite129to256Box934=true := by decide +kernel
theorem InwardFinite129to256Cert934 : InwardFinite129to256Box934.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree934 InwardFinite129to256Pass934

def InwardFinite129to256Box936 : InwardFiniteBox := ⟨245,248,279223176896970752,486388759756013568,496,1888⟩
def InwardFinite129to256Tree936 : InwardFiniteTree := (.splitA 960 (.splitA 720 .leaf .leaf) (.splitA 1376 (.splitA 1120 .leaf .leaf) .leaf))
theorem InwardFinite129to256Pass936 : InwardFinite129to256Tree936.checkFold InwardFinite129to256Box936=true := by decide +kernel
theorem InwardFinite129to256Cert936 : InwardFinite129to256Box936.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree936 InwardFinite129to256Pass936

def InwardFinite129to256Box938 : InwardFiniteBox := ⟨245,248,486388759756013568,2305843009213693952,496,720⟩
def InwardFinite129to256Tree938 : InwardFiniteTree := (.splitN 246 .leaf .leaf)
theorem InwardFinite129to256Pass938 : InwardFinite129to256Tree938.checkFold InwardFinite129to256Box938=true := by decide +kernel
theorem InwardFinite129to256Cert938 : InwardFinite129to256Box938.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree938 InwardFinite129to256Pass938

end SharpKL
