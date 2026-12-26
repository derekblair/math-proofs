import SharpKLInwardFiniteFold

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def InwardFinite129to256Box1261 : InwardFiniteBox := ⟨161,256,342273571680157696,558446353793941504,71680,131072⟩
def InwardFinite129to256Tree1261 : InwardFiniteTree := (.splitQ 450359962737049600 (.splitQ 396316767208603648 (.splitA 100352 (.splitQ 360287970189639680 .leaf (.splitA 86016 .leaf .leaf)) (.splitQ 360287970189639680 .leaf (.splitQ 378302368699121664 .leaf .leaf))) (.splitA 100352 (.splitA 86016 (.splitQ 414331165718085632 .leaf .leaf) (.splitQ 414331165718085632 .leaf .leaf)) (.splitQ 414331165718085632 .leaf (.splitQ 432345564227567616 .leaf .leaf)))) (.splitQ 504403158265495552 (.splitA 100352 (.splitA 86016 .leaf (.splitQ 468374361246531584 .leaf .leaf)) (.splitQ 468374361246531584 .leaf (.splitQ 486388759756013568 .leaf .leaf))) (.splitA 100352 (.splitA 86016 (.splitQ 540431955284459520 .leaf .leaf) (.splitQ 540431955284459520 .leaf .leaf)) (.splitQ 540431955284459520 (.splitQ 522417556774977536 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1261 : InwardFinite129to256Tree1261.checkFold InwardFinite129to256Box1261=true := by decide +kernel
theorem InwardFinite129to256Cert1261 : InwardFinite129to256Box1261.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1261 InwardFinite129to256Pass1261

def InwardFinite129to256Box1266 : InwardFiniteBox := ⟨161,256,558446353793941504,684547143360315392,71680,131072⟩
def InwardFinite129to256Tree1266 : InwardFiniteTree := (.splitQ 612489549322387456 (.splitA 100352 (.splitA 86016 (.splitQ 576460752303423488 .leaf .leaf) (.splitQ 576460752303423488 .leaf .leaf)) (.splitQ 576460752303423488 .leaf (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 648518346341351424 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 648518346341351424 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite129to256Pass1266 : InwardFinite129to256Tree1266.checkFold InwardFinite129to256Box1266=true := by decide +kernel
theorem InwardFinite129to256Cert1266 : InwardFinite129to256Box1266.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1266 InwardFinite129to256Pass1266

def InwardFinite129to256Box1267 : InwardFiniteBox := ⟨161,256,684547143360315392,864691128455135232,71680,131072⟩
def InwardFinite129to256Tree1267 : InwardFiniteTree := (.splitQ 792633534417207296 (.splitA 100352 (.splitQ 756604737398243328 (.splitQ 720575940379279360 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitA 86016 .leaf .leaf)) (.splitQ 756604737398243328 (.splitQ 720575940379279360 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 828662331436171264 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitQ 828662331436171264 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite129to256Pass1267 : InwardFinite129to256Tree1267.checkFold InwardFinite129to256Box1267=true := by decide +kernel
theorem InwardFinite129to256Cert1267 : InwardFinite129to256Box1267.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1267 InwardFinite129to256Pass1267

def InwardFinite129to256Box1269 : InwardFiniteBox := ⟨161,256,864691128455135232,1080863910568919040,71680,131072⟩
def InwardFinite129to256Tree1269 : InwardFiniteTree := (.splitQ 972777519512027136 (.splitA 100352 (.splitQ 936748722493063168 (.splitQ 900719925474099200 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitA 86016 .leaf .leaf)) (.splitQ 936748722493063168 (.splitQ 900719925474099200 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)) (.splitA 114688 .leaf .leaf))) (.splitA 100352 (.splitQ 1044835113549955072 (.splitQ 1008806316530991104 (.splitA 86016 .leaf .leaf) (.splitA 86016 .leaf .leaf)) (.splitA 86016 (.splitN 184 .leaf .leaf) .leaf)) (.splitQ 1044835113549955072 (.splitQ 1008806316530991104 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf .leaf)) (.splitA 114688 .leaf .leaf))))
theorem InwardFinite129to256Pass1269 : InwardFinite129to256Tree1269.checkFold InwardFinite129to256Box1269=true := by decide +kernel
theorem InwardFinite129to256Cert1269 : InwardFinite129to256Box1269.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1269 InwardFinite129to256Pass1269

def InwardFinite129to256Box1271 : InwardFiniteBox := ⟨161,256,1080863910568919040,1152921504606846976,71680,131072⟩
def InwardFinite129to256Tree1271 : InwardFiniteTree := (.splitA 100352 (.splitQ 1116892707587883008 (.splitA 86016 (.splitN 184 .leaf .leaf) (.splitN 184 .leaf .leaf)) (.splitA 86016 (.splitN 184 .leaf .leaf) (.splitN 184 .leaf .leaf))) (.splitQ 1116892707587883008 (.splitA 114688 .leaf (.splitN 184 .leaf .leaf)) (.splitA 114688 (.splitN 184 .leaf .leaf) (.splitN 184 .leaf .leaf))))
theorem InwardFinite129to256Pass1271 : InwardFinite129to256Tree1271.checkFold InwardFinite129to256Box1271=true := by decide +kernel
theorem InwardFinite129to256Cert1271 : InwardFinite129to256Box1271.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1271 InwardFinite129to256Pass1271

def InwardFinite129to256Box1272 : InwardFiniteBox := ⟨161,256,1152921504606846976,1224979098644774912,71680,131072⟩
def InwardFinite129to256Tree1272 : InwardFiniteTree := (.splitA 100352 (.splitA 86016 (.splitN 184 (.splitA 77824 .leaf .leaf) (.splitA 77824 .leaf (.splitN 220 .leaf .leaf))) (.splitN 184 (.splitA 92160 .leaf .leaf) (.splitN 202 .leaf (.splitA 92160 .leaf .leaf)))) (.splitN 184 (.splitA 114688 (.splitA 106496 .leaf (.splitN 172 .leaf .leaf)) (.splitA 122880 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf))) (.splitA 114688 (.splitN 220 (.splitA 106496 .leaf .leaf) .leaf) (.splitN 202 (.splitA 122880 .leaf .leaf) (.splitA 122880 .leaf (.splitN 229 .leaf .leaf))))))
theorem InwardFinite129to256Pass1272 : InwardFinite129to256Tree1272.checkFold InwardFinite129to256Box1272=true := by decide +kernel
theorem InwardFinite129to256Cert1272 : InwardFinite129to256Box1272.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1272 InwardFinite129to256Pass1272

def InwardFinite129to256Box1276 : InwardFiniteBox := ⟨161,256,1224979098644774912,1297036692682702848,71680,131072⟩
def InwardFinite129to256Tree1276 : InwardFiniteTree := (.splitA 100352 (.splitA 86016 (.splitN 184 (.splitA 77824 .leaf .leaf) (.splitN 202 .leaf (.splitA 77824 .leaf .leaf))) (.splitN 184 (.splitA 92160 .leaf (.splitN 172 .leaf .leaf)) (.splitN 202 .leaf (.splitA 92160 .leaf .leaf)))) (.splitN 184 (.splitA 114688 (.splitA 106496 .leaf (.splitN 172 .leaf .leaf)) (.splitA 122880 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf))) (.splitA 114688 (.splitN 202 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf)) (.splitN 202 (.splitA 122880 .leaf .leaf) (.splitA 122880 .leaf (.splitN 229 .leaf .leaf))))))
theorem InwardFinite129to256Pass1276 : InwardFinite129to256Tree1276.checkFold InwardFinite129to256Box1276=true := by decide +kernel
theorem InwardFinite129to256Cert1276 : InwardFinite129to256Box1276.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1276 InwardFinite129to256Pass1276

def InwardFinite129to256Box1278 : InwardFiniteBox := ⟨161,256,1297036692682702848,1369094286720630784,71680,100352⟩
def InwardFinite129to256Tree1278 : InwardFiniteTree := (.splitA 86016 (.splitN 184 (.splitA 77824 .leaf (.splitN 172 .leaf .leaf)) (.splitN 202 (.splitA 77824 .leaf .leaf) (.splitA 77824 .leaf .leaf))) (.splitN 184 (.splitA 92160 .leaf (.splitN 172 .leaf .leaf)) (.splitN 202 .leaf (.splitA 92160 .leaf .leaf))))
theorem InwardFinite129to256Pass1278 : InwardFinite129to256Tree1278.checkFold InwardFinite129to256Box1278=true := by decide +kernel
theorem InwardFinite129to256Cert1278 : InwardFinite129to256Box1278.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1278 InwardFinite129to256Pass1278

def InwardFinite129to256Box1279 : InwardFiniteBox := ⟨161,256,1297036692682702848,1369094286720630784,100352,131072⟩
def InwardFinite129to256Tree1279 : InwardFiniteTree := (.splitN 184 (.splitA 114688 (.splitA 106496 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf)) (.splitA 122880 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf))) (.splitA 114688 (.splitN 202 (.splitA 106496 .leaf .leaf) (.splitN 229 .leaf .leaf)) (.splitN 202 (.splitA 122880 .leaf .leaf) (.splitA 122880 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)))))
theorem InwardFinite129to256Pass1279 : InwardFinite129to256Tree1279.checkFold InwardFinite129to256Box1279=true := by decide +kernel
theorem InwardFinite129to256Cert1279 : InwardFinite129to256Box1279.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1279 InwardFinite129to256Pass1279

def InwardFinite129to256Box1281 : InwardFiniteBox := ⟨161,256,1369094286720630784,1441151880758558720,71680,100352⟩
def InwardFinite129to256Tree1281 : InwardFiniteTree := (.splitN 184 (.splitA 86016 (.splitA 77824 .leaf (.splitN 172 .leaf .leaf)) (.splitA 92160 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf))) (.splitA 86016 (.splitN 202 (.splitA 77824 .leaf .leaf) (.splitA 77824 .leaf .leaf)) (.splitN 202 (.splitA 92160 .leaf .leaf) (.splitA 92160 .leaf .leaf))))
theorem InwardFinite129to256Pass1281 : InwardFinite129to256Tree1281.checkFold InwardFinite129to256Box1281=true := by decide +kernel
theorem InwardFinite129to256Cert1281 : InwardFinite129to256Box1281.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1281 InwardFinite129to256Pass1281

def InwardFinite129to256Box1282 : InwardFiniteBox := ⟨161,256,1369094286720630784,1441151880758558720,100352,131072⟩
def InwardFinite129to256Tree1282 : InwardFiniteTree := (.splitN 184 (.splitA 114688 (.splitN 172 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf)) (.splitA 122880 (.splitN 172 .leaf .leaf) (.splitN 172 (.splitN 166 .leaf .leaf) .leaf))) (.splitA 114688 (.splitN 202 (.splitA 106496 .leaf .leaf) (.splitN 229 (.splitA 106496 .leaf .leaf) .leaf)) (.splitN 202 (.splitA 122880 .leaf .leaf) (.splitA 122880 (.splitN 229 .leaf .leaf) (.splitN 229 .leaf .leaf)))))
theorem InwardFinite129to256Pass1282 : InwardFinite129to256Tree1282.checkFold InwardFinite129to256Box1282=true := by decide +kernel
theorem InwardFinite129to256Cert1282 : InwardFinite129to256Box1282.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1282 InwardFinite129to256Pass1282

def InwardFinite129to256Box1286 : InwardFiniteBox := ⟨161,256,1441151880758558720,1513209474796486656,71680,100352⟩
def InwardFinite129to256Tree1286 : InwardFiniteTree := (.splitN 184 (.splitA 86016 (.splitA 77824 (.splitN 172 .leaf .leaf) (.splitN 172 .leaf .leaf)) (.splitN 172 (.splitA 92160 .leaf .leaf) (.splitA 92160 .leaf .leaf))) (.splitA 86016 (.splitN 202 (.splitA 77824 .leaf .leaf) (.splitA 77824 .leaf .leaf)) (.splitN 202 (.splitA 92160 .leaf .leaf) (.splitN 229 (.splitA 92160 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1286 : InwardFinite129to256Tree1286.checkFold InwardFinite129to256Box1286=true := by decide +kernel
theorem InwardFinite129to256Cert1286 : InwardFinite129to256Box1286.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1286 InwardFinite129to256Pass1286

def InwardFinite129to256Box1287 : InwardFiniteBox := ⟨161,256,1513209474796486656,1585267068834414592,71680,100352⟩
def InwardFinite129to256Tree1287 : InwardFiniteTree := (.splitN 184 (.splitN 166 .skip (.splitA 86016 (.splitA 77824 .leaf .leaf) (.splitA 92160 .leaf (.splitN 175 .leaf .leaf)))) (.splitA 86016 (.splitN 202 (.splitA 77824 .leaf .leaf) (.splitA 77824 .leaf (.splitN 229 .leaf .leaf))) (.splitN 202 (.splitA 92160 .leaf .leaf) (.splitN 229 (.splitA 92160 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1287 : InwardFinite129to256Tree1287.checkFold InwardFinite129to256Box1287=true := by decide +kernel
theorem InwardFinite129to256Cert1287 : InwardFinite129to256Box1287.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1287 InwardFinite129to256Pass1287

def InwardFinite129to256Box1289 : InwardFiniteBox := ⟨161,256,1441151880758558720,1513209474796486656,100352,131072⟩
def InwardFinite129to256Tree1289 : InwardFiniteTree := (.splitN 184 (.splitA 114688 (.splitN 172 (.splitA 106496 .leaf .leaf) (.splitA 106496 .leaf .leaf)) (.splitN 172 (.splitA 122880 (.splitN 166 .leaf .leaf) (.splitN 166 .leaf .leaf)) (.splitA 122880 .leaf .leaf))) (.splitA 114688 (.splitN 202 (.splitA 106496 .leaf .leaf) (.splitN 229 (.splitA 106496 .leaf .leaf) .leaf)) (.splitN 202 (.splitA 122880 .leaf .leaf) (.splitN 229 (.splitA 122880 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1289 : InwardFinite129to256Tree1289.checkFold InwardFinite129to256Box1289=true := by decide +kernel
theorem InwardFinite129to256Cert1289 : InwardFinite129to256Box1289.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1289 InwardFinite129to256Pass1289

def InwardFinite129to256Box1290 : InwardFiniteBox := ⟨161,256,1513209474796486656,1585267068834414592,100352,131072⟩
def InwardFinite129to256Tree1290 : InwardFiniteTree := (.splitN 184 (.splitN 166 .skip (.splitA 114688 (.splitA 106496 .leaf (.splitN 175 .leaf .leaf)) (.splitA 122880 (.splitN 175 .leaf .leaf) (.splitN 175 .leaf .leaf)))) (.splitA 114688 (.splitN 202 (.splitA 106496 .leaf .leaf) (.splitN 229 (.splitA 106496 .leaf .leaf) .leaf)) (.splitN 202 (.splitA 122880 .leaf .leaf) (.splitN 229 (.splitA 122880 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1290 : InwardFinite129to256Tree1290.checkFold InwardFinite129to256Box1290=true := by decide +kernel
theorem InwardFinite129to256Cert1290 : InwardFinite129to256Box1290.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1290 InwardFinite129to256Pass1290

def InwardFinite129to256Box1292 : InwardFiniteBox := ⟨161,256,1585267068834414592,1657324662872342528,71680,100352⟩
def InwardFinite129to256Tree1292 : InwardFiniteTree := (.splitN 184 (.splitN 172 .skip (.splitN 175 .skip (.splitA 86016 (.splitA 77824 .leaf .leaf) (.splitA 92160 .leaf .leaf)))) (.splitA 86016 (.splitN 202 (.splitA 77824 .leaf .leaf) (.splitN 229 (.splitA 77824 .leaf .leaf) .leaf)) (.splitN 202 (.splitA 92160 .leaf .leaf) (.splitN 229 (.splitA 92160 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1292 : InwardFinite129to256Tree1292.checkFold InwardFinite129to256Box1292=true := by decide +kernel
theorem InwardFinite129to256Cert1292 : InwardFinite129to256Box1292.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1292 InwardFinite129to256Pass1292

def InwardFinite129to256Box1293 : InwardFiniteBox := ⟨161,256,1585267068834414592,1657324662872342528,100352,131072⟩
def InwardFinite129to256Tree1293 : InwardFiniteTree := (.splitN 184 (.splitN 172 .skip (.splitN 175 .skip (.splitA 114688 (.splitA 106496 .leaf .leaf) (.splitA 122880 .leaf .leaf)))) (.splitA 114688 (.splitN 202 (.splitA 106496 .leaf .leaf) (.splitN 229 (.splitA 106496 .leaf .leaf) .leaf)) (.splitN 202 (.splitA 122880 .leaf .leaf) (.splitN 229 (.splitA 122880 .leaf .leaf) .leaf))))
theorem InwardFinite129to256Pass1293 : InwardFinite129to256Tree1293.checkFold InwardFinite129to256Box1293=true := by decide +kernel
theorem InwardFinite129to256Cert1293 : InwardFinite129to256Box1293.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1293 InwardFinite129to256Pass1293

def InwardFinite129to256Box1298 : InwardFiniteBox := ⟨161,256,1657324662872342528,1801439850948198400,71680,100352⟩
def InwardFinite129to256Tree1298 : InwardFiniteTree := (.splitN 184 (.splitQ 1729382256910270464 (.splitN 178 .skip (.splitN 182 .skip (.splitN 183 .skip (.splitA 86016 .leaf .leaf)))) .skip) (.splitQ 1729382256910270464 (.splitA 86016 (.splitN 202 (.splitA 77824 .leaf .leaf) (.splitN 229 (.splitA 77824 .leaf .leaf) .leaf)) (.splitN 202 (.splitA 92160 .leaf .leaf) (.splitN 229 (.splitA 92160 .leaf .leaf) .leaf))) (.splitA 86016 (.splitN 202 (.splitN 189 .skip (.splitA 77824 .leaf .leaf)) (.splitN 229 (.splitA 77824 .leaf .leaf) .leaf)) (.splitN 202 (.splitN 189 .skip (.splitA 92160 .leaf .leaf)) (.splitN 229 (.splitA 92160 .leaf .leaf) .leaf)))))
theorem InwardFinite129to256Pass1298 : InwardFinite129to256Tree1298.checkFold InwardFinite129to256Box1298=true := by decide +kernel
theorem InwardFinite129to256Cert1298 : InwardFinite129to256Box1298.Certified :=
  inward_finite_tree_Fold_sound InwardFinite129to256Tree1298 InwardFinite129to256Pass1298

end SharpKL
