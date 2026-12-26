import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox229 : OutwardMidBox := ⟨0,32,50,54,912,1248⟩
def midCapTree229 : OutwardMidTree := (.splitP 16 (.splitT 1024 (.splitQ 52 .leaf .leaf) (.splitQ 52 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 1120 (.splitQ 52 .leaf .leaf) (.splitQ 52 .leaf .leaf)) (.splitQ 52 (.splitT 1024 .leaf .leaf) (.splitT 1024 .leaf .leaf))))
theorem midCapPass229 : midCapTree229.check midCapBox229=true := by
  decide +kernel
theorem midCapCert229 : midCapBox229.Certified :=
  outward_mid_tree_sound midCapTree229 midCapPass229

def midCapBox230 : OutwardMidBox := ⟨0,32,54,59,912,1248⟩
def midCapTree230 : OutwardMidTree := (.splitP 16 (.splitT 1120 (.splitQ 56 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1024 .leaf .leaf) (.splitT 1024 .leaf .leaf))) (.splitQ 56 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 1120 (.splitQ 56 .leaf (.splitT 1024 .leaf .leaf)) (.splitQ 56 .leaf .leaf)) (.splitQ 56 (.splitT 1024 .leaf .leaf) (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf)))))
theorem midCapPass230 : midCapTree230.check midCapBox230=true := by
  decide +kernel
theorem midCapCert230 : midCapBox230.Certified :=
  outward_mid_tree_sound midCapTree230 midCapPass230

def midCapBox233 : OutwardMidBox := ⟨0,32,59,66,688,912⟩
def midCapTree233 : OutwardMidTree := (.splitP 16 (.splitT 800 (.splitQ 62 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 62 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 62 (.splitT 800 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitT 800 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass233 : midCapTree233.check midCapBox233=true := by
  decide +kernel
theorem midCapCert233 : midCapBox233.Certified :=
  outward_mid_tree_sound midCapTree233 midCapPass233

def midCapBox234 : OutwardMidBox := ⟨0,32,66,72,688,912⟩
def midCapTree234 : OutwardMidTree := (.splitP 16 (.splitT 800 (.splitP 8 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf)) (.splitP 8 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf))) (.splitT 800 (.splitP 24 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf)) (.splitP 24 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf))))
theorem midCapPass234 : midCapTree234.check midCapBox234=true := by
  decide +kernel
theorem midCapCert234 : midCapBox234.Certified :=
  outward_mid_tree_sound midCapTree234 midCapPass234

def midCapBox236 : OutwardMidBox := ⟨0,32,59,66,912,1248⟩
def midCapTree236 : OutwardMidTree := (.splitP 16 (.splitQ 62 (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitQ 64 .leaf .leaf)))) (.splitQ 62 (.splitP 24 (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf)) (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf))) (.splitP 24 (.splitT 1024 .leaf (.splitQ 64 .leaf .leaf)) (.splitT 1120 (.splitQ 64 .leaf .leaf) .leaf))))
theorem midCapPass236 : midCapTree236.check midCapBox236=true := by
  decide +kernel
theorem midCapCert236 : midCapBox236.Certified :=
  outward_mid_tree_sound midCapTree236 midCapPass236

def midCapBox237 : OutwardMidBox := ⟨0,32,66,72,912,1248⟩
def midCapTree237 : OutwardMidTree := (.splitP 16 (.splitT 1024 (.splitP 8 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf)) (.splitP 8 (.splitQ 68 .leaf (.splitT 1120 .leaf .leaf)) (.splitQ 68 .leaf (.splitT 1120 .leaf .leaf)))) (.splitP 24 (.splitT 1120 (.splitQ 68 .leaf (.splitT 1024 .leaf .leaf)) (.splitQ 68 .leaf .leaf)) (.splitT 1120 (.splitQ 68 .leaf (.splitQ 70 .leaf .leaf)) (.splitQ 68 .leaf .leaf))))
theorem midCapPass237 : midCapTree237.check midCapBox237=true := by
  decide +kernel
theorem midCapCert237 : midCapBox237.Certified :=
  outward_mid_tree_sound midCapTree237 midCapPass237

def midCapBox243 : OutwardMidBox := ⟨0,16,32,36,1248,1696⟩
def midCapTree243 : OutwardMidTree := (.splitQ 34 (.splitT 1472 (.splitP 8 .leaf (.splitQ 33 .leaf .leaf)) (.splitQ 33 .leaf .leaf)) (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))
theorem midCapPass243 : midCapTree243.check midCapBox243=true := by
  decide +kernel
theorem midCapCert243 : midCapBox243.Certified :=
  outward_mid_tree_sound midCapTree243 midCapPass243

def midCapBox244 : OutwardMidBox := ⟨16,32,32,36,1248,1696⟩
def midCapTree244 : OutwardMidTree := (.splitQ 34 (.splitT 1472 (.splitP 24 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf)) (.splitP 24 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 35 .leaf .leaf) (.splitQ 35 .leaf .leaf)) (.splitP 24 (.splitQ 35 .leaf .leaf) (.splitQ 35 .leaf .leaf))))
theorem midCapPass244 : midCapTree244.check midCapBox244=true := by
  decide +kernel
theorem midCapCert244 : midCapBox244.Certified :=
  outward_mid_tree_sound midCapTree244 midCapPass244

def midCapBox245 : OutwardMidBox := ⟨0,32,32,36,1696,4096⟩
def midCapTree245 : OutwardMidTree := (.splitP 16 (.splitQ 34 (.splitT 2688 (.splitT 2304 (.splitP 8 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf)) .skip) .skip) (.splitT 2688 (.splitP 8 (.splitT 2016 (.splitQ 35 .leaf .leaf) .leaf) (.splitT 2016 (.splitQ 35 .leaf .leaf) .leaf)) .skip)) (.splitQ 34 (.splitT 2688 (.splitT 2304 (.splitP 24 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf (.splitT 1920 .leaf .leaf))) .skip) .skip) (.splitT 2688 (.splitP 24 (.splitQ 35 (.splitT 2304 (.splitT 1920 .leaf .leaf) .skip) (.splitT 2016 .leaf .leaf)) (.splitQ 35 (.splitT 2304 (.splitT 1920 .leaf .leaf) .skip) (.splitT 2016 .leaf .leaf))) .skip)))
theorem midCapPass245 : midCapTree245.check midCapBox245=true := by
  decide +kernel
theorem midCapCert245 : midCapBox245.Certified :=
  outward_mid_tree_sound midCapTree245 midCapPass245

def midCapBox248 : OutwardMidBox := ⟨0,16,36,41,1248,1696⟩
def midCapTree248 : OutwardMidTree := (.splitQ 38 (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1472 (.splitP 8 (.splitQ 39 .leaf .leaf) (.splitQ 39 .leaf .leaf)) (.splitQ 39 .leaf (.splitP 8 .leaf .leaf))))
theorem midCapPass248 : midCapTree248.check midCapBox248=true := by
  decide +kernel
theorem midCapCert248 : midCapBox248.Certified :=
  outward_mid_tree_sound midCapTree248 midCapPass248

def midCapBox249 : OutwardMidBox := ⟨16,32,36,41,1248,1696⟩
def midCapTree249 : OutwardMidTree := (.splitQ 38 (.splitT 1472 (.splitP 24 (.splitQ 37 .leaf .leaf) (.splitQ 37 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 37 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 39 .leaf .leaf) (.splitQ 39 .leaf (.splitQ 40 .leaf .leaf))) (.splitP 24 (.splitQ 39 .leaf .leaf) (.splitQ 39 .leaf (.splitQ 40 .leaf .leaf)))))
theorem midCapPass249 : midCapTree249.check midCapBox249=true := by
  decide +kernel
theorem midCapCert249 : midCapBox249.Certified :=
  outward_mid_tree_sound midCapTree249 midCapPass249

def midCapBox251 : OutwardMidBox := ⟨0,32,36,39,1696,4096⟩
def midCapTree251 : OutwardMidTree := (.splitP 16 (.splitT 2016 (.splitQ 37 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 38 .leaf .leaf))) (.splitT 3008 (.splitT 2752 (.splitT 2560 (.splitQ 38 (.splitP 8 .leaf (.splitQ 37 .leaf .leaf)) (.splitP 8 .leaf .leaf)) .skip) .skip) .skip)) (.splitT 2688 (.splitT 2016 (.splitQ 37 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitQ 38 .leaf .leaf) (.splitQ 38 .leaf .leaf))) (.splitQ 38 (.splitT 2496 (.splitP 24 (.splitQ 37 .leaf .leaf) (.splitQ 37 .leaf .leaf)) .skip) (.splitP 24 .leaf .leaf))) .skip))
theorem midCapPass251 : midCapTree251.check midCapBox251=true := by
  decide +kernel
theorem midCapCert251 : midCapBox251.Certified :=
  outward_mid_tree_sound midCapTree251 midCapPass251

def midCapBox252 : OutwardMidBox := ⟨0,32,39,41,1696,4096⟩
def midCapTree252 : OutwardMidTree := (.splitP 16 (.splitT 2016 (.splitP 8 .leaf .leaf) (.splitT 3008 (.splitT 2752 (.splitP 8 (.splitQ 40 .leaf .leaf) (.splitQ 40 .leaf .leaf)) .skip) .skip)) (.splitT 2016 (.splitP 24 (.splitQ 40 .leaf .leaf) (.splitQ 40 .leaf .leaf)) (.splitT 3008 (.splitT 2752 (.splitP 24 (.splitQ 40 .leaf .leaf) (.splitQ 40 .leaf (.splitT 2368 .leaf .leaf))) .skip) .skip)))
theorem midCapPass252 : midCapTree252.check midCapBox252=true := by
  decide +kernel
theorem midCapCert252 : midCapBox252.Certified :=
  outward_mid_tree_sound midCapTree252 midCapPass252

def midCapBox255 : OutwardMidBox := ⟨0,32,41,45,1248,1696⟩
def midCapTree255 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitQ 43 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 43 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 43 (.splitT 1472 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitT 1472 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass255 : midCapTree255.check midCapBox255=true := by
  decide +kernel
theorem midCapCert255 : midCapBox255.Certified :=
  outward_mid_tree_sound midCapTree255 midCapPass255

def midCapBox256 : OutwardMidBox := ⟨0,32,45,50,1248,1696⟩
def midCapTree256 : OutwardMidTree := (.splitP 16 (.splitQ 47 (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1472 (.splitP 8 .leaf (.splitQ 48 .leaf .leaf)) (.splitP 8 .leaf (.splitQ 48 .leaf .leaf)))) (.splitQ 47 (.splitT 1472 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitT 1472 (.splitP 24 (.splitQ 48 .leaf .leaf) (.splitQ 48 .leaf .leaf)) (.splitP 24 (.splitQ 48 .leaf .leaf) (.splitQ 48 .leaf .leaf)))))
theorem midCapPass256 : midCapTree256.check midCapBox256=true := by
  decide +kernel
theorem midCapCert256 : midCapBox256.Certified :=
  outward_mid_tree_sound midCapTree256 midCapPass256

def midCapBox259 : OutwardMidBox := ⟨0,16,41,45,1696,4096⟩
def midCapTree259 : OutwardMidTree := (.splitT 2016 (.splitQ 43 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 43 (.splitT 3008 (.splitT 2240 (.splitP 8 .leaf .leaf) (.splitT 2816 (.splitP 8 .leaf (.splitQ 42 .leaf .leaf)) .skip)) .skip) (.splitT 3008 (.splitT 2496 (.splitP 8 (.splitT 2240 .leaf .leaf) (.splitT 2240 .leaf .leaf)) (.splitP 8 .leaf .leaf)) .skip)))
theorem midCapPass259 : midCapTree259.check midCapBox259=true := by
  decide +kernel
theorem midCapCert259 : midCapBox259.Certified :=
  outward_mid_tree_sound midCapTree259 midCapPass259

end SharpKL
