import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox260 : OutwardMidBox := ⟨16,32,41,45,1696,4096⟩
def midCapTree260 : OutwardMidTree := (.splitQ 43 (.splitT 2016 (.splitP 24 (.splitQ 42 .leaf .leaf) (.splitQ 42 .leaf .leaf)) (.splitT 3008 (.splitP 24 (.splitT 2240 .leaf (.splitT 2816 (.splitQ 42 .leaf .leaf) .skip)) (.splitQ 42 (.splitT 2752 (.splitT 2368 .leaf .leaf) .skip) (.splitT 2240 .leaf .leaf))) .skip)) (.splitT 2016 (.splitP 24 .leaf (.splitQ 44 .leaf .leaf)) (.splitT 3008 (.splitP 24 (.splitT 2496 (.splitQ 44 .leaf .leaf) .leaf) (.splitT 2496 (.splitQ 44 .leaf .leaf) (.splitQ 44 .leaf .leaf))) .skip)))
theorem midCapPass260 : midCapTree260.check midCapBox260=true := by
  decide +kernel
theorem midCapCert260 : midCapBox260.Certified :=
  outward_mid_tree_sound midCapTree260 midCapPass260

def midCapBox262 : OutwardMidBox := ⟨0,16,45,50,1696,4096⟩
def midCapTree262 : OutwardMidTree := (.splitT 2016 (.splitQ 47 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 48 .leaf .leaf) (.splitQ 48 .leaf .leaf))) (.splitQ 48 (.splitT 2496 (.splitP 8 (.splitQ 46 .leaf (.splitT 2240 .leaf .leaf)) (.splitQ 46 .leaf (.splitT 2240 .leaf .leaf))) (.splitT 3264 (.splitQ 47 (.splitT 3072 (.splitP 8 .leaf .leaf) .skip) (.splitP 8 .leaf .leaf)) .skip)) (.splitT 2496 (.splitP 8 (.splitT 2240 .leaf .leaf) (.splitT 2240 .leaf .leaf)) (.splitT 3264 (.splitP 8 (.splitT 2880 .leaf .leaf) (.splitQ 49 .leaf .leaf)) .skip))))
theorem midCapPass262 : midCapTree262.check midCapBox262=true := by
  decide +kernel
theorem midCapCert262 : midCapBox262.Certified :=
  outward_mid_tree_sound midCapTree262 midCapPass262

def midCapBox264 : OutwardMidBox := ⟨16,32,45,48,1696,4096⟩
def midCapTree264 : OutwardMidTree := (.splitT 2016 (.splitP 24 (.splitQ 46 .leaf .leaf) (.splitQ 46 .leaf (.splitQ 47 .leaf .leaf))) (.splitT 2496 (.splitP 24 (.splitQ 46 .leaf (.splitQ 47 .leaf .leaf)) (.splitQ 46 .leaf (.splitQ 47 .leaf .leaf))) (.splitT 3264 (.splitP 24 (.splitQ 47 (.splitT 3072 (.splitQ 46 .leaf .leaf) .skip) .leaf) (.splitQ 47 (.splitT 3072 (.splitQ 46 .leaf .leaf) .skip) .leaf)) .skip)))
theorem midCapPass264 : midCapTree264.check midCapBox264=true := by
  decide +kernel
theorem midCapCert264 : midCapBox264.Certified :=
  outward_mid_tree_sound midCapTree264 midCapPass264

def midCapBox265 : OutwardMidBox := ⟨16,32,48,50,1696,4096⟩
def midCapTree265 : OutwardMidTree := (.splitT 2016 (.splitP 24 .leaf (.splitQ 49 .leaf .leaf)) (.splitT 2496 (.splitP 24 (.splitT 2240 .leaf .leaf) (.splitQ 49 .leaf .leaf)) (.splitT 3264 (.splitP 24 (.splitQ 49 .leaf .leaf) (.splitQ 49 .leaf .leaf)) .skip)))
theorem midCapPass265 : midCapTree265.check midCapBox265=true := by
  decide +kernel
theorem midCapCert265 : midCapBox265.Certified :=
  outward_mid_tree_sound midCapTree265 midCapPass265

def midCapBox270 : OutwardMidBox := ⟨0,32,50,56,1248,1696⟩
def midCapTree270 : OutwardMidTree := (.splitP 16 (.splitQ 53 (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 53 (.splitT 1472 (.splitP 24 (.splitQ 51 .leaf .leaf) (.splitQ 51 .leaf .leaf)) (.splitP 24 (.splitQ 51 .leaf .leaf) (.splitQ 51 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 54 .leaf .leaf) (.splitQ 54 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 54 .leaf .leaf)))))
theorem midCapPass270 : midCapTree270.check midCapBox270=true := by
  decide +kernel
theorem midCapCert270 : midCapBox270.Certified :=
  outward_mid_tree_sound midCapTree270 midCapPass270

def midCapBox272 : OutwardMidBox := ⟨0,32,50,53,1696,2240⟩
def midCapTree272 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 51 .leaf .leaf) (.splitQ 51 .leaf .leaf))) (.splitP 24 (.splitT 1920 (.splitQ 51 .leaf .leaf) (.splitQ 51 .leaf .leaf)) (.splitT 1920 (.splitQ 51 .leaf .leaf) (.splitQ 51 .leaf .leaf))))
theorem midCapPass272 : midCapTree272.check midCapBox272=true := by
  decide +kernel
theorem midCapCert272 : midCapBox272.Certified :=
  outward_mid_tree_sound midCapTree272 midCapPass272

def midCapBox273 : OutwardMidBox := ⟨0,32,53,56,1696,2240⟩
def midCapTree273 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 54 .leaf .leaf))) (.splitP 24 (.splitT 1920 .leaf (.splitQ 54 .leaf .leaf)) (.splitT 1920 (.splitQ 54 .leaf .leaf) (.splitQ 54 .leaf .leaf))))
theorem midCapPass273 : midCapTree273.check midCapBox273=true := by
  decide +kernel
theorem midCapCert273 : midCapBox273.Certified :=
  outward_mid_tree_sound midCapTree273 midCapPass273

def midCapBox276 : OutwardMidBox := ⟨0,16,56,63,1248,1696⟩
def midCapTree276 : OutwardMidTree := (.splitQ 59 (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1472 (.splitQ 61 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 61 (.splitP 8 .leaf .leaf) .leaf)))
theorem midCapPass276 : midCapTree276.check midCapBox276=true := by
  decide +kernel
theorem midCapCert276 : midCapBox276.Certified :=
  outward_mid_tree_sound midCapTree276 midCapPass276

def midCapBox277 : OutwardMidBox := ⟨16,32,56,63,1248,1696⟩
def midCapTree277 : OutwardMidTree := (.splitQ 59 (.splitT 1472 (.splitP 24 .leaf (.splitQ 57 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 57 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 61 .leaf .leaf) (.splitQ 61 .leaf .leaf)) (.splitP 24 (.splitQ 61 .leaf .leaf) (.splitQ 61 .leaf .leaf))))
theorem midCapPass277 : midCapTree277.check midCapBox277=true := by
  decide +kernel
theorem midCapCert277 : midCapBox277.Certified :=
  outward_mid_tree_sound midCapTree277 midCapPass277

def midCapBox279 : OutwardMidBox := ⟨0,32,56,59,1696,2240⟩
def midCapTree279 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitP 24 (.splitT 1920 .leaf (.splitQ 57 .leaf .leaf)) (.splitT 1920 (.splitQ 57 .leaf .leaf) (.splitQ 57 .leaf .leaf))))
theorem midCapPass279 : midCapTree279.check midCapBox279=true := by
  decide +kernel
theorem midCapCert279 : midCapBox279.Certified :=
  outward_mid_tree_sound midCapTree279 midCapPass279

def midCapBox280 : OutwardMidBox := ⟨0,32,59,63,1696,2240⟩
def midCapTree280 : OutwardMidTree := (.splitP 16 (.splitQ 61 (.splitT 1920 .leaf (.splitP 8 .leaf .leaf)) (.splitT 1920 .leaf (.splitP 8 .leaf .leaf))) (.splitQ 61 (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)) (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf))))
theorem midCapPass280 : midCapTree280.check midCapBox280=true := by
  decide +kernel
theorem midCapCert280 : midCapBox280.Certified :=
  outward_mid_tree_sound midCapTree280 midCapPass280

def midCapBox283 : OutwardMidBox := ⟨0,32,50,53,2240,4096⟩
def midCapTree283 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 51 .leaf .leaf) (.splitQ 51 .leaf .leaf)) (.splitT 3712 (.splitT 3456 (.splitP 8 (.splitQ 52 .leaf .leaf) (.splitQ 52 .leaf .leaf)) .skip) .skip)) (.splitT 2688 (.splitP 24 (.splitQ 51 .leaf (.splitQ 52 .leaf .leaf)) (.splitQ 51 .leaf (.splitQ 52 .leaf .leaf))) (.splitT 3712 (.splitT 3456 (.splitP 24 (.splitQ 52 (.splitQ 51 .leaf .leaf) .leaf) (.splitQ 52 (.splitQ 51 .leaf .leaf) .leaf)) .skip) .skip)))
theorem midCapPass283 : midCapTree283.check midCapBox283=true := by
  decide +kernel
theorem midCapCert283 : midCapBox283.Certified :=
  outward_mid_tree_sound midCapTree283 midCapPass283

def midCapBox284 : OutwardMidBox := ⟨0,32,53,56,2240,4096⟩
def midCapTree284 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 54 .leaf .leaf) (.splitQ 54 .leaf .leaf)) (.splitT 3712 (.splitP 8 (.splitQ 55 (.splitT 2944 .leaf .leaf) .leaf) (.splitQ 55 (.splitT 2944 .leaf .leaf) .leaf)) .skip)) (.splitT 2688 (.splitP 24 (.splitQ 54 .leaf .leaf) (.splitQ 54 .leaf (.splitQ 55 .leaf .leaf))) (.splitT 3712 (.splitP 24 (.splitQ 55 (.splitT 2944 .leaf .leaf) .leaf) (.splitQ 55 (.splitQ 54 .leaf (.splitT 2944 .leaf .leaf)) (.splitT 3200 .leaf .leaf))) .skip)))
theorem midCapPass284 : midCapTree284.check midCapBox284=true := by
  decide +kernel
theorem midCapCert284 : midCapBox284.Certified :=
  outward_mid_tree_sound midCapTree284 midCapPass284

def midCapBox286 : OutwardMidBox := ⟨0,16,56,63,2240,4096⟩
def midCapTree286 : OutwardMidTree := (.splitQ 59 (.splitT 2688 (.splitP 8 (.splitQ 57 .leaf .leaf) (.splitQ 57 .leaf .leaf)) (.splitT 3008 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 58 .leaf .leaf) (.splitQ 58 .leaf .leaf)))) (.splitT 3136 (.splitT 2688 (.splitQ 61 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 61 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 61 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitT 3584 .leaf .leaf)))))
theorem midCapPass286 : midCapTree286.check midCapBox286=true := by
  decide +kernel
theorem midCapCert286 : midCapBox286.Certified :=
  outward_mid_tree_sound midCapTree286 midCapPass286

def midCapBox288 : OutwardMidBox := ⟨16,32,56,59,2240,4096⟩
def midCapTree288 : OutwardMidTree := (.splitT 2688 (.splitP 24 (.splitQ 57 .leaf .leaf) (.splitQ 57 .leaf (.splitQ 58 .leaf .leaf))) (.splitP 24 (.splitT 3008 (.splitQ 57 .leaf .leaf) (.splitQ 58 (.splitT 3776 (.splitQ 57 .leaf .leaf) .skip) .leaf)) (.splitQ 58 (.splitT 3008 .leaf (.splitT 3776 (.splitQ 57 .leaf .leaf) .skip)) (.splitT 3008 .leaf .leaf))))
theorem midCapPass288 : midCapTree288.check midCapBox288=true := by
  decide +kernel
theorem midCapCert288 : midCapBox288.Certified :=
  outward_mid_tree_sound midCapTree288 midCapPass288

def midCapBox289 : OutwardMidBox := ⟨16,32,59,63,2240,4096⟩
def midCapTree289 : OutwardMidTree := (.splitT 3136 (.splitQ 61 (.splitT 2688 (.splitP 24 .leaf (.splitQ 60 .leaf .leaf)) (.splitP 24 .leaf .leaf)) (.splitT 2688 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))) (.splitQ 61 (.splitP 24 (.splitQ 60 .leaf .leaf) (.splitQ 60 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf))))
theorem midCapPass289 : midCapTree289.check midCapBox289=true := by
  decide +kernel
theorem midCapCert289 : midCapBox289.Certified :=
  outward_mid_tree_sound midCapTree289 midCapPass289

end SharpKL
