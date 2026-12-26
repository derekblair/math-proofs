import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox70 : OutwardMidBox := ⟨0,16,32,38,320,376⟩
def midCapTree70 : OutwardMidTree := (.splitQ 35 (.splitT 344 (.splitP 8 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf)) (.splitP 8 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf))) (.splitT 344 (.splitP 8 (.splitQ 36 .leaf .leaf) .leaf) (.splitP 8 (.splitQ 36 .leaf .leaf) (.splitQ 36 .leaf .leaf))))
theorem midCapPass70 : midCapTree70.check midCapBox70=true := by
  decide +kernel
theorem midCapCert70 : midCapBox70.Certified :=
  outward_mid_tree_sound midCapTree70 midCapPass70

def midCapBox71 : OutwardMidBox := ⟨16,32,32,38,264,376⟩
def midCapTree71 : OutwardMidTree := (.splitT 320 (.splitQ 35 (.splitP 24 (.splitT 288 (.splitQ 33 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitT 288 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf))) (.splitP 24 (.splitT 288 (.splitP 20 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitT 288 (.splitP 28 .leaf .leaf) (.splitP 28 .leaf .leaf)))) (.splitQ 35 (.splitP 24 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf)) (.splitP 24 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf))))
theorem midCapPass71 : midCapTree71.check midCapBox71=true := by
  decide +kernel
theorem midCapCert71 : midCapBox71.Certified :=
  outward_mid_tree_sound midCapTree71 midCapPass71

def midCapBox74 : OutwardMidBox := ⟨0,16,38,44,264,320⟩
def midCapTree74 : OutwardMidTree := (.splitT 288 (.splitQ 41 (.splitP 8 (.splitT 272 .leaf (.splitQ 39 .leaf .leaf)) (.splitP 12 .leaf .leaf)) (.splitP 8 (.splitT 272 .leaf (.splitP 4 .leaf .leaf)) (.splitP 12 .leaf .leaf))) (.splitQ 41 (.splitP 8 (.splitT 304 (.splitQ 39 .leaf .leaf) .leaf) (.splitT 304 .leaf .leaf)) (.splitP 8 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf))))
theorem midCapPass74 : midCapTree74.check midCapBox74=true := by
  decide +kernel
theorem midCapCert74 : midCapBox74.Certified :=
  outward_mid_tree_sound midCapTree74 midCapPass74

def midCapBox75 : OutwardMidBox := ⟨0,16,38,44,320,376⟩
def midCapTree75 : OutwardMidTree := (.splitQ 41 (.splitT 344 (.splitP 8 (.splitQ 39 .leaf .leaf) .leaf) (.splitP 8 (.splitT 360 .leaf .leaf) .leaf)) (.splitT 344 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 360 .leaf .leaf) .leaf)))
theorem midCapPass75 : midCapTree75.check midCapBox75=true := by
  decide +kernel
theorem midCapCert75 : midCapBox75.Certified :=
  outward_mid_tree_sound midCapTree75 midCapPass75

def midCapBox76 : OutwardMidBox := ⟨16,32,38,44,264,376⟩
def midCapTree76 : OutwardMidTree := (.splitT 320 (.splitQ 41 (.splitP 24 (.splitT 288 (.splitP 20 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitT 288 .leaf .leaf)) (.splitP 24 (.splitT 288 (.splitP 20 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitT 288 .leaf .leaf))) (.splitQ 41 (.splitP 24 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf)) (.splitP 24 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf))))
theorem midCapPass76 : midCapTree76.check midCapBox76=true := by
  decide +kernel
theorem midCapCert76 : midCapBox76.Certified :=
  outward_mid_tree_sound midCapTree76 midCapPass76

def midCapBox81 : OutwardMidBox := ⟨0,16,44,50,204,232⟩
def midCapTree81 : OutwardMidTree := (.splitP 8 (.splitQ 47 (.splitT 216 (.splitP 4 .leaf .leaf) (.splitT 224 (.splitP 4 .leaf .leaf) .leaf)) (.splitT 216 (.splitP 4 .leaf .leaf) (.splitT 224 .leaf .leaf))) (.splitQ 47 (.splitT 216 (.splitP 12 .leaf .leaf) (.splitT 224 .leaf .leaf)) (.splitT 216 (.splitP 12 .leaf .leaf) (.splitT 224 .leaf .leaf))))
theorem midCapPass81 : midCapTree81.check midCapBox81=true := by
  decide +kernel
theorem midCapCert81 : midCapBox81.Certified :=
  outward_mid_tree_sound midCapTree81 midCapPass81

def midCapBox82 : OutwardMidBox := ⟨0,16,44,50,232,264⟩
def midCapTree82 : OutwardMidTree := (.splitQ 47 (.splitP 8 (.splitT 244 (.splitP 4 .leaf .leaf) (.splitT 252 .leaf (.splitP 4 .leaf .leaf))) (.splitT 244 .leaf (.splitT 252 .leaf .leaf))) (.splitP 8 (.splitT 244 (.splitP 4 .leaf .leaf) (.splitT 252 .leaf .leaf)) (.splitT 244 .leaf (.splitT 252 .leaf .leaf))))
theorem midCapPass82 : midCapTree82.check midCapBox82=true := by
  decide +kernel
theorem midCapCert82 : midCapBox82.Certified :=
  outward_mid_tree_sound midCapTree82 midCapPass82

def midCapBox84 : OutwardMidBox := ⟨0,16,50,56,204,232⟩
def midCapTree84 : OutwardMidTree := (.splitP 8 (.splitT 216 (.splitQ 53 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf)) (.splitQ 53 (.splitT 224 .leaf .leaf) (.splitT 224 .leaf .leaf))) (.splitQ 53 (.splitT 216 .leaf (.splitT 224 .leaf .leaf)) (.splitT 216 .leaf (.splitT 224 .leaf .leaf))))
theorem midCapPass84 : midCapTree84.check midCapBox84=true := by
  decide +kernel
theorem midCapCert84 : midCapBox84.Certified :=
  outward_mid_tree_sound midCapTree84 midCapPass84

def midCapBox85 : OutwardMidBox := ⟨0,16,50,56,232,264⟩
def midCapTree85 : OutwardMidTree := (.splitP 8 (.splitQ 53 (.splitT 244 (.splitP 4 .leaf .leaf) (.splitT 252 .leaf .leaf)) (.splitT 244 .leaf (.splitT 252 .leaf .leaf))) (.splitQ 53 (.splitT 244 .leaf (.splitT 252 .leaf .leaf)) (.splitT 244 .leaf (.splitT 252 .leaf .leaf))))
theorem midCapPass85 : midCapTree85.check midCapBox85=true := by
  decide +kernel
theorem midCapCert85 : midCapBox85.Certified :=
  outward_mid_tree_sound midCapTree85 midCapPass85

def midCapBox87 : OutwardMidBox := ⟨16,32,44,50,204,264⟩
def midCapTree87 : OutwardMidTree := (.splitT 232 (.splitP 24 (.splitQ 47 (.splitT 216 .leaf (.splitP 20 .leaf .leaf)) (.splitT 216 .leaf .leaf)) (.splitQ 47 (.splitT 216 .leaf .leaf) (.splitT 216 .leaf .leaf))) (.splitP 24 (.splitQ 47 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf)) (.splitQ 47 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf))))
theorem midCapPass87 : midCapTree87.check midCapBox87=true := by
  decide +kernel
theorem midCapCert87 : midCapBox87.Certified :=
  outward_mid_tree_sound midCapTree87 midCapPass87

def midCapBox88 : OutwardMidBox := ⟨16,32,50,56,204,264⟩
def midCapTree88 : OutwardMidTree := (.splitT 232 (.splitP 24 (.splitQ 53 (.splitT 216 .leaf .leaf) (.splitT 216 .leaf .leaf)) (.splitQ 53 (.splitT 216 .leaf .leaf) (.splitT 216 .leaf .leaf))) (.splitP 24 (.splitQ 53 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf)) (.splitQ 53 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf))))
theorem midCapPass88 : midCapTree88.check midCapBox88=true := by
  decide +kernel
theorem midCapCert88 : midCapBox88.Certified :=
  outward_mid_tree_sound midCapTree88 midCapPass88

def midCapBox92 : OutwardMidBox := ⟨0,16,44,50,264,320⟩
def midCapTree92 : OutwardMidTree := (.splitT 288 (.splitQ 47 (.splitP 8 (.splitT 272 .leaf (.splitP 4 .leaf .leaf)) (.splitP 12 .leaf .leaf)) (.splitP 8 (.splitT 272 .leaf .leaf) (.splitP 12 .leaf .leaf))) (.splitQ 47 (.splitP 8 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitP 8 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf))))
theorem midCapPass92 : midCapTree92.check midCapBox92=true := by
  decide +kernel
theorem midCapCert92 : midCapBox92.Certified :=
  outward_mid_tree_sound midCapTree92 midCapPass92

def midCapBox93 : OutwardMidBox := ⟨0,16,50,56,264,320⟩
def midCapTree93 : OutwardMidTree := (.splitT 288 (.splitP 8 (.splitQ 53 (.splitT 272 .leaf .leaf) (.splitT 272 .leaf .leaf)) (.splitQ 53 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitQ 53 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitQ 53 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf))))
theorem midCapPass93 : midCapTree93.check midCapBox93=true := by
  decide +kernel
theorem midCapCert93 : midCapBox93.Certified :=
  outward_mid_tree_sound midCapTree93 midCapPass93

def midCapBox94 : OutwardMidBox := ⟨16,32,44,56,264,320⟩
def midCapTree94 : OutwardMidTree := (.splitQ 50 (.splitP 24 (.splitT 288 (.splitQ 47 .leaf .leaf) (.splitQ 47 (.splitT 304 .leaf .leaf) .leaf)) (.splitQ 47 (.splitT 288 .leaf .leaf) (.splitT 288 .leaf .leaf))) (.splitP 24 (.splitT 288 (.splitQ 53 .leaf .leaf) (.splitQ 53 .leaf .leaf)) (.splitT 288 (.splitQ 53 .leaf .leaf) (.splitQ 53 .leaf .leaf))))
theorem midCapPass94 : midCapTree94.check midCapBox94=true := by
  decide +kernel
theorem midCapCert94 : midCapBox94.Certified :=
  outward_mid_tree_sound midCapTree94 midCapPass94

def midCapBox96 : OutwardMidBox := ⟨0,32,44,50,320,376⟩
def midCapTree96 : OutwardMidTree := (.splitP 16 (.splitQ 47 (.splitT 344 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 344 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 47 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf)) (.splitQ 47 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf))))
theorem midCapPass96 : midCapTree96.check midCapBox96=true := by
  decide +kernel
theorem midCapCert96 : midCapBox96.Certified :=
  outward_mid_tree_sound midCapTree96 midCapPass96

def midCapBox97 : OutwardMidBox := ⟨0,32,50,56,320,376⟩
def midCapTree97 : OutwardMidTree := (.splitP 16 (.splitT 344 (.splitP 8 (.splitQ 53 .leaf .leaf) (.splitQ 53 .leaf .leaf)) (.splitP 8 (.splitQ 53 .leaf .leaf) (.splitQ 53 .leaf .leaf))) (.splitP 24 (.splitQ 53 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf)) (.splitQ 53 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf))))
theorem midCapPass97 : midCapTree97.check midCapBox97=true := by
  decide +kernel
theorem midCapCert97 : midCapBox97.Certified :=
  outward_mid_tree_sound midCapTree97 midCapPass97

end SharpKL
