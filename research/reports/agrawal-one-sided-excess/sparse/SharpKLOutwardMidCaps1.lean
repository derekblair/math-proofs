import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox37 : OutwardMidBox := ⟨0,32,50,56,124,160⟩
def midCapTree37 : OutwardMidTree := (.splitP 16 (.splitT 148 (.splitT 140 (.splitQ 53 .leaf .leaf) (.splitQ 53 .leaf .leaf)) (.splitP 8 (.splitQ 53 .leaf .leaf) (.splitQ 53 .leaf .leaf))) (.splitT 140 (.splitP 24 (.splitQ 53 .leaf .leaf) (.splitQ 53 .leaf .leaf)) (.splitP 24 (.splitT 152 (.splitQ 53 .leaf .leaf) (.splitQ 53 .leaf .leaf)) (.splitQ 53 (.splitT 152 .leaf .leaf) (.splitT 152 .leaf .leaf)))))
theorem midCapPass37 : midCapTree37.check midCapBox37=true := by
  decide +kernel
theorem midCapCert37 : midCapBox37.Certified :=
  outward_mid_tree_sound midCapTree37 midCapPass37

def midCapBox41 : OutwardMidBox := ⟨0,16,44,50,160,180⟩
def midCapTree41 : OutwardMidTree := (.splitQ 47 (.splitP 8 (.splitT 172 (.splitP 4 .leaf .leaf) .leaf) (.splitT 172 (.splitP 12 .leaf .leaf) .leaf)) (.splitP 8 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf)))
theorem midCapPass41 : midCapTree41.check midCapBox41=true := by
  decide +kernel
theorem midCapCert41 : midCapBox41.Certified :=
  outward_mid_tree_sound midCapTree41 midCapPass41

def midCapBox42 : OutwardMidBox := ⟨0,16,44,50,180,204⟩
def midCapTree42 : OutwardMidTree := (.splitP 8 (.splitQ 47 (.splitT 192 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf)) (.splitT 192 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf))) (.splitQ 47 (.splitT 192 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf)) (.splitT 192 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))))
theorem midCapPass42 : midCapTree42.check midCapBox42=true := by
  decide +kernel
theorem midCapCert42 : midCapBox42.Certified :=
  outward_mid_tree_sound midCapTree42 midCapPass42

def midCapBox43 : OutwardMidBox := ⟨16,32,44,50,160,204⟩
def midCapTree43 : OutwardMidTree := (.splitT 180 (.splitP 24 (.splitQ 47 (.splitT 172 (.splitP 20 .leaf .leaf) .leaf) (.splitT 172 .leaf .leaf)) (.splitQ 47 (.splitT 168 .leaf .leaf) (.splitT 168 .leaf .leaf))) (.splitP 24 (.splitQ 47 (.splitT 192 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 192 .leaf .leaf)) (.splitQ 47 (.splitT 192 .leaf .leaf) (.splitT 192 .leaf .leaf))))
theorem midCapPass43 : midCapTree43.check midCapBox43=true := by
  decide +kernel
theorem midCapCert43 : midCapBox43.Certified :=
  outward_mid_tree_sound midCapTree43 midCapPass43

def midCapBox45 : OutwardMidBox := ⟨0,16,50,56,160,204⟩
def midCapTree45 : OutwardMidTree := (.splitT 180 (.splitP 8 (.splitQ 53 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf)) (.splitQ 53 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf))) (.splitP 8 (.splitT 192 (.splitQ 53 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf)) (.splitQ 53 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf))) (.splitT 192 (.splitQ 53 (.splitP 12 .leaf .leaf) .leaf) (.splitQ 53 (.splitP 12 .leaf .leaf) .leaf))))
theorem midCapPass45 : midCapTree45.check midCapBox45=true := by
  decide +kernel
theorem midCapCert45 : midCapBox45.Certified :=
  outward_mid_tree_sound midCapTree45 midCapPass45

def midCapBox46 : OutwardMidBox := ⟨16,32,50,56,160,204⟩
def midCapTree46 : OutwardMidTree := (.splitT 180 (.splitP 24 (.splitQ 53 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf)) (.splitQ 53 (.splitT 168 .leaf .leaf) (.splitT 168 .leaf .leaf))) (.splitP 24 (.splitQ 53 (.splitT 192 .leaf .leaf) (.splitT 192 .leaf .leaf)) (.splitQ 53 (.splitT 192 .leaf .leaf) (.splitT 192 .leaf .leaf))))
theorem midCapPass46 : midCapTree46.check midCapBox46=true := by
  decide +kernel
theorem midCapCert46 : midCapBox46.Certified :=
  outward_mid_tree_sound midCapTree46 midCapPass46

def midCapBox53 : OutwardMidBox := ⟨0,16,32,35,204,232⟩
def midCapTree53 : OutwardMidTree := (.splitP 8 (.splitT 216 (.splitQ 33 .leaf (.splitP 4 .leaf .leaf)) (.splitQ 33 (.splitT 224 .leaf .leaf) (.splitT 224 (.splitP 4 .leaf .leaf) .leaf))) (.splitT 216 (.splitQ 33 .leaf (.splitP 12 .leaf .leaf)) (.splitQ 33 .leaf (.splitT 224 .leaf .leaf))))
theorem midCapPass53 : midCapTree53.check midCapBox53=true := by
  decide +kernel
theorem midCapCert53 : midCapBox53.Certified :=
  outward_mid_tree_sound midCapTree53 midCapPass53

def midCapBox54 : OutwardMidBox := ⟨0,16,35,38,204,232⟩
def midCapTree54 : OutwardMidTree := (.splitP 8 (.splitT 216 (.splitQ 36 .leaf (.splitP 4 .leaf .leaf)) (.splitT 224 (.splitQ 36 .leaf .leaf) (.splitQ 36 .leaf .leaf))) (.splitT 216 (.splitQ 36 .leaf (.splitP 12 .leaf .leaf)) (.splitQ 36 .leaf (.splitT 224 .leaf .leaf))))
theorem midCapPass54 : midCapTree54.check midCapBox54=true := by
  decide +kernel
theorem midCapCert54 : midCapBox54.Certified :=
  outward_mid_tree_sound midCapTree54 midCapPass54

def midCapBox55 : OutwardMidBox := ⟨0,16,32,38,232,264⟩
def midCapTree55 : OutwardMidTree := (.splitQ 35 (.splitP 8 (.splitT 244 (.splitQ 33 .leaf (.splitP 4 .leaf .leaf)) (.splitQ 33 (.splitT 252 .leaf .leaf) (.splitT 252 .leaf .leaf))) (.splitT 244 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf (.splitT 252 .leaf .leaf)))) (.splitP 8 (.splitT 244 (.splitQ 36 .leaf (.splitP 4 .leaf .leaf)) (.splitT 252 (.splitQ 36 .leaf .leaf) (.splitQ 36 .leaf .leaf))) (.splitT 244 (.splitQ 36 .leaf .leaf) (.splitQ 36 .leaf (.splitT 252 .leaf .leaf)))))
theorem midCapPass55 : midCapTree55.check midCapBox55=true := by
  decide +kernel
theorem midCapCert55 : midCapBox55.Certified :=
  outward_mid_tree_sound midCapTree55 midCapPass55

def midCapBox57 : OutwardMidBox := ⟨16,32,32,38,204,232⟩
def midCapTree57 : OutwardMidTree := (.splitQ 35 (.splitP 24 (.splitT 216 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf (.splitP 20 .leaf .leaf))) (.splitT 216 (.splitP 28 .leaf .leaf) (.splitP 28 .leaf .leaf))) (.splitP 24 (.splitT 216 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 216 (.splitP 28 .leaf .leaf) (.splitP 28 .leaf .leaf))))
theorem midCapPass57 : midCapTree57.check midCapBox57=true := by
  decide +kernel
theorem midCapCert57 : midCapBox57.Certified :=
  outward_mid_tree_sound midCapTree57 midCapPass57

def midCapBox58 : OutwardMidBox := ⟨16,32,32,38,232,264⟩
def midCapTree58 : OutwardMidTree := (.splitQ 35 (.splitP 24 (.splitT 244 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf)) (.splitT 244 .leaf (.splitP 28 .leaf .leaf))) (.splitP 24 (.splitT 244 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 244 .leaf (.splitP 28 .leaf .leaf))))
theorem midCapPass58 : midCapTree58.check midCapBox58=true := by
  decide +kernel
theorem midCapCert58 : midCapBox58.Certified :=
  outward_mid_tree_sound midCapTree58 midCapPass58

def midCapBox61 : OutwardMidBox := ⟨0,16,38,44,204,232⟩
def midCapTree61 : OutwardMidTree := (.splitQ 41 (.splitP 8 (.splitT 216 (.splitQ 39 .leaf (.splitP 4 .leaf .leaf)) (.splitT 224 (.splitQ 39 .leaf .leaf) (.splitQ 39 .leaf .leaf))) (.splitT 216 (.splitP 12 .leaf .leaf) (.splitT 224 (.splitP 12 .leaf .leaf) .leaf))) (.splitP 8 (.splitT 216 (.splitP 4 .leaf .leaf) (.splitT 224 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf))) (.splitT 216 (.splitP 12 .leaf .leaf) (.splitT 224 .leaf .leaf))))
theorem midCapPass61 : midCapTree61.check midCapBox61=true := by
  decide +kernel
theorem midCapCert61 : midCapBox61.Certified :=
  outward_mid_tree_sound midCapTree61 midCapPass61

def midCapBox62 : OutwardMidBox := ⟨0,16,38,44,232,264⟩
def midCapTree62 : OutwardMidTree := (.splitQ 41 (.splitP 8 (.splitT 244 (.splitQ 39 .leaf .leaf) (.splitT 252 (.splitQ 39 .leaf .leaf) (.splitQ 39 .leaf .leaf))) (.splitT 244 (.splitP 12 .leaf .leaf) (.splitT 252 .leaf .leaf))) (.splitP 8 (.splitT 244 (.splitP 4 .leaf .leaf) (.splitT 252 .leaf (.splitP 4 .leaf .leaf))) (.splitT 244 (.splitP 12 .leaf .leaf) (.splitT 252 .leaf .leaf))))
theorem midCapPass62 : midCapTree62.check midCapBox62=true := by
  decide +kernel
theorem midCapCert62 : midCapBox62.Certified :=
  outward_mid_tree_sound midCapTree62 midCapPass62

def midCapBox63 : OutwardMidBox := ⟨16,32,38,44,204,264⟩
def midCapTree63 : OutwardMidTree := (.splitT 232 (.splitP 24 (.splitQ 41 (.splitT 216 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 216 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf))) (.splitQ 41 (.splitT 216 .leaf (.splitP 28 .leaf .leaf)) (.splitT 216 .leaf .leaf))) (.splitP 24 (.splitQ 41 (.splitT 244 .leaf (.splitP 20 .leaf .leaf)) (.splitT 244 .leaf (.splitP 20 .leaf .leaf))) (.splitQ 41 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf))))
theorem midCapPass63 : midCapTree63.check midCapBox63=true := by
  decide +kernel
theorem midCapCert63 : midCapBox63.Certified :=
  outward_mid_tree_sound midCapTree63 midCapPass63

def midCapBox68 : OutwardMidBox := ⟨0,16,32,35,264,320⟩
def midCapTree68 : OutwardMidTree := (.splitT 288 (.splitP 8 (.splitQ 33 .leaf (.splitT 272 .leaf .leaf)) (.splitQ 33 .leaf (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitT 304 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf)) (.splitT 304 (.splitQ 33 .leaf .leaf) .leaf)))
theorem midCapPass68 : midCapTree68.check midCapBox68=true := by
  decide +kernel
theorem midCapCert68 : midCapBox68.Certified :=
  outward_mid_tree_sound midCapTree68 midCapPass68

def midCapBox69 : OutwardMidBox := ⟨0,16,35,38,264,320⟩
def midCapTree69 : OutwardMidTree := (.splitT 288 (.splitP 8 (.splitQ 36 .leaf (.splitT 272 .leaf .leaf)) (.splitQ 36 .leaf (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitT 304 (.splitQ 36 .leaf .leaf) (.splitQ 36 .leaf .leaf)) (.splitT 304 .leaf .leaf)))
theorem midCapPass69 : midCapTree69.check midCapBox69=true := by
  decide +kernel
theorem midCapCert69 : midCapBox69.Certified :=
  outward_mid_tree_sound midCapTree69 midCapPass69

end SharpKL
