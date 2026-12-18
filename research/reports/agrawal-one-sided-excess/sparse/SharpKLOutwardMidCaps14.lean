import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox453 : OutwardMidBox := ⟨0,32,184,208,0,148⟩
def midCapTree453 : OutwardMidTree := (.splitT 48 .leaf (.splitT 61 .leaf (.splitT 118 (.splitT 72 .leaf (.splitT 106 .leaf (.splitP 24 .leaf .leaf))) (.splitP 24 (.splitT 136 (.splitP 18 .leaf .leaf) (.splitP 12 .leaf (.splitQ 196 .leaf .leaf))) (.splitT 136 (.splitQ 196 .leaf .leaf) (.splitQ 196 .leaf .leaf))))))
theorem midCapPass453 : midCapTree453.check midCapBox453=true := by
  decide +kernel
theorem midCapCert453 : midCapBox453.Certified :=
  outward_mid_tree_sound midCapTree453 midCapPass453

def midCapBox457 : OutwardMidBox := ⟨0,16,160,184,148,196⟩
def midCapTree457 : OutwardMidTree := (.splitT 172 (.splitQ 172 (.splitT 160 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 160 .leaf (.splitP 8 .leaf .leaf))) (.splitQ 172 (.splitP 8 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf)) (.splitP 8 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass457 : midCapTree457.check midCapBox457=true := by
  decide +kernel
theorem midCapCert457 : midCapBox457.Certified :=
  outward_mid_tree_sound midCapTree457 midCapPass457

def midCapBox458 : OutwardMidBox := ⟨16,32,160,184,148,196⟩
def midCapTree458 : OutwardMidTree := (.splitT 172 (.splitQ 172 (.splitP 24 (.splitT 160 .leaf .leaf) (.splitT 160 .leaf .leaf)) (.splitP 24 (.splitT 160 .leaf .leaf) (.splitT 160 .leaf .leaf))) (.splitP 24 (.splitQ 172 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf)) (.splitQ 172 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass458 : midCapTree458.check midCapBox458=true := by
  decide +kernel
theorem midCapCert458 : midCapBox458.Certified :=
  outward_mid_tree_sound midCapTree458 midCapPass458

def midCapBox460 : OutwardMidBox := ⟨0,16,184,208,148,196⟩
def midCapTree460 : OutwardMidTree := (.splitT 172 (.splitQ 196 (.splitT 160 .leaf (.splitP 8 .leaf .leaf)) (.splitT 160 .leaf (.splitP 8 .leaf .leaf))) (.splitQ 196 (.splitP 8 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf)) (.splitP 8 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass460 : midCapTree460.check midCapBox460=true := by
  decide +kernel
theorem midCapCert460 : midCapBox460.Certified :=
  outward_mid_tree_sound midCapTree460 midCapPass460

def midCapBox461 : OutwardMidBox := ⟨16,32,184,208,148,196⟩
def midCapTree461 : OutwardMidTree := (.splitT 172 (.splitP 24 (.splitT 160 (.splitQ 196 .leaf .leaf) (.splitQ 196 .leaf .leaf)) (.splitQ 196 (.splitT 160 .leaf .leaf) (.splitT 160 .leaf .leaf))) (.splitP 24 (.splitQ 196 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf)) (.splitQ 196 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass461 : midCapTree461.check midCapBox461=true := by
  decide +kernel
theorem midCapCert461 : midCapBox461.Certified :=
  outward_mid_tree_sound midCapTree461 midCapPass461

def midCapBox464 : OutwardMidBox := ⟨0,16,160,184,196,244⟩
def midCapTree464 : OutwardMidTree := (.splitT 220 (.splitQ 172 (.splitP 8 (.splitT 208 .leaf (.splitP 4 .leaf .leaf)) (.splitT 208 .leaf .leaf)) (.splitP 8 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitQ 172 (.splitP 8 (.splitT 232 (.splitP 4 .leaf .leaf) .leaf) (.splitT 232 .leaf .leaf)) (.splitP 8 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf))))
theorem midCapPass464 : midCapTree464.check midCapBox464=true := by
  decide +kernel
theorem midCapCert464 : midCapBox464.Certified :=
  outward_mid_tree_sound midCapTree464 midCapPass464

def midCapBox465 : OutwardMidBox := ⟨16,32,160,184,196,244⟩
def midCapTree465 : OutwardMidTree := (.splitT 220 (.splitP 24 (.splitQ 172 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 172 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 24 (.splitQ 172 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 172 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf))))
theorem midCapPass465 : midCapTree465.check midCapBox465=true := by
  decide +kernel
theorem midCapCert465 : midCapBox465.Certified :=
  outward_mid_tree_sound midCapTree465 midCapPass465

def midCapBox467 : OutwardMidBox := ⟨0,16,184,208,196,244⟩
def midCapTree467 : OutwardMidTree := (.splitT 220 (.splitP 8 (.splitQ 196 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 196 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 8 (.splitQ 196 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 196 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf))))
theorem midCapPass467 : midCapTree467.check midCapBox467=true := by
  decide +kernel
theorem midCapCert467 : midCapBox467.Certified :=
  outward_mid_tree_sound midCapTree467 midCapPass467

def midCapBox468 : OutwardMidBox := ⟨16,32,184,208,196,244⟩
def midCapTree468 : OutwardMidTree := (.splitT 220 (.splitP 24 (.splitQ 196 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 196 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 24 (.splitQ 196 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 196 .leaf .leaf)))
theorem midCapPass468 : midCapTree468.check midCapBox468=true := by
  decide +kernel
theorem midCapCert468 : midCapBox468.Certified :=
  outward_mid_tree_sound midCapTree468 midCapPass468

def midCapBox470 : OutwardMidBox := ⟨0,32,208,256,0,148⟩
def midCapTree470 : OutwardMidTree := (.splitT 48 .leaf (.splitT 61 .leaf (.splitT 118 (.splitQ 232 (.splitT 72 .leaf (.splitT 106 .leaf .leaf)) (.splitT 72 .leaf (.splitT 106 .leaf .leaf))) (.splitQ 232 (.splitP 24 (.splitT 136 (.splitP 18 .leaf .leaf) (.splitP 12 .leaf (.splitQ 220 .leaf .leaf))) (.splitT 136 .leaf .leaf)) (.splitP 24 (.splitT 136 (.splitP 18 .leaf .leaf) (.splitP 12 .leaf .leaf)) (.splitT 136 .leaf .leaf))))))
theorem midCapPass470 : midCapTree470.check midCapBox470=true := by
  decide +kernel
theorem midCapCert470 : midCapBox470.Certified :=
  outward_mid_tree_sound midCapTree470 midCapPass470

def midCapBox474 : OutwardMidBox := ⟨0,16,208,232,148,196⟩
def midCapTree474 : OutwardMidTree := (.splitT 172 (.splitT 160 (.splitQ 220 .leaf .leaf) (.splitP 8 .leaf (.splitQ 220 .leaf .leaf))) (.splitP 8 (.splitT 184 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf)) (.splitT 184 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf))))
theorem midCapPass474 : midCapTree474.check midCapBox474=true := by
  decide +kernel
theorem midCapCert474 : midCapBox474.Certified :=
  outward_mid_tree_sound midCapTree474 midCapPass474

def midCapBox475 : OutwardMidBox := ⟨16,32,208,232,148,196⟩
def midCapTree475 : OutwardMidTree := (.splitT 172 (.splitP 24 (.splitT 160 .leaf (.splitQ 220 .leaf .leaf)) (.splitT 160 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf))) (.splitP 24 (.splitT 184 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf)) (.splitQ 220 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass475 : midCapTree475.check midCapBox475=true := by
  decide +kernel
theorem midCapCert475 : midCapBox475.Certified :=
  outward_mid_tree_sound midCapTree475 midCapPass475

def midCapBox476 : OutwardMidBox := ⟨0,32,232,256,148,196⟩
def midCapTree476 : OutwardMidTree := (.splitP 16 (.splitT 172 (.splitT 160 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitP 8 (.splitT 184 .leaf (.splitQ 244 .leaf .leaf)) (.splitT 184 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)))) (.splitT 172 (.splitP 24 (.splitT 160 .leaf .leaf) (.splitT 160 .leaf (.splitQ 244 .leaf .leaf))) (.splitP 24 (.splitT 184 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitT 184 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)))))
theorem midCapPass476 : midCapTree476.check midCapBox476=true := by
  decide +kernel
theorem midCapCert476 : midCapBox476.Certified :=
  outward_mid_tree_sound midCapTree476 midCapPass476

def midCapBox479 : OutwardMidBox := ⟨0,16,208,232,196,244⟩
def midCapTree479 : OutwardMidTree := (.splitT 220 (.splitP 8 (.splitQ 220 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 220 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 8 (.splitQ 220 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 220 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf))))
theorem midCapPass479 : midCapTree479.check midCapBox479=true := by
  decide +kernel
theorem midCapCert479 : midCapBox479.Certified :=
  outward_mid_tree_sound midCapTree479 midCapPass479

def midCapBox480 : OutwardMidBox := ⟨0,16,232,256,196,244⟩
def midCapTree480 : OutwardMidTree := (.splitT 220 (.splitP 8 (.splitT 208 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitT 208 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf))) (.splitP 8 (.splitQ 244 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 244 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf))))
theorem midCapPass480 : midCapTree480.check midCapBox480=true := by
  decide +kernel
theorem midCapCert480 : midCapBox480.Certified :=
  outward_mid_tree_sound midCapTree480 midCapPass480

def midCapBox481 : OutwardMidBox := ⟨16,32,208,256,196,244⟩
def midCapTree481 : OutwardMidTree := (.splitQ 232 (.splitT 220 (.splitP 24 (.splitQ 220 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 220 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 24 (.splitQ 220 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 220 .leaf .leaf))) (.splitT 220 (.splitP 24 (.splitT 208 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitQ 244 .leaf .leaf)) (.splitP 24 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf))))
theorem midCapPass481 : midCapTree481.check midCapBox481=true := by
  decide +kernel
theorem midCapCert481 : midCapBox481.Certified :=
  outward_mid_tree_sound midCapTree481 midCapPass481

end SharpKL
