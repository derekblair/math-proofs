import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox487 : OutwardMidBox := ⟨0,16,160,184,244,296⟩
def midCapTree487 : OutwardMidTree := (.splitT 264 (.splitQ 172 (.splitP 8 (.splitT 252 .leaf .leaf) (.splitP 12 .leaf .leaf)) (.splitP 8 (.splitT 252 .leaf .leaf) (.splitP 12 .leaf .leaf))) (.splitQ 172 (.splitP 8 (.splitT 280 (.splitQ 164 .leaf .leaf) .leaf) (.splitT 280 .leaf .leaf)) (.splitP 8 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))))
theorem midCapPass487 : midCapTree487.check midCapBox487=true := by
  decide +kernel
theorem midCapCert487 : midCapBox487.Certified :=
  outward_mid_tree_sound midCapTree487 midCapPass487

def midCapBox488 : OutwardMidBox := ⟨16,32,160,184,244,296⟩
def midCapTree488 : OutwardMidTree := (.splitP 24 (.splitQ 172 (.splitT 264 .leaf (.splitT 280 .leaf .leaf)) (.splitT 264 .leaf (.splitT 280 .leaf .leaf))) (.splitQ 172 (.splitT 264 .leaf (.splitT 280 .leaf .leaf)) (.splitT 264 .leaf .leaf)))
theorem midCapPass488 : midCapTree488.check midCapBox488=true := by
  decide +kernel
theorem midCapCert488 : midCapBox488.Certified :=
  outward_mid_tree_sound midCapTree488 midCapPass488

def midCapBox489 : OutwardMidBox := ⟨0,32,184,208,244,296⟩
def midCapTree489 : OutwardMidTree := (.splitP 16 (.splitT 264 (.splitP 8 (.splitQ 196 (.splitT 252 .leaf .leaf) (.splitT 252 .leaf .leaf)) (.splitQ 196 .leaf .leaf)) (.splitQ 196 (.splitP 8 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf)) (.splitP 8 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf)))) (.splitP 24 (.splitT 264 (.splitQ 196 .leaf .leaf) (.splitQ 196 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))) (.splitQ 196 (.splitT 264 .leaf .leaf) (.splitT 264 .leaf .leaf))))
theorem midCapPass489 : midCapTree489.check midCapBox489=true := by
  decide +kernel
theorem midCapCert489 : midCapBox489.Certified :=
  outward_mid_tree_sound midCapTree489 midCapPass489

def midCapBox491 : OutwardMidBox := ⟨0,32,160,184,296,360⟩
def midCapTree491 : OutwardMidTree := (.splitP 16 (.splitT 328 (.splitQ 172 (.splitP 8 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf)) (.splitP 8 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf))) (.splitQ 172 (.splitP 8 (.splitT 344 .leaf .leaf) .leaf) (.splitP 8 (.splitT 344 .leaf .leaf) .leaf))) (.splitQ 172 (.splitP 24 (.splitT 328 .leaf .leaf) (.splitT 328 .leaf .leaf)) (.splitP 24 (.splitT 328 .leaf .leaf) (.splitT 328 .leaf .leaf))))
theorem midCapPass491 : midCapTree491.check midCapBox491=true := by
  decide +kernel
theorem midCapCert491 : midCapBox491.Certified :=
  outward_mid_tree_sound midCapTree491 midCapPass491

def midCapBox492 : OutwardMidBox := ⟨0,32,184,208,296,360⟩
def midCapTree492 : OutwardMidTree := (.splitP 16 (.splitT 328 (.splitQ 196 (.splitP 8 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf)) (.splitP 8 (.splitT 312 .leaf .leaf) .leaf)) (.splitQ 196 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 328 (.splitQ 196 .leaf .leaf) (.splitQ 196 .leaf .leaf)) (.splitQ 196 (.splitT 328 .leaf .leaf) (.splitT 328 .leaf .leaf))))
theorem midCapPass492 : midCapTree492.check midCapBox492=true := by
  decide +kernel
theorem midCapCert492 : midCapBox492.Certified :=
  outward_mid_tree_sound midCapTree492 midCapPass492

def midCapBox495 : OutwardMidBox := ⟨0,16,160,184,360,488⟩
def midCapTree495 : OutwardMidTree := (.splitT 424 (.splitQ 172 (.splitP 8 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitP 8 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf))) (.splitQ 172 (.splitP 8 (.splitT 456 .leaf .leaf) (.splitT 456 .leaf .leaf)) (.splitP 8 (.splitT 456 .leaf .leaf) (.splitT 456 .leaf .leaf))))
theorem midCapPass495 : midCapTree495.check midCapBox495=true := by
  decide +kernel
theorem midCapCert495 : midCapBox495.Certified :=
  outward_mid_tree_sound midCapTree495 midCapPass495

def midCapBox496 : OutwardMidBox := ⟨16,32,160,184,360,488⟩
def midCapTree496 : OutwardMidTree := (.splitT 424 (.splitQ 172 (.splitP 24 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitP 24 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf))) (.splitQ 172 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)))
theorem midCapPass496 : midCapTree496.check midCapBox496=true := by
  decide +kernel
theorem midCapCert496 : midCapBox496.Certified :=
  outward_mid_tree_sound midCapTree496 midCapPass496

def midCapBox498 : OutwardMidBox := ⟨0,16,184,208,360,488⟩
def midCapTree498 : OutwardMidTree := (.splitT 424 (.splitQ 196 (.splitP 8 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitT 392 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 196 (.splitP 8 (.splitT 456 .leaf .leaf) .leaf) (.splitP 8 .leaf .leaf)))
theorem midCapPass498 : midCapTree498.check midCapBox498=true := by
  decide +kernel
theorem midCapCert498 : midCapBox498.Certified :=
  outward_mid_tree_sound midCapTree498 midCapPass498

def midCapBox499 : OutwardMidBox := ⟨16,32,184,208,360,488⟩
def midCapTree499 : OutwardMidTree := (.splitT 424 (.splitP 24 (.splitQ 196 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitQ 196 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf))) (.splitQ 196 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)))
theorem midCapPass499 : midCapTree499.check midCapBox499=true := by
  decide +kernel
theorem midCapCert499 : midCapBox499.Certified :=
  outward_mid_tree_sound midCapTree499 midCapPass499

def midCapBox504 : OutwardMidBox := ⟨0,16,208,232,244,296⟩
def midCapTree504 : OutwardMidTree := (.splitT 264 (.splitP 8 (.splitQ 220 (.splitT 252 .leaf .leaf) (.splitT 252 .leaf .leaf)) (.splitQ 220 .leaf .leaf)) (.splitP 8 (.splitQ 220 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf)) (.splitQ 220 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))))
theorem midCapPass504 : midCapTree504.check midCapBox504=true := by
  decide +kernel
theorem midCapCert504 : midCapBox504.Certified :=
  outward_mid_tree_sound midCapTree504 midCapPass504

def midCapBox505 : OutwardMidBox := ⟨0,16,232,256,244,296⟩
def midCapTree505 : OutwardMidTree := (.splitT 264 (.splitP 8 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitP 8 (.splitQ 244 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf)) (.splitQ 244 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))))
theorem midCapPass505 : midCapTree505.check midCapBox505=true := by
  decide +kernel
theorem midCapCert505 : midCapBox505.Certified :=
  outward_mid_tree_sound midCapTree505 midCapPass505

def midCapBox506 : OutwardMidBox := ⟨16,32,208,256,244,296⟩
def midCapTree506 : OutwardMidTree := (.splitQ 232 (.splitP 24 (.splitT 264 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf)) (.splitT 264 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf))) (.splitP 24 (.splitT 264 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitT 264 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf))))
theorem midCapPass506 : midCapTree506.check midCapBox506=true := by
  decide +kernel
theorem midCapCert506 : midCapBox506.Certified :=
  outward_mid_tree_sound midCapTree506 midCapPass506

def midCapBox508 : OutwardMidBox := ⟨0,16,208,256,296,360⟩
def midCapTree508 : OutwardMidTree := (.splitQ 232 (.splitT 328 (.splitP 8 (.splitQ 220 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf)) (.splitQ 220 .leaf .leaf)) (.splitP 8 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf))) (.splitT 328 (.splitP 8 (.splitQ 244 (.splitT 312 .leaf .leaf) .leaf) (.splitQ 244 .leaf .leaf)) (.splitP 8 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf))))
theorem midCapPass508 : midCapTree508.check midCapBox508=true := by
  decide +kernel
theorem midCapCert508 : midCapBox508.Certified :=
  outward_mid_tree_sound midCapTree508 midCapPass508

def midCapBox509 : OutwardMidBox := ⟨16,32,208,256,296,360⟩
def midCapTree509 : OutwardMidTree := (.splitQ 232 (.splitP 24 (.splitT 328 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf)) (.splitT 328 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf))) (.splitP 24 (.splitT 328 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitT 328 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf))))
theorem midCapPass509 : midCapTree509.check midCapBox509=true := by
  decide +kernel
theorem midCapCert509 : midCapBox509.Certified :=
  outward_mid_tree_sound midCapTree509 midCapPass509

def midCapBox511 : OutwardMidBox := ⟨0,16,208,256,360,488⟩
def midCapTree511 : OutwardMidTree := (.splitQ 232 (.splitT 424 (.splitP 8 (.splitT 392 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf)) (.splitQ 220 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf))) (.splitQ 220 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 424 (.splitP 8 (.splitT 392 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitT 392 (.splitQ 244 .leaf .leaf) .leaf)) (.splitP 8 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf))))
theorem midCapPass511 : midCapTree511.check midCapBox511=true := by
  decide +kernel
theorem midCapCert511 : midCapBox511.Certified :=
  outward_mid_tree_sound midCapTree511 midCapPass511

def midCapBox512 : OutwardMidBox := ⟨16,32,208,256,360,488⟩
def midCapTree512 : OutwardMidTree := (.splitQ 232 (.splitT 424 (.splitP 24 (.splitQ 220 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitQ 220 .leaf .leaf)) (.splitP 24 (.splitQ 220 .leaf .leaf) (.splitQ 220 .leaf .leaf))) (.splitT 424 (.splitP 24 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitP 24 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf))))
theorem midCapPass512 : midCapTree512.check midCapBox512=true := by
  decide +kernel
theorem midCapCert512 : midCapBox512.Certified :=
  outward_mid_tree_sound midCapTree512 midCapPass512

end SharpKL
