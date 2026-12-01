import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox422 : OutwardMidBox := ⟨0,16,96,120,296,360⟩
def midCapTree422 : OutwardMidTree := (.splitQ 108 (.splitT 328 (.splitP 8 (.splitQ 102 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf)) (.splitQ 102 (.splitT 312 .leaf .leaf) .leaf)) (.splitQ 102 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 328 (.splitP 8 (.splitQ 114 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf)) (.splitQ 114 .leaf .leaf)) (.splitP 8 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))))
theorem midCapPass422 : midCapTree422.check midCapBox422=true := by
  decide +kernel
theorem midCapCert422 : midCapBox422.Certified :=
  outward_mid_tree_sound midCapTree422 midCapPass422

def midCapBox423 : OutwardMidBox := ⟨16,32,96,120,296,360⟩
def midCapTree423 : OutwardMidTree := (.splitQ 108 (.splitP 24 (.splitT 328 (.splitQ 102 .leaf .leaf) (.splitQ 102 .leaf .leaf)) (.splitQ 102 (.splitT 328 .leaf .leaf) (.splitT 328 .leaf .leaf))) (.splitP 24 (.splitT 328 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf)) (.splitT 328 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))))
theorem midCapPass423 : midCapTree423.check midCapBox423=true := by
  decide +kernel
theorem midCapCert423 : midCapBox423.Certified :=
  outward_mid_tree_sound midCapTree423 midCapPass423

def midCapBox425 : OutwardMidBox := ⟨0,32,96,108,360,488⟩
def midCapTree425 : OutwardMidTree := (.splitP 16 (.splitT 424 (.splitQ 102 (.splitT 392 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 392 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 102 (.splitP 8 (.splitT 456 .leaf .leaf) .leaf) (.splitP 8 .leaf .leaf))) (.splitT 424 (.splitP 24 (.splitQ 102 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitQ 102 (.splitT 392 .leaf .leaf) .leaf)) (.splitQ 102 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass425 : midCapTree425.check midCapBox425=true := by
  decide +kernel
theorem midCapCert425 : midCapBox425.Certified :=
  outward_mid_tree_sound midCapTree425 midCapPass425

def midCapBox426 : OutwardMidBox := ⟨0,32,108,120,360,488⟩
def midCapTree426 : OutwardMidTree := (.splitP 16 (.splitT 424 (.splitP 8 (.splitT 392 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf)) (.splitQ 114 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf))) (.splitP 8 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))) (.splitT 424 (.splitP 24 (.splitQ 114 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitQ 114 .leaf .leaf)) (.splitP 24 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))))
theorem midCapPass426 : midCapTree426.check midCapBox426=true := by
  decide +kernel
theorem midCapCert426 : midCapBox426.Certified :=
  outward_mid_tree_sound midCapTree426 midCapPass426

def midCapBox431 : OutwardMidBox := ⟨0,16,120,136,244,296⟩
def midCapTree431 : OutwardMidTree := (.splitT 264 (.splitQ 128 (.splitP 8 (.splitT 252 .leaf .leaf) (.splitQ 124 .leaf .leaf)) (.splitP 8 (.splitT 252 .leaf .leaf) .leaf)) (.splitQ 128 (.splitP 8 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf)) (.splitP 8 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))))
theorem midCapPass431 : midCapTree431.check midCapBox431=true := by
  decide +kernel
theorem midCapCert431 : midCapBox431.Certified :=
  outward_mid_tree_sound midCapTree431 midCapPass431

def midCapBox432 : OutwardMidBox := ⟨16,32,120,136,244,296⟩
def midCapTree432 : OutwardMidTree := (.splitP 24 (.splitT 264 (.splitQ 128 .leaf .leaf) (.splitQ 128 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))) (.splitQ 128 (.splitT 264 .leaf .leaf) (.splitT 264 .leaf .leaf)))
theorem midCapPass432 : midCapTree432.check midCapBox432=true := by
  decide +kernel
theorem midCapCert432 : midCapBox432.Certified :=
  outward_mid_tree_sound midCapTree432 midCapPass432

def midCapBox433 : OutwardMidBox := ⟨0,32,120,136,296,360⟩
def midCapTree433 : OutwardMidTree := (.splitP 16 (.splitT 328 (.splitQ 128 (.splitP 8 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf)) (.splitP 8 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf))) (.splitQ 128 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 328 (.splitQ 128 .leaf .leaf) (.splitQ 128 .leaf .leaf)) (.splitQ 128 (.splitT 328 .leaf .leaf) (.splitT 328 .leaf .leaf))))
theorem midCapPass433 : midCapTree433.check midCapBox433=true := by
  decide +kernel
theorem midCapCert433 : midCapBox433.Certified :=
  outward_mid_tree_sound midCapTree433 midCapPass433

def midCapBox436 : OutwardMidBox := ⟨0,16,136,160,244,296⟩
def midCapTree436 : OutwardMidTree := (.splitQ 148 (.splitT 264 (.splitP 8 (.splitQ 140 .leaf (.splitT 252 .leaf .leaf)) (.splitQ 140 .leaf .leaf)) (.splitP 8 (.splitT 280 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf)) (.splitT 280 (.splitQ 140 .leaf .leaf) .leaf))) (.splitT 264 (.splitP 8 (.splitT 252 .leaf .leaf) (.splitP 12 .leaf .leaf)) (.splitP 8 (.splitT 280 (.splitQ 152 .leaf .leaf) .leaf) (.splitT 280 .leaf .leaf))))
theorem midCapPass436 : midCapTree436.check midCapBox436=true := by
  decide +kernel
theorem midCapCert436 : midCapBox436.Certified :=
  outward_mid_tree_sound midCapTree436 midCapPass436

def midCapBox437 : OutwardMidBox := ⟨16,32,136,160,244,296⟩
def midCapTree437 : OutwardMidTree := (.splitQ 148 (.splitP 24 (.splitT 264 (.splitQ 140 .leaf .leaf) (.splitT 280 .leaf .leaf)) (.splitT 264 .leaf (.splitT 280 .leaf .leaf))) (.splitP 24 (.splitT 264 (.splitP 20 .leaf .leaf) (.splitT 280 .leaf .leaf)) (.splitT 264 .leaf (.splitT 280 .leaf .leaf))))
theorem midCapPass437 : midCapTree437.check midCapBox437=true := by
  decide +kernel
theorem midCapCert437 : midCapBox437.Certified :=
  outward_mid_tree_sound midCapTree437 midCapPass437

def midCapBox439 : OutwardMidBox := ⟨0,16,136,160,296,360⟩
def midCapTree439 : OutwardMidTree := (.splitQ 148 (.splitT 328 (.splitP 8 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf)) (.splitP 8 (.splitT 344 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitT 328 (.splitP 8 (.splitT 312 .leaf .leaf) (.splitT 312 .leaf .leaf)) (.splitP 8 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf))))
theorem midCapPass439 : midCapTree439.check midCapBox439=true := by
  decide +kernel
theorem midCapCert439 : midCapBox439.Certified :=
  outward_mid_tree_sound midCapTree439 midCapPass439

def midCapBox440 : OutwardMidBox := ⟨16,32,136,160,296,360⟩
def midCapTree440 : OutwardMidTree := (.splitQ 148 (.splitP 24 (.splitT 328 (.splitT 312 .leaf .leaf) .leaf) (.splitT 328 (.splitP 28 .leaf .leaf) .leaf)) (.splitP 24 (.splitT 328 (.splitT 312 .leaf .leaf) .leaf) (.splitT 328 .leaf .leaf)))
theorem midCapPass440 : midCapTree440.check midCapBox440=true := by
  decide +kernel
theorem midCapCert440 : midCapBox440.Certified :=
  outward_mid_tree_sound midCapTree440 midCapPass440

def midCapBox443 : OutwardMidBox := ⟨0,16,120,136,360,488⟩
def midCapTree443 : OutwardMidTree := (.splitT 424 (.splitQ 128 (.splitP 8 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitT 392 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 128 (.splitP 8 (.splitT 456 .leaf .leaf) .leaf) (.splitP 8 (.splitT 456 .leaf .leaf) .leaf)))
theorem midCapPass443 : midCapTree443.check midCapBox443=true := by
  decide +kernel
theorem midCapCert443 : midCapBox443.Certified :=
  outward_mid_tree_sound midCapTree443 midCapPass443

def midCapBox444 : OutwardMidBox := ⟨16,32,120,136,360,488⟩
def midCapTree444 : OutwardMidTree := (.splitT 424 (.splitP 24 (.splitQ 128 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitQ 128 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf))) (.splitQ 128 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)))
theorem midCapPass444 : midCapTree444.check midCapBox444=true := by
  decide +kernel
theorem midCapCert444 : midCapBox444.Certified :=
  outward_mid_tree_sound midCapTree444 midCapPass444

def midCapBox446 : OutwardMidBox := ⟨0,16,136,160,360,488⟩
def midCapTree446 : OutwardMidTree := (.splitT 424 (.splitQ 148 (.splitP 8 (.splitT 392 (.splitQ 140 .leaf .leaf) .leaf) (.splitT 392 .leaf .leaf)) (.splitP 8 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf))) (.splitQ 148 (.splitP 8 (.splitT 456 .leaf .leaf) (.splitT 456 .leaf .leaf)) (.splitP 8 (.splitT 456 .leaf .leaf) (.splitT 456 .leaf .leaf))))
theorem midCapPass446 : midCapTree446.check midCapBox446=true := by
  decide +kernel
theorem midCapCert446 : midCapBox446.Certified :=
  outward_mid_tree_sound midCapTree446 midCapPass446

def midCapBox447 : OutwardMidBox := ⟨16,32,136,160,360,488⟩
def midCapTree447 : OutwardMidTree := (.splitQ 148 (.splitT 424 (.splitP 24 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitP 24 (.splitT 456 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitT 424 (.splitP 24 (.splitT 392 .leaf .leaf) (.splitT 392 .leaf .leaf)) (.splitP 24 (.splitT 456 .leaf .leaf) (.splitT 456 .leaf .leaf))))
theorem midCapPass447 : midCapTree447.check midCapBox447=true := by
  decide +kernel
theorem midCapCert447 : midCapBox447.Certified :=
  outward_mid_tree_sound midCapTree447 midCapPass447

def midCapBox452 : OutwardMidBox := ⟨0,32,160,184,0,148⟩
def midCapTree452 : OutwardMidTree := (.splitT 48 .leaf (.splitT 61 .leaf (.splitT 118 (.splitT 72 .leaf (.splitQ 172 (.splitT 106 .leaf .leaf) (.splitT 106 .leaf .leaf))) (.splitP 24 (.splitT 136 (.splitQ 172 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf)) (.splitP 12 .leaf (.splitQ 172 .leaf .leaf))) (.splitT 136 (.splitQ 172 .leaf .leaf) (.splitQ 172 .leaf .leaf))))))
theorem midCapPass452 : midCapTree452.check midCapBox452=true := by
  decide +kernel
theorem midCapCert452 : midCapBox452.Certified :=
  outward_mid_tree_sound midCapTree452 midCapPass452

end SharpKL
