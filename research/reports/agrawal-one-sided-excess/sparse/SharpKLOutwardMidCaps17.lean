import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox549 : OutwardMidBox := ⟨0,32,160,184,488,624⟩
def midCapTree549 : OutwardMidTree := (.splitP 16 (.splitQ 172 (.splitT 544 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 544 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 172 (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf)) (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))))
theorem midCapPass549 : midCapTree549.check midCapBox549=true := by
  decide +kernel
theorem midCapCert549 : midCapBox549.Certified :=
  outward_mid_tree_sound midCapTree549 midCapPass549

def midCapBox550 : OutwardMidBox := ⟨0,32,160,184,624,800⟩
def midCapTree550 : OutwardMidTree := (.splitP 16 (.splitQ 172 (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 172 (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf)) (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf))))
theorem midCapPass550 : midCapTree550.check midCapBox550=true := by
  decide +kernel
theorem midCapCert550 : midCapBox550.Certified :=
  outward_mid_tree_sound midCapTree550 midCapPass550

def midCapBox552 : OutwardMidBox := ⟨0,32,184,208,488,624⟩
def midCapTree552 : OutwardMidTree := (.splitP 16 (.splitT 544 (.splitQ 196 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 196 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 196 (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf)) (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))))
theorem midCapPass552 : midCapTree552.check midCapBox552=true := by
  decide +kernel
theorem midCapCert552 : midCapBox552.Certified :=
  outward_mid_tree_sound midCapTree552 midCapPass552

def midCapBox553 : OutwardMidBox := ⟨0,32,184,208,624,800⟩
def midCapTree553 : OutwardMidTree := (.splitP 16 (.splitQ 196 (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 196 (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf)) (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf))))
theorem midCapPass553 : midCapTree553.check midCapBox553=true := by
  decide +kernel
theorem midCapCert553 : midCapBox553.Certified :=
  outward_mid_tree_sound midCapTree553 midCapPass553

def midCapBox556 : OutwardMidBox := ⟨0,16,160,184,800,1248⟩
def midCapTree556 : OutwardMidTree := (.splitT 1056 (.splitQ 172 (.splitT 912 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 164 .leaf .leaf))) (.splitT 912 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 172 (.splitP 8 (.splitT 1152 .leaf .leaf) (.splitQ 164 .leaf .leaf)) (.splitP 8 (.splitT 1152 .leaf .leaf) (.splitT 1152 .leaf .leaf))))
theorem midCapPass556 : midCapTree556.check midCapBox556=true := by
  decide +kernel
theorem midCapCert556 : midCapBox556.Certified :=
  outward_mid_tree_sound midCapTree556 midCapPass556

def midCapBox557 : OutwardMidBox := ⟨16,32,160,184,800,1248⟩
def midCapTree557 : OutwardMidTree := (.splitQ 172 (.splitT 1056 (.splitP 24 (.splitT 912 .leaf (.splitQ 164 .leaf .leaf)) (.splitT 912 (.splitQ 164 .leaf .leaf) (.splitQ 164 .leaf .leaf))) (.splitP 24 (.splitQ 164 .leaf .leaf) (.splitQ 164 .leaf .leaf))) (.splitT 1056 (.splitP 24 (.splitT 912 .leaf (.splitQ 176 .leaf .leaf)) (.splitT 912 .leaf (.splitQ 176 .leaf .leaf))) (.splitP 24 (.splitQ 176 .leaf .leaf) (.splitQ 176 .leaf .leaf))))
theorem midCapPass557 : midCapTree557.check midCapBox557=true := by
  decide +kernel
theorem midCapCert557 : midCapBox557.Certified :=
  outward_mid_tree_sound midCapTree557 midCapPass557

def midCapBox559 : OutwardMidBox := ⟨0,16,184,208,800,1248⟩
def midCapTree559 : OutwardMidTree := (.splitT 1056 (.splitQ 196 (.splitT 912 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 912 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 196 (.splitP 8 .leaf (.splitT 1152 .leaf .leaf)) (.splitP 8 .leaf .leaf)))
theorem midCapPass559 : midCapTree559.check midCapBox559=true := by
  decide +kernel
theorem midCapCert559 : midCapBox559.Certified :=
  outward_mid_tree_sound midCapTree559 midCapPass559

def midCapBox560 : OutwardMidBox := ⟨16,32,184,208,800,1248⟩
def midCapTree560 : OutwardMidTree := (.splitT 1056 (.splitQ 196 (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf (.splitQ 188 .leaf .leaf))) (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf .leaf))) (.splitQ 196 (.splitP 24 (.splitQ 188 .leaf .leaf) (.splitQ 188 .leaf .leaf)) (.splitP 24 (.splitT 1152 .leaf .leaf) (.splitQ 200 .leaf .leaf))))
theorem midCapPass560 : midCapTree560.check midCapBox560=true := by
  decide +kernel
theorem midCapCert560 : midCapBox560.Certified :=
  outward_mid_tree_sound midCapTree560 midCapPass560

def midCapBox564 : OutwardMidBox := ⟨0,32,208,232,488,624⟩
def midCapTree564 : OutwardMidTree := (.splitP 16 (.splitT 544 (.splitQ 220 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 220 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 220 (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf)) (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))))
theorem midCapPass564 : midCapTree564.check midCapBox564=true := by
  decide +kernel
theorem midCapCert564 : midCapBox564.Certified :=
  outward_mid_tree_sound midCapTree564 midCapPass564

def midCapBox565 : OutwardMidBox := ⟨0,32,232,256,488,624⟩
def midCapTree565 : OutwardMidTree := (.splitP 16 (.splitT 544 (.splitP 8 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitQ 244 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 544 (.splitQ 244 .leaf .leaf) (.splitQ 244 .leaf .leaf)) (.splitQ 244 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))))
theorem midCapPass565 : midCapTree565.check midCapBox565=true := by
  decide +kernel
theorem midCapCert565 : midCapBox565.Certified :=
  outward_mid_tree_sound midCapTree565 midCapPass565

def midCapBox567 : OutwardMidBox := ⟨0,32,208,232,624,800⟩
def midCapTree567 : OutwardMidTree := (.splitP 16 (.splitT 704 (.splitQ 220 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 220 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 220 (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf)) (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf))))
theorem midCapPass567 : midCapTree567.check midCapBox567=true := by
  decide +kernel
theorem midCapCert567 : midCapBox567.Certified :=
  outward_mid_tree_sound midCapTree567 midCapPass567

def midCapBox568 : OutwardMidBox := ⟨0,32,232,256,624,800⟩
def midCapTree568 : OutwardMidTree := (.splitP 16 (.splitT 704 (.splitQ 244 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 244 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 244 (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf)) (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf))))
theorem midCapPass568 : midCapTree568.check midCapBox568=true := by
  decide +kernel
theorem midCapCert568 : midCapBox568.Certified :=
  outward_mid_tree_sound midCapTree568 midCapPass568

def midCapBox571 : OutwardMidBox := ⟨0,16,208,232,800,1248⟩
def midCapTree571 : OutwardMidTree := (.splitT 960 (.splitQ 220 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 220 (.splitT 1056 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1056 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))))
theorem midCapPass571 : midCapTree571.check midCapBox571=true := by
  decide +kernel
theorem midCapCert571 : midCapBox571.Certified :=
  outward_mid_tree_sound midCapTree571 midCapPass571

def midCapBox572 : OutwardMidBox := ⟨16,32,208,232,800,1248⟩
def midCapTree572 : OutwardMidTree := (.splitT 1056 (.splitQ 220 (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf .leaf)) (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf .leaf))) (.splitQ 220 (.splitP 24 .leaf (.splitQ 212 .leaf .leaf)) (.splitP 24 .leaf (.splitT 1152 .leaf .leaf))))
theorem midCapPass572 : midCapTree572.check midCapBox572=true := by
  decide +kernel
theorem midCapCert572 : midCapBox572.Certified :=
  outward_mid_tree_sound midCapTree572 midCapPass572

def midCapBox573 : OutwardMidBox := ⟨0,32,232,256,800,1248⟩
def midCapTree573 : OutwardMidTree := (.splitP 16 (.splitT 960 (.splitQ 244 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 244 (.splitT 1056 .leaf (.splitP 8 .leaf .leaf)) (.splitT 1056 .leaf (.splitP 8 .leaf .leaf)))) (.splitT 1056 (.splitQ 244 (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf .leaf)) (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf .leaf))) (.splitQ 244 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass573 : midCapTree573.check midCapBox573=true := by
  decide +kernel
theorem midCapCert573 : midCapBox573.Certified :=
  outward_mid_tree_sound midCapTree573 midCapPass573

def midCapBox580 : OutwardMidBox := ⟨0,16,96,108,1248,1696⟩
def midCapTree580 : OutwardMidTree := (.splitQ 102 (.splitT 1472 (.splitP 8 .leaf (.splitQ 98 .leaf .leaf)) (.splitP 8 .leaf .leaf)) (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))
theorem midCapPass580 : midCapTree580.check midCapBox580=true := by
  decide +kernel
theorem midCapCert580 : midCapBox580.Certified :=
  outward_mid_tree_sound midCapTree580 midCapPass580

end SharpKL
