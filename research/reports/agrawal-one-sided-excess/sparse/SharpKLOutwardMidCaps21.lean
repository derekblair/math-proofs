import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox673 : OutwardMidBox := ⟨0,32,232,256,1696,2240⟩
def midCapTree673 : OutwardMidTree := (.splitP 16 (.splitQ 244 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 244 (.splitP 24 (.splitT 1920 .leaf (.splitQ 236 .leaf .leaf)) (.splitT 1920 (.splitQ 236 .leaf .leaf) (.splitQ 236 .leaf .leaf))) (.splitP 24 (.splitT 1920 .leaf (.splitQ 248 .leaf .leaf)) (.splitT 1920 .leaf (.splitQ 248 .leaf .leaf)))))
theorem midCapPass673 : midCapTree673.check midCapBox673=true := by
  decide +kernel
theorem midCapCert673 : midCapBox673.Certified :=
  outward_mid_tree_sound midCapTree673 midCapPass673

def midCapBox677 : OutwardMidBox := ⟨0,32,208,220,2240,3136⟩
def midCapTree677 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 212 .leaf .leaf) (.splitQ 212 .leaf .leaf)) (.splitP 8 (.splitQ 212 .leaf .leaf) (.splitQ 212 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 212 .leaf .leaf) (.splitQ 212 .leaf (.splitQ 216 .leaf .leaf))) (.splitP 24 (.splitQ 212 .leaf .leaf) (.splitQ 212 .leaf (.splitQ 216 .leaf .leaf)))))
theorem midCapPass677 : midCapTree677.check midCapBox677=true := by
  decide +kernel
theorem midCapCert677 : midCapBox677.Certified :=
  outward_mid_tree_sound midCapTree677 midCapPass677

def midCapBox678 : OutwardMidBox := ⟨0,32,220,232,2240,3136⟩
def midCapTree678 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 224 .leaf .leaf) (.splitQ 224 .leaf .leaf)) (.splitP 8 (.splitQ 224 .leaf .leaf) (.splitQ 224 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 224 .leaf .leaf) (.splitQ 224 .leaf (.splitQ 228 .leaf .leaf))) (.splitP 24 (.splitQ 224 .leaf .leaf) (.splitQ 224 .leaf (.splitQ 228 .leaf .leaf)))))
theorem midCapPass678 : midCapTree678.check midCapBox678=true := by
  decide +kernel
theorem midCapCert678 : midCapBox678.Certified :=
  outward_mid_tree_sound midCapTree678 midCapPass678

def midCapBox680 : OutwardMidBox := ⟨0,32,208,220,3136,4096⟩
def midCapTree680 : OutwardMidTree := (.splitP 16 (.splitT 3584 (.splitQ 212 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 212 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 212 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 212 (.splitT 3584 .leaf .leaf) (.splitQ 216 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass680 : midCapTree680.check midCapBox680=true := by
  decide +kernel
theorem midCapCert680 : midCapBox680.Certified :=
  outward_mid_tree_sound midCapTree680 midCapPass680

def midCapBox681 : OutwardMidBox := ⟨0,32,220,232,3136,4096⟩
def midCapTree681 : OutwardMidTree := (.splitP 16 (.splitT 3584 (.splitP 8 (.splitQ 224 .leaf .leaf) (.splitQ 224 .leaf .leaf)) (.splitQ 224 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 224 .leaf (.splitT 3584 .leaf .leaf)) (.splitQ 224 (.splitT 3584 .leaf .leaf) (.splitT 3584 (.splitQ 228 .leaf .leaf) (.splitQ 228 .leaf .leaf)))))
theorem midCapPass681 : midCapTree681.check midCapBox681=true := by
  decide +kernel
theorem midCapCert681 : midCapBox681.Certified :=
  outward_mid_tree_sound midCapTree681 midCapPass681

def midCapBox684 : OutwardMidBox := ⟨0,32,232,244,2240,3136⟩
def midCapTree684 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 236 .leaf .leaf) (.splitQ 236 .leaf .leaf)) (.splitP 8 (.splitQ 236 .leaf .leaf) (.splitQ 236 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 236 .leaf .leaf) (.splitQ 236 .leaf (.splitQ 240 .leaf .leaf))) (.splitP 24 (.splitQ 236 .leaf .leaf) (.splitQ 236 .leaf .leaf))))
theorem midCapPass684 : midCapTree684.check midCapBox684=true := by
  decide +kernel
theorem midCapCert684 : midCapBox684.Certified :=
  outward_mid_tree_sound midCapTree684 midCapPass684

def midCapBox685 : OutwardMidBox := ⟨0,32,244,256,2240,3136⟩
def midCapTree685 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitT 2432 .leaf .leaf) (.splitQ 248 .leaf .leaf)) (.splitP 8 .leaf (.splitQ 248 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 248 .leaf .leaf) (.splitQ 248 .leaf .leaf)) (.splitP 24 (.splitQ 248 .leaf .leaf) (.splitQ 248 .leaf .leaf))))
theorem midCapPass685 : midCapTree685.check midCapBox685=true := by
  decide +kernel
theorem midCapCert685 : midCapBox685.Certified :=
  outward_mid_tree_sound midCapTree685 midCapPass685

def midCapBox687 : OutwardMidBox := ⟨0,32,232,244,3136,4096⟩
def midCapTree687 : OutwardMidTree := (.splitP 16 (.splitT 3584 (.splitP 8 .leaf (.splitQ 236 .leaf .leaf)) (.splitP 8 (.splitQ 236 .leaf .leaf) (.splitQ 236 .leaf .leaf))) (.splitP 24 (.splitT 3584 (.splitQ 236 .leaf .leaf) (.splitQ 236 .leaf .leaf)) (.splitQ 236 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf (.splitQ 240 .leaf .leaf)))))
theorem midCapPass687 : midCapTree687.check midCapBox687=true := by
  decide +kernel
theorem midCapCert687 : midCapBox687.Certified :=
  outward_mid_tree_sound midCapTree687 midCapPass687

def midCapBox688 : OutwardMidBox := ⟨0,32,244,256,3136,4096⟩
def midCapTree688 : OutwardMidTree := (.splitP 16 (.splitT 3584 (.splitP 8 .leaf (.splitQ 248 .leaf .leaf)) (.splitP 8 (.splitQ 248 .leaf .leaf) (.splitQ 248 .leaf .leaf))) (.splitP 24 (.splitT 3584 (.splitQ 248 .leaf .leaf) (.splitQ 248 .leaf .leaf)) (.splitQ 248 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf))))
theorem midCapPass688 : midCapTree688.check midCapBox688=true := by
  decide +kernel
theorem midCapCert688 : midCapBox688.Certified :=
  outward_mid_tree_sound midCapTree688 midCapPass688

end SharpKL
