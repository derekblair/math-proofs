import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox611 : OutwardMidBox := ⟨0,32,128,136,1696,2240⟩
def midCapTree611 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitQ 132 .leaf .leaf) (.splitQ 132 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 132 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)) (.splitQ 132 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf))))
theorem midCapPass611 : midCapTree611.check midCapBox611=true := by
  decide +kernel
theorem midCapCert611 : midCapBox611.Certified :=
  outward_mid_tree_sound midCapTree611 midCapPass611

def midCapBox614 : OutwardMidBox := ⟨0,32,120,128,2240,3136⟩
def midCapTree614 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 124 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 124 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 124 (.splitT 2688 (.splitP 24 .leaf (.splitQ 122 .leaf .leaf)) (.splitP 24 .leaf .leaf)) (.splitT 2688 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass614 : midCapTree614.check midCapBox614=true := by
  decide +kernel
theorem midCapCert614 : midCapBox614.Certified :=
  outward_mid_tree_sound midCapTree614 midCapPass614

def midCapBox615 : OutwardMidBox := ⟨0,32,120,128,3136,4096⟩
def midCapTree615 : OutwardMidTree := (.splitP 16 (.splitQ 124 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 124 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf (.splitQ 122 .leaf .leaf))) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf))))
theorem midCapPass615 : midCapTree615.check midCapBox615=true := by
  decide +kernel
theorem midCapCert615 : midCapBox615.Certified :=
  outward_mid_tree_sound midCapTree615 midCapPass615

def midCapBox617 : OutwardMidBox := ⟨0,32,128,136,2240,3136⟩
def midCapTree617 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 132 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 132 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 2688 (.splitQ 132 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitQ 132 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass617 : midCapTree617.check midCapBox617=true := by
  decide +kernel
theorem midCapCert617 : midCapBox617.Certified :=
  outward_mid_tree_sound midCapTree617 midCapPass617

def midCapBox618 : OutwardMidBox := ⟨0,32,128,136,3136,4096⟩
def midCapTree618 : OutwardMidTree := (.splitP 16 (.splitQ 132 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 132 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf))))
theorem midCapPass618 : midCapTree618.check midCapBox618=true := by
  decide +kernel
theorem midCapCert618 : midCapBox618.Certified :=
  outward_mid_tree_sound midCapTree618 midCapPass618

def midCapBox622 : OutwardMidBox := ⟨0,32,136,148,1248,1696⟩
def midCapTree622 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitQ 140 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 140 .leaf (.splitP 8 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 140 .leaf (.splitQ 144 .leaf .leaf)) (.splitQ 140 .leaf (.splitQ 144 .leaf .leaf))) (.splitQ 140 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf (.splitQ 144 .leaf .leaf)))))
theorem midCapPass622 : midCapTree622.check midCapBox622=true := by
  decide +kernel
theorem midCapCert622 : midCapBox622.Certified :=
  outward_mid_tree_sound midCapTree622 midCapPass622

def midCapBox623 : OutwardMidBox := ⟨0,32,136,148,1696,2240⟩
def midCapTree623 : OutwardMidTree := (.splitP 16 (.splitQ 140 (.splitT 1920 .leaf (.splitP 8 .leaf .leaf)) (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitQ 144 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))) (.splitQ 140 (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)) (.splitP 24 (.splitT 1920 .leaf (.splitQ 144 .leaf .leaf)) (.splitQ 144 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)))))
theorem midCapPass623 : midCapTree623.check midCapBox623=true := by
  decide +kernel
theorem midCapCert623 : midCapBox623.Certified :=
  outward_mid_tree_sound midCapTree623 midCapPass623

def midCapBox625 : OutwardMidBox := ⟨0,32,148,160,1248,1696⟩
def midCapTree625 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf .leaf)) (.splitQ 152 .leaf (.splitP 8 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf (.splitQ 156 .leaf .leaf))) (.splitP 24 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf (.splitQ 156 .leaf .leaf)))))
theorem midCapPass625 : midCapTree625.check midCapBox625=true := by
  decide +kernel
theorem midCapCert625 : midCapBox625.Certified :=
  outward_mid_tree_sound midCapTree625 midCapPass625

def midCapBox626 : OutwardMidBox := ⟨0,32,148,160,1696,2240⟩
def midCapTree626 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitQ 152 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 152 .leaf (.splitP 8 .leaf .leaf))) (.splitQ 152 (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)) (.splitP 24 (.splitT 1920 .leaf (.splitQ 156 .leaf .leaf)) (.splitQ 156 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)))))
theorem midCapPass626 : midCapTree626.check midCapBox626=true := by
  decide +kernel
theorem midCapCert626 : midCapBox626.Certified :=
  outward_mid_tree_sound midCapTree626 midCapPass626

def midCapBox629 : OutwardMidBox := ⟨0,32,136,148,2240,3136⟩
def midCapTree629 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 140 (.splitP 8 .leaf .leaf) (.splitQ 144 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 140 (.splitP 8 .leaf .leaf) (.splitQ 144 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))) (.splitQ 140 (.splitT 2688 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitT 2688 (.splitQ 144 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitQ 144 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)))))
theorem midCapPass629 : midCapTree629.check midCapBox629=true := by
  decide +kernel
theorem midCapCert629 : midCapBox629.Certified :=
  outward_mid_tree_sound midCapTree629 midCapPass629

def midCapBox630 : OutwardMidBox := ⟨0,32,136,148,3136,4096⟩
def midCapTree630 : OutwardMidTree := (.splitP 16 (.splitQ 140 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 144 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))) (.splitQ 140 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 144 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass630 : midCapTree630.check midCapBox630=true := by
  decide +kernel
theorem midCapCert630 : midCapBox630.Certified :=
  outward_mid_tree_sound midCapTree630 midCapPass630

def midCapBox632 : OutwardMidBox := ⟨0,32,148,160,2240,3136⟩
def midCapTree632 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 152 (.splitP 8 .leaf .leaf) (.splitQ 156 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 152 (.splitP 8 .leaf .leaf) (.splitQ 156 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))) (.splitQ 152 (.splitT 2688 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitT 2688 (.splitP 24 (.splitQ 156 .leaf .leaf) (.splitQ 156 .leaf .leaf)) (.splitQ 156 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)))))
theorem midCapPass632 : midCapTree632.check midCapBox632=true := by
  decide +kernel
theorem midCapCert632 : midCapBox632.Certified :=
  outward_mid_tree_sound midCapTree632 midCapPass632

def midCapBox633 : OutwardMidBox := ⟨0,32,148,160,3136,4096⟩
def midCapTree633 : OutwardMidTree := (.splitP 16 (.splitQ 152 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 156 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 3584 .leaf (.splitP 8 .leaf .leaf)))) (.splitQ 152 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 156 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass633 : midCapTree633.check midCapBox633=true := by
  decide +kernel
theorem midCapCert633 : midCapBox633.Certified :=
  outward_mid_tree_sound midCapTree633 midCapPass633

def midCapBox639 : OutwardMidBox := ⟨0,32,160,172,1248,1696⟩
def midCapTree639 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 (.splitQ 164 .leaf .leaf) (.splitQ 164 .leaf .leaf)) (.splitP 8 (.splitQ 164 .leaf .leaf) (.splitQ 164 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 164 .leaf .leaf) (.splitQ 164 .leaf .leaf)) (.splitP 24 (.splitQ 164 .leaf .leaf) (.splitQ 164 .leaf .leaf))))
theorem midCapPass639 : midCapTree639.check midCapBox639=true := by
  decide +kernel
theorem midCapCert639 : midCapBox639.Certified :=
  outward_mid_tree_sound midCapTree639 midCapPass639

def midCapBox640 : OutwardMidBox := ⟨0,32,172,184,1248,1696⟩
def midCapTree640 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 (.splitQ 176 .leaf .leaf) (.splitQ 176 .leaf .leaf)) (.splitP 8 (.splitQ 176 .leaf .leaf) (.splitQ 176 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 176 .leaf .leaf) (.splitQ 176 .leaf .leaf)) (.splitP 24 (.splitQ 176 .leaf .leaf) (.splitQ 176 .leaf .leaf))))
theorem midCapPass640 : midCapTree640.check midCapBox640=true := by
  decide +kernel
theorem midCapCert640 : midCapBox640.Certified :=
  outward_mid_tree_sound midCapTree640 midCapPass640

def midCapBox642 : OutwardMidBox := ⟨0,32,160,172,1696,2240⟩
def midCapTree642 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitQ 164 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 164 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 164 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 168 .leaf .leaf))) (.splitQ 164 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 168 .leaf .leaf)))))
theorem midCapPass642 : midCapTree642.check midCapBox642=true := by
  decide +kernel
theorem midCapCert642 : midCapBox642.Certified :=
  outward_mid_tree_sound midCapTree642 midCapPass642

end SharpKL
