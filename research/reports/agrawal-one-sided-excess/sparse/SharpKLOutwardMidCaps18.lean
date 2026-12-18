import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox581 : OutwardMidBox := ⟨16,32,96,108,1248,1696⟩
def midCapTree581 : OutwardMidTree := (.splitQ 102 (.splitT 1472 (.splitP 24 (.splitQ 98 .leaf .leaf) (.splitQ 98 .leaf .leaf)) (.splitP 24 (.splitQ 98 .leaf .leaf) (.splitQ 98 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 104 .leaf .leaf) (.splitQ 104 .leaf .leaf)) (.splitP 24 (.splitQ 104 .leaf .leaf) (.splitQ 104 .leaf .leaf))))
theorem midCapPass581 : midCapTree581.check midCapBox581=true := by
  decide +kernel
theorem midCapCert581 : midCapBox581.Certified :=
  outward_mid_tree_sound midCapTree581 midCapPass581

def midCapBox583 : OutwardMidBox := ⟨0,32,96,102,1696,2240⟩
def midCapTree583 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 98 .leaf .leaf) (.splitQ 98 .leaf .leaf))) (.splitP 24 (.splitT 1920 (.splitQ 98 .leaf .leaf) (.splitQ 98 .leaf .leaf)) (.splitT 1920 (.splitQ 98 .leaf .leaf) (.splitQ 98 .leaf .leaf))))
theorem midCapPass583 : midCapTree583.check midCapBox583=true := by
  decide +kernel
theorem midCapCert583 : midCapBox583.Certified :=
  outward_mid_tree_sound midCapTree583 midCapPass583

def midCapBox584 : OutwardMidBox := ⟨0,32,102,108,1696,2240⟩
def midCapTree584 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 104 .leaf .leaf) (.splitQ 104 .leaf .leaf))) (.splitP 24 (.splitT 1920 .leaf (.splitQ 104 .leaf .leaf)) (.splitT 1920 (.splitQ 104 .leaf .leaf) (.splitQ 104 .leaf .leaf))))
theorem midCapPass584 : midCapTree584.check midCapBox584=true := by
  decide +kernel
theorem midCapCert584 : midCapBox584.Certified :=
  outward_mid_tree_sound midCapTree584 midCapPass584

def midCapBox586 : OutwardMidBox := ⟨0,32,108,120,1248,1696⟩
def midCapTree586 : OutwardMidTree := (.splitP 16 (.splitQ 114 (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 114 (.splitT 1472 (.splitP 24 (.splitQ 110 .leaf .leaf) (.splitQ 110 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 110 .leaf .leaf))) (.splitT 1472 (.splitP 24 .leaf (.splitQ 116 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 116 .leaf .leaf)))))
theorem midCapPass586 : midCapTree586.check midCapBox586=true := by
  decide +kernel
theorem midCapCert586 : midCapBox586.Certified :=
  outward_mid_tree_sound midCapTree586 midCapPass586

def midCapBox587 : OutwardMidBox := ⟨0,32,108,120,1696,2240⟩
def midCapTree587 : OutwardMidTree := (.splitP 16 (.splitQ 114 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 110 .leaf .leaf))) (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 114 (.splitP 24 (.splitT 1920 .leaf (.splitQ 110 .leaf .leaf)) (.splitT 1920 (.splitQ 110 .leaf .leaf) (.splitQ 110 .leaf .leaf))) (.splitP 24 (.splitT 1920 .leaf (.splitQ 116 .leaf .leaf)) (.splitT 1920 (.splitQ 116 .leaf .leaf) (.splitQ 116 .leaf .leaf)))))
theorem midCapPass587 : midCapTree587.check midCapBox587=true := by
  decide +kernel
theorem midCapCert587 : midCapBox587.Certified :=
  outward_mid_tree_sound midCapTree587 midCapPass587

def midCapBox591 : OutwardMidBox := ⟨0,32,96,102,2240,3136⟩
def midCapTree591 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 98 .leaf .leaf) (.splitQ 98 .leaf .leaf)) (.splitQ 98 .leaf (.splitP 8 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 98 .leaf (.splitQ 100 .leaf .leaf)) (.splitQ 98 .leaf (.splitQ 100 .leaf .leaf))) (.splitP 24 (.splitQ 98 .leaf .leaf) (.splitQ 98 .leaf (.splitQ 100 .leaf .leaf)))))
theorem midCapPass591 : midCapTree591.check midCapBox591=true := by
  decide +kernel
theorem midCapCert591 : midCapBox591.Certified :=
  outward_mid_tree_sound midCapTree591 midCapPass591

def midCapBox592 : OutwardMidBox := ⟨0,32,102,108,2240,3136⟩
def midCapTree592 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 104 .leaf .leaf) (.splitQ 104 .leaf .leaf)) (.splitP 8 (.splitQ 104 .leaf .leaf) (.splitQ 104 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 104 .leaf .leaf) (.splitQ 104 .leaf (.splitQ 106 .leaf .leaf))) (.splitP 24 (.splitQ 104 .leaf .leaf) (.splitQ 104 .leaf (.splitQ 106 .leaf .leaf)))))
theorem midCapPass592 : midCapTree592.check midCapBox592=true := by
  decide +kernel
theorem midCapCert592 : midCapBox592.Certified :=
  outward_mid_tree_sound midCapTree592 midCapPass592

def midCapBox594 : OutwardMidBox := ⟨0,32,96,102,3136,4096⟩
def midCapTree594 : OutwardMidTree := (.splitP 16 (.splitQ 98 (.splitT 3584 .leaf .leaf) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitQ 100 .leaf .leaf))) (.splitQ 98 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf (.splitQ 100 .leaf .leaf)) (.splitQ 100 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass594 : midCapTree594.check midCapBox594=true := by
  decide +kernel
theorem midCapCert594 : midCapBox594.Certified :=
  outward_mid_tree_sound midCapTree594 midCapPass594

def midCapBox595 : OutwardMidBox := ⟨0,32,102,108,3136,4096⟩
def midCapTree595 : OutwardMidTree := (.splitP 16 (.splitT 3584 (.splitQ 104 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 104 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 104 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 104 (.splitT 3584 .leaf .leaf) (.splitQ 106 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass595 : midCapTree595.check midCapBox595=true := by
  decide +kernel
theorem midCapCert595 : midCapBox595.Certified :=
  outward_mid_tree_sound midCapTree595 midCapPass595

def midCapBox598 : OutwardMidBox := ⟨0,32,108,114,2240,3136⟩
def midCapTree598 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 110 .leaf .leaf) (.splitQ 110 .leaf .leaf)) (.splitP 8 (.splitQ 110 .leaf .leaf) (.splitQ 110 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 110 .leaf .leaf) (.splitQ 110 .leaf (.splitQ 112 .leaf .leaf))) (.splitP 24 (.splitQ 110 .leaf .leaf) (.splitQ 110 .leaf (.splitQ 112 .leaf .leaf)))))
theorem midCapPass598 : midCapTree598.check midCapBox598=true := by
  decide +kernel
theorem midCapCert598 : midCapBox598.Certified :=
  outward_mid_tree_sound midCapTree598 midCapPass598

def midCapBox599 : OutwardMidBox := ⟨0,32,114,120,2240,3136⟩
def midCapTree599 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 116 .leaf .leaf) (.splitQ 116 .leaf .leaf)) (.splitP 8 (.splitQ 116 .leaf .leaf) (.splitQ 116 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 116 .leaf .leaf) (.splitQ 116 .leaf (.splitQ 118 .leaf .leaf))) (.splitP 24 (.splitQ 116 .leaf .leaf) (.splitQ 116 .leaf .leaf))))
theorem midCapPass599 : midCapTree599.check midCapBox599=true := by
  decide +kernel
theorem midCapCert599 : midCapBox599.Certified :=
  outward_mid_tree_sound midCapTree599 midCapPass599

def midCapBox601 : OutwardMidBox := ⟨0,32,108,114,3136,4096⟩
def midCapTree601 : OutwardMidTree := (.splitP 16 (.splitT 3584 (.splitQ 110 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 110 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 110 .leaf (.splitT 3584 .leaf .leaf)) (.splitQ 110 (.splitT 3584 .leaf .leaf) (.splitT 3584 (.splitQ 112 .leaf .leaf) (.splitQ 112 .leaf .leaf)))))
theorem midCapPass601 : midCapTree601.check midCapBox601=true := by
  decide +kernel
theorem midCapCert601 : midCapBox601.Certified :=
  outward_mid_tree_sound midCapTree601 midCapPass601

def midCapBox602 : OutwardMidBox := ⟨0,32,114,120,3136,4096⟩
def midCapTree602 : OutwardMidTree := (.splitP 16 (.splitT 3584 (.splitP 8 (.splitQ 116 .leaf .leaf) (.splitQ 116 .leaf .leaf)) (.splitQ 116 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 3584 (.splitQ 116 .leaf .leaf) (.splitQ 116 .leaf .leaf)) (.splitQ 116 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf (.splitQ 118 .leaf .leaf)))))
theorem midCapPass602 : midCapTree602.check midCapBox602=true := by
  decide +kernel
theorem midCapCert602 : midCapBox602.Certified :=
  outward_mid_tree_sound midCapTree602 midCapPass602

def midCapBox607 : OutwardMidBox := ⟨0,32,120,128,1248,1696⟩
def midCapTree607 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 (.splitQ 124 .leaf .leaf) (.splitQ 124 .leaf .leaf)) (.splitQ 124 (.splitP 8 .leaf .leaf) .leaf)) (.splitT 1472 (.splitP 24 (.splitQ 124 .leaf .leaf) (.splitQ 124 .leaf .leaf)) (.splitP 24 (.splitQ 124 .leaf .leaf) (.splitQ 124 .leaf .leaf))))
theorem midCapPass607 : midCapTree607.check midCapBox607=true := by
  decide +kernel
theorem midCapCert607 : midCapBox607.Certified :=
  outward_mid_tree_sound midCapTree607 midCapPass607

def midCapBox608 : OutwardMidBox := ⟨0,32,128,136,1248,1696⟩
def midCapTree608 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 .leaf (.splitQ 132 .leaf .leaf)) (.splitQ 132 .leaf .leaf)) (.splitT 1472 (.splitP 24 (.splitQ 132 .leaf .leaf) (.splitQ 132 .leaf .leaf)) (.splitP 24 (.splitQ 132 .leaf .leaf) (.splitQ 132 .leaf .leaf))))
theorem midCapPass608 : midCapTree608.check midCapBox608=true := by
  decide +kernel
theorem midCapCert608 : midCapBox608.Certified :=
  outward_mid_tree_sound midCapTree608 midCapPass608

def midCapBox610 : OutwardMidBox := ⟨0,32,120,128,1696,2240⟩
def midCapTree610 : OutwardMidTree := (.splitP 16 (.splitQ 124 (.splitT 1920 .leaf (.splitP 8 .leaf .leaf)) (.splitT 1920 .leaf (.splitP 8 .leaf .leaf))) (.splitQ 124 (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)) (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf))))
theorem midCapPass610 : midCapTree610.check midCapBox610=true := by
  decide +kernel
theorem midCapCert610 : midCapBox610.Certified :=
  outward_mid_tree_sound midCapTree610 midCapPass610

end SharpKL
