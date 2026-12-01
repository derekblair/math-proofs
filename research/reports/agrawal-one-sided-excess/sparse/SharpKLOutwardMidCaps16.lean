import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox518 : OutwardMidBox := ⟨0,32,96,108,488,624⟩
def midCapTree518 : OutwardMidTree := (.splitP 16 (.splitT 544 (.splitQ 102 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 102 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 102 (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf)) (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))))
theorem midCapPass518 : midCapTree518.check midCapBox518=true := by
  decide +kernel
theorem midCapCert518 : midCapBox518.Certified :=
  outward_mid_tree_sound midCapTree518 midCapPass518

def midCapBox519 : OutwardMidBox := ⟨0,32,96,108,624,800⟩
def midCapTree519 : OutwardMidTree := (.splitP 16 (.splitQ 102 (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 102 (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf)) (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf))))
theorem midCapPass519 : midCapTree519.check midCapBox519=true := by
  decide +kernel
theorem midCapCert519 : midCapBox519.Certified :=
  outward_mid_tree_sound midCapTree519 midCapPass519

def midCapBox521 : OutwardMidBox := ⟨0,32,108,120,488,624⟩
def midCapTree521 : OutwardMidTree := (.splitP 16 (.splitT 544 (.splitQ 114 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 114 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 544 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf)) (.splitQ 114 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))))
theorem midCapPass521 : midCapTree521.check midCapBox521=true := by
  decide +kernel
theorem midCapCert521 : midCapBox521.Certified :=
  outward_mid_tree_sound midCapTree521 midCapPass521

def midCapBox522 : OutwardMidBox := ⟨0,32,108,120,624,800⟩
def midCapTree522 : OutwardMidTree := (.splitP 16 (.splitT 704 (.splitQ 114 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 114 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 114 (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf)) (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf))))
theorem midCapPass522 : midCapTree522.check midCapBox522=true := by
  decide +kernel
theorem midCapCert522 : midCapBox522.Certified :=
  outward_mid_tree_sound midCapTree522 midCapPass522

def midCapBox525 : OutwardMidBox := ⟨0,16,96,108,800,1248⟩
def midCapTree525 : OutwardMidTree := (.splitT 1056 (.splitQ 102 (.splitT 912 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 912 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 102 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))
theorem midCapPass525 : midCapTree525.check midCapBox525=true := by
  decide +kernel
theorem midCapCert525 : midCapBox525.Certified :=
  outward_mid_tree_sound midCapTree525 midCapPass525

def midCapBox526 : OutwardMidBox := ⟨16,32,96,108,800,1248⟩
def midCapTree526 : OutwardMidTree := (.splitT 1056 (.splitQ 102 (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf (.splitQ 98 .leaf .leaf))) (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf .leaf))) (.splitQ 102 (.splitP 24 (.splitT 1152 .leaf .leaf) (.splitQ 98 .leaf .leaf)) (.splitP 24 (.splitT 1152 .leaf .leaf) (.splitQ 104 .leaf .leaf))))
theorem midCapPass526 : midCapTree526.check midCapBox526=true := by
  decide +kernel
theorem midCapCert526 : midCapBox526.Certified :=
  outward_mid_tree_sound midCapTree526 midCapPass526

def midCapBox528 : OutwardMidBox := ⟨0,16,108,120,800,1248⟩
def midCapTree528 : OutwardMidTree := (.splitT 960 (.splitQ 114 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 114 (.splitT 1056 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1056 .leaf (.splitP 8 .leaf .leaf))))
theorem midCapPass528 : midCapTree528.check midCapBox528=true := by
  decide +kernel
theorem midCapCert528 : midCapBox528.Certified :=
  outward_mid_tree_sound midCapTree528 midCapPass528

def midCapBox529 : OutwardMidBox := ⟨16,32,108,120,800,1248⟩
def midCapTree529 : OutwardMidTree := (.splitT 1056 (.splitQ 114 (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf .leaf)) (.splitP 24 (.splitT 912 .leaf .leaf) (.splitT 912 .leaf .leaf))) (.splitQ 114 (.splitP 24 .leaf (.splitT 1152 .leaf .leaf)) (.splitP 24 .leaf (.splitT 1152 .leaf .leaf))))
theorem midCapPass529 : midCapTree529.check midCapBox529=true := by
  decide +kernel
theorem midCapCert529 : midCapBox529.Certified :=
  outward_mid_tree_sound midCapTree529 midCapPass529

def midCapBox533 : OutwardMidBox := ⟨0,32,120,136,488,624⟩
def midCapTree533 : OutwardMidTree := (.splitP 16 (.splitT 544 (.splitQ 128 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 128 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 128 (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf)) (.splitP 24 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))))
theorem midCapPass533 : midCapTree533.check midCapBox533=true := by
  decide +kernel
theorem midCapCert533 : midCapBox533.Certified :=
  outward_mid_tree_sound midCapTree533 midCapPass533

def midCapBox534 : OutwardMidBox := ⟨0,32,120,136,624,800⟩
def midCapTree534 : OutwardMidTree := (.splitP 16 (.splitQ 128 (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 128 (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf)) (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf .leaf))))
theorem midCapPass534 : midCapTree534.check midCapBox534=true := by
  decide +kernel
theorem midCapCert534 : midCapBox534.Certified :=
  outward_mid_tree_sound midCapTree534 midCapPass534

def midCapBox536 : OutwardMidBox := ⟨0,32,136,160,488,624⟩
def midCapTree536 : OutwardMidTree := (.splitP 16 (.splitQ 148 (.splitT 544 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitT 544 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 576 .leaf .leaf) (.splitQ 152 .leaf .leaf)))) (.splitQ 148 (.splitP 24 (.splitT 544 .leaf (.splitQ 140 .leaf .leaf)) (.splitT 544 .leaf (.splitQ 140 .leaf .leaf))) (.splitP 24 (.splitT 544 .leaf (.splitQ 152 .leaf .leaf)) (.splitT 544 .leaf (.splitQ 152 .leaf .leaf)))))
theorem midCapPass536 : midCapTree536.check midCapBox536=true := by
  decide +kernel
theorem midCapCert536 : midCapBox536.Certified :=
  outward_mid_tree_sound midCapTree536 midCapPass536

def midCapBox537 : OutwardMidBox := ⟨0,32,136,160,624,800⟩
def midCapTree537 : OutwardMidTree := (.splitP 16 (.splitQ 148 (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitT 704 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 148 (.splitP 24 (.splitT 704 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf)) (.splitT 704 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitP 24 (.splitT 704 .leaf .leaf) (.splitT 704 .leaf (.splitQ 152 .leaf .leaf)))))
theorem midCapPass537 : midCapTree537.check midCapBox537=true := by
  decide +kernel
theorem midCapCert537 : midCapBox537.Certified :=
  outward_mid_tree_sound midCapTree537 midCapPass537

def midCapBox540 : OutwardMidBox := ⟨0,16,120,136,800,1248⟩
def midCapTree540 : OutwardMidTree := (.splitT 1056 (.splitQ 128 (.splitT 912 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 912 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 128 (.splitP 8 (.splitQ 124 .leaf .leaf) (.splitQ 124 .leaf .leaf)) (.splitP 8 .leaf .leaf)))
theorem midCapPass540 : midCapTree540.check midCapBox540=true := by
  decide +kernel
theorem midCapCert540 : midCapBox540.Certified :=
  outward_mid_tree_sound midCapTree540 midCapPass540

def midCapBox541 : OutwardMidBox := ⟨16,32,120,136,800,1248⟩
def midCapTree541 : OutwardMidTree := (.splitQ 128 (.splitT 960 (.splitP 24 (.splitQ 124 .leaf .leaf) (.splitQ 124 .leaf .leaf)) (.splitP 24 (.splitT 1056 .leaf (.splitQ 124 .leaf .leaf)) (.splitQ 124 (.splitT 1056 .leaf .leaf) (.splitT 1056 .leaf .leaf)))) (.splitT 960 (.splitP 24 (.splitT 880 .leaf .leaf) (.splitQ 132 .leaf .leaf)) (.splitP 24 (.splitT 1056 .leaf (.splitQ 132 .leaf .leaf)) (.splitQ 132 (.splitT 1056 .leaf .leaf) (.splitT 1056 .leaf .leaf)))))
theorem midCapPass541 : midCapTree541.check midCapBox541=true := by
  decide +kernel
theorem midCapCert541 : midCapBox541.Certified :=
  outward_mid_tree_sound midCapTree541 midCapPass541

def midCapBox543 : OutwardMidBox := ⟨0,32,136,148,800,1248⟩
def midCapTree543 : OutwardMidTree := (.splitP 16 (.splitT 960 (.splitP 8 (.splitT 880 .leaf .leaf) (.splitT 880 .leaf .leaf)) (.splitT 1056 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf)))) (.splitT 1056 (.splitP 24 (.splitT 912 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf)) (.splitT 912 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitP 24 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf (.splitQ 144 .leaf .leaf)))))
theorem midCapPass543 : midCapTree543.check midCapBox543=true := by
  decide +kernel
theorem midCapCert543 : midCapBox543.Certified :=
  outward_mid_tree_sound midCapTree543 midCapPass543

def midCapBox544 : OutwardMidBox := ⟨0,32,148,160,800,1248⟩
def midCapTree544 : OutwardMidTree := (.splitP 16 (.splitT 960 (.splitP 8 (.splitT 880 .leaf .leaf) (.splitT 880 .leaf .leaf)) (.splitT 1056 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf .leaf)))) (.splitT 1056 (.splitP 24 (.splitT 912 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf .leaf)) (.splitT 912 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf .leaf))) (.splitP 24 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf (.splitQ 156 .leaf .leaf)))))
theorem midCapPass544 : midCapTree544.check midCapBox544=true := by
  decide +kernel
theorem midCapCert544 : midCapBox544.Certified :=
  outward_mid_tree_sound midCapTree544 midCapPass544

end SharpKL
