import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox293 : OutwardMidBox := ⟨0,16,63,72,1248,1696⟩
def midCapTree293 : OutwardMidTree := (.splitQ 68 (.splitT 1472 (.splitQ 66 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 66 (.splitP 8 .leaf .leaf) .leaf)) (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))
theorem midCapPass293 : midCapTree293.check midCapBox293=true := by
  decide +kernel
theorem midCapCert293 : midCapBox293.Certified :=
  outward_mid_tree_sound midCapTree293 midCapPass293

def midCapBox294 : OutwardMidBox := ⟨16,32,63,72,1248,1696⟩
def midCapTree294 : OutwardMidTree := (.splitQ 68 (.splitT 1472 (.splitP 24 (.splitQ 66 .leaf .leaf) (.splitQ 66 .leaf .leaf)) (.splitP 24 (.splitQ 66 .leaf .leaf) (.splitQ 66 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 70 .leaf .leaf) (.splitQ 70 .leaf .leaf)) (.splitP 24 (.splitQ 70 .leaf .leaf) (.splitQ 70 .leaf .leaf))))
theorem midCapPass294 : midCapTree294.check midCapBox294=true := by
  decide +kernel
theorem midCapCert294 : midCapBox294.Certified :=
  outward_mid_tree_sound midCapTree294 midCapPass294

def midCapBox296 : OutwardMidBox := ⟨0,32,63,68,1696,2240⟩
def midCapTree296 : OutwardMidTree := (.splitP 16 (.splitQ 66 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1920 .leaf (.splitP 8 .leaf .leaf))) (.splitQ 66 (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 64 .leaf .leaf))) (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf))))
theorem midCapPass296 : midCapTree296.check midCapBox296=true := by
  decide +kernel
theorem midCapCert296 : midCapBox296.Certified :=
  outward_mid_tree_sound midCapTree296 midCapPass296

def midCapBox297 : OutwardMidBox := ⟨0,32,68,72,1696,2240⟩
def midCapTree297 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitQ 70 .leaf .leaf) (.splitQ 70 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 70 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)) (.splitQ 70 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf))))
theorem midCapPass297 : midCapTree297.check midCapBox297=true := by
  decide +kernel
theorem midCapCert297 : midCapBox297.Certified :=
  outward_mid_tree_sound midCapTree297 midCapPass297

def midCapBox300 : OutwardMidBox := ⟨0,32,63,68,2240,3136⟩
def midCapTree300 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 66 (.splitP 8 .leaf (.splitQ 64 .leaf .leaf)) (.splitP 8 .leaf .leaf)) (.splitQ 66 (.splitP 8 .leaf (.splitQ 64 .leaf .leaf)) (.splitP 8 .leaf .leaf))) (.splitQ 66 (.splitT 2688 (.splitP 24 (.splitQ 64 .leaf .leaf) (.splitQ 64 .leaf .leaf)) (.splitP 24 (.splitQ 64 .leaf .leaf) (.splitQ 64 .leaf .leaf))) (.splitT 2688 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass300 : midCapTree300.check midCapBox300=true := by
  decide +kernel
theorem midCapCert300 : midCapBox300.Certified :=
  outward_mid_tree_sound midCapTree300 midCapPass300

def midCapBox301 : OutwardMidBox := ⟨0,32,63,68,3136,4096⟩
def midCapTree301 : OutwardMidTree := (.splitP 16 (.splitQ 66 (.splitT 3584 (.splitP 8 .leaf (.splitQ 64 .leaf .leaf)) (.splitP 8 .leaf (.splitQ 64 .leaf .leaf))) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 66 (.splitP 24 (.splitT 3584 (.splitQ 64 .leaf .leaf) (.splitQ 64 .leaf .leaf)) (.splitT 3584 (.splitQ 64 .leaf .leaf) (.splitQ 64 .leaf .leaf))) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf))))
theorem midCapPass301 : midCapTree301.check midCapBox301=true := by
  decide +kernel
theorem midCapCert301 : midCapBox301.Certified :=
  outward_mid_tree_sound midCapTree301 midCapPass301

def midCapBox303 : OutwardMidBox := ⟨0,32,68,72,2240,3136⟩
def midCapTree303 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 70 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 70 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 2688 (.splitQ 70 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitQ 70 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass303 : midCapTree303.check midCapBox303=true := by
  decide +kernel
theorem midCapCert303 : midCapBox303.Certified :=
  outward_mid_tree_sound midCapTree303 midCapPass303

def midCapBox304 : OutwardMidBox := ⟨0,32,68,72,3136,4096⟩
def midCapTree304 : OutwardMidTree := (.splitP 16 (.splitQ 70 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 70 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf))))
theorem midCapPass304 : midCapTree304.check midCapBox304=true := by
  decide +kernel
theorem midCapCert304 : midCapBox304.Certified :=
  outward_mid_tree_sound midCapTree304 midCapPass304

def midCapBox310 : OutwardMidBox := ⟨0,16,72,84,376,488⟩
def midCapTree310 : OutwardMidTree := (.splitT 432 (.splitQ 78 (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf)) (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf))) (.splitQ 78 (.splitP 8 (.splitT 456 .leaf .leaf) (.splitT 456 .leaf .leaf)) (.splitP 8 (.splitT 456 .leaf .leaf) .leaf)))
theorem midCapPass310 : midCapTree310.check midCapBox310=true := by
  decide +kernel
theorem midCapCert310 : midCapBox310.Certified :=
  outward_mid_tree_sound midCapTree310 midCapPass310

def midCapBox311 : OutwardMidBox := ⟨16,32,72,84,376,488⟩
def midCapTree311 : OutwardMidTree := (.splitQ 78 (.splitT 432 (.splitP 24 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf)) (.splitP 24 .leaf .leaf)) (.splitT 432 (.splitP 24 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf)) (.splitP 24 .leaf .leaf)))
theorem midCapPass311 : midCapTree311.check midCapBox311=true := by
  decide +kernel
theorem midCapCert311 : midCapBox311.Certified :=
  outward_mid_tree_sound midCapTree311 midCapPass311

def midCapBox313 : OutwardMidBox := ⟨0,16,72,84,488,688⟩
def midCapTree313 : OutwardMidTree := (.splitT 576 (.splitQ 78 (.splitP 8 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf)) (.splitP 8 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))) (.splitQ 78 (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)) (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf))))
theorem midCapPass313 : midCapTree313.check midCapBox313=true := by
  decide +kernel
theorem midCapCert313 : midCapBox313.Certified :=
  outward_mid_tree_sound midCapTree313 midCapPass313

def midCapBox314 : OutwardMidBox := ⟨16,32,72,84,488,688⟩
def midCapTree314 : OutwardMidTree := (.splitQ 78 (.splitT 576 (.splitP 24 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf .leaf)) (.splitP 24 (.splitT 624 .leaf .leaf) (.splitQ 74 .leaf .leaf))) (.splitT 576 (.splitP 24 (.splitT 544 .leaf .leaf) (.splitQ 80 .leaf .leaf)) (.splitP 24 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf))))
theorem midCapPass314 : midCapTree314.check midCapBox314=true := by
  decide +kernel
theorem midCapCert314 : midCapBox314.Certified :=
  outward_mid_tree_sound midCapTree314 midCapPass314

def midCapBox316 : OutwardMidBox := ⟨0,32,84,96,376,488⟩
def midCapTree316 : OutwardMidTree := (.splitP 16 (.splitT 432 (.splitQ 90 (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf)) (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf))) (.splitQ 90 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 432 (.splitQ 90 (.splitP 24 (.splitT 400 .leaf .leaf) .leaf) (.splitP 24 .leaf .leaf)) (.splitQ 90 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass316 : midCapTree316.check midCapBox316=true := by
  decide +kernel
theorem midCapCert316 : midCapBox316.Certified :=
  outward_mid_tree_sound midCapTree316 midCapPass316

def midCapBox318 : OutwardMidBox := ⟨0,16,84,96,488,688⟩
def midCapTree318 : OutwardMidTree := (.splitT 576 (.splitQ 90 (.splitP 8 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf)) (.splitP 8 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))) (.splitQ 90 (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)) (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf))))
theorem midCapPass318 : midCapTree318.check midCapBox318=true := by
  decide +kernel
theorem midCapCert318 : midCapBox318.Certified :=
  outward_mid_tree_sound midCapTree318 midCapPass318

def midCapBox319 : OutwardMidBox := ⟨16,32,84,96,488,688⟩
def midCapTree319 : OutwardMidTree := (.splitT 576 (.splitQ 90 (.splitP 24 (.splitT 544 .leaf .leaf) (.splitP 28 .leaf .leaf)) (.splitP 24 (.splitT 544 .leaf .leaf) (.splitP 28 .leaf .leaf))) (.splitQ 90 (.splitP 24 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)) (.splitP 24 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf))))
theorem midCapPass319 : midCapTree319.check midCapBox319=true := by
  decide +kernel
theorem midCapCert319 : midCapBox319.Certified :=
  outward_mid_tree_sound midCapTree319 midCapPass319

def midCapBox323 : OutwardMidBox := ⟨0,16,72,84,688,912⟩
def midCapTree323 : OutwardMidTree := (.splitQ 78 (.splitT 800 (.splitP 8 (.splitT 736 .leaf .leaf) (.splitQ 74 .leaf .leaf)) (.splitP 8 .leaf (.splitQ 74 .leaf .leaf))) (.splitT 800 (.splitP 8 (.splitT 736 .leaf .leaf) (.splitQ 80 .leaf .leaf)) (.splitP 8 .leaf .leaf)))
theorem midCapPass323 : midCapTree323.check midCapBox323=true := by
  decide +kernel
theorem midCapCert323 : midCapBox323.Certified :=
  outward_mid_tree_sound midCapTree323 midCapPass323

end SharpKL
