import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox324 : OutwardMidBox := ⟨16,32,72,84,688,912⟩
def midCapTree324 : OutwardMidTree := (.splitQ 78 (.splitT 800 (.splitP 24 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf .leaf)) (.splitP 24 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf .leaf))) (.splitT 800 (.splitP 24 (.splitQ 80 .leaf .leaf) (.splitQ 80 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 80 .leaf .leaf))))
theorem midCapPass324 : midCapTree324.check midCapBox324=true := by
  decide +kernel
theorem midCapCert324 : midCapBox324.Certified :=
  outward_mid_tree_sound midCapTree324 midCapPass324

def midCapBox326 : OutwardMidBox := ⟨0,32,72,78,912,1248⟩
def midCapTree326 : OutwardMidTree := (.splitP 16 (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitQ 74 .leaf (.splitT 1120 .leaf .leaf)))) (.splitP 24 (.splitT 1120 (.splitQ 74 .leaf (.splitT 1024 .leaf .leaf)) (.splitQ 74 .leaf .leaf)) (.splitT 1120 (.splitQ 74 .leaf (.splitT 1024 .leaf .leaf)) (.splitQ 74 .leaf .leaf))))
theorem midCapPass326 : midCapTree326.check midCapBox326=true := by
  decide +kernel
theorem midCapCert326 : midCapBox326.Certified :=
  outward_mid_tree_sound midCapTree326 midCapPass326

def midCapBox327 : OutwardMidBox := ⟨0,32,78,84,912,1248⟩
def midCapTree327 : OutwardMidTree := (.splitP 16 (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitT 1120 .leaf .leaf))) (.splitP 24 (.splitT 1120 (.splitT 1024 .leaf .leaf) (.splitQ 80 .leaf .leaf)) (.splitT 1120 (.splitQ 80 .leaf (.splitT 1024 .leaf .leaf)) (.splitQ 80 .leaf .leaf))))
theorem midCapPass327 : midCapTree327.check midCapBox327=true := by
  decide +kernel
theorem midCapCert327 : midCapBox327.Certified :=
  outward_mid_tree_sound midCapTree327 midCapPass327

def midCapBox329 : OutwardMidBox := ⟨0,32,84,96,688,912⟩
def midCapTree329 : OutwardMidTree := (.splitP 16 (.splitQ 90 (.splitT 800 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 800 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 90 (.splitT 800 (.splitP 24 .leaf (.splitQ 86 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 86 .leaf .leaf))) (.splitT 800 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass329 : midCapTree329.check midCapBox329=true := by
  decide +kernel
theorem midCapCert329 : midCapBox329.Certified :=
  outward_mid_tree_sound midCapTree329 midCapPass329

def midCapBox331 : OutwardMidBox := ⟨0,16,84,96,912,1248⟩
def midCapTree331 : OutwardMidTree := (.splitQ 90 (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitT 1120 .leaf .leaf))) (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitT 1120 .leaf .leaf))))
theorem midCapPass331 : midCapTree331.check midCapBox331=true := by
  decide +kernel
theorem midCapCert331 : midCapBox331.Certified :=
  outward_mid_tree_sound midCapTree331 midCapPass331

def midCapBox332 : OutwardMidBox := ⟨16,32,84,96,912,1248⟩
def midCapTree332 : OutwardMidTree := (.splitQ 90 (.splitP 24 (.splitT 1024 .leaf (.splitQ 86 .leaf .leaf)) (.splitT 1120 (.splitT 1024 .leaf .leaf) (.splitQ 86 .leaf .leaf))) (.splitP 24 (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf)) (.splitT 1120 (.splitT 1024 .leaf .leaf) .leaf)))
theorem midCapPass332 : midCapTree332.check midCapBox332=true := by
  decide +kernel
theorem midCapCert332 : midCapBox332.Certified :=
  outward_mid_tree_sound midCapTree332 midCapPass332

def midCapBox337 : OutwardMidBox := ⟨0,32,72,78,1248,1696⟩
def midCapTree337 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf .leaf)) (.splitQ 74 .leaf (.splitP 8 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf (.splitQ 76 .leaf .leaf))) (.splitP 24 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf (.splitQ 76 .leaf .leaf)))))
theorem midCapPass337 : midCapTree337.check midCapBox337=true := by
  decide +kernel
theorem midCapCert337 : midCapBox337.Certified :=
  outward_mid_tree_sound midCapTree337 midCapPass337

def midCapBox338 : OutwardMidBox := ⟨0,32,72,78,1696,2240⟩
def midCapTree338 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitQ 74 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 74 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 76 .leaf .leaf)))) (.splitQ 74 (.splitP 24 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)) (.splitP 24 (.splitT 1920 .leaf (.splitQ 76 .leaf .leaf)) (.splitQ 76 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf .leaf)))))
theorem midCapPass338 : midCapTree338.check midCapBox338=true := by
  decide +kernel
theorem midCapCert338 : midCapBox338.Certified :=
  outward_mid_tree_sound midCapTree338 midCapPass338

def midCapBox340 : OutwardMidBox := ⟨0,32,78,84,1248,1696⟩
def midCapTree340 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 (.splitQ 80 .leaf .leaf) (.splitQ 80 .leaf .leaf)) (.splitP 8 (.splitQ 80 .leaf .leaf) (.splitQ 80 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 80 .leaf .leaf) (.splitQ 80 .leaf (.splitQ 82 .leaf .leaf))) (.splitP 24 (.splitQ 80 .leaf .leaf) (.splitQ 80 .leaf .leaf))))
theorem midCapPass340 : midCapTree340.check midCapBox340=true := by
  decide +kernel
theorem midCapCert340 : midCapBox340.Certified :=
  outward_mid_tree_sound midCapTree340 midCapPass340

def midCapBox341 : OutwardMidBox := ⟨0,32,78,84,1696,2240⟩
def midCapTree341 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitQ 80 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 80 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 80 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 82 .leaf .leaf))) (.splitQ 80 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 82 .leaf .leaf)))))
theorem midCapPass341 : midCapTree341.check midCapBox341=true := by
  decide +kernel
theorem midCapCert341 : midCapBox341.Certified :=
  outward_mid_tree_sound midCapTree341 midCapPass341

def midCapBox344 : OutwardMidBox := ⟨0,32,72,78,2240,3136⟩
def midCapTree344 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 74 (.splitP 8 .leaf .leaf) (.splitQ 76 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 74 (.splitP 8 .leaf .leaf) (.splitQ 76 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))) (.splitQ 74 (.splitT 2688 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitT 2688 (.splitP 24 (.splitQ 76 .leaf .leaf) (.splitQ 76 .leaf .leaf)) (.splitQ 76 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)))))
theorem midCapPass344 : midCapTree344.check midCapBox344=true := by
  decide +kernel
theorem midCapCert344 : midCapBox344.Certified :=
  outward_mid_tree_sound midCapTree344 midCapPass344

def midCapBox345 : OutwardMidBox := ⟨0,32,72,78,3136,4096⟩
def midCapTree345 : OutwardMidTree := (.splitP 16 (.splitQ 74 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 76 (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))) (.splitQ 74 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 76 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass345 : midCapTree345.check midCapBox345=true := by
  decide +kernel
theorem midCapCert345 : midCapBox345.Certified :=
  outward_mid_tree_sound midCapTree345 midCapPass345

def midCapBox347 : OutwardMidBox := ⟨0,32,78,84,2240,3136⟩
def midCapTree347 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 80 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 82 .leaf .leaf) (.splitQ 82 .leaf .leaf))) (.splitQ 80 (.splitP 8 .leaf .leaf) (.splitQ 82 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))) (.splitT 2688 (.splitQ 80 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitQ 82 .leaf .leaf) (.splitQ 82 .leaf .leaf))) (.splitQ 80 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitQ 82 .leaf .leaf) (.splitQ 82 .leaf .leaf)))))
theorem midCapPass347 : midCapTree347.check midCapBox347=true := by
  decide +kernel
theorem midCapCert347 : midCapBox347.Certified :=
  outward_mid_tree_sound midCapTree347 midCapPass347

def midCapBox348 : OutwardMidBox := ⟨0,32,78,84,3136,4096⟩
def midCapTree348 : OutwardMidTree := (.splitP 16 (.splitQ 80 (.splitT 3584 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 82 (.splitT 3584 .leaf (.splitP 8 .leaf .leaf)) (.splitT 3584 .leaf .leaf))) (.splitQ 80 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 82 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass348 : midCapTree348.check midCapBox348=true := by
  decide +kernel
theorem midCapCert348 : midCapBox348.Certified :=
  outward_mid_tree_sound midCapTree348 midCapPass348

def midCapBox352 : OutwardMidBox := ⟨0,32,84,90,1248,1696⟩
def midCapTree352 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 (.splitQ 86 .leaf .leaf) (.splitQ 86 .leaf .leaf)) (.splitP 8 (.splitQ 86 .leaf .leaf) (.splitQ 86 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 86 .leaf .leaf) (.splitQ 86 .leaf .leaf)) (.splitP 24 (.splitQ 86 .leaf .leaf) (.splitQ 86 .leaf .leaf))))
theorem midCapPass352 : midCapTree352.check midCapBox352=true := by
  decide +kernel
theorem midCapCert352 : midCapBox352.Certified :=
  outward_mid_tree_sound midCapTree352 midCapPass352

def midCapBox353 : OutwardMidBox := ⟨0,32,90,96,1248,1696⟩
def midCapTree353 : OutwardMidTree := (.splitP 16 (.splitT 1472 (.splitP 8 (.splitQ 92 .leaf .leaf) (.splitQ 92 .leaf .leaf)) (.splitP 8 .leaf (.splitQ 92 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 92 .leaf .leaf) (.splitQ 92 .leaf .leaf)) (.splitP 24 (.splitQ 92 .leaf .leaf) (.splitQ 92 .leaf .leaf))))
theorem midCapPass353 : midCapTree353.check midCapBox353=true := by
  decide +kernel
theorem midCapCert353 : midCapBox353.Certified :=
  outward_mid_tree_sound midCapTree353 midCapPass353

end SharpKL
