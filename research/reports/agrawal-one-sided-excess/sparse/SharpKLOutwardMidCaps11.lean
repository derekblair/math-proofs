import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox355 : OutwardMidBox := ⟨0,32,84,90,1696,2240⟩
def midCapTree355 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 (.splitQ 86 .leaf .leaf) (.splitQ 86 .leaf .leaf)) (.splitQ 86 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 1920 (.splitQ 86 .leaf .leaf) (.splitQ 86 .leaf .leaf)) (.splitQ 86 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 88 .leaf .leaf)))))
theorem midCapPass355 : midCapTree355.check midCapBox355=true := by
  decide +kernel
theorem midCapCert355 : midCapBox355.Certified :=
  outward_mid_tree_sound midCapTree355 midCapPass355

def midCapBox356 : OutwardMidBox := ⟨0,32,90,96,1696,2240⟩
def midCapTree356 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf (.splitQ 92 .leaf .leaf)) (.splitP 8 (.splitQ 92 .leaf .leaf) (.splitQ 92 .leaf .leaf))) (.splitP 24 (.splitT 1920 (.splitQ 92 .leaf .leaf) (.splitQ 92 .leaf .leaf)) (.splitQ 92 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 94 .leaf .leaf)))))
theorem midCapPass356 : midCapTree356.check midCapBox356=true := by
  decide +kernel
theorem midCapCert356 : midCapBox356.Certified :=
  outward_mid_tree_sound midCapTree356 midCapPass356

def midCapBox359 : OutwardMidBox := ⟨0,32,84,90,2240,3136⟩
def midCapTree359 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 86 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 88 .leaf .leaf))) (.splitQ 86 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 86 .leaf (.splitQ 88 .leaf .leaf)) (.splitQ 86 .leaf (.splitQ 88 .leaf .leaf))) (.splitQ 86 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitQ 88 .leaf .leaf) (.splitQ 88 .leaf .leaf)))))
theorem midCapPass359 : midCapTree359.check midCapBox359=true := by
  decide +kernel
theorem midCapCert359 : midCapBox359.Certified :=
  outward_mid_tree_sound midCapTree359 midCapPass359

def midCapBox360 : OutwardMidBox := ⟨0,32,84,90,3136,4096⟩
def midCapTree360 : OutwardMidTree := (.splitP 16 (.splitQ 86 (.splitT 3584 .leaf .leaf) (.splitT 3584 (.splitQ 88 .leaf .leaf) (.splitQ 88 .leaf .leaf))) (.splitQ 86 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitQ 88 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 88 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass360 : midCapTree360.check midCapBox360=true := by
  decide +kernel
theorem midCapCert360 : midCapBox360.Certified :=
  outward_mid_tree_sound midCapTree360 midCapPass360

def midCapBox362 : OutwardMidBox := ⟨0,32,90,96,2240,3136⟩
def midCapTree362 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 92 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 92 .leaf (.splitP 8 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 92 .leaf (.splitQ 94 .leaf .leaf)) (.splitQ 92 .leaf (.splitQ 94 .leaf .leaf))) (.splitQ 92 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitQ 94 .leaf .leaf) (.splitQ 94 .leaf .leaf)))))
theorem midCapPass362 : midCapTree362.check midCapBox362=true := by
  decide +kernel
theorem midCapCert362 : midCapBox362.Certified :=
  outward_mid_tree_sound midCapTree362 midCapPass362

def midCapBox363 : OutwardMidBox := ⟨0,32,90,96,3136,4096⟩
def midCapTree363 : OutwardMidTree := (.splitP 16 (.splitQ 92 (.splitT 3584 .leaf .leaf) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitQ 94 .leaf .leaf))) (.splitQ 92 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitQ 94 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 94 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass363 : midCapTree363.check midCapBox363=true := by
  decide +kernel
theorem midCapCert363 : midCapBox363.Certified :=
  outward_mid_tree_sound midCapTree363 midCapPass363

def midCapBox371 : OutwardMidBox := ⟨0,32,96,120,0,48⟩
def midCapTree371 : OutwardMidTree := .leaf
theorem midCapPass371 : midCapTree371.check midCapBox371=true := by
  decide +kernel
theorem midCapCert371 : midCapBox371.Certified :=
  outward_mid_tree_sound midCapTree371 midCapPass371

def midCapBox373 : OutwardMidBox := ⟨0,32,96,120,48,61⟩
def midCapTree373 : OutwardMidTree := .leaf
theorem midCapPass373 : midCapTree373.check midCapBox373=true := by
  decide +kernel
theorem midCapCert373 : midCapBox373.Certified :=
  outward_mid_tree_sound midCapTree373 midCapPass373

def midCapBox375 : OutwardMidBox := ⟨0,32,96,120,61,118⟩
def midCapTree375 : OutwardMidTree := (.splitQ 108 (.splitT 72 .leaf (.splitT 106 .leaf (.splitP 24 .leaf .leaf))) (.splitT 72 .leaf (.splitT 106 .leaf (.splitP 24 .leaf .leaf))))
theorem midCapPass375 : midCapTree375.check midCapBox375=true := by
  decide +kernel
theorem midCapCert375 : midCapBox375.Certified :=
  outward_mid_tree_sound midCapTree375 midCapPass375

def midCapBox376 : OutwardMidBox := ⟨0,32,96,120,118,148⟩
def midCapTree376 : OutwardMidTree := (.splitQ 108 (.splitP 24 (.splitT 136 (.splitP 18 (.splitQ 102 .leaf .leaf) .leaf) (.splitP 12 .leaf (.splitQ 102 .leaf .leaf))) (.splitT 136 (.splitQ 102 .leaf .leaf) (.splitQ 102 .leaf .leaf))) (.splitP 24 (.splitT 136 (.splitP 12 .leaf (.splitQ 114 .leaf .leaf)) (.splitP 12 .leaf (.splitQ 114 .leaf .leaf))) (.splitT 136 (.splitT 128 .leaf .leaf) (.splitQ 114 .leaf .leaf))))
theorem midCapPass376 : midCapTree376.check midCapBox376=true := by
  decide +kernel
theorem midCapCert376 : midCapBox376.Certified :=
  outward_mid_tree_sound midCapTree376 midCapPass376

def midCapBox380 : OutwardMidBox := ⟨0,16,96,108,148,196⟩
def midCapTree380 : OutwardMidTree := (.splitT 172 (.splitT 160 (.splitQ 102 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 102 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitP 8 (.splitT 184 (.splitQ 102 .leaf .leaf) (.splitQ 102 .leaf .leaf)) (.splitT 184 (.splitQ 102 .leaf .leaf) (.splitQ 102 .leaf .leaf))))
theorem midCapPass380 : midCapTree380.check midCapBox380=true := by
  decide +kernel
theorem midCapCert380 : midCapBox380.Certified :=
  outward_mid_tree_sound midCapTree380 midCapPass380

def midCapBox381 : OutwardMidBox := ⟨16,32,96,108,148,196⟩
def midCapTree381 : OutwardMidTree := (.splitT 172 (.splitP 24 (.splitT 160 (.splitQ 102 .leaf .leaf) (.splitQ 102 .leaf .leaf)) (.splitT 160 (.splitQ 102 .leaf .leaf) (.splitQ 102 .leaf .leaf))) (.splitP 24 (.splitQ 102 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf)) (.splitQ 102 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass381 : midCapTree381.check midCapBox381=true := by
  decide +kernel
theorem midCapCert381 : midCapBox381.Certified :=
  outward_mid_tree_sound midCapTree381 midCapPass381

def midCapBox383 : OutwardMidBox := ⟨0,16,108,120,148,196⟩
def midCapTree383 : OutwardMidTree := (.splitT 172 (.splitT 160 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))) (.splitP 8 (.splitT 184 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf)) (.splitT 184 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))))
theorem midCapPass383 : midCapTree383.check midCapBox383=true := by
  decide +kernel
theorem midCapCert383 : midCapBox383.Certified :=
  outward_mid_tree_sound midCapTree383 midCapPass383

def midCapBox384 : OutwardMidBox := ⟨16,32,108,120,148,196⟩
def midCapTree384 : OutwardMidTree := (.splitT 172 (.splitP 24 (.splitT 160 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf)) (.splitT 160 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))) (.splitP 24 (.splitT 184 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf)) (.splitT 184 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))))
theorem midCapPass384 : midCapTree384.check midCapBox384=true := by
  decide +kernel
theorem midCapCert384 : midCapBox384.Certified :=
  outward_mid_tree_sound midCapTree384 midCapPass384

def midCapBox387 : OutwardMidBox := ⟨0,16,96,108,196,244⟩
def midCapTree387 : OutwardMidTree := (.splitT 220 (.splitP 8 (.splitQ 102 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 102 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 8 (.splitQ 102 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 102 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf))))
theorem midCapPass387 : midCapTree387.check midCapBox387=true := by
  decide +kernel
theorem midCapCert387 : midCapBox387.Certified :=
  outward_mid_tree_sound midCapTree387 midCapPass387

def midCapBox388 : OutwardMidBox := ⟨0,16,108,120,196,244⟩
def midCapTree388 : OutwardMidTree := (.splitT 220 (.splitP 8 (.splitT 208 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf)) (.splitT 208 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))) (.splitP 8 (.splitQ 114 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 114 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf))))
theorem midCapPass388 : midCapTree388.check midCapBox388=true := by
  decide +kernel
theorem midCapCert388 : midCapBox388.Certified :=
  outward_mid_tree_sound midCapTree388 midCapPass388

end SharpKL
