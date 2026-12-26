import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox390 : OutwardMidBox := ⟨16,32,96,108,196,244⟩
def midCapTree390 : OutwardMidTree := (.splitT 220 (.splitP 24 (.splitQ 102 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 102 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 24 (.splitQ 102 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 102 (.splitT 232 .leaf .leaf) .leaf)))
theorem midCapPass390 : midCapTree390.check midCapBox390=true := by
  decide +kernel
theorem midCapCert390 : midCapBox390.Certified :=
  outward_mid_tree_sound midCapTree390 midCapPass390

def midCapBox391 : OutwardMidBox := ⟨16,32,108,120,196,244⟩
def midCapTree391 : OutwardMidTree := (.splitT 220 (.splitP 24 (.splitQ 114 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 114 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 24 (.splitQ 114 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 114 .leaf .leaf)))
theorem midCapPass391 : midCapTree391.check midCapBox391=true := by
  decide +kernel
theorem midCapCert391 : midCapBox391.Certified :=
  outward_mid_tree_sound midCapTree391 midCapPass391

def midCapBox394 : OutwardMidBox := ⟨0,32,120,136,0,148⟩
def midCapTree394 : OutwardMidTree := (.splitT 48 .leaf (.splitT 61 .leaf (.splitT 118 (.splitT 72 .leaf (.splitT 106 .leaf (.splitP 24 .leaf .leaf))) (.splitP 24 (.splitT 136 (.splitP 18 (.splitQ 128 .leaf .leaf) .leaf) (.splitP 12 .leaf (.splitQ 128 .leaf .leaf))) (.splitT 136 (.splitQ 128 .leaf .leaf) (.splitQ 128 .leaf .leaf))))))
theorem midCapPass394 : midCapTree394.check midCapBox394=true := by
  decide +kernel
theorem midCapCert394 : midCapBox394.Certified :=
  outward_mid_tree_sound midCapTree394 midCapPass394

def midCapBox395 : OutwardMidBox := ⟨0,32,136,160,0,148⟩
def midCapTree395 : OutwardMidTree := (.splitT 48 .leaf (.splitT 61 .leaf (.splitT 118 (.splitQ 148 (.splitT 72 .leaf (.splitT 106 .leaf .leaf)) (.splitT 72 .leaf (.splitT 106 .leaf .leaf))) (.splitP 24 (.splitQ 148 (.splitT 136 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf)) (.splitT 136 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))) (.splitT 136 (.splitQ 148 .leaf .leaf) (.splitQ 148 .leaf .leaf))))))
theorem midCapPass395 : midCapTree395.check midCapBox395=true := by
  decide +kernel
theorem midCapCert395 : midCapBox395.Certified :=
  outward_mid_tree_sound midCapTree395 midCapPass395

def midCapBox399 : OutwardMidBox := ⟨0,16,120,136,148,196⟩
def midCapTree399 : OutwardMidTree := (.splitT 172 (.splitQ 128 (.splitT 160 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 160 .leaf (.splitP 8 .leaf .leaf))) (.splitQ 128 (.splitP 8 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf)) (.splitP 8 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass399 : midCapTree399.check midCapBox399=true := by
  decide +kernel
theorem midCapCert399 : midCapBox399.Certified :=
  outward_mid_tree_sound midCapTree399 midCapPass399

def midCapBox400 : OutwardMidBox := ⟨16,32,120,136,148,196⟩
def midCapTree400 : OutwardMidTree := (.splitT 172 (.splitP 24 (.splitT 160 (.splitQ 128 .leaf .leaf) (.splitQ 128 .leaf .leaf)) (.splitQ 128 (.splitT 160 .leaf .leaf) (.splitT 160 .leaf .leaf))) (.splitP 24 (.splitQ 128 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf)) (.splitQ 128 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass400 : midCapTree400.check midCapBox400=true := by
  decide +kernel
theorem midCapCert400 : midCapBox400.Certified :=
  outward_mid_tree_sound midCapTree400 midCapPass400

def midCapBox402 : OutwardMidBox := ⟨0,16,136,160,148,196⟩
def midCapTree402 : OutwardMidTree := (.splitT 172 (.splitQ 148 (.splitT 160 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 160 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 148 (.splitP 8 (.splitT 184 .leaf (.splitQ 140 .leaf .leaf)) (.splitT 184 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitP 8 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass402 : midCapTree402.check midCapBox402=true := by
  decide +kernel
theorem midCapCert402 : midCapBox402.Certified :=
  outward_mid_tree_sound midCapTree402 midCapPass402

def midCapBox403 : OutwardMidBox := ⟨16,32,136,160,148,196⟩
def midCapTree403 : OutwardMidTree := (.splitT 172 (.splitQ 148 (.splitP 24 (.splitT 160 .leaf .leaf) (.splitT 160 .leaf .leaf)) (.splitP 24 (.splitT 160 .leaf .leaf) (.splitT 160 .leaf .leaf))) (.splitQ 148 (.splitP 24 (.splitT 184 .leaf (.splitP 20 .leaf .leaf)) (.splitT 184 .leaf .leaf)) (.splitP 24 (.splitT 184 .leaf .leaf) (.splitT 184 .leaf .leaf))))
theorem midCapPass403 : midCapTree403.check midCapBox403=true := by
  decide +kernel
theorem midCapCert403 : midCapBox403.Certified :=
  outward_mid_tree_sound midCapTree403 midCapPass403

def midCapBox406 : OutwardMidBox := ⟨0,16,120,136,196,244⟩
def midCapTree406 : OutwardMidTree := (.splitT 220 (.splitP 8 (.splitQ 128 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 128 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 8 (.splitQ 128 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 128 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf))))
theorem midCapPass406 : midCapTree406.check midCapBox406=true := by
  decide +kernel
theorem midCapCert406 : midCapBox406.Certified :=
  outward_mid_tree_sound midCapTree406 midCapPass406

def midCapBox407 : OutwardMidBox := ⟨16,32,120,136,196,244⟩
def midCapTree407 : OutwardMidTree := (.splitT 220 (.splitP 24 (.splitQ 128 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf)) (.splitQ 128 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitP 24 (.splitQ 128 (.splitT 232 .leaf .leaf) (.splitT 232 .leaf .leaf)) (.splitQ 128 (.splitT 232 .leaf .leaf) .leaf)))
theorem midCapPass407 : midCapTree407.check midCapBox407=true := by
  decide +kernel
theorem midCapCert407 : midCapBox407.Certified :=
  outward_mid_tree_sound midCapTree407 midCapPass407

def midCapBox410 : OutwardMidBox := ⟨0,16,136,160,196,220⟩
def midCapTree410 : OutwardMidTree := (.splitQ 148 (.splitP 8 (.splitT 208 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf)) (.splitT 208 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitP 8 (.splitT 208 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf .leaf)) (.splitT 208 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))))
theorem midCapPass410 : midCapTree410.check midCapBox410=true := by
  decide +kernel
theorem midCapCert410 : midCapBox410.Certified :=
  outward_mid_tree_sound midCapTree410 midCapPass410

def midCapBox411 : OutwardMidBox := ⟨0,16,136,160,220,244⟩
def midCapTree411 : OutwardMidTree := (.splitQ 148 (.splitP 8 (.splitT 232 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf)) (.splitT 232 (.splitQ 140 .leaf .leaf) (.splitQ 140 .leaf .leaf))) (.splitP 8 (.splitT 232 (.splitQ 152 .leaf .leaf) (.splitQ 152 .leaf .leaf)) (.splitT 232 .leaf .leaf)))
theorem midCapPass411 : midCapTree411.check midCapBox411=true := by
  decide +kernel
theorem midCapCert411 : midCapBox411.Certified :=
  outward_mid_tree_sound midCapTree411 midCapPass411

def midCapBox412 : OutwardMidBox := ⟨16,32,136,160,196,244⟩
def midCapTree412 : OutwardMidTree := (.splitT 220 (.splitQ 148 (.splitP 24 (.splitT 208 (.splitP 20 .leaf .leaf) .leaf) (.splitT 208 .leaf .leaf)) (.splitP 24 (.splitT 208 .leaf .leaf) (.splitT 208 .leaf .leaf))) (.splitQ 148 (.splitP 24 (.splitT 232 .leaf .leaf) (.splitP 28 .leaf .leaf)) (.splitP 24 (.splitT 232 .leaf .leaf) (.splitP 28 .leaf .leaf))))
theorem midCapPass412 : midCapTree412.check midCapBox412=true := by
  decide +kernel
theorem midCapCert412 : midCapBox412.Certified :=
  outward_mid_tree_sound midCapTree412 midCapPass412

def midCapBox418 : OutwardMidBox := ⟨0,16,96,108,244,296⟩
def midCapTree418 : OutwardMidTree := (.splitT 264 (.splitP 8 (.splitQ 102 (.splitT 252 .leaf .leaf) (.splitT 252 .leaf .leaf)) (.splitQ 102 (.splitT 252 .leaf .leaf) .leaf)) (.splitP 8 (.splitQ 102 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf)) (.splitQ 102 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))))
theorem midCapPass418 : midCapTree418.check midCapBox418=true := by
  decide +kernel
theorem midCapCert418 : midCapBox418.Certified :=
  outward_mid_tree_sound midCapTree418 midCapPass418

def midCapBox419 : OutwardMidBox := ⟨0,16,108,120,244,296⟩
def midCapTree419 : OutwardMidTree := (.splitT 264 (.splitP 8 (.splitQ 114 (.splitT 252 .leaf .leaf) (.splitT 252 .leaf .leaf)) (.splitQ 114 .leaf .leaf)) (.splitP 8 (.splitQ 114 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf)) (.splitQ 114 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))))
theorem midCapPass419 : midCapTree419.check midCapBox419=true := by
  decide +kernel
theorem midCapCert419 : midCapBox419.Certified :=
  outward_mid_tree_sound midCapTree419 midCapPass419

def midCapBox420 : OutwardMidBox := ⟨16,32,96,120,244,296⟩
def midCapTree420 : OutwardMidTree := (.splitQ 108 (.splitP 24 (.splitT 264 (.splitQ 102 .leaf .leaf) (.splitQ 102 (.splitT 280 .leaf .leaf) (.splitT 280 .leaf .leaf))) (.splitT 264 (.splitQ 102 .leaf .leaf) (.splitQ 102 .leaf .leaf))) (.splitP 24 (.splitT 264 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf)) (.splitT 264 (.splitQ 114 .leaf .leaf) (.splitQ 114 .leaf .leaf))))
theorem midCapPass420 : midCapTree420.check midCapBox420=true := by
  decide +kernel
theorem midCapCert420 : midCapBox420.Certified :=
  outward_mid_tree_sound midCapTree420 midCapPass420

end SharpKL
