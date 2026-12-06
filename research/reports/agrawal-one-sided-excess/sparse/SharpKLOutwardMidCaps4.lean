import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox134 : OutwardMidBox := ⟨0,16,56,62,204,264⟩
def midCapTree134 : OutwardMidTree := (.splitT 232 (.splitP 8 (.splitT 216 (.splitQ 59 (.splitP 4 .leaf .leaf) .leaf) (.splitQ 59 (.splitT 224 .leaf .leaf) (.splitT 224 .leaf .leaf))) (.splitT 216 (.splitQ 59 .leaf .leaf) (.splitQ 59 (.splitT 224 .leaf .leaf) .leaf))) (.splitP 8 (.splitT 244 (.splitQ 59 .leaf .leaf) (.splitQ 59 (.splitT 252 .leaf .leaf) (.splitT 252 .leaf .leaf))) (.splitQ 59 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf))))
theorem midCapPass134 : midCapTree134.check midCapBox134=true := by
  decide +kernel
theorem midCapCert134 : midCapBox134.Certified :=
  outward_mid_tree_sound midCapTree134 midCapPass134

def midCapBox136 : OutwardMidBox := ⟨0,16,62,72,204,232⟩
def midCapTree136 : OutwardMidTree := (.splitQ 66 (.splitP 8 (.splitT 216 (.splitQ 64 .leaf .leaf) (.splitT 224 .leaf .leaf)) (.splitT 216 .leaf (.splitT 224 .leaf .leaf))) (.splitP 8 (.splitT 216 (.splitQ 68 .leaf (.splitP 4 .leaf .leaf)) (.splitQ 68 .leaf (.splitT 224 .leaf .leaf))) (.splitT 216 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf (.splitT 224 .leaf .leaf)))))
theorem midCapPass136 : midCapTree136.check midCapBox136=true := by
  decide +kernel
theorem midCapCert136 : midCapBox136.Certified :=
  outward_mid_tree_sound midCapTree136 midCapPass136

def midCapBox137 : OutwardMidBox := ⟨0,16,62,72,232,264⟩
def midCapTree137 : OutwardMidTree := (.splitQ 66 (.splitP 8 (.splitT 244 (.splitQ 64 .leaf .leaf) (.splitT 252 .leaf .leaf)) (.splitT 244 .leaf (.splitT 252 .leaf .leaf))) (.splitP 8 (.splitT 244 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf (.splitT 252 .leaf .leaf))) (.splitT 244 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf (.splitT 252 .leaf .leaf)))))
theorem midCapPass137 : midCapTree137.check midCapBox137=true := by
  decide +kernel
theorem midCapCert137 : midCapBox137.Certified :=
  outward_mid_tree_sound midCapTree137 midCapPass137

def midCapBox139 : OutwardMidBox := ⟨16,32,56,62,204,264⟩
def midCapTree139 : OutwardMidTree := (.splitT 232 (.splitP 24 (.splitT 216 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf)) (.splitQ 59 (.splitT 216 .leaf .leaf) (.splitT 216 .leaf .leaf))) (.splitP 24 (.splitQ 59 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf)) (.splitQ 59 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf))))
theorem midCapPass139 : midCapTree139.check midCapBox139=true := by
  decide +kernel
theorem midCapCert139 : midCapBox139.Certified :=
  outward_mid_tree_sound midCapTree139 midCapPass139

def midCapBox140 : OutwardMidBox := ⟨16,32,62,72,204,264⟩
def midCapTree140 : OutwardMidTree := (.splitT 232 (.splitP 24 (.splitQ 66 (.splitT 216 .leaf .leaf) (.splitT 216 (.splitP 20 .leaf .leaf) (.splitQ 68 .leaf .leaf))) (.splitQ 66 (.splitT 216 .leaf .leaf) (.splitT 216 .leaf (.splitP 28 .leaf .leaf)))) (.splitP 24 (.splitQ 66 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf (.splitQ 68 .leaf .leaf))) (.splitQ 66 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf (.splitP 28 .leaf .leaf)))))
theorem midCapPass140 : midCapTree140.check midCapBox140=true := by
  decide +kernel
theorem midCapCert140 : midCapBox140.Certified :=
  outward_mid_tree_sound midCapTree140 midCapPass140

def midCapBox144 : OutwardMidBox := ⟨0,16,56,62,264,320⟩
def midCapTree144 : OutwardMidTree := (.splitT 288 (.splitP 8 (.splitQ 59 (.splitT 272 .leaf .leaf) (.splitT 272 .leaf .leaf)) (.splitQ 59 .leaf .leaf)) (.splitP 8 (.splitQ 59 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitQ 59 (.splitT 304 .leaf .leaf) .leaf)))
theorem midCapPass144 : midCapTree144.check midCapBox144=true := by
  decide +kernel
theorem midCapCert144 : midCapBox144.Certified :=
  outward_mid_tree_sound midCapTree144 midCapPass144

def midCapBox145 : OutwardMidBox := ⟨0,16,62,72,264,320⟩
def midCapTree145 : OutwardMidTree := (.splitT 288 (.splitQ 66 (.splitP 8 (.splitT 272 .leaf .leaf) (.splitQ 64 .leaf .leaf)) (.splitP 8 (.splitQ 68 .leaf (.splitT 272 .leaf .leaf)) (.splitQ 68 .leaf (.splitP 12 .leaf .leaf)))) (.splitQ 66 (.splitP 8 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitP 8 (.splitT 304 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf)) (.splitT 304 .leaf .leaf))))
theorem midCapPass145 : midCapTree145.check midCapBox145=true := by
  decide +kernel
theorem midCapCert145 : midCapBox145.Certified :=
  outward_mid_tree_sound midCapTree145 midCapPass145

def midCapBox146 : OutwardMidBox := ⟨16,32,56,72,264,320⟩
def midCapTree146 : OutwardMidTree := (.splitQ 62 (.splitP 24 (.splitT 288 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf)) (.splitT 288 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf))) (.splitP 24 (.splitT 288 (.splitQ 66 .leaf (.splitQ 68 .leaf .leaf)) (.splitQ 66 .leaf (.splitT 304 .leaf .leaf))) (.splitQ 66 (.splitT 288 .leaf .leaf) (.splitT 288 (.splitP 28 .leaf .leaf) (.splitQ 68 .leaf .leaf)))))
theorem midCapPass146 : midCapTree146.check midCapBox146=true := by
  decide +kernel
theorem midCapCert146 : midCapBox146.Certified :=
  outward_mid_tree_sound midCapTree146 midCapPass146

def midCapBox148 : OutwardMidBox := ⟨0,16,56,72,320,376⟩
def midCapTree148 : OutwardMidTree := (.splitQ 62 (.splitT 344 (.splitP 8 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf)) (.splitP 8 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf))) (.splitQ 66 (.splitT 344 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 344 (.splitP 8 (.splitQ 68 .leaf .leaf) .leaf) (.splitP 8 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf)))))
theorem midCapPass148 : midCapTree148.check midCapBox148=true := by
  decide +kernel
theorem midCapCert148 : midCapBox148.Certified :=
  outward_mid_tree_sound midCapTree148 midCapPass148

def midCapBox149 : OutwardMidBox := ⟨16,32,56,72,320,376⟩
def midCapTree149 : OutwardMidTree := (.splitQ 62 (.splitP 24 (.splitT 344 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf)) (.splitQ 59 .leaf .leaf)) (.splitQ 66 (.splitP 24 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf)) (.splitP 24 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf))))
theorem midCapPass149 : midCapTree149.check midCapBox149=true := by
  decide +kernel
theorem midCapCert149 : midCapBox149.Certified :=
  outward_mid_tree_sound midCapTree149 midCapPass149

def midCapBox154 : OutwardMidBox := ⟨0,16,72,84,204,232⟩
def midCapTree154 : OutwardMidTree := (.splitQ 78 (.splitP 8 (.splitT 216 (.splitQ 74 .leaf .leaf) (.splitT 224 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf .leaf))) (.splitT 216 (.splitP 12 .leaf .leaf) (.splitQ 74 .leaf .leaf))) (.splitP 8 (.splitT 216 (.splitP 4 .leaf .leaf) (.splitT 224 .leaf .leaf)) (.splitT 216 (.splitP 12 .leaf .leaf) (.splitT 224 .leaf .leaf))))
theorem midCapPass154 : midCapTree154.check midCapBox154=true := by
  decide +kernel
theorem midCapCert154 : midCapBox154.Certified :=
  outward_mid_tree_sound midCapTree154 midCapPass154

def midCapBox155 : OutwardMidBox := ⟨0,16,72,84,232,264⟩
def midCapTree155 : OutwardMidTree := (.splitQ 78 (.splitP 8 (.splitT 244 (.splitQ 74 .leaf .leaf) (.splitT 252 .leaf (.splitQ 74 .leaf .leaf))) (.splitT 244 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf .leaf))) (.splitP 8 (.splitT 244 (.splitP 4 .leaf .leaf) (.splitT 252 .leaf (.splitQ 80 .leaf .leaf))) (.splitT 244 .leaf (.splitP 12 .leaf .leaf))))
theorem midCapPass155 : midCapTree155.check midCapBox155=true := by
  decide +kernel
theorem midCapCert155 : midCapBox155.Certified :=
  outward_mid_tree_sound midCapTree155 midCapPass155

def midCapBox156 : OutwardMidBox := ⟨16,32,72,84,204,264⟩
def midCapTree156 : OutwardMidTree := (.splitT 232 (.splitQ 78 (.splitP 24 (.splitT 216 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 216 .leaf .leaf)) (.splitP 24 (.splitT 216 .leaf (.splitP 20 .leaf .leaf)) (.splitT 216 .leaf .leaf))) (.splitQ 78 (.splitP 24 (.splitT 244 .leaf (.splitP 20 .leaf .leaf)) (.splitT 244 .leaf .leaf)) (.splitP 24 (.splitT 244 .leaf (.splitP 20 .leaf .leaf)) (.splitT 244 .leaf .leaf))))
theorem midCapPass156 : midCapTree156.check midCapBox156=true := by
  decide +kernel
theorem midCapCert156 : midCapBox156.Certified :=
  outward_mid_tree_sound midCapTree156 midCapPass156

def midCapBox159 : OutwardMidBox := ⟨0,16,84,96,204,232⟩
def midCapTree159 : OutwardMidTree := (.splitQ 90 (.splitP 8 (.splitT 216 (.splitP 4 .leaf .leaf) (.splitT 224 .leaf .leaf)) (.splitT 216 (.splitP 12 .leaf .leaf) (.splitT 224 .leaf .leaf))) (.splitP 8 (.splitT 216 (.splitP 4 .leaf .leaf) (.splitT 224 .leaf .leaf)) (.splitT 216 .leaf (.splitT 224 .leaf .leaf))))
theorem midCapPass159 : midCapTree159.check midCapBox159=true := by
  decide +kernel
theorem midCapCert159 : midCapBox159.Certified :=
  outward_mid_tree_sound midCapTree159 midCapPass159

def midCapBox160 : OutwardMidBox := ⟨0,16,84,96,232,264⟩
def midCapTree160 : OutwardMidTree := (.splitQ 90 (.splitP 8 (.splitT 244 (.splitP 4 .leaf .leaf) (.splitT 252 .leaf .leaf)) (.splitT 244 .leaf (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitT 244 .leaf (.splitT 252 .leaf .leaf)) (.splitT 244 .leaf (.splitT 252 .leaf .leaf))))
theorem midCapPass160 : midCapTree160.check midCapBox160=true := by
  decide +kernel
theorem midCapCert160 : midCapBox160.Certified :=
  outward_mid_tree_sound midCapTree160 midCapPass160

def midCapBox161 : OutwardMidBox := ⟨16,32,84,96,204,264⟩
def midCapTree161 : OutwardMidTree := (.splitT 232 (.splitP 24 (.splitQ 90 (.splitT 216 .leaf .leaf) (.splitT 216 .leaf .leaf)) (.splitQ 90 (.splitT 216 .leaf .leaf) (.splitT 216 .leaf .leaf))) (.splitP 24 (.splitQ 90 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf)) (.splitQ 90 (.splitT 244 .leaf .leaf) (.splitT 244 .leaf .leaf))))
theorem midCapPass161 : midCapTree161.check midCapBox161=true := by
  decide +kernel
theorem midCapCert161 : midCapBox161.Certified :=
  outward_mid_tree_sound midCapTree161 midCapPass161

end SharpKL
