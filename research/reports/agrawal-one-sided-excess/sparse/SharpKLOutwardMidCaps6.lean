import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox198 : OutwardMidBox := ⟨0,16,36,41,912,1248⟩
def midCapTree198 : OutwardMidTree := (.splitQ 38 (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitT 1120 .leaf .leaf))) (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitQ 39 .leaf .leaf))))
theorem midCapPass198 : midCapTree198.check midCapBox198=true := by
  decide +kernel
theorem midCapCert198 : midCapBox198.Certified :=
  outward_mid_tree_sound midCapTree198 midCapPass198

def midCapBox199 : OutwardMidBox := ⟨16,32,36,41,912,1248⟩
def midCapTree199 : OutwardMidTree := (.splitQ 38 (.splitP 24 (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf)) (.splitT 1024 .leaf (.splitQ 37 .leaf .leaf))) (.splitP 24 (.splitT 1120 (.splitT 1024 .leaf .leaf) (.splitQ 39 .leaf .leaf)) (.splitT 1120 (.splitQ 39 .leaf (.splitT 1024 .leaf .leaf)) (.splitQ 39 .leaf .leaf))))
theorem midCapPass199 : midCapTree199.check midCapBox199=true := by
  decide +kernel
theorem midCapCert199 : midCapBox199.Certified :=
  outward_mid_tree_sound midCapTree199 midCapPass199

def midCapBox202 : OutwardMidBox := ⟨0,32,41,45,688,912⟩
def midCapTree202 : OutwardMidTree := (.splitP 16 (.splitT 800 (.splitQ 43 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 43 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 800 (.splitQ 43 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitQ 43 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass202 : midCapTree202.check midCapBox202=true := by
  decide +kernel
theorem midCapCert202 : midCapBox202.Certified :=
  outward_mid_tree_sound midCapTree202 midCapPass202

def midCapBox203 : OutwardMidBox := ⟨0,32,45,50,688,912⟩
def midCapTree203 : OutwardMidTree := (.splitP 16 (.splitT 800 (.splitQ 47 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 47 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 800 (.splitQ 47 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitQ 47 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass203 : midCapTree203.check midCapBox203=true := by
  decide +kernel
theorem midCapCert203 : midCapBox203.Certified :=
  outward_mid_tree_sound midCapTree203 midCapPass203

def midCapBox205 : OutwardMidBox := ⟨0,32,41,45,912,1248⟩
def midCapTree205 : OutwardMidTree := (.splitP 16 (.splitQ 43 (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 43 (.splitP 24 (.splitT 1024 .leaf .leaf) (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf))) (.splitP 24 (.splitT 1024 .leaf .leaf) (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf)))))
theorem midCapPass205 : midCapTree205.check midCapBox205=true := by
  decide +kernel
theorem midCapCert205 : midCapBox205.Certified :=
  outward_mid_tree_sound midCapTree205 midCapPass205

def midCapBox206 : OutwardMidBox := ⟨0,32,45,50,912,1248⟩
def midCapTree206 : OutwardMidTree := (.splitP 16 (.splitQ 47 (.splitT 1024 .leaf (.splitP 8 .leaf .leaf)) (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitT 1120 .leaf .leaf)))) (.splitQ 47 (.splitP 24 (.splitT 1024 .leaf .leaf) (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf))) (.splitP 24 (.splitT 1024 .leaf (.splitT 1120 .leaf .leaf)) (.splitT 1120 (.splitT 1024 .leaf .leaf) .leaf))))
theorem midCapPass206 : midCapTree206.check midCapBox206=true := by
  decide +kernel
theorem midCapCert206 : midCapBox206.Certified :=
  outward_mid_tree_sound midCapTree206 midCapPass206

def midCapBox211 : OutwardMidBox := ⟨0,16,50,59,376,488⟩
def midCapTree211 : OutwardMidTree := (.splitT 432 (.splitQ 54 (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf)) (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf))) (.splitQ 54 (.splitP 8 (.splitQ 52 .leaf .leaf) .leaf) (.splitP 8 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf))))
theorem midCapPass211 : midCapTree211.check midCapBox211=true := by
  decide +kernel
theorem midCapCert211 : midCapBox211.Certified :=
  outward_mid_tree_sound midCapTree211 midCapPass211

def midCapBox212 : OutwardMidBox := ⟨16,32,50,59,376,488⟩
def midCapTree212 : OutwardMidTree := (.splitQ 54 (.splitT 432 (.splitP 24 (.splitT 400 .leaf .leaf) (.splitQ 52 .leaf .leaf)) (.splitP 24 .leaf .leaf)) (.splitT 432 (.splitP 24 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf)) (.splitP 24 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf))))
theorem midCapPass212 : midCapTree212.check midCapBox212=true := by
  decide +kernel
theorem midCapCert212 : midCapBox212.Certified :=
  outward_mid_tree_sound midCapTree212 midCapPass212

def midCapBox214 : OutwardMidBox := ⟨0,16,50,59,488,688⟩
def midCapTree214 : OutwardMidTree := (.splitT 576 (.splitQ 54 (.splitP 8 (.splitQ 52 .leaf .leaf) (.splitQ 52 .leaf .leaf)) (.splitP 8 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf))) (.splitQ 54 (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)) (.splitP 8 (.splitT 624 .leaf .leaf) (.splitQ 56 .leaf .leaf))))
theorem midCapPass214 : midCapTree214.check midCapBox214=true := by
  decide +kernel
theorem midCapCert214 : midCapBox214.Certified :=
  outward_mid_tree_sound midCapTree214 midCapPass214

def midCapBox215 : OutwardMidBox := ⟨16,32,50,59,488,688⟩
def midCapTree215 : OutwardMidTree := (.splitQ 54 (.splitT 576 (.splitP 24 (.splitQ 52 .leaf .leaf) (.splitQ 52 .leaf .leaf)) (.splitP 24 (.splitQ 52 .leaf .leaf) (.splitQ 52 .leaf .leaf))) (.splitT 576 (.splitP 24 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf)) (.splitP 24 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf))))
theorem midCapPass215 : midCapTree215.check midCapBox215=true := by
  decide +kernel
theorem midCapCert215 : midCapBox215.Certified :=
  outward_mid_tree_sound midCapTree215 midCapPass215

def midCapBox218 : OutwardMidBox := ⟨0,16,59,72,376,488⟩
def midCapTree218 : OutwardMidTree := (.splitQ 66 (.splitT 432 (.splitP 8 (.splitQ 62 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf)) (.splitQ 62 .leaf (.splitT 400 .leaf .leaf))) (.splitP 8 (.splitQ 62 .leaf .leaf) (.splitQ 62 .leaf .leaf))) (.splitT 432 (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf)) (.splitP 8 (.splitT 456 .leaf .leaf) (.splitQ 68 .leaf .leaf))))
theorem midCapPass218 : midCapTree218.check midCapBox218=true := by
  decide +kernel
theorem midCapCert218 : midCapBox218.Certified :=
  outward_mid_tree_sound midCapTree218 midCapPass218

def midCapBox219 : OutwardMidBox := ⟨16,32,59,72,376,488⟩
def midCapTree219 : OutwardMidTree := (.splitQ 66 (.splitT 432 (.splitP 24 (.splitQ 62 .leaf .leaf) (.splitQ 62 .leaf .leaf)) (.splitP 24 (.splitQ 62 .leaf .leaf) (.splitQ 62 .leaf .leaf))) (.splitT 432 (.splitP 24 (.splitT 400 .leaf .leaf) (.splitQ 68 .leaf .leaf)) (.splitP 24 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf))))
theorem midCapPass219 : midCapTree219.check midCapBox219=true := by
  decide +kernel
theorem midCapCert219 : midCapBox219.Certified :=
  outward_mid_tree_sound midCapTree219 midCapPass219

def midCapBox221 : OutwardMidBox := ⟨0,32,59,66,488,688⟩
def midCapTree221 : OutwardMidTree := (.splitP 16 (.splitT 576 (.splitQ 62 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))) (.splitQ 62 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)))) (.splitT 576 (.splitP 24 (.splitQ 62 .leaf .leaf) (.splitQ 62 .leaf .leaf)) (.splitQ 62 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitT 624 .leaf .leaf) (.splitQ 64 .leaf .leaf)))))
theorem midCapPass221 : midCapTree221.check midCapBox221=true := by
  decide +kernel
theorem midCapCert221 : midCapBox221.Certified :=
  outward_mid_tree_sound midCapTree221 midCapPass221

def midCapBox222 : OutwardMidBox := ⟨0,32,66,72,488,688⟩
def midCapTree222 : OutwardMidTree := (.splitP 16 (.splitT 576 (.splitP 8 (.splitT 544 (.splitQ 68 .leaf .leaf) .leaf) (.splitQ 68 .leaf .leaf)) (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf))) (.splitT 576 (.splitP 24 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf)) (.splitP 24 (.splitT 624 .leaf .leaf) (.splitQ 68 .leaf .leaf))))
theorem midCapPass222 : midCapTree222.check midCapBox222=true := by
  decide +kernel
theorem midCapCert222 : midCapBox222.Certified :=
  outward_mid_tree_sound midCapTree222 midCapPass222

def midCapBox226 : OutwardMidBox := ⟨0,32,50,54,688,912⟩
def midCapTree226 : OutwardMidTree := (.splitP 16 (.splitT 800 (.splitP 8 (.splitQ 52 .leaf .leaf) (.splitQ 52 .leaf .leaf)) (.splitP 8 .leaf .leaf)) (.splitT 800 (.splitP 24 (.splitQ 52 .leaf .leaf) (.splitQ 52 .leaf .leaf)) (.splitP 24 (.splitQ 52 .leaf .leaf) (.splitQ 52 .leaf .leaf))))
theorem midCapPass226 : midCapTree226.check midCapBox226=true := by
  decide +kernel
theorem midCapCert226 : midCapBox226.Certified :=
  outward_mid_tree_sound midCapTree226 midCapPass226

def midCapBox227 : OutwardMidBox := ⟨0,32,54,59,688,912⟩
def midCapTree227 : OutwardMidTree := (.splitP 16 (.splitT 800 (.splitP 8 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf)) (.splitP 8 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf))) (.splitT 800 (.splitP 24 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf)) (.splitP 24 (.splitQ 56 .leaf .leaf) (.splitQ 56 .leaf .leaf))))
theorem midCapPass227 : midCapTree227.check midCapBox227=true := by
  decide +kernel
theorem midCapCert227 : midCapBox227.Certified :=
  outward_mid_tree_sound midCapTree227 midCapPass227

end SharpKL
