import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox165 : OutwardMidBox := ⟨0,16,72,84,264,320⟩
def midCapTree165 : OutwardMidTree := (.splitQ 78 (.splitT 288 (.splitP 8 (.splitQ 74 .leaf (.splitT 272 .leaf .leaf)) (.splitQ 74 .leaf .leaf)) (.splitP 8 (.splitT 304 (.splitQ 74 .leaf .leaf) .leaf) (.splitT 304 .leaf .leaf))) (.splitT 288 (.splitP 8 (.splitT 272 .leaf (.splitQ 80 .leaf .leaf)) (.splitP 12 .leaf .leaf)) (.splitP 8 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf))))
theorem midCapPass165 : midCapTree165.check midCapBox165=true := by
  decide +kernel
theorem midCapCert165 : midCapBox165.Certified :=
  outward_mid_tree_sound midCapTree165 midCapPass165

def midCapBox166 : OutwardMidBox := ⟨0,16,72,84,320,376⟩
def midCapTree166 : OutwardMidTree := (.splitQ 78 (.splitT 344 (.splitP 8 (.splitQ 74 .leaf .leaf) .leaf) (.splitP 8 (.splitT 360 .leaf .leaf) .leaf)) (.splitT 344 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 360 .leaf .leaf) .leaf)))
theorem midCapPass166 : midCapTree166.check midCapBox166=true := by
  decide +kernel
theorem midCapCert166 : midCapBox166.Certified :=
  outward_mid_tree_sound midCapTree166 midCapPass166

def midCapBox167 : OutwardMidBox := ⟨16,32,72,84,264,376⟩
def midCapTree167 : OutwardMidTree := (.splitT 320 (.splitQ 78 (.splitP 24 (.splitT 288 (.splitP 20 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitT 288 .leaf (.splitP 28 .leaf .leaf))) (.splitP 24 (.splitT 288 (.splitP 20 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitT 288 .leaf .leaf))) (.splitQ 78 (.splitP 24 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf)) (.splitP 24 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf))))
theorem midCapPass167 : midCapTree167.check midCapBox167=true := by
  decide +kernel
theorem midCapCert167 : midCapBox167.Certified :=
  outward_mid_tree_sound midCapTree167 midCapPass167

def midCapBox169 : OutwardMidBox := ⟨0,16,84,96,264,376⟩
def midCapTree169 : OutwardMidTree := (.splitT 320 (.splitT 288 (.splitQ 90 (.splitP 8 (.splitT 272 .leaf .leaf) (.splitP 12 .leaf .leaf)) (.splitP 8 (.splitT 272 .leaf .leaf) (.splitP 12 .leaf .leaf))) (.splitQ 90 (.splitP 8 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf)) (.splitP 8 (.splitT 304 .leaf .leaf) (.splitT 304 .leaf .leaf)))) (.splitQ 90 (.splitT 344 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 344 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))))
theorem midCapPass169 : midCapTree169.check midCapBox169=true := by
  decide +kernel
theorem midCapCert169 : midCapBox169.Certified :=
  outward_mid_tree_sound midCapTree169 midCapPass169

def midCapBox170 : OutwardMidBox := ⟨16,32,84,96,264,376⟩
def midCapTree170 : OutwardMidTree := (.splitT 320 (.splitP 24 (.splitT 288 (.splitQ 90 .leaf .leaf) (.splitQ 90 (.splitT 304 .leaf .leaf) .leaf)) (.splitQ 90 (.splitT 288 .leaf .leaf) (.splitT 288 .leaf .leaf))) (.splitP 24 (.splitQ 90 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf)) (.splitQ 90 (.splitT 344 .leaf .leaf) (.splitT 344 .leaf .leaf))))
theorem midCapPass170 : midCapTree170.check midCapBox170=true := by
  decide +kernel
theorem midCapCert170 : midCapBox170.Certified :=
  outward_mid_tree_sound midCapTree170 midCapPass170

def midCapBox178 : OutwardMidBox := ⟨0,32,32,36,376,488⟩
def midCapTree178 : OutwardMidTree := (.splitP 16 (.splitT 432 (.splitQ 34 (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf)) (.splitP 8 (.splitT 400 .leaf .leaf) .leaf)) (.splitQ 34 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 432 (.splitP 24 (.splitQ 34 .leaf .leaf) (.splitQ 34 .leaf .leaf)) (.splitQ 34 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass178 : midCapTree178.check midCapBox178=true := by
  decide +kernel
theorem midCapCert178 : midCapBox178.Certified :=
  outward_mid_tree_sound midCapTree178 midCapPass178

def midCapBox179 : OutwardMidBox := ⟨0,32,36,41,376,488⟩
def midCapTree179 : OutwardMidTree := (.splitP 16 (.splitT 432 (.splitQ 38 (.splitP 8 (.splitT 400 .leaf .leaf) .leaf) (.splitP 8 (.splitT 400 .leaf .leaf) (.splitT 400 .leaf .leaf))) (.splitQ 38 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 456 .leaf .leaf) .leaf))) (.splitT 432 (.splitP 24 (.splitQ 38 .leaf (.splitT 400 .leaf .leaf)) (.splitQ 38 .leaf (.splitT 400 .leaf .leaf))) (.splitQ 38 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass179 : midCapTree179.check midCapBox179=true := by
  decide +kernel
theorem midCapCert179 : midCapBox179.Certified :=
  outward_mid_tree_sound midCapTree179 midCapPass179

def midCapBox181 : OutwardMidBox := ⟨0,32,32,36,488,688⟩
def midCapTree181 : OutwardMidTree := (.splitP 16 (.splitT 576 (.splitQ 34 (.splitP 8 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf)) (.splitP 8 (.splitT 544 .leaf .leaf) .leaf)) (.splitQ 34 (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)) (.splitP 8 (.splitT 624 .leaf .leaf) .leaf))) (.splitT 576 (.splitQ 34 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitQ 34 (.splitP 24 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)) (.splitP 24 .leaf .leaf))))
theorem midCapPass181 : midCapTree181.check midCapBox181=true := by
  decide +kernel
theorem midCapCert181 : midCapBox181.Certified :=
  outward_mid_tree_sound midCapTree181 midCapPass181

def midCapBox182 : OutwardMidBox := ⟨0,32,36,41,488,688⟩
def midCapTree182 : OutwardMidTree := (.splitP 16 (.splitT 576 (.splitQ 38 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 544 .leaf .leaf) (.splitT 544 .leaf .leaf))) (.splitQ 38 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)))) (.splitT 576 (.splitQ 38 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitT 544 .leaf .leaf) (.splitQ 39 .leaf .leaf))) (.splitQ 38 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)))))
theorem midCapPass182 : midCapTree182.check midCapBox182=true := by
  decide +kernel
theorem midCapCert182 : midCapBox182.Certified :=
  outward_mid_tree_sound midCapTree182 midCapPass182

def midCapBox185 : OutwardMidBox := ⟨0,16,41,50,376,488⟩
def midCapTree185 : OutwardMidTree := (.splitQ 45 (.splitT 432 (.splitP 8 (.splitT 400 .leaf .leaf) (.splitQ 43 .leaf .leaf)) (.splitP 8 (.splitQ 43 .leaf .leaf) (.splitQ 43 .leaf .leaf))) (.splitT 432 (.splitP 8 (.splitT 400 (.splitQ 47 .leaf .leaf) (.splitQ 47 .leaf .leaf)) (.splitQ 47 .leaf (.splitT 400 .leaf .leaf))) (.splitP 8 (.splitQ 47 .leaf .leaf) (.splitQ 47 .leaf .leaf))))
theorem midCapPass185 : midCapTree185.check midCapBox185=true := by
  decide +kernel
theorem midCapCert185 : midCapBox185.Certified :=
  outward_mid_tree_sound midCapTree185 midCapPass185

def midCapBox186 : OutwardMidBox := ⟨16,32,41,50,376,488⟩
def midCapTree186 : OutwardMidTree := (.splitQ 45 (.splitT 432 (.splitP 24 (.splitQ 43 .leaf .leaf) (.splitQ 43 .leaf .leaf)) (.splitP 24 (.splitQ 43 .leaf .leaf) (.splitQ 43 .leaf .leaf))) (.splitT 432 (.splitP 24 (.splitQ 47 .leaf .leaf) (.splitQ 47 .leaf .leaf)) (.splitP 24 (.splitQ 47 .leaf .leaf) (.splitQ 47 .leaf .leaf))))
theorem midCapPass186 : midCapTree186.check midCapBox186=true := by
  decide +kernel
theorem midCapCert186 : midCapBox186.Certified :=
  outward_mid_tree_sound midCapTree186 midCapPass186

def midCapBox188 : OutwardMidBox := ⟨0,32,41,45,488,688⟩
def midCapTree188 : OutwardMidTree := (.splitP 16 (.splitT 576 (.splitP 8 (.splitQ 43 .leaf .leaf) (.splitQ 43 .leaf .leaf)) (.splitP 8 (.splitQ 43 .leaf .leaf) (.splitQ 43 .leaf .leaf))) (.splitT 576 (.splitP 24 (.splitQ 43 .leaf .leaf) (.splitQ 43 .leaf .leaf)) (.splitP 24 (.splitQ 43 .leaf .leaf) (.splitQ 43 .leaf .leaf))))
theorem midCapPass188 : midCapTree188.check midCapBox188=true := by
  decide +kernel
theorem midCapCert188 : midCapBox188.Certified :=
  outward_mid_tree_sound midCapTree188 midCapPass188

def midCapBox189 : OutwardMidBox := ⟨0,32,45,50,488,688⟩
def midCapTree189 : OutwardMidTree := (.splitP 16 (.splitT 576 (.splitP 8 (.splitQ 47 .leaf (.splitT 544 .leaf .leaf)) (.splitQ 47 .leaf (.splitT 544 .leaf .leaf))) (.splitQ 47 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 624 .leaf .leaf) (.splitT 624 .leaf .leaf)))) (.splitT 576 (.splitP 24 (.splitQ 47 .leaf .leaf) (.splitQ 47 .leaf .leaf)) (.splitP 24 (.splitQ 47 .leaf (.splitT 624 .leaf .leaf)) (.splitQ 47 .leaf (.splitT 624 .leaf .leaf)))))
theorem midCapPass189 : midCapTree189.check midCapBox189=true := by
  decide +kernel
theorem midCapCert189 : midCapBox189.Certified :=
  outward_mid_tree_sound midCapTree189 midCapPass189

def midCapBox193 : OutwardMidBox := ⟨0,32,32,36,688,912⟩
def midCapTree193 : OutwardMidTree := (.splitP 16 (.splitT 800 (.splitQ 34 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 34 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 34 (.splitT 800 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitT 800 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf))))
theorem midCapPass193 : midCapTree193.check midCapBox193=true := by
  decide +kernel
theorem midCapCert193 : midCapBox193.Certified :=
  outward_mid_tree_sound midCapTree193 midCapPass193

def midCapBox194 : OutwardMidBox := ⟨0,32,32,36,912,1248⟩
def midCapTree194 : OutwardMidTree := (.splitP 16 (.splitQ 34 (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitQ 33 .leaf .leaf))) (.splitT 1024 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 1120 .leaf .leaf) (.splitT 1120 .leaf .leaf)))) (.splitQ 34 (.splitP 24 (.splitT 1024 .leaf (.splitQ 33 .leaf .leaf)) (.splitT 1120 (.splitQ 33 .leaf .leaf) .leaf)) (.splitP 24 (.splitT 1024 .leaf (.splitQ 35 .leaf .leaf)) (.splitT 1120 (.splitQ 35 .leaf .leaf) .leaf))))
theorem midCapPass194 : midCapTree194.check midCapBox194=true := by
  decide +kernel
theorem midCapCert194 : midCapBox194.Certified :=
  outward_mid_tree_sound midCapTree194 midCapPass194

def midCapBox196 : OutwardMidBox := ⟨0,32,36,41,688,912⟩
def midCapTree196 : OutwardMidTree := (.splitP 16 (.splitT 800 (.splitQ 38 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitT 736 .leaf .leaf) (.splitQ 39 .leaf .leaf))) (.splitQ 38 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 38 (.splitT 800 (.splitP 24 .leaf .leaf) (.splitP 24 .leaf .leaf)) (.splitT 800 (.splitP 24 (.splitQ 39 .leaf .leaf) (.splitQ 39 .leaf .leaf)) (.splitP 24 (.splitQ 39 .leaf .leaf) (.splitQ 39 .leaf .leaf)))))
theorem midCapPass196 : midCapTree196.check midCapBox196=true := by
  decide +kernel
theorem midCapCert196 : midCapBox196.Certified :=
  outward_mid_tree_sound midCapTree196 midCapPass196

end SharpKL
