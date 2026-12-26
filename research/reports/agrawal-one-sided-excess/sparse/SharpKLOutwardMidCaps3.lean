import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox101 : OutwardMidBox := ⟨0,32,56,72,0,124⟩
def midCapTree101 : OutwardMidTree := (.splitT 46 .leaf (.splitQ 62 (.splitT 58 .leaf (.splitT 70 .leaf (.splitT 110 (.splitT 80 .leaf (.splitT 102 .leaf .leaf)) (.splitP 24 (.splitP 18 .leaf .leaf) .leaf)))) (.splitT 58 .leaf (.splitT 70 .leaf (.splitT 110 (.splitQ 66 .leaf (.splitT 80 .leaf .leaf)) (.splitP 24 (.splitQ 66 .leaf .leaf) (.splitQ 66 .leaf .leaf)))))))
theorem midCapPass101 : midCapTree101.check midCapBox101=true := by
  decide +kernel
theorem midCapCert101 : midCapBox101.Certified :=
  outward_mid_tree_sound midCapTree101 midCapPass101

def midCapBox104 : OutwardMidBox := ⟨0,32,56,62,124,160⟩
def midCapTree104 : OutwardMidTree := (.splitP 16 (.splitT 148 (.splitT 140 (.splitQ 59 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitP 8 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf))) (.splitT 140 (.splitP 24 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf)) (.splitP 24 (.splitT 152 (.splitQ 59 .leaf .leaf) .leaf) (.splitT 152 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf)))))
theorem midCapPass104 : midCapTree104.check midCapBox104=true := by
  decide +kernel
theorem midCapCert104 : midCapBox104.Certified :=
  outward_mid_tree_sound midCapTree104 midCapPass104

def midCapBox105 : OutwardMidBox := ⟨0,32,62,72,124,160⟩
def midCapTree105 : OutwardMidTree := (.splitP 24 (.splitT 148 (.splitQ 66 (.splitP 12 (.splitT 140 .leaf .leaf) (.splitT 140 .leaf .leaf)) (.splitP 12 (.splitT 140 .leaf .leaf) (.splitT 140 (.splitT 132 .leaf .leaf) .leaf))) (.splitP 12 (.splitQ 66 .leaf (.splitP 6 .leaf .leaf)) (.splitQ 66 (.splitP 18 .leaf .leaf) (.splitP 18 .leaf .leaf)))) (.splitT 140 (.splitQ 66 .leaf (.splitT 132 .leaf .leaf)) (.splitQ 66 (.splitT 152 .leaf .leaf) (.splitT 152 .leaf .leaf))))
theorem midCapPass105 : midCapTree105.check midCapBox105=true := by
  decide +kernel
theorem midCapCert105 : midCapBox105.Certified :=
  outward_mid_tree_sound midCapTree105 midCapPass105

def midCapBox108 : OutwardMidBox := ⟨0,16,56,62,160,204⟩
def midCapTree108 : OutwardMidTree := (.splitT 180 (.splitP 8 (.splitT 172 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf)) (.splitT 172 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf))) (.splitP 8 (.splitT 192 (.splitQ 59 .leaf .leaf) (.splitQ 59 (.splitP 4 .leaf .leaf) .leaf)) (.splitT 192 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf))))
theorem midCapPass108 : midCapTree108.check midCapBox108=true := by
  decide +kernel
theorem midCapCert108 : midCapBox108.Certified :=
  outward_mid_tree_sound midCapTree108 midCapPass108

def midCapBox109 : OutwardMidBox := ⟨16,32,56,62,160,204⟩
def midCapTree109 : OutwardMidTree := (.splitT 180 (.splitP 24 (.splitQ 59 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf)) (.splitQ 59 (.splitT 168 .leaf .leaf) (.splitT 168 .leaf .leaf))) (.splitP 24 (.splitT 192 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf)) (.splitT 192 (.splitQ 59 .leaf .leaf) (.splitQ 59 .leaf .leaf))))
theorem midCapPass109 : midCapTree109.check midCapBox109=true := by
  decide +kernel
theorem midCapCert109 : midCapBox109.Certified :=
  outward_mid_tree_sound midCapTree109 midCapPass109

def midCapBox112 : OutwardMidBox := ⟨0,16,62,72,160,180⟩
def midCapTree112 : OutwardMidTree := (.splitQ 66 (.splitP 8 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf)) (.splitP 8 (.splitT 172 (.splitQ 68 .leaf .leaf) .leaf) (.splitT 172 (.splitQ 68 .leaf .leaf) .leaf)))
theorem midCapPass112 : midCapTree112.check midCapBox112=true := by
  decide +kernel
theorem midCapCert112 : midCapBox112.Certified :=
  outward_mid_tree_sound midCapTree112 midCapPass112

def midCapBox113 : OutwardMidBox := ⟨0,16,62,72,180,204⟩
def midCapTree113 : OutwardMidTree := (.splitQ 66 (.splitP 8 (.splitT 192 (.splitQ 64 .leaf .leaf) (.splitQ 64 .leaf .leaf)) (.splitT 192 .leaf (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitT 192 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf (.splitP 4 .leaf .leaf))) (.splitT 192 (.splitQ 68 .leaf .leaf) (.splitQ 68 .leaf .leaf))))
theorem midCapPass113 : midCapTree113.check midCapBox113=true := by
  decide +kernel
theorem midCapCert113 : midCapBox113.Certified :=
  outward_mid_tree_sound midCapTree113 midCapPass113

def midCapBox114 : OutwardMidBox := ⟨16,32,62,72,160,204⟩
def midCapTree114 : OutwardMidTree := (.splitT 180 (.splitP 24 (.splitQ 66 (.splitT 172 .leaf .leaf) (.splitT 172 (.splitP 20 .leaf .leaf) .leaf)) (.splitQ 66 (.splitT 168 .leaf .leaf) (.splitT 172 (.splitP 28 .leaf .leaf) .leaf))) (.splitP 24 (.splitQ 66 (.splitT 192 .leaf .leaf) (.splitT 192 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf))) (.splitQ 66 (.splitT 192 .leaf .leaf) (.splitT 192 (.splitP 28 .leaf .leaf) (.splitP 28 .leaf .leaf)))))
theorem midCapPass114 : midCapTree114.check midCapBox114=true := by
  decide +kernel
theorem midCapCert114 : midCapBox114.Certified :=
  outward_mid_tree_sound midCapTree114 midCapPass114

def midCapBox116 : OutwardMidBox := ⟨0,32,72,96,0,124⟩
def midCapTree116 : OutwardMidTree := (.splitQ 84 (.splitT 46 .leaf (.splitT 58 .leaf (.splitT 70 .leaf (.splitT 110 (.splitQ 78 .leaf .leaf) (.splitP 24 (.splitQ 78 .leaf .leaf) (.splitQ 78 .leaf .leaf)))))) (.splitT 46 .leaf (.splitT 58 .leaf (.splitT 70 .leaf (.splitT 110 (.splitQ 90 .leaf .leaf) (.splitP 24 (.splitQ 90 .leaf .leaf) .leaf))))))
theorem midCapPass116 : midCapTree116.check midCapBox116=true := by
  decide +kernel
theorem midCapCert116 : midCapBox116.Certified :=
  outward_mid_tree_sound midCapTree116 midCapPass116

def midCapBox119 : OutwardMidBox := ⟨0,32,72,84,124,160⟩
def midCapTree119 : OutwardMidTree := (.splitP 24 (.splitT 148 (.splitQ 78 (.splitP 12 (.splitT 140 .leaf .leaf) (.splitT 140 (.splitT 132 .leaf .leaf) .leaf)) (.splitP 12 (.splitT 140 .leaf .leaf) (.splitT 140 .leaf .leaf))) (.splitP 12 (.splitQ 78 (.splitP 6 .leaf .leaf) .leaf) (.splitQ 78 (.splitP 18 .leaf .leaf) (.splitP 18 .leaf .leaf)))) (.splitT 140 (.splitQ 78 .leaf .leaf) (.splitQ 78 (.splitT 152 .leaf .leaf) (.splitT 152 .leaf .leaf))))
theorem midCapPass119 : midCapTree119.check midCapBox119=true := by
  decide +kernel
theorem midCapCert119 : midCapBox119.Certified :=
  outward_mid_tree_sound midCapTree119 midCapPass119

def midCapBox120 : OutwardMidBox := ⟨0,32,84,96,124,160⟩
def midCapTree120 : OutwardMidTree := (.splitP 24 (.splitT 148 (.splitQ 90 (.splitP 12 (.splitT 140 .leaf .leaf) (.splitT 140 .leaf .leaf)) (.splitP 12 .leaf (.splitT 140 .leaf .leaf))) (.splitP 12 (.splitQ 90 .leaf .leaf) (.splitQ 90 (.splitP 18 .leaf .leaf) (.splitP 18 .leaf .leaf)))) (.splitT 140 (.splitQ 90 .leaf .leaf) (.splitQ 90 (.splitT 152 .leaf .leaf) (.splitT 152 .leaf .leaf))))
theorem midCapPass120 : midCapTree120.check midCapBox120=true := by
  decide +kernel
theorem midCapCert120 : midCapBox120.Certified :=
  outward_mid_tree_sound midCapTree120 midCapPass120

def midCapBox124 : OutwardMidBox := ⟨0,16,72,84,160,180⟩
def midCapTree124 : OutwardMidTree := (.splitQ 78 (.splitP 8 (.splitT 172 .leaf .leaf) (.splitT 172 (.splitP 12 .leaf .leaf) .leaf)) (.splitP 8 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf)))
theorem midCapPass124 : midCapTree124.check midCapBox124=true := by
  decide +kernel
theorem midCapCert124 : midCapBox124.Certified :=
  outward_mid_tree_sound midCapTree124 midCapPass124

def midCapBox125 : OutwardMidBox := ⟨0,16,72,84,180,204⟩
def midCapTree125 : OutwardMidTree := (.splitQ 78 (.splitP 8 (.splitT 192 (.splitQ 74 .leaf .leaf) (.splitQ 74 .leaf .leaf)) (.splitT 192 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitT 192 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf)) (.splitT 192 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))))
theorem midCapPass125 : midCapTree125.check midCapBox125=true := by
  decide +kernel
theorem midCapCert125 : midCapBox125.Certified :=
  outward_mid_tree_sound midCapTree125 midCapPass125

def midCapBox126 : OutwardMidBox := ⟨16,32,72,84,160,204⟩
def midCapTree126 : OutwardMidTree := (.splitT 180 (.splitQ 78 (.splitP 24 (.splitT 172 (.splitP 20 .leaf .leaf) .leaf) (.splitT 172 (.splitP 28 .leaf .leaf) .leaf)) (.splitP 24 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf))) (.splitQ 78 (.splitP 24 (.splitT 192 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 192 .leaf .leaf)) (.splitP 24 (.splitT 192 .leaf .leaf) (.splitT 192 .leaf .leaf))))
theorem midCapPass126 : midCapTree126.check midCapBox126=true := by
  decide +kernel
theorem midCapCert126 : midCapBox126.Certified :=
  outward_mid_tree_sound midCapTree126 midCapPass126

def midCapBox128 : OutwardMidBox := ⟨0,16,84,96,160,204⟩
def midCapTree128 : OutwardMidTree := (.splitT 180 (.splitQ 90 (.splitP 8 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf)) (.splitP 8 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf))) (.splitQ 90 (.splitP 8 (.splitT 192 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf)) (.splitT 192 .leaf (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitT 192 .leaf (.splitP 4 .leaf .leaf)) (.splitT 192 .leaf .leaf))))
theorem midCapPass128 : midCapTree128.check midCapBox128=true := by
  decide +kernel
theorem midCapCert128 : midCapBox128.Certified :=
  outward_mid_tree_sound midCapTree128 midCapPass128

def midCapBox129 : OutwardMidBox := ⟨16,32,84,96,160,204⟩
def midCapTree129 : OutwardMidTree := (.splitT 180 (.splitP 24 (.splitQ 90 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf)) (.splitQ 90 (.splitT 172 .leaf .leaf) (.splitT 172 .leaf .leaf))) (.splitP 24 (.splitQ 90 (.splitT 192 .leaf .leaf) (.splitT 192 .leaf .leaf)) (.splitQ 90 (.splitT 192 .leaf .leaf) (.splitT 192 .leaf .leaf))))
theorem midCapPass129 : midCapTree129.check midCapBox129=true := by
  decide +kernel
theorem midCapCert129 : midCapBox129.Certified :=
  outward_mid_tree_sound midCapTree129 midCapPass129

end SharpKL
