import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox7 : OutwardMidBox := ⟨0,32,32,38,0,124⟩
def midCapTree7 : OutwardMidTree := (.splitT 46 .leaf (.splitT 58 .leaf (.splitT 106 (.splitQ 35 (.splitT 64 .leaf (.splitT 74 .leaf (.splitT 82 .leaf .leaf))) .leaf) (.splitP 24 (.splitQ 35 (.splitP 18 .leaf .leaf) (.splitP 18 .leaf .leaf)) (.splitQ 35 (.splitT 118 .leaf .leaf) .leaf)))))
theorem midCapPass7 : midCapTree7.check midCapBox7=true := by
  decide +kernel
theorem midCapCert7 : midCapBox7.Certified :=
  outward_mid_tree_sound midCapTree7 midCapPass7

def midCapBox8 : OutwardMidBox := ⟨0,32,38,44,0,124⟩
def midCapTree8 : OutwardMidTree := (.splitT 46 .leaf (.splitT 58 .leaf (.splitT 106 (.splitT 64 .leaf (.splitQ 41 .leaf .leaf)) (.splitP 24 (.splitQ 41 (.splitP 18 .leaf .leaf) (.splitP 18 .leaf .leaf)) (.splitQ 41 .leaf .leaf)))))
theorem midCapPass8 : midCapTree8.check midCapBox8=true := by
  decide +kernel
theorem midCapCert8 : midCapBox8.Certified :=
  outward_mid_tree_sound midCapTree8 midCapPass8

def midCapBox12 : OutwardMidBox := ⟨0,16,32,38,124,160⟩
def midCapTree12 : OutwardMidTree := (.splitT 148 (.splitQ 35 (.splitT 140 (.splitP 8 .leaf (.splitT 132 .leaf .leaf)) (.splitP 8 .leaf .leaf)) (.splitT 140 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 35 (.splitP 8 (.splitQ 33 .leaf .leaf) (.splitQ 33 .leaf .leaf)) (.splitP 8 (.splitQ 36 .leaf .leaf) (.splitQ 36 .leaf .leaf))))
theorem midCapPass12 : midCapTree12.check midCapBox12=true := by
  decide +kernel
theorem midCapCert12 : midCapBox12.Certified :=
  outward_mid_tree_sound midCapTree12 midCapPass12

def midCapBox13 : OutwardMidBox := ⟨16,32,32,38,124,160⟩
def midCapTree13 : OutwardMidTree := (.splitT 140 (.splitQ 35 (.splitP 24 (.splitT 132 .leaf .leaf) (.splitT 132 .leaf .leaf)) (.splitP 24 (.splitT 132 .leaf .leaf) (.splitT 132 .leaf .leaf))) (.splitQ 35 (.splitP 24 (.splitT 152 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 152 (.splitP 28 .leaf .leaf) (.splitP 28 .leaf .leaf))) (.splitP 24 (.splitT 152 (.splitP 20 .leaf .leaf) .leaf) (.splitT 152 (.splitP 28 .leaf .leaf) .leaf))))
theorem midCapPass13 : midCapTree13.check midCapBox13=true := by
  decide +kernel
theorem midCapCert13 : midCapBox13.Certified :=
  outward_mid_tree_sound midCapTree13 midCapPass13

def midCapBox16 : OutwardMidBox := ⟨0,16,32,38,160,180⟩
def midCapTree16 : OutwardMidTree := (.splitQ 35 (.splitP 8 (.splitT 172 (.splitQ 33 .leaf (.splitP 4 .leaf .leaf)) (.splitQ 33 .leaf .leaf)) (.splitT 172 (.splitQ 33 .leaf (.splitP 12 .leaf .leaf)) (.splitQ 33 .leaf .leaf))) (.splitP 8 (.splitT 172 (.splitQ 36 .leaf .leaf) (.splitQ 36 .leaf .leaf)) (.splitT 172 (.splitQ 36 .leaf .leaf) (.splitP 12 .leaf .leaf))))
theorem midCapPass16 : midCapTree16.check midCapBox16=true := by
  decide +kernel
theorem midCapCert16 : midCapBox16.Certified :=
  outward_mid_tree_sound midCapTree16 midCapPass16

def midCapBox17 : OutwardMidBox := ⟨0,16,32,38,180,204⟩
def midCapTree17 : OutwardMidTree := (.splitQ 35 (.splitP 8 (.splitT 192 (.splitQ 33 .leaf (.splitP 4 .leaf .leaf)) (.splitQ 33 .leaf (.splitP 4 .leaf .leaf))) (.splitT 192 (.splitQ 33 .leaf (.splitP 12 .leaf .leaf)) (.splitQ 33 .leaf (.splitP 12 .leaf .leaf)))) (.splitP 8 (.splitT 192 (.splitQ 36 .leaf (.splitP 4 .leaf .leaf)) (.splitQ 36 .leaf (.splitP 4 .leaf .leaf))) (.splitT 192 (.splitQ 36 .leaf (.splitP 12 .leaf .leaf)) (.splitQ 36 .leaf (.splitP 12 .leaf .leaf)))))
theorem midCapPass17 : midCapTree17.check midCapBox17=true := by
  decide +kernel
theorem midCapCert17 : midCapBox17.Certified :=
  outward_mid_tree_sound midCapTree17 midCapPass17

def midCapBox19 : OutwardMidBox := ⟨16,32,32,38,160,180⟩
def midCapTree19 : OutwardMidTree := (.splitQ 35 (.splitP 24 (.splitT 172 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 168 (.splitP 28 .leaf .leaf) (.splitP 28 .leaf .leaf))) (.splitP 24 (.splitT 172 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 168 .leaf (.splitP 28 .leaf .leaf))))
theorem midCapPass19 : midCapTree19.check midCapBox19=true := by
  decide +kernel
theorem midCapCert19 : midCapBox19.Certified :=
  outward_mid_tree_sound midCapTree19 midCapPass19

def midCapBox20 : OutwardMidBox := ⟨16,32,32,38,180,204⟩
def midCapTree20 : OutwardMidTree := (.splitQ 35 (.splitP 24 (.splitT 192 (.splitQ 33 .leaf (.splitP 20 .leaf .leaf)) (.splitQ 33 .leaf .leaf)) (.splitT 192 (.splitP 28 .leaf .leaf) (.splitP 28 .leaf .leaf))) (.splitP 24 (.splitT 192 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 192 (.splitP 28 .leaf .leaf) (.splitP 28 .leaf .leaf))))
theorem midCapPass20 : midCapTree20.check midCapBox20=true := by
  decide +kernel
theorem midCapCert20 : midCapBox20.Certified :=
  outward_mid_tree_sound midCapTree20 midCapPass20

def midCapBox23 : OutwardMidBox := ⟨0,16,38,44,124,160⟩
def midCapTree23 : OutwardMidTree := (.splitT 148 (.splitQ 41 (.splitT 140 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 140 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 41 (.splitP 8 .leaf (.splitP 12 .leaf .leaf)) (.splitP 8 .leaf .leaf)))
theorem midCapPass23 : midCapTree23.check midCapBox23=true := by
  decide +kernel
theorem midCapCert23 : midCapBox23.Certified :=
  outward_mid_tree_sound midCapTree23 midCapPass23

def midCapBox24 : OutwardMidBox := ⟨16,32,38,44,124,160⟩
def midCapTree24 : OutwardMidTree := (.splitT 140 (.splitQ 41 (.splitP 24 .leaf (.splitT 132 .leaf .leaf)) (.splitP 24 .leaf (.splitT 132 .leaf .leaf))) (.splitQ 41 (.splitP 24 (.splitT 152 .leaf .leaf) (.splitT 152 (.splitP 28 .leaf .leaf) .leaf)) (.splitP 24 (.splitT 152 .leaf .leaf) (.splitT 152 .leaf .leaf))))
theorem midCapPass24 : midCapTree24.check midCapBox24=true := by
  decide +kernel
theorem midCapCert24 : midCapBox24.Certified :=
  outward_mid_tree_sound midCapTree24 midCapPass24

def midCapBox27 : OutwardMidBox := ⟨0,16,38,44,160,180⟩
def midCapTree27 : OutwardMidTree := (.splitQ 41 (.splitP 8 (.splitT 172 (.splitQ 39 .leaf .leaf) (.splitQ 39 .leaf .leaf)) (.splitT 172 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitT 172 (.splitP 4 .leaf .leaf) .leaf) (.splitT 172 (.splitP 12 .leaf .leaf) .leaf)))
theorem midCapPass27 : midCapTree27.check midCapBox27=true := by
  decide +kernel
theorem midCapCert27 : midCapBox27.Certified :=
  outward_mid_tree_sound midCapTree27 midCapPass27

def midCapBox28 : OutwardMidBox := ⟨0,16,38,44,180,204⟩
def midCapTree28 : OutwardMidTree := (.splitQ 41 (.splitP 8 (.splitT 192 (.splitQ 39 .leaf (.splitP 4 .leaf .leaf)) (.splitQ 39 .leaf (.splitP 4 .leaf .leaf))) (.splitT 192 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))) (.splitP 8 (.splitT 192 (.splitP 4 .leaf .leaf) (.splitP 4 .leaf .leaf)) (.splitT 192 (.splitP 12 .leaf .leaf) (.splitP 12 .leaf .leaf))))
theorem midCapPass28 : midCapTree28.check midCapBox28=true := by
  decide +kernel
theorem midCapCert28 : midCapBox28.Certified :=
  outward_mid_tree_sound midCapTree28 midCapPass28

def midCapBox30 : OutwardMidBox := ⟨16,32,38,44,160,180⟩
def midCapTree30 : OutwardMidTree := (.splitP 24 (.splitQ 41 (.splitT 172 (.splitP 20 .leaf .leaf) .leaf) (.splitT 172 (.splitP 20 .leaf .leaf) .leaf)) (.splitQ 41 (.splitT 168 .leaf (.splitP 28 .leaf .leaf)) (.splitT 168 .leaf (.splitP 28 .leaf .leaf))))
theorem midCapPass30 : midCapTree30.check midCapBox30=true := by
  decide +kernel
theorem midCapCert30 : midCapBox30.Certified :=
  outward_mid_tree_sound midCapTree30 midCapPass30

def midCapBox31 : OutwardMidBox := ⟨16,32,38,44,180,204⟩
def midCapTree31 : OutwardMidTree := (.splitP 24 (.splitQ 41 (.splitT 192 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf)) (.splitT 192 (.splitP 20 .leaf .leaf) (.splitP 20 .leaf .leaf))) (.splitQ 41 (.splitT 192 (.splitP 28 .leaf .leaf) .leaf) (.splitT 192 .leaf .leaf)))
theorem midCapPass31 : midCapTree31.check midCapBox31=true := by
  decide +kernel
theorem midCapCert31 : midCapBox31.Certified :=
  outward_mid_tree_sound midCapTree31 midCapPass31

def midCapBox33 : OutwardMidBox := ⟨0,32,44,56,0,124⟩
def midCapTree33 : OutwardMidTree := (.splitT 46 .leaf (.splitQ 50 (.splitT 58 .leaf (.splitT 70 .leaf (.splitT 110 (.splitT 80 .leaf (.splitQ 47 .leaf .leaf)) (.splitP 24 (.splitQ 47 .leaf .leaf) (.splitQ 47 .leaf .leaf))))) (.splitT 58 .leaf (.splitT 70 .leaf (.splitT 110 (.splitT 80 .leaf (.splitQ 53 .leaf .leaf)) (.splitP 24 (.splitP 18 .leaf .leaf) .leaf))))))
theorem midCapPass33 : midCapTree33.check midCapBox33=true := by
  decide +kernel
theorem midCapCert33 : midCapBox33.Certified :=
  outward_mid_tree_sound midCapTree33 midCapPass33

def midCapBox36 : OutwardMidBox := ⟨0,32,44,50,124,160⟩
def midCapTree36 : OutwardMidTree := (.splitP 16 (.splitT 148 (.splitT 140 (.splitQ 47 (.splitP 8 .leaf .leaf) .leaf) (.splitQ 47 .leaf .leaf)) (.splitQ 47 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitT 140 (.splitP 24 (.splitQ 47 .leaf .leaf) (.splitQ 47 .leaf .leaf)) (.splitP 24 (.splitQ 47 (.splitT 152 .leaf .leaf) (.splitT 152 .leaf .leaf)) (.splitQ 47 (.splitT 152 .leaf .leaf) (.splitT 152 .leaf .leaf)))))
theorem midCapPass36 : midCapTree36.check midCapBox36=true := by
  decide +kernel
theorem midCapCert36 : midCapBox36.Certified :=
  outward_mid_tree_sound midCapTree36 midCapPass36

end SharpKL
