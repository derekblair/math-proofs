import SharpKLOutwardMidTreeBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def midCapBox643 : OutwardMidBox := ⟨0,32,172,184,1696,2240⟩
def midCapTree643 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf (.splitQ 176 .leaf .leaf)) (.splitQ 176 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitT 1920 (.splitQ 176 .leaf .leaf) (.splitQ 176 .leaf .leaf)) (.splitQ 176 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 180 .leaf .leaf)))))
theorem midCapPass643 : midCapTree643.check midCapBox643=true := by
  decide +kernel
theorem midCapCert643 : midCapBox643.Certified :=
  outward_mid_tree_sound midCapTree643 midCapPass643

def midCapBox646 : OutwardMidBox := ⟨0,16,184,208,1248,1696⟩
def midCapTree646 : OutwardMidTree := (.splitQ 196 (.splitT 1472 (.splitP 8 (.splitQ 188 .leaf .leaf) (.splitQ 188 .leaf .leaf)) (.splitP 8 .leaf (.splitQ 188 .leaf .leaf))) (.splitT 1472 (.splitP 8 .leaf (.splitQ 200 .leaf .leaf)) (.splitP 8 .leaf .leaf)))
theorem midCapPass646 : midCapTree646.check midCapBox646=true := by
  decide +kernel
theorem midCapCert646 : midCapBox646.Certified :=
  outward_mid_tree_sound midCapTree646 midCapPass646

def midCapBox647 : OutwardMidBox := ⟨16,32,184,208,1248,1696⟩
def midCapTree647 : OutwardMidTree := (.splitQ 196 (.splitT 1472 (.splitP 24 (.splitQ 188 .leaf .leaf) (.splitQ 188 .leaf .leaf)) (.splitP 24 (.splitQ 188 .leaf .leaf) (.splitQ 188 .leaf .leaf))) (.splitT 1472 (.splitP 24 (.splitQ 200 .leaf .leaf) (.splitQ 200 .leaf .leaf)) (.splitP 24 (.splitQ 200 .leaf .leaf) (.splitQ 200 .leaf .leaf))))
theorem midCapPass647 : midCapTree647.check midCapBox647=true := by
  decide +kernel
theorem midCapCert647 : midCapBox647.Certified :=
  outward_mid_tree_sound midCapTree647 midCapPass647

def midCapBox649 : OutwardMidBox := ⟨0,32,184,196,1696,2240⟩
def midCapTree649 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf (.splitQ 188 .leaf .leaf)) (.splitP 8 (.splitQ 188 .leaf .leaf) (.splitQ 188 .leaf .leaf))) (.splitP 24 (.splitT 1920 (.splitQ 188 .leaf .leaf) (.splitQ 188 .leaf .leaf)) (.splitQ 188 (.splitT 1920 .leaf .leaf) (.splitT 1920 .leaf (.splitQ 192 .leaf .leaf)))))
theorem midCapPass649 : midCapTree649.check midCapBox649=true := by
  decide +kernel
theorem midCapCert649 : midCapBox649.Certified :=
  outward_mid_tree_sound midCapTree649 midCapPass649

def midCapBox650 : OutwardMidBox := ⟨0,32,196,208,1696,2240⟩
def midCapTree650 : OutwardMidTree := (.splitP 16 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 200 .leaf .leaf) (.splitQ 200 .leaf .leaf))) (.splitP 24 (.splitT 1920 (.splitQ 200 .leaf .leaf) (.splitQ 200 .leaf .leaf)) (.splitT 1920 (.splitQ 200 .leaf .leaf) (.splitQ 200 .leaf .leaf))))
theorem midCapPass650 : midCapTree650.check midCapBox650=true := by
  decide +kernel
theorem midCapCert650 : midCapBox650.Certified :=
  outward_mid_tree_sound midCapTree650 midCapPass650

def midCapBox654 : OutwardMidBox := ⟨0,32,160,172,2240,3136⟩
def midCapTree654 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 164 (.splitP 8 .leaf .leaf) (.splitP 8 (.splitQ 168 .leaf .leaf) (.splitQ 168 .leaf .leaf))) (.splitQ 164 (.splitP 8 .leaf .leaf) (.splitQ 168 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)))) (.splitT 2688 (.splitQ 164 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitQ 168 .leaf .leaf) (.splitQ 168 .leaf .leaf))) (.splitQ 164 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitQ 168 .leaf .leaf) (.splitQ 168 .leaf .leaf)))))
theorem midCapPass654 : midCapTree654.check midCapBox654=true := by
  decide +kernel
theorem midCapCert654 : midCapBox654.Certified :=
  outward_mid_tree_sound midCapTree654 midCapPass654

def midCapBox655 : OutwardMidBox := ⟨0,32,160,172,3136,4096⟩
def midCapTree655 : OutwardMidTree := (.splitP 16 (.splitQ 164 (.splitT 3584 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 168 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf))) (.splitQ 164 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 168 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass655 : midCapTree655.check midCapBox655=true := by
  decide +kernel
theorem midCapCert655 : midCapBox655.Certified :=
  outward_mid_tree_sound midCapTree655 midCapPass655

def midCapBox657 : OutwardMidBox := ⟨0,32,172,184,2240,3136⟩
def midCapTree657 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 176 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 180 .leaf .leaf))) (.splitQ 176 .leaf (.splitP 8 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 176 .leaf (.splitQ 180 .leaf .leaf)) (.splitQ 176 .leaf (.splitQ 180 .leaf .leaf))) (.splitQ 176 (.splitP 24 .leaf .leaf) (.splitP 24 (.splitQ 180 .leaf .leaf) (.splitQ 180 .leaf .leaf)))))
theorem midCapPass657 : midCapTree657.check midCapBox657=true := by
  decide +kernel
theorem midCapCert657 : midCapBox657.Certified :=
  outward_mid_tree_sound midCapTree657 midCapPass657

def midCapBox658 : OutwardMidBox := ⟨0,32,172,184,3136,4096⟩
def midCapTree658 : OutwardMidTree := (.splitP 16 (.splitQ 176 (.splitT 3584 .leaf .leaf) (.splitT 3584 (.splitQ 180 .leaf .leaf) (.splitQ 180 .leaf .leaf))) (.splitQ 176 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitQ 180 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 180 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass658 : midCapTree658.check midCapBox658=true := by
  decide +kernel
theorem midCapCert658 : midCapBox658.Certified :=
  outward_mid_tree_sound midCapTree658 midCapPass658

def midCapBox661 : OutwardMidBox := ⟨0,32,184,196,2240,3136⟩
def midCapTree661 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitQ 188 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitQ 188 .leaf (.splitP 8 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 188 .leaf (.splitQ 192 .leaf .leaf)) (.splitQ 188 .leaf (.splitQ 192 .leaf .leaf))) (.splitP 24 (.splitQ 188 .leaf (.splitQ 192 .leaf .leaf)) (.splitQ 188 .leaf (.splitQ 192 .leaf .leaf)))))
theorem midCapPass661 : midCapTree661.check midCapBox661=true := by
  decide +kernel
theorem midCapCert661 : midCapBox661.Certified :=
  outward_mid_tree_sound midCapTree661 midCapPass661

def midCapBox662 : OutwardMidBox := ⟨0,32,184,196,3136,4096⟩
def midCapTree662 : OutwardMidTree := (.splitP 16 (.splitQ 188 (.splitT 3584 .leaf .leaf) (.splitT 3584 (.splitP 8 .leaf .leaf) (.splitQ 192 .leaf .leaf))) (.splitQ 188 (.splitP 24 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitP 24 (.splitQ 192 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)) (.splitQ 192 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass662 : midCapTree662.check midCapBox662=true := by
  decide +kernel
theorem midCapCert662 : midCapBox662.Certified :=
  outward_mid_tree_sound midCapTree662 midCapPass662

def midCapBox664 : OutwardMidBox := ⟨0,32,196,208,2240,3136⟩
def midCapTree664 : OutwardMidTree := (.splitP 16 (.splitT 2688 (.splitP 8 (.splitQ 200 .leaf .leaf) (.splitQ 200 .leaf .leaf)) (.splitQ 200 .leaf (.splitP 8 .leaf .leaf))) (.splitT 2688 (.splitP 24 (.splitQ 200 .leaf (.splitQ 204 .leaf .leaf)) (.splitQ 200 .leaf (.splitQ 204 .leaf .leaf))) (.splitP 24 (.splitQ 200 .leaf .leaf) (.splitQ 200 .leaf (.splitQ 204 .leaf .leaf)))))
theorem midCapPass664 : midCapTree664.check midCapBox664=true := by
  decide +kernel
theorem midCapCert664 : midCapBox664.Certified :=
  outward_mid_tree_sound midCapTree664 midCapPass664

def midCapBox665 : OutwardMidBox := ⟨0,32,196,208,3136,4096⟩
def midCapTree665 : OutwardMidTree := (.splitP 16 (.splitT 3584 (.splitQ 200 .leaf (.splitP 8 .leaf .leaf)) (.splitQ 200 .leaf (.splitP 8 .leaf .leaf))) (.splitP 24 (.splitQ 200 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf (.splitQ 204 .leaf .leaf))) (.splitQ 200 (.splitT 3584 .leaf .leaf) (.splitQ 204 (.splitT 3584 .leaf .leaf) (.splitT 3584 .leaf .leaf)))))
theorem midCapPass665 : midCapTree665.check midCapBox665=true := by
  decide +kernel
theorem midCapCert665 : midCapBox665.Certified :=
  outward_mid_tree_sound midCapTree665 midCapPass665

def midCapBox669 : OutwardMidBox := ⟨0,32,208,232,1248,1696⟩
def midCapTree669 : OutwardMidTree := (.splitP 16 (.splitQ 220 (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 220 (.splitT 1472 (.splitP 24 (.splitQ 212 .leaf .leaf) (.splitQ 212 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 212 .leaf .leaf))) (.splitT 1472 (.splitP 24 .leaf (.splitQ 224 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 224 .leaf .leaf)))))
theorem midCapPass669 : midCapTree669.check midCapBox669=true := by
  decide +kernel
theorem midCapCert669 : midCapBox669.Certified :=
  outward_mid_tree_sound midCapTree669 midCapPass669

def midCapBox670 : OutwardMidBox := ⟨0,32,208,232,1696,2240⟩
def midCapTree670 : OutwardMidTree := (.splitP 16 (.splitQ 220 (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 212 .leaf .leaf))) (.splitT 1920 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf (.splitQ 224 .leaf .leaf)))) (.splitQ 220 (.splitP 24 (.splitT 1920 .leaf (.splitQ 212 .leaf .leaf)) (.splitT 1920 (.splitQ 212 .leaf .leaf) (.splitQ 212 .leaf .leaf))) (.splitP 24 (.splitT 1920 .leaf (.splitQ 224 .leaf .leaf)) (.splitT 1920 (.splitQ 224 .leaf .leaf) (.splitQ 224 .leaf .leaf)))))
theorem midCapPass670 : midCapTree670.check midCapBox670=true := by
  decide +kernel
theorem midCapCert670 : midCapBox670.Certified :=
  outward_mid_tree_sound midCapTree670 midCapPass670

def midCapBox672 : OutwardMidBox := ⟨0,32,232,256,1248,1696⟩
def midCapTree672 : OutwardMidTree := (.splitP 16 (.splitQ 244 (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf)) (.splitT 1472 (.splitP 8 .leaf .leaf) (.splitP 8 .leaf .leaf))) (.splitQ 244 (.splitT 1472 (.splitP 24 .leaf (.splitQ 236 .leaf .leaf)) (.splitP 24 .leaf (.splitQ 236 .leaf .leaf))) (.splitT 1472 (.splitP 24 .leaf (.splitP 28 .leaf .leaf)) (.splitP 24 .leaf .leaf))))
theorem midCapPass672 : midCapTree672.check midCapBox672=true := by
  decide +kernel
theorem midCapCert672 : midCapBox672.Certified :=
  outward_mid_tree_sound midCapTree672 midCapPass672

end SharpKL
