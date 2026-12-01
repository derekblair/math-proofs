import SharpKLOutwardMass256CoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def m256Box38 : OutwardMass256Box := ⟨16,32,385024,409600⟩
def m256Tree38 : OutwardMass256Tree := (.splitT 393216 (.splitP 24 (.splitP 20 (.leaf 192 43) (.leaf 192 42)) (.leaf 192 43)) (.splitT 401408 (.splitP 24 (.splitP 20 (.leaf 192 42) (.leaf 192 43)) (.leaf 192 43)) (.splitP 24 (.splitP 20 (.leaf 192 43) (.leaf 192 42)) (.leaf 192 44))))
theorem m256Pass38 : m256Tree38.check m256Box38=true := by decide +kernel
theorem m256Cert38 : m256Box38.Certified := outward_m256_sound m256Tree38 m256Pass38

def m256Box40 : OutwardMass256Box := ⟨0,32,409600,425984⟩
def m256Tree40 : OutwardMass256Tree := (.splitP 16 (.splitT 417792 (.splitP 8 (.splitP 4 (.splitP 2 (.leaf 192 41) (.leaf 192 41)) (.leaf 192 42)) (.splitP 12 (.leaf 192 41) (.leaf 192 42))) (.splitP 8 (.splitP 4 (.splitP 2 (.leaf 192 42) (.leaf 192 41)) (.leaf 192 41)) (.splitP 12 (.leaf 192 42) (.leaf 192 42)))) (.splitT 417792 (.splitP 24 (.leaf 192 42) (.leaf 192 43)) (.splitP 24 (.leaf 192 43) (.leaf 192 44))))
theorem m256Pass40 : m256Tree40.check m256Box40=true := by decide +kernel
theorem m256Cert40 : m256Box40.Certified := outward_m256_sound m256Tree40 m256Pass40

def m256Box41 : OutwardMass256Box := ⟨0,32,425984,442368⟩
def m256Tree41 : OutwardMass256Tree := (.splitP 16 (.splitT 434176 (.splitP 8 (.splitP 4 (.leaf 192 41) (.leaf 192 42)) (.splitP 12 (.leaf 192 41) (.leaf 96 21))) (.splitP 8 (.splitP 4 (.leaf 192 42) (.leaf 192 41)) (.leaf 192 42))) (.splitT 434176 (.splitP 24 (.leaf 192 42) (.leaf 96 22)) (.splitP 24 (.leaf 192 43) (.leaf 96 22))))
theorem m256Pass41 : m256Tree41.check m256Box41=true := by decide +kernel
theorem m256Cert41 : m256Box41.Certified := outward_m256_sound m256Tree41 m256Pass41

def m256Box42 : OutwardMass256Box := ⟨32,64,385024,442368⟩
def m256Tree42 : OutwardMass256Tree := (.splitT 409600 (.splitP 48 (.splitT 393216 (.splitP 40 (.leaf 192 44) (.leaf 96 22)) (.splitT 401408 (.splitP 40 (.leaf 192 43) (.leaf 96 22)) (.splitP 40 (.leaf 96 22) (.leaf 96 22)))) (.splitT 393216 (.leaf 192 46) (.splitT 401408 (.leaf 192 46) (.leaf 192 46)))) (.splitT 425984 (.splitP 48 (.splitT 417792 (.splitP 40 (.leaf 96 22) (.leaf 96 22)) (.splitP 40 (.leaf 96 22) (.leaf 96 22))) (.splitT 417792 (.leaf 192 45) (.leaf 96 23))) (.splitP 48 (.splitT 434176 (.leaf 192 44) (.leaf 192 44)) (.splitT 434176 (.leaf 96 23) (.leaf 96 23)))))
theorem m256Pass42 : m256Tree42.check m256Box42=true := by decide +kernel
theorem m256Cert42 : m256Box42.Certified := outward_m256_sound m256Tree42 m256Pass42

def m256Box44 : OutwardMass256Box := ⟨64,128,335872,385024⟩
def m256Tree44 : OutwardMass256Tree := (.splitP 96 (.splitT 360448 (.splitP 80 (.splitT 344064 (.leaf 192 46) (.splitT 352256 (.leaf 192 47) (.leaf 192 46))) (.splitT 344064 (.leaf 96 24) (.splitT 352256 (.leaf 96 24) (.leaf 96 24)))) (.splitP 80 (.splitT 368640 (.leaf 192 47) (.splitT 376832 (.leaf 192 47) (.leaf 96 23))) (.splitT 368640 (.leaf 96 24) (.splitT 376832 (.leaf 96 24) (.leaf 96 24))))) (.splitT 360448 (.splitP 112 (.splitT 344064 (.leaf 96 25) (.leaf 192 49)) (.splitT 344064 (.leaf 48 13) (.leaf 96 26))) (.splitP 112 (.splitT 368640 (.leaf 96 25) (.leaf 96 25)) (.leaf 192 52))))
theorem m256Pass44 : m256Tree44.check m256Box44=true := by decide +kernel
theorem m256Cert44 : m256Box44.Certified := outward_m256_sound m256Tree44 m256Pass44

def m256Box45 : OutwardMass256Box := ⟨64,128,385024,442368⟩
def m256Tree45 : OutwardMass256Tree := (.splitP 96 (.splitT 409600 (.splitP 80 (.splitT 393216 (.leaf 96 23) (.splitT 401408 (.leaf 96 23) (.leaf 96 23))) (.splitT 393216 (.leaf 96 24) (.leaf 192 48))) (.splitP 80 (.splitT 425984 (.leaf 192 47) (.leaf 192 47)) (.splitT 425984 (.leaf 96 24) (.leaf 96 25)))) (.splitT 409600 (.splitP 112 (.leaf 192 50) (.leaf 96 26)) (.splitP 112 (.splitT 425984 (.leaf 96 25) (.leaf 48 13)) (.leaf 96 26))))
theorem m256Pass45 : m256Tree45.check m256Box45=true := by decide +kernel
theorem m256Cert45 : m256Box45.Certified := outward_m256_sound m256Tree45 m256Pass45

def m256Box49 : OutwardMass256Box := ⟨0,32,442368,499712⟩
def m256Tree49 : OutwardMass256Tree := (.splitT 466944 (.splitP 16 (.splitT 450560 (.splitP 8 (.splitP 4 (.leaf 192 41) (.leaf 192 42)) (.leaf 192 42)) (.splitT 458752 (.splitP 8 (.leaf 192 42) (.leaf 192 42)) (.splitP 8 (.leaf 192 42) (.leaf 96 21)))) (.splitT 450560 (.splitP 24 (.leaf 96 21) (.leaf 96 22)) (.splitT 458752 (.splitP 24 (.leaf 96 21) (.leaf 96 22)) (.leaf 192 44)))) (.splitT 483328 (.splitP 16 (.splitT 475136 (.splitP 8 (.leaf 192 42) (.leaf 96 21)) (.splitP 8 (.leaf 96 21) (.leaf 96 21))) (.splitT 475136 (.leaf 192 43) (.leaf 192 44))) (.splitP 16 (.splitT 491520 (.splitP 8 (.leaf 96 21) (.leaf 96 21)) (.leaf 192 43)) (.splitP 24 (.leaf 96 22) (.leaf 96 22)))))
theorem m256Pass49 : m256Tree49.check m256Box49=true := by decide +kernel
theorem m256Cert49 : m256Box49.Certified := outward_m256_sound m256Tree49 m256Pass49

def m256Box50 : OutwardMass256Box := ⟨32,64,442368,499712⟩
def m256Tree50 : OutwardMass256Tree := (.splitT 466944 (.splitP 48 (.splitT 450560 (.leaf 192 45) (.splitT 458752 (.leaf 96 22) (.leaf 96 22))) (.splitT 450560 (.leaf 96 23) (.leaf 192 46))) (.splitP 48 (.splitT 483328 (.leaf 192 45) (.leaf 192 45)) (.splitT 483328 (.leaf 96 23) (.leaf 96 23))))
theorem m256Pass50 : m256Tree50.check m256Box50=true := by decide +kernel
theorem m256Cert50 : m256Box50.Certified := outward_m256_sound m256Tree50 m256Pass50

end SharpKL
