import SharpKLOutwardMass256CoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def m256Box2 : OutwardMass256Box := ⟨0,128,0,9984⟩
def m256Tree2 : OutwardMass256Tree := (.leaf 12 6)
theorem m256Pass2 : m256Tree2.check m256Box2=true := by decide +kernel
theorem m256Cert2 : m256Box2.Certified := outward_m256_sound m256Tree2 m256Pass2

def m256Box5 : OutwardMass256Box := ⟨0,128,9984,24064⟩
def m256Tree5 : OutwardMass256Tree := (.leaf 12 6)
theorem m256Pass5 : m256Tree5.check m256Box5=true := by decide +kernel
theorem m256Cert5 : m256Box5.Certified := outward_m256_sound m256Tree5 m256Pass5

def m256Box7 : OutwardMass256Box := ⟨0,128,24064,46080⟩
def m256Tree7 : OutwardMass256Tree := (.leaf 12 6)
theorem m256Pass7 : m256Tree7.check m256Box7=true := by decide +kernel
theorem m256Cert7 : m256Box7.Certified := outward_m256_sound m256Tree7 m256Pass7

def m256Box9 : OutwardMass256Box := ⟨0,128,46080,73728⟩
def m256Tree9 : OutwardMass256Tree := (.leaf 12 6)
theorem m256Pass9 : m256Tree9.check m256Box9=true := by decide +kernel
theorem m256Cert9 : m256Box9.Certified := outward_m256_sound m256Tree9 m256Pass9

def m256Box11 : OutwardMass256Box := ⟨0,128,73728,108544⟩
def m256Tree11 : OutwardMass256Tree := (.leaf 12 6)
theorem m256Pass11 : m256Tree11.check m256Box11=true := by decide +kernel
theorem m256Cert11 : m256Box11.Certified := outward_m256_sound m256Tree11 m256Pass11

def m256Box13 : OutwardMass256Box := ⟨0,128,108544,245760⟩
def m256Tree13 : OutwardMass256Tree := (.splitT 126976 (.leaf 12 6) (.splitT 151552 (.leaf 12 6) (.splitT 221184 (.splitT 167936 (.leaf 12 6) (.splitP 96 (.leaf 192 92) (.splitT 204800 (.leaf 24 11) (.leaf 48 16)))) (.splitP 96 (.splitP 72 (.splitP 54 (.leaf 48 26) (.leaf 48 25)) (.leaf 96 30)) (.splitT 237568 (.leaf 96 29) (.leaf 96 28))))))
theorem m256Pass13 : m256Tree13.check m256Box13=true := by decide +kernel
theorem m256Cert13 : m256Box13.Certified := outward_m256_sound m256Tree13 m256Pass13

def m256Box16 : OutwardMass256Box := ⟨0,96,245760,303104⟩
def m256Tree16 : OutwardMass256Tree := (.splitT 278528 (.splitP 48 (.splitT 262144 (.leaf 96 55) (.splitP 24 (.leaf 48 1) (.leaf 192 51))) (.splitT 262144 (.splitP 72 (.leaf 96 27) (.leaf 96 27)) (.splitP 72 (.splitT 270336 (.leaf 48 13) (.leaf 96 25)) (.splitP 84 (.leaf 96 25) (.leaf 96 26))))) (.splitP 48 (.splitP 24 (.splitT 294912 (.splitT 286720 (.leaf 48 1) (.leaf 96 1)) (.leaf 192 1)) (.splitT 294912 (.splitT 286720 (.leaf 96 25) (.leaf 192 48)) (.splitP 36 (.leaf 96 23) (.leaf 96 23)))) (.splitP 72 (.splitT 294912 (.splitP 60 (.leaf 192 48) (.leaf 192 48)) (.splitP 60 (.leaf 96 24) (.leaf 96 24))) (.splitT 294912 (.splitP 84 (.leaf 192 50) (.leaf 192 50)) (.splitP 84 (.leaf 96 24) (.leaf 48 12))))))
theorem m256Pass16 : m256Tree16.check m256Box16=true := by decide +kernel
theorem m256Cert16 : m256Box16.Certified := outward_m256_sound m256Tree16 m256Pass16

def m256Box17 : OutwardMass256Box := ⟨96,128,245760,303104⟩
def m256Tree17 : OutwardMass256Tree := (.splitT 278528 (.splitT 262144 (.splitP 112 (.leaf 96 27) (.leaf 96 27)) (.splitP 112 (.leaf 192 51) (.leaf 96 26))) (.splitP 112 (.splitT 294912 (.leaf 192 50) (.leaf 96 25)) (.splitT 294912 (.leaf 192 51) (.leaf 48 13))))
theorem m256Pass17 : m256Tree17.check m256Box17=true := by decide +kernel
theorem m256Cert17 : m256Box17.Certified := outward_m256_sound m256Tree17 m256Pass17

end SharpKL
