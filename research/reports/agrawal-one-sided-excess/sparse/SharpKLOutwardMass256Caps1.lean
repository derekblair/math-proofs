import SharpKLOutwardMass256CoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def m256Box19 : OutwardMass256Box := ⟨0,64,303104,335872⟩
def m256Tree19 : OutwardMass256Tree := (.splitP 32 (.splitT 319488 (.splitP 16 (.splitT 311296 (.leaf 96 1) (.leaf 192 1)) (.splitT 311296 (.leaf 192 46) (.splitP 24 (.leaf 96 23) (.leaf 96 22)))) (.splitP 16 (.splitT 327680 (.splitP 8 (.leaf 96 1) (.leaf 192 44)) (.splitP 8 (.leaf 192 44) (.leaf 192 44))) (.splitT 327680 (.splitP 24 (.leaf 96 22) (.leaf 96 23)) (.splitP 24 (.leaf 192 44) (.leaf 192 44))))) (.splitT 319488 (.splitP 48 (.splitT 311296 (.leaf 192 46) (.leaf 192 46)) (.splitT 311296 (.leaf 192 47) (.leaf 192 46))) (.splitP 48 (.splitT 327680 (.splitP 40 (.leaf 96 23) (.leaf 96 23)) (.splitP 40 (.leaf 96 22) (.leaf 96 23))) (.splitT 327680 (.leaf 192 46) (.splitP 56 (.leaf 96 23) (.leaf 96 23))))))
theorem m256Pass19 : m256Tree19.check m256Box19=true := by decide +kernel
theorem m256Cert19 : m256Box19.Certified := outward_m256_sound m256Tree19 m256Pass19

def m256Box20 : OutwardMass256Box := ⟨64,128,303104,335872⟩
def m256Tree20 : OutwardMass256Tree := (.splitP 96 (.splitT 319488 (.splitP 80 (.splitT 311296 (.leaf 96 24) (.leaf 192 48)) (.splitT 311296 (.leaf 96 25) (.leaf 96 24))) (.splitP 80 (.splitT 327680 (.leaf 192 48) (.leaf 192 47)) (.splitT 327680 (.leaf 96 24) (.leaf 96 24)))) (.splitT 319488 (.splitP 112 (.splitT 311296 (.leaf 96 25) (.leaf 96 25)) (.leaf 192 51)) (.splitP 112 (.splitT 327680 (.leaf 96 25) (.leaf 96 25)) (.leaf 192 51))))
theorem m256Pass20 : m256Tree20.check m256Box20=true := by decide +kernel
theorem m256Cert20 : m256Box20.Certified := outward_m256_sound m256Tree20 m256Pass20

def m256Box27 : OutwardMass256Box := ⟨0,32,335872,360448⟩
def m256Tree27 : OutwardMass256Tree := (.splitP 16 (.splitT 352256 (.splitT 344064 (.splitP 8 (.splitP 4 (.leaf 192 43) (.leaf 192 43)) (.splitP 12 (.leaf 192 43) (.leaf 192 44))) (.splitP 8 (.splitP 4 (.leaf 192 42) (.leaf 192 43)) (.splitP 12 (.leaf 192 43) (.leaf 192 43)))) (.splitP 8 (.splitP 4 (.splitP 2 (.leaf 192 42) (.leaf 192 42)) (.splitP 6 (.leaf 192 43) (.leaf 192 43))) (.splitP 12 (.leaf 192 43) (.leaf 192 43)))) (.splitT 352256 (.splitT 344064 (.splitP 24 (.leaf 192 44) (.leaf 192 44)) (.splitP 24 (.splitP 20 (.leaf 192 43) (.leaf 192 44)) (.leaf 192 43))) (.splitP 24 (.splitP 20 (.leaf 192 44) (.leaf 192 43)) (.leaf 192 44))))
theorem m256Pass27 : m256Tree27.check m256Box27=true := by decide +kernel
theorem m256Cert27 : m256Box27.Certified := outward_m256_sound m256Tree27 m256Pass27

def m256Box30 : OutwardMass256Box := ⟨0,16,360448,376832⟩
def m256Tree30 : OutwardMass256Tree := (.splitT 368640 (.splitP 8 (.splitP 4 (.splitP 2 (.leaf 192 41) (.leaf 192 43)) (.splitP 6 (.leaf 192 43) (.leaf 192 42))) (.splitP 12 (.splitP 10 (.leaf 192 42) (.leaf 192 43)) (.leaf 192 43))) (.splitP 8 (.splitP 4 (.splitP 2 (.splitP 1 (.leaf 192 42) (.leaf 192 42)) (.splitP 3 (.leaf 192 42) (.leaf 192 42))) (.splitP 6 (.leaf 192 42) (.leaf 192 42))) (.splitP 12 (.splitP 10 (.leaf 192 41) (.leaf 192 42)) (.leaf 192 43))))
theorem m256Pass30 : m256Tree30.check m256Box30=true := by decide +kernel
theorem m256Cert30 : m256Box30.Certified := outward_m256_sound m256Tree30 m256Pass30

def m256Box31 : OutwardMass256Box := ⟨0,16,376832,385024⟩
def m256Tree31 : OutwardMass256Tree := (.splitP 8 (.splitP 4 (.splitP 2 (.splitP 1 (.leaf 192 41) (.leaf 192 42)) (.splitP 3 (.leaf 192 42) (.leaf 192 41))) (.splitP 6 (.leaf 192 41) (.leaf 192 41))) (.splitP 12 (.splitP 10 (.leaf 192 42) (.leaf 192 42)) (.leaf 192 42)))
theorem m256Pass31 : m256Tree31.check m256Box31=true := by decide +kernel
theorem m256Cert31 : m256Box31.Certified := outward_m256_sound m256Tree31 m256Pass31

def m256Box32 : OutwardMass256Box := ⟨16,32,360448,385024⟩
def m256Tree32 : OutwardMass256Tree := (.splitT 376832 (.splitT 368640 (.splitP 24 (.splitP 20 (.leaf 192 43) (.leaf 192 42)) (.leaf 192 44)) (.splitP 24 (.splitP 20 (.leaf 192 43) (.leaf 192 43)) (.leaf 192 43))) (.splitP 24 (.splitP 20 (.leaf 192 42) (.leaf 192 43)) (.leaf 192 43)))
theorem m256Pass32 : m256Tree32.check m256Box32=true := by decide +kernel
theorem m256Cert32 : m256Box32.Certified := outward_m256_sound m256Tree32 m256Pass32

def m256Box33 : OutwardMass256Box := ⟨32,64,335872,385024⟩
def m256Tree33 : OutwardMass256Tree := (.splitT 360448 (.splitP 48 (.splitT 352256 (.splitT 344064 (.splitP 40 (.leaf 192 44) (.leaf 96 22)) (.splitP 40 (.leaf 192 45) (.leaf 96 22))) (.splitP 40 (.leaf 192 44) (.leaf 192 44))) (.splitT 352256 (.splitT 344064 (.splitP 56 (.leaf 96 23) (.leaf 96 23)) (.splitP 56 (.leaf 96 23) (.leaf 96 23))) (.splitP 56 (.leaf 96 23) (.leaf 96 23)))) (.splitP 48 (.splitT 368640 (.splitP 40 (.leaf 192 44) (.leaf 192 44)) (.splitT 376832 (.splitP 40 (.leaf 192 44) (.leaf 192 45)) (.splitP 40 (.leaf 192 43) (.leaf 96 22)))) (.splitT 368640 (.splitP 56 (.leaf 96 23) (.leaf 96 23)) (.splitT 376832 (.splitP 56 (.leaf 96 23) (.leaf 96 23)) (.splitP 56 (.leaf 96 22) (.leaf 96 23))))))
theorem m256Pass33 : m256Tree33.check m256Box33=true := by decide +kernel
theorem m256Cert33 : m256Box33.Certified := outward_m256_sound m256Tree33 m256Pass33

def m256Box37 : OutwardMass256Box := ⟨0,16,385024,409600⟩
def m256Tree37 : OutwardMass256Tree := (.splitT 393216 (.splitP 8 (.splitP 4 (.splitP 2 (.splitP 1 (.leaf 192 41) (.leaf 192 41)) (.splitP 3 (.leaf 192 41) (.leaf 192 41))) (.splitP 6 (.leaf 192 42) (.leaf 192 42))) (.splitP 12 (.splitP 10 (.leaf 192 42) (.leaf 192 42)) (.leaf 192 42))) (.splitT 401408 (.splitP 8 (.splitP 4 (.splitP 2 (.splitP 1 (.leaf 192 41) (.leaf 192 41)) (.leaf 192 42)) (.splitP 6 (.leaf 192 42) (.leaf 192 42))) (.splitP 12 (.leaf 192 41) (.leaf 192 42))) (.splitP 8 (.splitP 4 (.splitP 2 (.splitP 1 (.leaf 192 41) (.leaf 192 41)) (.leaf 192 41)) (.splitP 6 (.leaf 192 42) (.leaf 192 41))) (.splitP 12 (.leaf 192 42) (.leaf 192 42)))))
theorem m256Pass37 : m256Tree37.check m256Box37=true := by decide +kernel
theorem m256Cert37 : m256Box37.Certified := outward_m256_sound m256Tree37 m256Pass37

end SharpKL
