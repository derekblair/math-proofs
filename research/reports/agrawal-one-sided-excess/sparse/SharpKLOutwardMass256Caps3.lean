import SharpKLOutwardMass256CoverBase

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def m256Box51 : OutwardMass256Box := ⟨0,64,499712,589824⟩
def m256Tree51 : OutwardMass256Tree := (.splitP 32 (.splitT 557056 (.splitT 524288 (.splitP 16 (.splitT 507904 (.leaf 192 43) (.splitP 8 (.leaf 192 43) (.leaf 96 22))) (.splitT 507904 (.leaf 96 22) (.leaf 192 44))) (.splitP 16 (.splitT 540672 (.leaf 192 43) (.leaf 192 43)) (.splitT 540672 (.leaf 96 22) (.leaf 96 22)))) (.splitP 16 (.splitT 573440 (.leaf 96 22) (.leaf 96 22)) (.leaf 192 45))) (.splitT 557056 (.splitT 524288 (.splitP 48 (.leaf 192 45) (.leaf 96 24)) (.splitP 48 (.leaf 192 46) (.leaf 96 24))) (.splitP 48 (.leaf 96 24) (.leaf 96 24))))
theorem m256Pass51 : m256Tree51.check m256Box51=true := by decide +kernel
theorem m256Cert51 : m256Box51.Certified := outward_m256_sound m256Tree51 m256Pass51

def m256Box52 : OutwardMass256Box := ⟨64,128,442368,589824⟩
def m256Tree52 : OutwardMass256Tree := (.splitT 499712 (.splitP 96 (.splitT 466944 (.splitP 80 (.leaf 192 48) (.leaf 96 25)) (.splitP 80 (.leaf 192 48) (.leaf 96 25))) (.splitT 466944 (.splitP 112 (.leaf 96 26) (.leaf 48 13)) (.splitP 112 (.leaf 96 26) (.leaf 48 14)))) (.splitP 96 (.splitT 557056 (.splitT 524288 (.splitP 80 (.leaf 96 25) (.leaf 48 13)) (.splitP 80 (.leaf 96 25) (.leaf 48 13))) (.leaf 192 52)) (.splitT 557056 (.splitT 524288 (.leaf 96 27) (.leaf 96 28)) (.leaf 96 28))))
theorem m256Pass52 : m256Tree52.check m256Box52=true := by decide +kernel
theorem m256Cert52 : m256Box52.Certified := outward_m256_sound m256Tree52 m256Pass52

def m256Box54 : OutwardMass256Box := ⟨0,128,589824,802816⟩
def m256Tree54 : OutwardMass256Tree := (.splitP 64 (.splitT 688128 (.splitP 32 (.splitT 638976 (.splitT 606208 (.leaf 192 45) (.splitP 16 (.leaf 96 23) (.leaf 96 23))) (.splitP 16 (.leaf 192 46) (.leaf 96 24))) (.splitT 638976 (.splitP 48 (.leaf 96 24) (.leaf 96 25)) (.leaf 192 51))) (.splitT 737280 (.splitP 32 (.leaf 192 48) (.leaf 96 26)) (.splitP 32 (.leaf 192 50) (.leaf 96 27)))) (.splitT 688128 (.splitP 96 (.splitT 638976 (.leaf 192 54) (.leaf 96 28)) (.splitT 638976 (.leaf 96 29) (.leaf 96 30))) (.splitP 96 (.splitT 737280 (.leaf 48 14) (.leaf 96 30)) (.splitT 737280 (.leaf 48 16) (.leaf 48 16)))))
theorem m256Pass54 : m256Tree54.check m256Box54=true := by decide +kernel
theorem m256Cert54 : m256Box54.Certified := outward_m256_sound m256Tree54 m256Pass54

def m256Box55 : OutwardMass256Box := ⟨0,128,802816,1032192⟩
def m256Tree55 : OutwardMass256Tree := (.splitP 64 (.splitT 917504 (.splitP 32 (.splitT 851968 (.leaf 48 13) (.leaf 48 14)) (.leaf 192 57)) (.splitP 32 (.leaf 96 28) (.leaf 96 31))) (.splitT 917504 (.splitP 96 (.leaf 96 31) (.leaf 96 34)) (.splitP 96 (.leaf 48 17) (.leaf 48 18))))
theorem m256Pass55 : m256Tree55.check m256Box55=true := by decide +kernel
theorem m256Cert55 : m256Box55.Certified := outward_m256_sound m256Tree55 m256Pass55

def m256Box58 : OutwardMass256Box := ⟨0,128,1032192,1802240⟩
def m256Tree58 : OutwardMass256Tree := (.splitT 1409024 (.splitP 64 (.splitT 1212416 (.splitP 32 (.leaf 192 61) (.leaf 96 33)) (.splitP 32 (.leaf 96 34) (.leaf 96 36))) (.splitT 1212416 (.splitP 96 (.leaf 96 36) (.leaf 96 39)) (.splitP 96 (.leaf 96 39) (.leaf 96 42)))) (.splitP 64 (.splitT 1605632 (.splitP 32 (.leaf 48 18) (.leaf 48 20)) (.leaf 192 80)) (.splitP 96 (.splitT 1605632 (.leaf 48 21) (.leaf 48 22)) (.splitT 1605632 (.leaf 48 23) (.leaf 48 24)))))
theorem m256Pass58 : m256Tree58.check m256Box58=true := by decide +kernel
theorem m256Cert58 : m256Box58.Certified := outward_m256_sound m256Tree58 m256Pass58

def m256Box59 : OutwardMass256Box := ⟨0,128,1802240,3080192⟩
def m256Tree59 : OutwardMass256Tree := (.splitT 2293760 (.splitP 64 (.splitT 1998848 (.leaf 96 43) (.leaf 192 89)) (.splitP 96 (.leaf 192 94) (.splitT 1998848 (.leaf 48 25) (.leaf 96 52)))) (.splitP 64 (.splitT 2686976 (.splitP 32 (.leaf 48 24) (.leaf 96 49)) (.leaf 192 101)) (.splitT 2686976 (.splitP 96 (.leaf 96 52) (.leaf 96 55)) (.splitP 96 (.leaf 96 55) (.leaf 96 58)))))
theorem m256Pass59 : m256Tree59.check m256Box59=true := by decide +kernel
theorem m256Cert59 : m256Box59.Certified := outward_m256_sound m256Tree59 m256Pass59

def m256Box60 : OutwardMass256Box := ⟨0,128,3080192,8388608⟩
def m256Tree60 : OutwardMass256Tree := (.splitT 5111808 (.splitP 64 (.splitT 3866624 (.splitT 3473408 (.leaf 192 107) (.leaf 96 55)) (.splitT 4325376 (.leaf 192 115) (.splitP 32 (.leaf 96 59) (.leaf 96 61)))) (.splitT 3866624 (.splitP 96 (.leaf 192 115) (.leaf 192 120)) (.splitP 96 (.splitT 4325376 (.leaf 96 61) (.leaf 96 63)) (.splitT 4325376 (.leaf 96 64) (.leaf 192 131))))) (.splitP 64 (.splitT 6684672 (.splitT 5898240 (.leaf 192 124) (.leaf 192 128)) (.splitP 32 (.leaf 192 131) (.leaf 192 135))) (.splitT 6684672 (.splitP 96 (.splitT 5898240 (.leaf 96 65) (.leaf 96 67)) (.splitT 5898240 (.leaf 96 68) (.leaf 96 70))) (.splitP 96 (.leaf 192 138) (.splitT 7471104 (.leaf 96 71) (.leaf 192 145))))))
theorem m256Pass60 : m256Tree60.check m256Box60=true := by decide +kernel
theorem m256Cert60 : m256Box60.Certified := outward_m256_sound m256Tree60 m256Pass60

end SharpKL
