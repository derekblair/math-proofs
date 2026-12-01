import SharpKLOutwardRightHigh
import SharpKLOutwardMass256Caps0
import SharpKLOutwardMass256Caps1
import SharpKLOutwardMass256Caps2
import SharpKLOutwardMass256Caps3

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem m256Cert15 : (⟨0,128,245760,303104⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,128,245760,303104⟩) (m:=96) m256Cert16 m256Cert17

theorem m256Cert18 : (⟨0,128,303104,335872⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,128,303104,335872⟩) (m:=64) m256Cert19 m256Cert20

theorem m256Cert14 : (⟨0,128,245760,335872⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,245760,335872⟩) (m:=303104) m256Cert15 m256Cert18

theorem m256Cert12 : (⟨0,128,108544,335872⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,108544,335872⟩) (m:=245760) m256Cert13 m256Cert14

theorem m256Cert10 : (⟨0,128,73728,335872⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,73728,335872⟩) (m:=108544) m256Cert11 m256Cert12

theorem m256Cert8 : (⟨0,128,46080,335872⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,46080,335872⟩) (m:=73728) m256Cert9 m256Cert10

theorem m256Cert6 : (⟨0,128,24064,335872⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,24064,335872⟩) (m:=46080) m256Cert7 m256Cert8

theorem m256Cert4 : (⟨0,128,9984,335872⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,9984,335872⟩) (m:=24064) m256Cert5 m256Cert6

theorem m256Cert29 : (⟨0,16,360448,385024⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,16,360448,385024⟩) (m:=376832) m256Cert30 m256Cert31

theorem m256Cert28 : (⟨0,32,360448,385024⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,32,360448,385024⟩) (m:=16) m256Cert29 m256Cert32

theorem m256Cert26 : (⟨0,32,335872,385024⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,32,335872,385024⟩) (m:=360448) m256Cert27 m256Cert28

theorem m256Cert25 : (⟨0,64,335872,385024⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,64,335872,385024⟩) (m:=32) m256Cert26 m256Cert33

theorem m256Cert36 : (⟨0,32,385024,409600⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,32,385024,409600⟩) (m:=16) m256Cert37 m256Cert38

theorem m256Cert39 : (⟨0,32,409600,442368⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,32,409600,442368⟩) (m:=425984) m256Cert40 m256Cert41

theorem m256Cert35 : (⟨0,32,385024,442368⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,32,385024,442368⟩) (m:=409600) m256Cert36 m256Cert39

theorem m256Cert34 : (⟨0,64,385024,442368⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,64,385024,442368⟩) (m:=32) m256Cert35 m256Cert42

theorem m256Cert24 : (⟨0,64,335872,442368⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,64,335872,442368⟩) (m:=385024) m256Cert25 m256Cert34

theorem m256Cert43 : (⟨64,128,335872,442368⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨64,128,335872,442368⟩) (m:=385024) m256Cert44 m256Cert45

theorem m256Cert23 : (⟨0,128,335872,442368⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,128,335872,442368⟩) (m:=64) m256Cert24 m256Cert43

theorem m256Cert48 : (⟨0,64,442368,499712⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,64,442368,499712⟩) (m:=32) m256Cert49 m256Cert50

theorem m256Cert47 : (⟨0,64,442368,589824⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,64,442368,589824⟩) (m:=499712) m256Cert48 m256Cert51

theorem m256Cert46 : (⟨0,128,442368,589824⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitP (b:=⟨0,128,442368,589824⟩) (m:=64) m256Cert47 m256Cert52

theorem m256Cert22 : (⟨0,128,335872,589824⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,335872,589824⟩) (m:=442368) m256Cert23 m256Cert46

theorem m256Cert53 : (⟨0,128,589824,1032192⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,589824,1032192⟩) (m:=802816) m256Cert54 m256Cert55

theorem m256Cert21 : (⟨0,128,335872,1032192⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,335872,1032192⟩) (m:=589824) m256Cert22 m256Cert53

theorem m256Cert3 : (⟨0,128,9984,1032192⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,9984,1032192⟩) (m:=335872) m256Cert4 m256Cert21

theorem m256Cert1 : (⟨0,128,0,1032192⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,0,1032192⟩) (m:=9984) m256Cert2 m256Cert3

theorem m256Cert57 : (⟨0,128,1032192,3080192⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,1032192,3080192⟩) (m:=1802240) m256Cert58 m256Cert59

theorem m256Cert56 : (⟨0,128,1032192,8388608⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,1032192,8388608⟩) (m:=3080192) m256Cert57 m256Cert60

theorem m256Cert0 : (⟨0,128,0,8388608⟩ : OutwardMass256Box).Certified :=
  outward_m256_splitT (b:=⟨0,128,0,8388608⟩) (m:=1032192) m256Cert1 m256Cert56
theorem outward_m256_compact_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (hB : 256≤(n:ℝ)*p)
    (hτ : a*((n:ℝ)*p)≤64) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a)≤2/exp 1 := by
  apply @m256Cert0 n p a hn hp hp' ha hB _ _
  · convert (show p∈Icc (0:ℝ) (1/2) from ⟨hp.le,hp'⟩) using 1 <;> norm_num
  · have hd : (a*(n:ℝ))*p∈Icc (0:ℝ) 64 := ⟨by positivity,by simpa only [mul_assoc] using hτ⟩
    convert hd using 1 <;> norm_num [tiltScale17]

theorem outward_m256_sharp {n : ℕ} (hn : 0<n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1) (hB : 256≤(n:ℝ)*p) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a)≤2/exp 1 := by
  rcases le_total (a*((n:ℝ)*p)) 64 with h|h
  · exact outward_m256_compact_sharp hn hp hp' ha.1 hB h
  · exact outward_right_high_tau_sharp hn hp hp' ha h

#print axioms outward_m256_sharp
end SharpKL
