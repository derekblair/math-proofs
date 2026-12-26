import SharpKLOutwardMidCaps0
import SharpKLOutwardMidCaps1
import SharpKLOutwardMidCaps2
import SharpKLOutwardMidCaps3
import SharpKLOutwardMidCaps4
import SharpKLOutwardMidCaps5
import SharpKLOutwardMidCaps6
import SharpKLOutwardMidCaps7
import SharpKLOutwardMidCaps8
import SharpKLOutwardMidCaps9
import SharpKLOutwardMidCaps10
import SharpKLOutwardMidCaps11
import SharpKLOutwardMidCaps12
import SharpKLOutwardMidCaps13
import SharpKLOutwardMidCaps14
import SharpKLOutwardMidCaps15
import SharpKLOutwardMidCaps16
import SharpKLOutwardMidCaps17
import SharpKLOutwardMidCaps18
import SharpKLOutwardMidCaps19
import SharpKLOutwardMidCaps20
import SharpKLOutwardMidCaps21

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem midCapCert6 : (⟨0,32,32,44,0,124⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,44,0,124⟩) (m:=38) midCapCert7 midCapCert8

theorem midCapCert11 : (⟨0,32,32,38,124,160⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,32,38,124,160⟩) (m:=16) midCapCert12 midCapCert13

theorem midCapCert15 : (⟨0,16,32,38,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,32,38,160,204⟩) (m:=180) midCapCert16 midCapCert17

theorem midCapCert18 : (⟨16,32,32,38,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨16,32,32,38,160,204⟩) (m:=180) midCapCert19 midCapCert20

theorem midCapCert14 : (⟨0,32,32,38,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,32,38,160,204⟩) (m:=16) midCapCert15 midCapCert18

theorem midCapCert10 : (⟨0,32,32,38,124,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,38,124,204⟩) (m:=160) midCapCert11 midCapCert14

theorem midCapCert22 : (⟨0,32,38,44,124,160⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,38,44,124,160⟩) (m:=16) midCapCert23 midCapCert24

theorem midCapCert26 : (⟨0,16,38,44,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,38,44,160,204⟩) (m:=180) midCapCert27 midCapCert28

theorem midCapCert29 : (⟨16,32,38,44,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨16,32,38,44,160,204⟩) (m:=180) midCapCert30 midCapCert31

theorem midCapCert25 : (⟨0,32,38,44,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,38,44,160,204⟩) (m:=16) midCapCert26 midCapCert29

theorem midCapCert21 : (⟨0,32,38,44,124,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,38,44,124,204⟩) (m:=160) midCapCert22 midCapCert25

theorem midCapCert9 : (⟨0,32,32,44,124,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,44,124,204⟩) (m:=38) midCapCert10 midCapCert21

theorem midCapCert5 : (⟨0,32,32,44,0,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,44,0,204⟩) (m:=124) midCapCert6 midCapCert9

theorem midCapCert35 : (⟨0,32,44,56,124,160⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,44,56,124,160⟩) (m:=50) midCapCert36 midCapCert37

theorem midCapCert40 : (⟨0,16,44,50,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,44,50,160,204⟩) (m:=180) midCapCert41 midCapCert42

theorem midCapCert39 : (⟨0,32,44,50,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,44,50,160,204⟩) (m:=16) midCapCert40 midCapCert43

theorem midCapCert44 : (⟨0,32,50,56,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,50,56,160,204⟩) (m:=16) midCapCert45 midCapCert46

theorem midCapCert38 : (⟨0,32,44,56,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,44,56,160,204⟩) (m:=50) midCapCert39 midCapCert44

theorem midCapCert34 : (⟨0,32,44,56,124,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,44,56,124,204⟩) (m:=160) midCapCert35 midCapCert38

theorem midCapCert32 : (⟨0,32,44,56,0,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,44,56,0,204⟩) (m:=124) midCapCert33 midCapCert34

theorem midCapCert4 : (⟨0,32,32,56,0,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,56,0,204⟩) (m:=44) midCapCert5 midCapCert32

theorem midCapCert52 : (⟨0,16,32,38,204,232⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,32,38,204,232⟩) (m:=35) midCapCert53 midCapCert54

theorem midCapCert51 : (⟨0,16,32,38,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,32,38,204,264⟩) (m:=232) midCapCert52 midCapCert55

theorem midCapCert56 : (⟨16,32,32,38,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨16,32,32,38,204,264⟩) (m:=232) midCapCert57 midCapCert58

theorem midCapCert50 : (⟨0,32,32,38,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,32,38,204,264⟩) (m:=16) midCapCert51 midCapCert56

theorem midCapCert60 : (⟨0,16,38,44,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,38,44,204,264⟩) (m:=232) midCapCert61 midCapCert62

theorem midCapCert59 : (⟨0,32,38,44,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,38,44,204,264⟩) (m:=16) midCapCert60 midCapCert63

theorem midCapCert49 : (⟨0,32,32,44,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,44,204,264⟩) (m:=38) midCapCert50 midCapCert59

theorem midCapCert67 : (⟨0,16,32,38,264,320⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,32,38,264,320⟩) (m:=35) midCapCert68 midCapCert69

theorem midCapCert66 : (⟨0,16,32,38,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,32,38,264,376⟩) (m:=320) midCapCert67 midCapCert70

theorem midCapCert65 : (⟨0,32,32,38,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,32,38,264,376⟩) (m:=16) midCapCert66 midCapCert71

theorem midCapCert73 : (⟨0,16,38,44,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,38,44,264,376⟩) (m:=320) midCapCert74 midCapCert75

theorem midCapCert72 : (⟨0,32,38,44,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,38,44,264,376⟩) (m:=16) midCapCert73 midCapCert76

theorem midCapCert64 : (⟨0,32,32,44,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,44,264,376⟩) (m:=38) midCapCert65 midCapCert72

theorem midCapCert48 : (⟨0,32,32,44,204,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,44,204,376⟩) (m:=264) midCapCert49 midCapCert64

theorem midCapCert80 : (⟨0,16,44,50,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,44,50,204,264⟩) (m:=232) midCapCert81 midCapCert82

theorem midCapCert83 : (⟨0,16,50,56,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,50,56,204,264⟩) (m:=232) midCapCert84 midCapCert85

theorem midCapCert79 : (⟨0,16,44,56,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,44,56,204,264⟩) (m:=50) midCapCert80 midCapCert83

theorem midCapCert86 : (⟨16,32,44,56,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨16,32,44,56,204,264⟩) (m:=50) midCapCert87 midCapCert88

theorem midCapCert78 : (⟨0,32,44,56,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,44,56,204,264⟩) (m:=16) midCapCert79 midCapCert86

theorem midCapCert91 : (⟨0,16,44,56,264,320⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,44,56,264,320⟩) (m:=50) midCapCert92 midCapCert93

theorem midCapCert90 : (⟨0,32,44,56,264,320⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,44,56,264,320⟩) (m:=16) midCapCert91 midCapCert94

theorem midCapCert95 : (⟨0,32,44,56,320,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,44,56,320,376⟩) (m:=50) midCapCert96 midCapCert97

theorem midCapCert89 : (⟨0,32,44,56,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,44,56,264,376⟩) (m:=320) midCapCert90 midCapCert95

theorem midCapCert77 : (⟨0,32,44,56,204,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,44,56,204,376⟩) (m:=264) midCapCert78 midCapCert89

theorem midCapCert47 : (⟨0,32,32,56,204,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,56,204,376⟩) (m:=44) midCapCert48 midCapCert77

theorem midCapCert3 : (⟨0,32,32,56,0,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,56,0,376⟩) (m:=204) midCapCert4 midCapCert47

theorem midCapCert103 : (⟨0,32,56,72,124,160⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,56,72,124,160⟩) (m:=62) midCapCert104 midCapCert105

theorem midCapCert107 : (⟨0,32,56,62,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,56,62,160,204⟩) (m:=16) midCapCert108 midCapCert109

theorem midCapCert111 : (⟨0,16,62,72,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,62,72,160,204⟩) (m:=180) midCapCert112 midCapCert113

theorem midCapCert110 : (⟨0,32,62,72,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,62,72,160,204⟩) (m:=16) midCapCert111 midCapCert114

theorem midCapCert106 : (⟨0,32,56,72,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,56,72,160,204⟩) (m:=62) midCapCert107 midCapCert110

theorem midCapCert102 : (⟨0,32,56,72,124,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,56,72,124,204⟩) (m:=160) midCapCert103 midCapCert106

theorem midCapCert100 : (⟨0,32,56,72,0,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,56,72,0,204⟩) (m:=124) midCapCert101 midCapCert102

theorem midCapCert118 : (⟨0,32,72,96,124,160⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,96,124,160⟩) (m:=84) midCapCert119 midCapCert120

theorem midCapCert123 : (⟨0,16,72,84,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,72,84,160,204⟩) (m:=180) midCapCert124 midCapCert125

theorem midCapCert122 : (⟨0,32,72,84,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,72,84,160,204⟩) (m:=16) midCapCert123 midCapCert126

theorem midCapCert127 : (⟨0,32,84,96,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,84,96,160,204⟩) (m:=16) midCapCert128 midCapCert129

theorem midCapCert121 : (⟨0,32,72,96,160,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,96,160,204⟩) (m:=84) midCapCert122 midCapCert127

theorem midCapCert117 : (⟨0,32,72,96,124,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,96,124,204⟩) (m:=160) midCapCert118 midCapCert121

theorem midCapCert115 : (⟨0,32,72,96,0,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,96,0,204⟩) (m:=124) midCapCert116 midCapCert117

theorem midCapCert99 : (⟨0,32,56,96,0,204⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,56,96,0,204⟩) (m:=72) midCapCert100 midCapCert115

theorem midCapCert135 : (⟨0,16,62,72,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,62,72,204,264⟩) (m:=232) midCapCert136 midCapCert137

theorem midCapCert133 : (⟨0,16,56,72,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,56,72,204,264⟩) (m:=62) midCapCert134 midCapCert135

theorem midCapCert138 : (⟨16,32,56,72,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨16,32,56,72,204,264⟩) (m:=62) midCapCert139 midCapCert140

theorem midCapCert132 : (⟨0,32,56,72,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,56,72,204,264⟩) (m:=16) midCapCert133 midCapCert138

theorem midCapCert143 : (⟨0,16,56,72,264,320⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,56,72,264,320⟩) (m:=62) midCapCert144 midCapCert145

theorem midCapCert142 : (⟨0,32,56,72,264,320⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,56,72,264,320⟩) (m:=16) midCapCert143 midCapCert146

theorem midCapCert147 : (⟨0,32,56,72,320,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,56,72,320,376⟩) (m:=16) midCapCert148 midCapCert149

theorem midCapCert141 : (⟨0,32,56,72,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,56,72,264,376⟩) (m:=320) midCapCert142 midCapCert147

theorem midCapCert131 : (⟨0,32,56,72,204,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,56,72,204,376⟩) (m:=264) midCapCert132 midCapCert141

theorem midCapCert153 : (⟨0,16,72,84,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,72,84,204,264⟩) (m:=232) midCapCert154 midCapCert155

theorem midCapCert152 : (⟨0,32,72,84,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,72,84,204,264⟩) (m:=16) midCapCert153 midCapCert156

theorem midCapCert158 : (⟨0,16,84,96,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,84,96,204,264⟩) (m:=232) midCapCert159 midCapCert160

theorem midCapCert157 : (⟨0,32,84,96,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,84,96,204,264⟩) (m:=16) midCapCert158 midCapCert161

theorem midCapCert151 : (⟨0,32,72,96,204,264⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,96,204,264⟩) (m:=84) midCapCert152 midCapCert157

theorem midCapCert164 : (⟨0,16,72,84,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,72,84,264,376⟩) (m:=320) midCapCert165 midCapCert166

theorem midCapCert163 : (⟨0,32,72,84,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,72,84,264,376⟩) (m:=16) midCapCert164 midCapCert167

theorem midCapCert168 : (⟨0,32,84,96,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,84,96,264,376⟩) (m:=16) midCapCert169 midCapCert170

theorem midCapCert162 : (⟨0,32,72,96,264,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,96,264,376⟩) (m:=84) midCapCert163 midCapCert168

theorem midCapCert150 : (⟨0,32,72,96,204,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,96,204,376⟩) (m:=264) midCapCert151 midCapCert162

theorem midCapCert130 : (⟨0,32,56,96,204,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,56,96,204,376⟩) (m:=72) midCapCert131 midCapCert150

theorem midCapCert98 : (⟨0,32,56,96,0,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,56,96,0,376⟩) (m:=204) midCapCert99 midCapCert130

theorem midCapCert2 : (⟨0,32,32,96,0,376⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,96,0,376⟩) (m:=56) midCapCert3 midCapCert98

theorem midCapCert177 : (⟨0,32,32,41,376,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,41,376,488⟩) (m:=36) midCapCert178 midCapCert179

theorem midCapCert180 : (⟨0,32,32,41,488,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,41,488,688⟩) (m:=36) midCapCert181 midCapCert182

theorem midCapCert176 : (⟨0,32,32,41,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,41,376,688⟩) (m:=488) midCapCert177 midCapCert180

theorem midCapCert184 : (⟨0,32,41,50,376,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,41,50,376,488⟩) (m:=16) midCapCert185 midCapCert186

theorem midCapCert187 : (⟨0,32,41,50,488,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,41,50,488,688⟩) (m:=45) midCapCert188 midCapCert189

theorem midCapCert183 : (⟨0,32,41,50,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,41,50,376,688⟩) (m:=488) midCapCert184 midCapCert187

end SharpKL
