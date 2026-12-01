import SharpKLOutwardCountCaps0
import SharpKLOutwardCountCaps1
import SharpKLOutwardCountCaps2
import SharpKLOutwardCountCaps3
import SharpKLOutwardCountCaps4
import SharpKLOutwardCountCaps5
import SharpKLOutwardCountCaps6
import SharpKLOutwardCountCaps7
import SharpKLOutwardCountCaps8
import SharpKLOutwardCountCaps9
import SharpKLOutwardCountCaps10
import SharpKLOutwardCountCaps11
import SharpKLOutwardCountCaps12
import SharpKLOutwardCountCaps13
import SharpKLOutwardCountCaps14
import SharpKLOutwardCountCaps15

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem outCapCert16 : (⟨0,1024,11264,14144,12160,15088⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,11264,14144,12160,15088⟩) (m:=13424) outCapCert17 outCapCert18

theorem outCapCert15 : (⟨0,1024,11264,15104,12160,15088⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,11264,15104,12160,15088⟩) (m:=14144) outCapCert16 outCapCert19

theorem outCapCert13 : (⟨0,1024,11264,15104,11200,15088⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,11264,15104,11200,15088⟩) (m:=12160) outCapCert14 outCapCert15

theorem outCapCert12 : (⟨0,1024,11264,16384,11200,15088⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,11264,16384,11200,15088⟩) (m:=15104) outCapCert13 outCapCert20

theorem outCapCert32 : (⟨0,768,11264,11424,16048,16288⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11264,11424,16048,16288⟩) (m:=16160) outCapCert33 outCapCert34

theorem outCapCert40 : (⟨0,96,11264,11344,16336,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,96,11264,11344,16336,16384⟩) (m:=11312) outCapCert41 outCapCert42

theorem outCapCert39 : (⟨0,384,11264,11344,16336,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,384,11264,11344,16336,16384⟩) (m:=96) outCapCert40 outCapCert43

theorem outCapCert37 : (⟨0,384,11264,11344,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,384,11264,11344,16288,16384⟩) (m:=16336) outCapCert38 outCapCert39

theorem outCapCert36 : (⟨0,768,11264,11344,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,768,11264,11344,16288,16384⟩) (m:=384) outCapCert37 outCapCert44

theorem outCapCert46 : (⟨0,384,11344,11424,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,384,11344,11424,16288,16384⟩) (m:=16336) outCapCert47 outCapCert48

theorem outCapCert45 : (⟨0,768,11344,11424,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,768,11344,11424,16288,16384⟩) (m:=384) outCapCert46 outCapCert49

theorem outCapCert35 : (⟨0,768,11264,11424,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11264,11424,16288,16384⟩) (m:=11344) outCapCert36 outCapCert45

theorem outCapCert31 : (⟨0,768,11264,11424,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11264,11424,16048,16384⟩) (m:=16288) outCapCert32 outCapCert35

theorem outCapCert51 : (⟨0,768,11424,11584,16048,16288⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11424,11584,16048,16288⟩) (m:=16160) outCapCert52 outCapCert53

theorem outCapCert56 : (⟨0,384,11424,11504,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,384,11424,11504,16288,16384⟩) (m:=11456) outCapCert57 outCapCert58

theorem outCapCert55 : (⟨0,768,11424,11504,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,768,11424,11504,16288,16384⟩) (m:=384) outCapCert56 outCapCert59

theorem outCapCert60 : (⟨0,768,11504,11584,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,768,11504,11584,16288,16384⟩) (m:=384) outCapCert61 outCapCert62

theorem outCapCert54 : (⟨0,768,11424,11584,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11424,11584,16288,16384⟩) (m:=11504) outCapCert55 outCapCert60

theorem outCapCert50 : (⟨0,768,11424,11584,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11424,11584,16048,16384⟩) (m:=16288) outCapCert51 outCapCert54

theorem outCapCert30 : (⟨0,768,11264,11584,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11264,11584,16048,16384⟩) (m:=11424) outCapCert31 outCapCert50

theorem outCapCert28 : (⟨0,768,11264,11584,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11264,11584,15728,16384⟩) (m:=16048) outCapCert29 outCapCert30

theorem outCapCert69 : (⟨0,384,11584,11744,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,384,11584,11744,16288,16384⟩) (m:=11664) outCapCert70 outCapCert71

theorem outCapCert68 : (⟨0,768,11584,11744,16288,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,768,11584,11744,16288,16384⟩) (m:=384) outCapCert69 outCapCert72

theorem outCapCert66 : (⟨0,768,11584,11744,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11584,11744,16048,16384⟩) (m:=16288) outCapCert67 outCapCert68

theorem outCapCert75 : (⟨0,768,11744,11904,16208,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11744,11904,16208,16384⟩) (m:=11824) outCapCert76 outCapCert77

theorem outCapCert73 : (⟨0,768,11744,11904,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11744,11904,16048,16384⟩) (m:=16208) outCapCert74 outCapCert75

theorem outCapCert65 : (⟨0,768,11584,11904,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11584,11904,16048,16384⟩) (m:=11744) outCapCert66 outCapCert73

theorem outCapCert63 : (⟨0,768,11584,11904,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11584,11904,15728,16384⟩) (m:=16048) outCapCert64 outCapCert65

theorem outCapCert27 : (⟨0,768,11264,11904,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11264,11904,15728,16384⟩) (m:=11584) outCapCert28 outCapCert63

theorem outCapCert25 : (⟨0,768,11264,11904,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11264,11904,15088,16384⟩) (m:=15728) outCapCert26 outCapCert27

theorem outCapCert86 : (⟨0,768,11904,12064,16208,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,768,11904,12064,16208,16384⟩) (m:=384) outCapCert87 outCapCert88

theorem outCapCert84 : (⟨0,768,11904,12064,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11904,12064,16048,16384⟩) (m:=16208) outCapCert85 outCapCert86

theorem outCapCert89 : (⟨0,768,12064,12224,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,12064,12224,16048,16384⟩) (m:=16208) outCapCert90 outCapCert91

theorem outCapCert83 : (⟨0,768,11904,12224,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11904,12224,16048,16384⟩) (m:=12064) outCapCert84 outCapCert89

theorem outCapCert81 : (⟨0,768,11904,12224,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11904,12224,15728,16384⟩) (m:=16048) outCapCert82 outCapCert83

theorem outCapCert95 : (⟨0,768,12224,12384,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,12224,12384,16048,16384⟩) (m:=16208) outCapCert96 outCapCert97

theorem outCapCert94 : (⟨0,768,12224,12544,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,12224,12544,16048,16384⟩) (m:=12384) outCapCert95 outCapCert98

theorem outCapCert92 : (⟨0,768,12224,12544,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,12224,12544,15728,16384⟩) (m:=16048) outCapCert93 outCapCert94

theorem outCapCert80 : (⟨0,768,11904,12544,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11904,12544,15728,16384⟩) (m:=12224) outCapCert81 outCapCert92

theorem outCapCert78 : (⟨0,768,11904,12544,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,768,11904,12544,15088,16384⟩) (m:=15728) outCapCert79 outCapCert80

theorem outCapCert24 : (⟨0,768,11264,12544,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,768,11264,12544,15088,16384⟩) (m:=11904) outCapCert25 outCapCert78

theorem outCapCert23 : (⟨0,1024,11264,12544,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,1024,11264,12544,15088,16384⟩) (m:=768) outCapCert24 outCapCert99

theorem outCapCert106 : (⟨0,1024,12544,12864,16048,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,12544,12864,16048,16384⟩) (m:=12704) outCapCert107 outCapCert108

theorem outCapCert104 : (⟨0,1024,12544,12864,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,12544,12864,15728,16384⟩) (m:=16048) outCapCert105 outCapCert106

theorem outCapCert109 : (⟨0,1024,12864,13184,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,12864,13184,15728,16384⟩) (m:=16048) outCapCert110 outCapCert111

theorem outCapCert103 : (⟨0,1024,12544,13184,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,12544,13184,15728,16384⟩) (m:=12864) outCapCert104 outCapCert109

theorem outCapCert101 : (⟨0,1024,12544,13184,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,12544,13184,15088,16384⟩) (m:=15728) outCapCert102 outCapCert103

theorem outCapCert115 : (⟨0,1024,13184,13504,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,13184,13504,15728,16384⟩) (m:=16048) outCapCert116 outCapCert117

theorem outCapCert114 : (⟨0,1024,13184,13824,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,13184,13824,15728,16384⟩) (m:=13504) outCapCert115 outCapCert118

theorem outCapCert112 : (⟨0,1024,13184,13824,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,13184,13824,15088,16384⟩) (m:=15728) outCapCert113 outCapCert114

theorem outCapCert100 : (⟨0,1024,12544,13824,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,12544,13824,15088,16384⟩) (m:=13184) outCapCert101 outCapCert112

theorem outCapCert22 : (⟨0,1024,11264,13824,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,11264,13824,15088,16384⟩) (m:=12544) outCapCert23 outCapCert100

theorem outCapCert123 : (⟨0,1024,13824,14464,15728,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,13824,14464,15728,16384⟩) (m:=14144) outCapCert124 outCapCert125

theorem outCapCert121 : (⟨0,1024,13824,14464,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,13824,14464,15088,16384⟩) (m:=15728) outCapCert122 outCapCert123

theorem outCapCert126 : (⟨0,1024,14464,15104,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,14464,15104,15088,16384⟩) (m:=15728) outCapCert127 outCapCert128

theorem outCapCert120 : (⟨0,1024,13824,15104,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,13824,15104,15088,16384⟩) (m:=14464) outCapCert121 outCapCert126

theorem outCapCert129 : (⟨0,1024,15104,16384,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,15104,16384,15088,16384⟩) (m:=15728) outCapCert130 outCapCert131

theorem outCapCert119 : (⟨0,1024,13824,16384,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,13824,16384,15088,16384⟩) (m:=15104) outCapCert120 outCapCert129

theorem outCapCert21 : (⟨0,1024,11264,16384,15088,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1024,11264,16384,15088,16384⟩) (m:=13824) outCapCert22 outCapCert119

theorem outCapCert11 : (⟨0,1024,11264,16384,11200,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,11264,16384,11200,16384⟩) (m:=15088) outCapCert12 outCapCert21

theorem outCapCert9 : (⟨0,1024,11264,16384,9472,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,11264,16384,9472,16384⟩) (m:=11200) outCapCert10 outCapCert11

theorem outCapCert7 : (⟨0,1024,11264,16384,7168,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,11264,16384,7168,16384⟩) (m:=9472) outCapCert8 outCapCert9

theorem outCapCert5 : (⟨0,1024,11264,16384,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,11264,16384,4096,16384⟩) (m:=7168) outCapCert6 outCapCert7

theorem outCapCert3 : (⟨0,1024,11264,16384,0,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1024,11264,16384,0,16384⟩) (m:=4096) outCapCert4 outCapCert5

theorem outCapCert2 : (⟨0,2048,11264,16384,0,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,2048,11264,16384,0,16384⟩) (m:=1024) outCapCert3 outCapCert132

theorem outCapCert1 : (⟨0,8192,11264,16384,0,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,11264,16384,0,16384⟩) (m:=2048) outCapCert2 outCapCert133

theorem outCapCert143 : (⟨0,8192,97024,200704,1024,1792⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,97024,200704,1024,1792⟩) (m:=174592) outCapCert144 outCapCert145

theorem outCapCert141 : (⟨0,8192,62464,200704,1024,1792⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,62464,200704,1024,1792⟩) (m:=97024) outCapCert142 outCapCert143

theorem outCapCert153 : (⟨0,8192,62464,105984,2224,3520⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,62464,105984,2224,3520⟩) (m:=94976) outCapCert154 outCapCert155

theorem outCapCert156 : (⟨0,8192,105984,120576,2224,3520⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,105984,120576,2224,3520⟩) (m:=2864) outCapCert157 outCapCert158

theorem outCapCert152 : (⟨0,8192,62464,120576,2224,3520⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,62464,120576,2224,3520⟩) (m:=105984) outCapCert153 outCapCert156

theorem outCapCert150 : (⟨0,8192,62464,120576,1792,3520⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,62464,120576,1792,3520⟩) (m:=2224) outCapCert151 outCapCert152

theorem outCapCert161 : (⟨0,8192,120576,140032,2656,3520⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,120576,140032,2656,3520⟩) (m:=3088) outCapCert162 outCapCert163

theorem outCapCert159 : (⟨0,8192,120576,140032,1792,3520⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,120576,140032,1792,3520⟩) (m:=2656) outCapCert160 outCapCert161

theorem outCapCert149 : (⟨0,8192,62464,140032,1792,3520⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,62464,140032,1792,3520⟩) (m:=120576) outCapCert150 outCapCert159

theorem outCapCert166 : (⟨0,6144,62464,101120,3520,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,6144,62464,101120,3520,4096⟩) (m:=81664) outCapCert167 outCapCert168

theorem outCapCert165 : (⟨0,8192,62464,101120,3520,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,62464,101120,3520,4096⟩) (m:=6144) outCapCert166 outCapCert169

theorem outCapCert170 : (⟨0,8192,101120,140032,3520,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,101120,140032,3520,4096⟩) (m:=120576) outCapCert171 outCapCert172

theorem outCapCert164 : (⟨0,8192,62464,140032,3520,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,62464,140032,3520,4096⟩) (m:=101120) outCapCert165 outCapCert170

theorem outCapCert148 : (⟨0,8192,62464,140032,1792,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,62464,140032,1792,4096⟩) (m:=3520) outCapCert149 outCapCert164

theorem outCapCert175 : (⟨0,8192,140032,166144,1792,2368⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,140032,166144,1792,2368⟩) (m:=4096) outCapCert176 outCapCert177

theorem outCapCert178 : (⟨0,8192,140032,166144,2368,2944⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,140032,166144,2368,2944⟩) (m:=4096) outCapCert179 outCapCert180

theorem outCapCert174 : (⟨0,8192,140032,166144,1792,2944⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,140032,166144,1792,2944⟩) (m:=2368) outCapCert175 outCapCert178

theorem outCapCert181 : (⟨0,8192,140032,166144,2944,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,140032,166144,2944,4096⟩) (m:=3520) outCapCert182 outCapCert183

theorem outCapCert173 : (⟨0,8192,140032,166144,1792,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,140032,166144,1792,4096⟩) (m:=2944) outCapCert174 outCapCert181

theorem outCapCert147 : (⟨0,8192,62464,166144,1792,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,62464,166144,1792,4096⟩) (m:=140032) outCapCert148 outCapCert173

theorem outCapCert186 : (⟨0,8192,166144,200704,1792,2368⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,166144,200704,1792,2368⟩) (m:=4096) outCapCert187 outCapCert188

theorem outCapCert189 : (⟨0,8192,166144,200704,2368,2944⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,166144,200704,2368,2944⟩) (m:=4096) outCapCert190 outCapCert191

theorem outCapCert185 : (⟨0,8192,166144,200704,1792,2944⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,166144,200704,1792,2944⟩) (m:=2368) outCapCert186 outCapCert189

theorem outCapCert192 : (⟨0,8192,166144,200704,2944,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,166144,200704,2944,4096⟩) (m:=4096) outCapCert193 outCapCert194

theorem outCapCert184 : (⟨0,8192,166144,200704,1792,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,166144,200704,1792,4096⟩) (m:=2944) outCapCert185 outCapCert192

theorem outCapCert146 : (⟨0,8192,62464,200704,1792,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,62464,200704,1792,4096⟩) (m:=166144) outCapCert147 outCapCert184

theorem outCapCert140 : (⟨0,8192,62464,200704,1024,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,62464,200704,1024,4096⟩) (m:=1792) outCapCert141 outCapCert146

theorem outCapCert138 : (⟨0,8192,16384,200704,1024,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,16384,200704,1024,4096⟩) (m:=62464) outCapCert139 outCapCert140

theorem outCapCert199 : (⟨0,8192,200704,262144,1408,1792⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,200704,262144,1408,1792⟩) (m:=231424) outCapCert200 outCapCert201

theorem outCapCert197 : (⟨0,8192,200704,262144,1024,1792⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,200704,262144,1024,1792⟩) (m:=1408) outCapCert198 outCapCert199

theorem outCapCert203 : (⟨0,8192,200704,231424,1792,2560⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,200704,231424,1792,2560⟩) (m:=2176) outCapCert204 outCapCert205

theorem outCapCert206 : (⟨0,8192,231424,262144,1792,2560⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,231424,262144,1792,2560⟩) (m:=2176) outCapCert207 outCapCert208

theorem outCapCert202 : (⟨0,8192,200704,262144,1792,2560⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,200704,262144,1792,2560⟩) (m:=231424) outCapCert203 outCapCert206

theorem outCapCert196 : (⟨0,8192,200704,262144,1024,2560⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,200704,262144,1024,2560⟩) (m:=1792) outCapCert197 outCapCert202

theorem outCapCert210 : (⟨0,8192,200704,262144,2560,3328⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,200704,262144,2560,3328⟩) (m:=231424) outCapCert211 outCapCert212

theorem outCapCert209 : (⟨0,8192,200704,262144,2560,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,200704,262144,2560,4096⟩) (m:=3328) outCapCert210 outCapCert213

theorem outCapCert195 : (⟨0,8192,200704,262144,1024,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,200704,262144,1024,4096⟩) (m:=2560) outCapCert196 outCapCert209

theorem outCapCert137 : (⟨0,8192,16384,262144,1024,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,16384,262144,1024,4096⟩) (m:=200704) outCapCert138 outCapCert195

theorem outCapCert135 : (⟨0,8192,16384,262144,0,4096⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,16384,262144,0,4096⟩) (m:=1024) outCapCert136 outCapCert137

theorem outCapCert226 : (⟨0,3456,25856,55040,4096,6400⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,3456,25856,55040,4096,6400⟩) (m:=47616) outCapCert227 outCapCert228

theorem outCapCert224 : (⟨0,3456,16384,55040,4096,6400⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,3456,16384,55040,4096,6400⟩) (m:=25856) outCapCert225 outCapCert226

theorem outCapCert239 : (⟨0,1936,16384,25344,7696,11584⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1936,16384,25344,7696,11584⟩) (m:=23040) outCapCert240 outCapCert241

theorem outCapCert238 : (⟨0,1936,16384,28416,7696,11584⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1936,16384,28416,7696,11584⟩) (m:=25344) outCapCert239 outCapCert242

theorem outCapCert236 : (⟨0,1936,16384,28416,6400,11584⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1936,16384,28416,6400,11584⟩) (m:=7696) outCapCert237 outCapCert238

theorem outCapCert235 : (⟨0,2592,16384,28416,6400,11584⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,2592,16384,28416,6400,11584⟩) (m:=1936) outCapCert236 outCapCert243

theorem outCapCert244 : (⟨0,2592,28416,32512,6400,11584⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,2592,28416,32512,6400,11584⟩) (m:=8992) outCapCert245 outCapCert246

theorem outCapCert234 : (⟨0,2592,16384,32512,6400,11584⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,2592,16384,32512,6400,11584⟩) (m:=28416) outCapCert235 outCapCert244

theorem outCapCert249 : (⟨0,1936,16384,24320,11584,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1936,16384,24320,11584,13312⟩) (m:=20224) outCapCert250 outCapCert251

theorem outCapCert248 : (⟨0,2592,16384,24320,11584,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,2592,16384,24320,11584,13312⟩) (m:=1936) outCapCert249 outCapCert252

theorem outCapCert247 : (⟨0,2592,16384,32512,11584,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,2592,16384,32512,11584,13312⟩) (m:=24320) outCapCert248 outCapCert253

theorem outCapCert233 : (⟨0,2592,16384,32512,6400,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,2592,16384,32512,6400,13312⟩) (m:=11584) outCapCert234 outCapCert247

theorem outCapCert254 : (⟨0,2592,32512,37888,6400,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,2592,32512,37888,6400,13312⟩) (m:=9856) outCapCert255 outCapCert256

theorem outCapCert232 : (⟨0,2592,16384,37888,6400,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,2592,16384,37888,6400,13312⟩) (m:=32512) outCapCert233 outCapCert254

theorem outCapCert231 : (⟨0,3456,16384,37888,6400,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,3456,16384,37888,6400,13312⟩) (m:=2592) outCapCert232 outCapCert257

theorem outCapCert259 : (⟨0,3456,37888,45312,6400,9856⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,3456,37888,45312,6400,9856⟩) (m:=8128) outCapCert260 outCapCert261

theorem outCapCert258 : (⟨0,3456,37888,45312,6400,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,3456,37888,45312,6400,13312⟩) (m:=9856) outCapCert259 outCapCert262

theorem outCapCert230 : (⟨0,3456,16384,45312,6400,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,3456,16384,45312,6400,13312⟩) (m:=37888) outCapCert231 outCapCert258

theorem outCapCert265 : (⟨0,3456,45312,55040,6400,8128⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,3456,45312,55040,6400,8128⟩) (m:=7264) outCapCert266 outCapCert267

theorem outCapCert264 : (⟨0,3456,45312,55040,6400,9856⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,3456,45312,55040,6400,9856⟩) (m:=8128) outCapCert265 outCapCert268

theorem outCapCert263 : (⟨0,3456,45312,55040,6400,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,3456,45312,55040,6400,13312⟩) (m:=9856) outCapCert264 outCapCert269

theorem outCapCert229 : (⟨0,3456,16384,55040,6400,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,3456,16384,55040,6400,13312⟩) (m:=45312) outCapCert230 outCapCert263

theorem outCapCert223 : (⟨0,3456,16384,55040,4096,13312⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,3456,16384,55040,4096,13312⟩) (m:=6400) outCapCert224 outCapCert229

theorem outCapCert276 : (⟨0,1296,16384,18688,13312,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,1296,16384,18688,13312,16384⟩) (m:=14848) outCapCert277 outCapCert278

theorem outCapCert275 : (⟨0,1296,16384,20992,13312,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1296,16384,20992,13312,16384⟩) (m:=18688) outCapCert276 outCapCert279

theorem outCapCert274 : (⟨0,1728,16384,20992,13312,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,1728,16384,20992,13312,16384⟩) (m:=1296) outCapCert275 outCapCert280

theorem outCapCert273 : (⟨0,1728,16384,25856,13312,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,1728,16384,25856,13312,16384⟩) (m:=20992) outCapCert274 outCapCert281

theorem outCapCert272 : (⟨0,3456,16384,25856,13312,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,3456,16384,25856,13312,16384⟩) (m:=1728) outCapCert273 outCapCert282

theorem outCapCert271 : (⟨0,3456,16384,35584,13312,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,3456,16384,35584,13312,16384⟩) (m:=25856) outCapCert272 outCapCert283

theorem outCapCert270 : (⟨0,3456,16384,55040,13312,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,3456,16384,55040,13312,16384⟩) (m:=35584) outCapCert271 outCapCert284

theorem outCapCert222 : (⟨0,3456,16384,55040,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,3456,16384,55040,4096,16384⟩) (m:=13312) outCapCert223 outCapCert270

theorem outCapCert221 : (⟨0,4608,16384,55040,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,4608,16384,55040,4096,16384⟩) (m:=3456) outCapCert222 outCapCert285

theorem outCapCert290 : (⟨0,4608,55040,68096,5632,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,4608,55040,68096,5632,7168⟩) (m:=6400) outCapCert291 outCapCert292

theorem outCapCert288 : (⟨0,4608,55040,68096,4096,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,4608,55040,68096,4096,7168⟩) (m:=5632) outCapCert289 outCapCert290

theorem outCapCert293 : (⟨0,4608,55040,68096,7168,10240⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,4608,55040,68096,7168,10240⟩) (m:=8704) outCapCert294 outCapCert295

theorem outCapCert287 : (⟨0,4608,55040,68096,4096,10240⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,4608,55040,68096,4096,10240⟩) (m:=7168) outCapCert288 outCapCert293

theorem outCapCert286 : (⟨0,4608,55040,68096,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,4608,55040,68096,4096,16384⟩) (m:=10240) outCapCert287 outCapCert296

theorem outCapCert220 : (⟨0,4608,16384,68096,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,4608,16384,68096,4096,16384⟩) (m:=55040) outCapCert221 outCapCert286

theorem outCapCert219 : (⟨0,6144,16384,68096,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,6144,16384,68096,4096,16384⟩) (m:=4608) outCapCert220 outCapCert297

theorem outCapCert218 : (⟨0,8192,16384,68096,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,16384,68096,4096,16384⟩) (m:=6144) outCapCert219 outCapCert298

theorem outCapCert302 : (⟨0,6144,68096,85504,4096,5632⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,6144,68096,85504,4096,5632⟩) (m:=4864) outCapCert303 outCapCert304

theorem outCapCert301 : (⟨0,8192,68096,85504,4096,5632⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,68096,85504,4096,5632⟩) (m:=6144) outCapCert302 outCapCert305

theorem outCapCert307 : (⟨0,6144,68096,85504,5632,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,6144,68096,85504,5632,7168⟩) (m:=76800) outCapCert308 outCapCert309

theorem outCapCert306 : (⟨0,8192,68096,85504,5632,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,68096,85504,5632,7168⟩) (m:=6144) outCapCert307 outCapCert310

theorem outCapCert300 : (⟨0,8192,68096,85504,4096,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,68096,85504,4096,7168⟩) (m:=5632) outCapCert301 outCapCert306

theorem outCapCert312 : (⟨0,8192,68096,85504,7168,11776⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,68096,85504,7168,11776⟩) (m:=9472) outCapCert313 outCapCert314

theorem outCapCert311 : (⟨0,8192,68096,85504,7168,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,68096,85504,7168,16384⟩) (m:=11776) outCapCert312 outCapCert315

theorem outCapCert299 : (⟨0,8192,68096,85504,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,68096,85504,4096,16384⟩) (m:=7168) outCapCert300 outCapCert311

theorem outCapCert217 : (⟨0,8192,16384,85504,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,16384,85504,4096,16384⟩) (m:=68096) outCapCert218 outCapCert299

theorem outCapCert319 : (⟨0,8192,85504,108544,4096,4864⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,85504,108544,4096,4864⟩) (m:=97024) outCapCert320 outCapCert321

theorem outCapCert318 : (⟨0,8192,85504,108544,4096,5632⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,85504,108544,4096,5632⟩) (m:=4864) outCapCert319 outCapCert322

theorem outCapCert317 : (⟨0,8192,85504,108544,4096,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,85504,108544,4096,7168⟩) (m:=5632) outCapCert318 outCapCert323

theorem outCapCert325 : (⟨0,8192,85504,108544,7168,11776⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,85504,108544,7168,11776⟩) (m:=9472) outCapCert326 outCapCert327

theorem outCapCert324 : (⟨0,8192,85504,108544,7168,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,85504,108544,7168,16384⟩) (m:=11776) outCapCert325 outCapCert328

theorem outCapCert316 : (⟨0,8192,85504,108544,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,85504,108544,4096,16384⟩) (m:=7168) outCapCert317 outCapCert324

theorem outCapCert216 : (⟨0,8192,16384,108544,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,16384,108544,4096,16384⟩) (m:=85504) outCapCert217 outCapCert316

theorem outCapCert331 : (⟨0,8192,108544,139264,4096,5632⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,108544,139264,4096,5632⟩) (m:=123904) outCapCert332 outCapCert333

theorem outCapCert330 : (⟨0,8192,108544,139264,4096,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,108544,139264,4096,7168⟩) (m:=5632) outCapCert331 outCapCert334

theorem outCapCert336 : (⟨0,8192,108544,139264,7168,11776⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,108544,139264,7168,11776⟩) (m:=9472) outCapCert337 outCapCert338

theorem outCapCert335 : (⟨0,8192,108544,139264,7168,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,108544,139264,7168,16384⟩) (m:=11776) outCapCert336 outCapCert339

theorem outCapCert329 : (⟨0,8192,108544,139264,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,108544,139264,4096,16384⟩) (m:=7168) outCapCert330 outCapCert335

theorem outCapCert215 : (⟨0,8192,16384,139264,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,16384,139264,4096,16384⟩) (m:=108544) outCapCert216 outCapCert329

theorem outCapCert345 : (⟨0,8192,139264,169984,4096,5632⟩ : OutwardCountBox).Certified :=
  outward_count_splitP (b:=⟨0,8192,139264,169984,4096,5632⟩) (m:=4096) outCapCert346 outCapCert347

theorem outCapCert344 : (⟨0,8192,139264,169984,4096,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,139264,169984,4096,7168⟩) (m:=5632) outCapCert345 outCapCert348

theorem outCapCert349 : (⟨0,8192,169984,200704,4096,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,169984,200704,4096,7168⟩) (m:=5632) outCapCert350 outCapCert351

theorem outCapCert343 : (⟨0,8192,139264,200704,4096,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,139264,200704,4096,7168⟩) (m:=169984) outCapCert344 outCapCert349

theorem outCapCert352 : (⟨0,8192,139264,200704,7168,10240⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,139264,200704,7168,10240⟩) (m:=169984) outCapCert353 outCapCert354

theorem outCapCert342 : (⟨0,8192,139264,200704,4096,10240⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,139264,200704,4096,10240⟩) (m:=7168) outCapCert343 outCapCert352

theorem outCapCert356 : (⟨0,8192,200704,262144,4096,7168⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,200704,262144,4096,7168⟩) (m:=231424) outCapCert357 outCapCert358

theorem outCapCert359 : (⟨0,8192,200704,262144,7168,10240⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,200704,262144,7168,10240⟩) (m:=231424) outCapCert360 outCapCert361

theorem outCapCert355 : (⟨0,8192,200704,262144,4096,10240⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,200704,262144,4096,10240⟩) (m:=7168) outCapCert356 outCapCert359

theorem outCapCert341 : (⟨0,8192,139264,262144,4096,10240⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,139264,262144,4096,10240⟩) (m:=200704) outCapCert342 outCapCert355

theorem outCapCert364 : (⟨0,8192,139264,169984,10240,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,139264,169984,10240,16384⟩) (m:=154624) outCapCert365 outCapCert366

theorem outCapCert363 : (⟨0,8192,139264,200704,10240,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,139264,200704,10240,16384⟩) (m:=169984) outCapCert364 outCapCert367

theorem outCapCert368 : (⟨0,8192,200704,262144,10240,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,200704,262144,10240,16384⟩) (m:=231424) outCapCert369 outCapCert370

theorem outCapCert362 : (⟨0,8192,139264,262144,10240,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,139264,262144,10240,16384⟩) (m:=200704) outCapCert363 outCapCert368

theorem outCapCert340 : (⟨0,8192,139264,262144,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,139264,262144,4096,16384⟩) (m:=10240) outCapCert341 outCapCert362

theorem outCapCert214 : (⟨0,8192,16384,262144,4096,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,16384,262144,4096,16384⟩) (m:=139264) outCapCert215 outCapCert340

theorem outCapCert134 : (⟨0,8192,16384,262144,0,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitA (b:=⟨0,8192,16384,262144,0,16384⟩) (m:=4096) outCapCert135 outCapCert214

theorem outCapCert0 : (⟨0,8192,11264,262144,0,16384⟩ : OutwardCountBox).Certified :=
  outward_count_splitQ (b:=⟨0,8192,11264,262144,0,16384⟩) (m:=16384) outCapCert1 outCapCert134
theorem outward_q11to32_sharp {n : ℕ} (hn : 33≤n) {p a : ℝ}
    (hp : 0<p) (hp' : p≤1/2) (ha : a∈Icc (0:ℝ) 1)
    (hq : (n:ℝ)*p∈Icc (11/8) 32) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1 := by
  apply @outCapCert0 n p a hn hp hp' _ _ _
  · convert (show p∈Icc (0:ℝ) (1/2) from ⟨hp.le,hp'⟩) using 1 <;> norm_num
  · convert hq using 1 <;> norm_num
  · convert ha using 1 <;> norm_num

#print axioms outward_q11to32_sharp
end SharpKL
