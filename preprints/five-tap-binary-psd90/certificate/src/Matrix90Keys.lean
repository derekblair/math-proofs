import Matrix90Key000
import Matrix90Key001
import Matrix90Key002
import Matrix90Key003
import Matrix90Key004
import Matrix90Key005
import Matrix90Key006
import Matrix90Key007
import Matrix90Key008
import Matrix90Key009
import Matrix90Key010
import Matrix90Key011
import Matrix90Key012
import Matrix90Key013
import Matrix90Key014
import Matrix90Key015
import Matrix90Key016
import Matrix90Key017
import Matrix90Key018
import Matrix90Key019
import Matrix90Key020
import Matrix90Key021
import Matrix90Key022
import Matrix90Key023
import Matrix90Key024
import Matrix90Key025
import Matrix90Key026
import Matrix90Key027
import Matrix90Key028
import Matrix90Key029
import Matrix90Key030
import Matrix90Key031
import Matrix90Key032
import Matrix90Key033
import Matrix90Key034
import Matrix90Key035
import Matrix90Key036
import Matrix90Key037
import Matrix90Key038
import Matrix90Key039
import Matrix90Key040
import Matrix90Key041
import Matrix90Key042
import Matrix90Key043
import Matrix90Key044
import Matrix90Key045
import Matrix90Key046
import Matrix90Key047
import Matrix90Key048
import Matrix90Key049
import Matrix90Key050
import Matrix90Key051
import Matrix90Key052
import Matrix90Key053
import Matrix90Key054
import Matrix90Key055
import Matrix90Key056
import Matrix90Key057
import Matrix90Key058
import Matrix90Key059
import Matrix90Key060
import Matrix90Key061
import Matrix90Key062
import Matrix90Key063
import Matrix90Key064
import Matrix90Key065
import Matrix90Key066
import Matrix90Key067
import Matrix90Key068
import Matrix90Key069
import Matrix90Key070
import Matrix90Key071
import Matrix90Key072
import Matrix90Key073
import Matrix90Key074
import Matrix90Key075
import Matrix90Key076
import Matrix90Key077
import Matrix90Key078
import Matrix90Key079
import Matrix90Key080
import Matrix90Key081
import Matrix90Key082
import Matrix90Key083
import Matrix90Key084
import Matrix90Key085
import Matrix90Key086
import Matrix90Key087
import Matrix90Key088
import Matrix90Key089
import Matrix90Key090
import Matrix90Key091
import Matrix90Key092
import Matrix90Key093
import Matrix90Key094
import Matrix90Key095
import Matrix90Key096
import Matrix90Key097
import Matrix90Key098
import Matrix90Key099
import Matrix90Key100
import Matrix90Key101
import Matrix90Key102
import Matrix90Key103
import Matrix90Key104
import Matrix90Key105
import Matrix90Key106
import Matrix90Key107
import Matrix90Key108
import Matrix90Key109
import Matrix90Key110
import Matrix90Key111
import Matrix90Key112
import Matrix90Key113
import Matrix90Key114
import Matrix90Key115
import Matrix90Key116
import Matrix90Key117
import Matrix90Key118
import Matrix90Key119
import Matrix90Key120
import Matrix90Key121
import Matrix90Key122
import Matrix90Key123
import Matrix90Key124
import Matrix90Key125
import Matrix90Key126
import Matrix90Key127
import Matrix90Key128
import Matrix90Key129
import Matrix90Sparse
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def allKeys : List (Fin 1291) := keyChunk000 ++ keyChunk001 ++ keyChunk002 ++ keyChunk003 ++ keyChunk004 ++ keyChunk005 ++ keyChunk006 ++ keyChunk007 ++ keyChunk008 ++ keyChunk009 ++ keyChunk010 ++ keyChunk011 ++ keyChunk012 ++ keyChunk013 ++ keyChunk014 ++ keyChunk015 ++ keyChunk016 ++ keyChunk017 ++ keyChunk018 ++ keyChunk019 ++ keyChunk020 ++ keyChunk021 ++ keyChunk022 ++ keyChunk023 ++ keyChunk024 ++ keyChunk025 ++ keyChunk026 ++ keyChunk027 ++ keyChunk028 ++ keyChunk029 ++ keyChunk030 ++ keyChunk031 ++ keyChunk032 ++ keyChunk033 ++ keyChunk034 ++ keyChunk035 ++ keyChunk036 ++ keyChunk037 ++ keyChunk038 ++ keyChunk039 ++ keyChunk040 ++ keyChunk041 ++ keyChunk042 ++ keyChunk043 ++ keyChunk044 ++ keyChunk045 ++ keyChunk046 ++ keyChunk047 ++ keyChunk048 ++ keyChunk049 ++ keyChunk050 ++ keyChunk051 ++ keyChunk052 ++ keyChunk053 ++ keyChunk054 ++ keyChunk055 ++ keyChunk056 ++ keyChunk057 ++ keyChunk058 ++ keyChunk059 ++ keyChunk060 ++ keyChunk061 ++ keyChunk062 ++ keyChunk063 ++ keyChunk064 ++ keyChunk065 ++ keyChunk066 ++ keyChunk067 ++ keyChunk068 ++ keyChunk069 ++ keyChunk070 ++ keyChunk071 ++ keyChunk072 ++ keyChunk073 ++ keyChunk074 ++ keyChunk075 ++ keyChunk076 ++ keyChunk077 ++ keyChunk078 ++ keyChunk079 ++ keyChunk080 ++ keyChunk081 ++ keyChunk082 ++ keyChunk083 ++ keyChunk084 ++ keyChunk085 ++ keyChunk086 ++ keyChunk087 ++ keyChunk088 ++ keyChunk089 ++ keyChunk090 ++ keyChunk091 ++ keyChunk092 ++ keyChunk093 ++ keyChunk094 ++ keyChunk095 ++ keyChunk096 ++ keyChunk097 ++ keyChunk098 ++ keyChunk099 ++ keyChunk100 ++ keyChunk101 ++ keyChunk102 ++ keyChunk103 ++ keyChunk104 ++ keyChunk105 ++ keyChunk106 ++ keyChunk107 ++ keyChunk108 ++ keyChunk109 ++ keyChunk110 ++ keyChunk111 ++ keyChunk112 ++ keyChunk113 ++ keyChunk114 ++ keyChunk115 ++ keyChunk116 ++ keyChunk117 ++ keyChunk118 ++ keyChunk119 ++ keyChunk120 ++ keyChunk121 ++ keyChunk122 ++ keyChunk123 ++ keyChunk124 ++ keyChunk125 ++ keyChunk126 ++ keyChunk127 ++ keyChunk128 ++ keyChunk129
theorem allKeys_eq : allKeys = List.finRange 1291 := by decide
theorem allKeys_ok : allKeys.all keyCheck = true := by
  simp only [allKeys,List.all_append,keyChunk000_pass,keyChunk001_pass,keyChunk002_pass,keyChunk003_pass,keyChunk004_pass,keyChunk005_pass,keyChunk006_pass,keyChunk007_pass,keyChunk008_pass,keyChunk009_pass,keyChunk010_pass,keyChunk011_pass,keyChunk012_pass,keyChunk013_pass,keyChunk014_pass,keyChunk015_pass,keyChunk016_pass,keyChunk017_pass,keyChunk018_pass,keyChunk019_pass,keyChunk020_pass,keyChunk021_pass,keyChunk022_pass,keyChunk023_pass,keyChunk024_pass,keyChunk025_pass,keyChunk026_pass,keyChunk027_pass,keyChunk028_pass,keyChunk029_pass,keyChunk030_pass,keyChunk031_pass,keyChunk032_pass,keyChunk033_pass,keyChunk034_pass,keyChunk035_pass,keyChunk036_pass,keyChunk037_pass,keyChunk038_pass,keyChunk039_pass,keyChunk040_pass,keyChunk041_pass,keyChunk042_pass,keyChunk043_pass,keyChunk044_pass,keyChunk045_pass,keyChunk046_pass,keyChunk047_pass,keyChunk048_pass,keyChunk049_pass,keyChunk050_pass,keyChunk051_pass,keyChunk052_pass,keyChunk053_pass,keyChunk054_pass,keyChunk055_pass,keyChunk056_pass,keyChunk057_pass,keyChunk058_pass,keyChunk059_pass,keyChunk060_pass,keyChunk061_pass,keyChunk062_pass,keyChunk063_pass,keyChunk064_pass,keyChunk065_pass,keyChunk066_pass,keyChunk067_pass,keyChunk068_pass,keyChunk069_pass,keyChunk070_pass,keyChunk071_pass,keyChunk072_pass,keyChunk073_pass,keyChunk074_pass,keyChunk075_pass,keyChunk076_pass,keyChunk077_pass,keyChunk078_pass,keyChunk079_pass,keyChunk080_pass,keyChunk081_pass,keyChunk082_pass,keyChunk083_pass,keyChunk084_pass,keyChunk085_pass,keyChunk086_pass,keyChunk087_pass,keyChunk088_pass,keyChunk089_pass,keyChunk090_pass,keyChunk091_pass,keyChunk092_pass,keyChunk093_pass,keyChunk094_pass,keyChunk095_pass,keyChunk096_pass,keyChunk097_pass,keyChunk098_pass,keyChunk099_pass,keyChunk100_pass,keyChunk101_pass,keyChunk102_pass,keyChunk103_pass,keyChunk104_pass,keyChunk105_pass,keyChunk106_pass,keyChunk107_pass,keyChunk108_pass,keyChunk109_pass,keyChunk110_pass,keyChunk111_pass,keyChunk112_pass,keyChunk113_pass,keyChunk114_pass,keyChunk115_pass,keyChunk116_pass,keyChunk117_pass,keyChunk118_pass,keyChunk119_pass,keyChunk120_pass,keyChunk121_pass,keyChunk122_pass,keyChunk123_pass,keyChunk124_pass,keyChunk125_pass,keyChunk126_pass,keyChunk127_pass,keyChunk128_pass,keyChunk129_pass,Bool.and_self]
theorem key_all (d : Fin 1291) : keyCheck d=true := by
  have hd : d ∈ allKeys := by rw [allKeys_eq]; exact List.mem_finRange d
  exact List.all_eq_true.mp allKeys_ok d hd
theorem forward_all (d : Fin 1291) (p : Fin 90×Fin 90) (hp : p∈members d) : g p=d :=
  (keyCheck_spec d (key_all d)).1 p hp
theorem nodup_all (d : Fin 1291) : (members d).Nodup := (keyCheck_spec d (key_all d)).2.1
theorem witness_all (d : Fin 1291) : witnessOK d := (keyCheck_spec d (key_all d)).2.2.1
theorem unique_all (d : Fin 1291) : (∀ v,diff d v=0)→d=z :=
  (keyCheck_spec d (key_all d)).2.2.2
#print axioms allKeys_eq
#print axioms allKeys_ok
#print axioms key_all
#print axioms forward_all
#print axioms nodup_all
#print axioms witness_all
#print axioms unique_all
end Stencil90
