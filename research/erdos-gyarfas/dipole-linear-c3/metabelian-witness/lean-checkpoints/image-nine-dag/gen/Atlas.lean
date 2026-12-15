import Sound
import Chart000
import Chart001
import Chart002
import Chart003
import Chart004
import Chart005
import Chart006
import Chart007
import Chart008
import Chart009
import Chart010
import Chart011
import Chart012
import Chart013
import Chart014
import Chart015
import Chart016
import Chart017
import Chart018
import Chart019
import Chart020
import Chart021
import Chart022
import Chart023
import Chart024
import Chart025
import Chart026
import Chart027
import Chart028
import Chart029
import Chart030
import Chart031
import Chart032
import Chart033
import Chart034
import Chart035
import Chart036
import Chart037
import Chart038
import Chart039
import Chart040
import Chart041
import Chart042
import Chart043
import Chart044
import Chart045
import Chart046
import Chart047
import Chart048
import Chart049
import Chart050
import Chart051
import Chart052
import Chart053
import Chart054
import Chart055
import Chart056
import Chart057
import Chart058
import Chart059
import Chart060
import Chart061
import Chart062
import Chart063
import Chart064
import Chart065
import Chart066
import Chart067
import Chart068
import Chart069
import Chart070
import Chart071
import Chart072
import Chart073
import Chart074
import Chart075
import Chart076
import Chart077
import Chart078
import Chart079
import Chart080
import Chart081
import Chart082
import Chart083
import Chart084
import Chart085
import Chart086
import Chart087
import Chart088
import Chart089
import Chart090
import Chart091
import Chart092
import Chart093
import Chart094
import Chart095
import Chart096
import Chart097
import Chart098
import Chart099
import Chart100
import Chart101
import Chart102
import Chart103
import Chart104
import Chart105
import Chart106
import Chart107
import Chart108
import Chart109
import Chart110
import Chart111
import Chart112
import Chart113
import Chart114
import Chart115
import Chart116
import Chart117
import Chart118
import Chart119
import Chart120
import Chart121
import Chart122
import Chart123
import Chart124
import Chart125
import Chart126
import Chart127
import Chart128
import Chart129
import Chart130
import Chart131
import Chart132
import Chart133
import Chart134
import Chart135
import Chart136
import Chart137
import Chart138
import Chart139
import Chart140
import Chart141
import Chart142
import Chart143
import Chart144
import Chart145
import Chart146
import Chart147
import Chart148
import Chart149
namespace NineDag
structure VerifiedChart where
  label : String
  id : Nat × Nat × Nat
  D : Dag
  checked : checkDag D = true
def atlas : List VerifiedChart := [
  ⟨"C3sq-0-0", (0, 0, 0), data000, ok000⟩,
  ⟨"C3sq-0-1", (0, 0, 1), data001, ok001⟩,
  ⟨"C3sq-0-10", (0, 0, 10), data002, ok002⟩,
  ⟨"C3sq-0-11", (0, 0, 11), data003, ok003⟩,
  ⟨"C3sq-0-12", (0, 0, 12), data004, ok004⟩,
  ⟨"C3sq-0-13", (0, 0, 13), data005, ok005⟩,
  ⟨"C3sq-0-14", (0, 0, 14), data006, ok006⟩,
  ⟨"C3sq-0-15", (0, 0, 15), data007, ok007⟩,
  ⟨"C3sq-0-16", (0, 0, 16), data008, ok008⟩,
  ⟨"C3sq-0-17", (0, 0, 17), data009, ok009⟩,
  ⟨"C3sq-0-18", (0, 0, 18), data010, ok010⟩,
  ⟨"C3sq-0-19", (0, 0, 19), data011, ok011⟩,
  ⟨"C3sq-0-2", (0, 0, 2), data012, ok012⟩,
  ⟨"C3sq-0-20", (0, 0, 20), data013, ok013⟩,
  ⟨"C3sq-0-3", (0, 0, 3), data014, ok014⟩,
  ⟨"C3sq-0-4", (0, 0, 4), data015, ok015⟩,
  ⟨"C3sq-0-5", (0, 0, 5), data016, ok016⟩,
  ⟨"C3sq-0-6", (0, 0, 6), data017, ok017⟩,
  ⟨"C3sq-0-7", (0, 0, 7), data018, ok018⟩,
  ⟨"C3sq-0-8", (0, 0, 8), data019, ok019⟩,
  ⟨"C3sq-0-9", (0, 0, 9), data020, ok020⟩,
  ⟨"C3sq-1-0", (0, 1, 0), data021, ok021⟩,
  ⟨"C3sq-1-1", (0, 1, 1), data022, ok022⟩,
  ⟨"C3sq-1-2", (0, 1, 2), data023, ok023⟩,
  ⟨"C3sq-1-3", (0, 1, 3), data024, ok024⟩,
  ⟨"C3sq-1-4", (0, 1, 4), data025, ok025⟩,
  ⟨"C3sq-1-5", (0, 1, 5), data026, ok026⟩,
  ⟨"C3sq-1-6", (0, 1, 6), data027, ok027⟩,
  ⟨"C3sq-1-7", (0, 1, 7), data028, ok028⟩,
  ⟨"C3sq-1-8", (0, 1, 8), data029, ok029⟩,
  ⟨"C3sq-2-0", (0, 2, 0), data030, ok030⟩,
  ⟨"C3sq-2-1", (0, 2, 1), data031, ok031⟩,
  ⟨"C3sq-2-2", (0, 2, 2), data032, ok032⟩,
  ⟨"C3sq-2-3", (0, 2, 3), data033, ok033⟩,
  ⟨"C3sq-2-4", (0, 2, 4), data034, ok034⟩,
  ⟨"C3sq-2-5", (0, 2, 5), data035, ok035⟩,
  ⟨"C3sq-2-6", (0, 2, 6), data036, ok036⟩,
  ⟨"C3sq-2-7", (0, 2, 7), data037, ok037⟩,
  ⟨"C3sq-2-8", (0, 2, 8), data038, ok038⟩,
  ⟨"C3sq-3-0", (0, 3, 0), data039, ok039⟩,
  ⟨"C3sq-3-1", (0, 3, 1), data040, ok040⟩,
  ⟨"C3sq-3-2", (0, 3, 2), data041, ok041⟩,
  ⟨"C3sq-3-3", (0, 3, 3), data042, ok042⟩,
  ⟨"C3sq-3-4", (0, 3, 4), data043, ok043⟩,
  ⟨"C3sq-3-5", (0, 3, 5), data044, ok044⟩,
  ⟨"C3sq-3-6", (0, 3, 6), data045, ok045⟩,
  ⟨"C3sq-3-7", (0, 3, 7), data046, ok046⟩,
  ⟨"C3sq-3-8", (0, 3, 8), data047, ok047⟩,
  ⟨"C3sq-4-0", (0, 4, 0), data048, ok048⟩,
  ⟨"C3sq-4-1", (0, 4, 1), data049, ok049⟩,
  ⟨"C3sq-4-10", (0, 4, 10), data050, ok050⟩,
  ⟨"C3sq-4-11", (0, 4, 11), data051, ok051⟩,
  ⟨"C3sq-4-12", (0, 4, 12), data052, ok052⟩,
  ⟨"C3sq-4-13", (0, 4, 13), data053, ok053⟩,
  ⟨"C3sq-4-2", (0, 4, 2), data054, ok054⟩,
  ⟨"C3sq-4-3", (0, 4, 3), data055, ok055⟩,
  ⟨"C3sq-4-4", (0, 4, 4), data056, ok056⟩,
  ⟨"C3sq-4-5", (0, 4, 5), data057, ok057⟩,
  ⟨"C3sq-4-6", (0, 4, 6), data058, ok058⟩,
  ⟨"C3sq-4-7", (0, 4, 7), data059, ok059⟩,
  ⟨"C3sq-4-8", (0, 4, 8), data060, ok060⟩,
  ⟨"C3sq-4-9", (0, 4, 9), data061, ok061⟩,
  ⟨"C3sq-5-0", (0, 5, 0), data062, ok062⟩,
  ⟨"C3sq-5-1", (0, 5, 1), data063, ok063⟩,
  ⟨"C3sq-5-10", (0, 5, 10), data064, ok064⟩,
  ⟨"C3sq-5-11", (0, 5, 11), data065, ok065⟩,
  ⟨"C3sq-5-12", (0, 5, 12), data066, ok066⟩,
  ⟨"C3sq-5-13", (0, 5, 13), data067, ok067⟩,
  ⟨"C3sq-5-2", (0, 5, 2), data068, ok068⟩,
  ⟨"C3sq-5-3", (0, 5, 3), data069, ok069⟩,
  ⟨"C3sq-5-4", (0, 5, 4), data070, ok070⟩,
  ⟨"C3sq-5-5", (0, 5, 5), data071, ok071⟩,
  ⟨"C3sq-5-6", (0, 5, 6), data072, ok072⟩,
  ⟨"C3sq-5-7", (0, 5, 7), data073, ok073⟩,
  ⟨"C3sq-5-8", (0, 5, 8), data074, ok074⟩,
  ⟨"C3sq-5-9", (0, 5, 9), data075, ok075⟩,
  ⟨"C3sq-6-0", (0, 6, 0), data076, ok076⟩,
  ⟨"C3sq-6-1", (0, 6, 1), data077, ok077⟩,
  ⟨"C3sq-6-2", (0, 6, 2), data078, ok078⟩,
  ⟨"C3sq-6-3", (0, 6, 3), data079, ok079⟩,
  ⟨"C9-0-0", (1, 0, 0), data080, ok080⟩,
  ⟨"C9-0-1", (1, 0, 1), data081, ok081⟩,
  ⟨"C9-0-10", (1, 0, 10), data082, ok082⟩,
  ⟨"C9-0-11", (1, 0, 11), data083, ok083⟩,
  ⟨"C9-0-12", (1, 0, 12), data084, ok084⟩,
  ⟨"C9-0-13", (1, 0, 13), data085, ok085⟩,
  ⟨"C9-0-2", (1, 0, 2), data086, ok086⟩,
  ⟨"C9-0-3", (1, 0, 3), data087, ok087⟩,
  ⟨"C9-0-4", (1, 0, 4), data088, ok088⟩,
  ⟨"C9-0-5", (1, 0, 5), data089, ok089⟩,
  ⟨"C9-0-6", (1, 0, 6), data090, ok090⟩,
  ⟨"C9-0-7", (1, 0, 7), data091, ok091⟩,
  ⟨"C9-0-8", (1, 0, 8), data092, ok092⟩,
  ⟨"C9-0-9", (1, 0, 9), data093, ok093⟩,
  ⟨"C9-1-0", (1, 1, 0), data094, ok094⟩,
  ⟨"C9-1-1", (1, 1, 1), data095, ok095⟩,
  ⟨"C9-1-10", (1, 1, 10), data096, ok096⟩,
  ⟨"C9-1-11", (1, 1, 11), data097, ok097⟩,
  ⟨"C9-1-12", (1, 1, 12), data098, ok098⟩,
  ⟨"C9-1-13", (1, 1, 13), data099, ok099⟩,
  ⟨"C9-1-2", (1, 1, 2), data100, ok100⟩,
  ⟨"C9-1-3", (1, 1, 3), data101, ok101⟩,
  ⟨"C9-1-4", (1, 1, 4), data102, ok102⟩,
  ⟨"C9-1-5", (1, 1, 5), data103, ok103⟩,
  ⟨"C9-1-6", (1, 1, 6), data104, ok104⟩,
  ⟨"C9-1-7", (1, 1, 7), data105, ok105⟩,
  ⟨"C9-1-8", (1, 1, 8), data106, ok106⟩,
  ⟨"C9-1-9", (1, 1, 9), data107, ok107⟩,
  ⟨"C9-2-0", (1, 2, 0), data108, ok108⟩,
  ⟨"C9-2-1", (1, 2, 1), data109, ok109⟩,
  ⟨"C9-2-10", (1, 2, 10), data110, ok110⟩,
  ⟨"C9-2-11", (1, 2, 11), data111, ok111⟩,
  ⟨"C9-2-12", (1, 2, 12), data112, ok112⟩,
  ⟨"C9-2-13", (1, 2, 13), data113, ok113⟩,
  ⟨"C9-2-2", (1, 2, 2), data114, ok114⟩,
  ⟨"C9-2-3", (1, 2, 3), data115, ok115⟩,
  ⟨"C9-2-4", (1, 2, 4), data116, ok116⟩,
  ⟨"C9-2-5", (1, 2, 5), data117, ok117⟩,
  ⟨"C9-2-6", (1, 2, 6), data118, ok118⟩,
  ⟨"C9-2-7", (1, 2, 7), data119, ok119⟩,
  ⟨"C9-2-8", (1, 2, 8), data120, ok120⟩,
  ⟨"C9-2-9", (1, 2, 9), data121, ok121⟩,
  ⟨"C9-3-0", (1, 3, 0), data122, ok122⟩,
  ⟨"C9-3-1", (1, 3, 1), data123, ok123⟩,
  ⟨"C9-3-10", (1, 3, 10), data124, ok124⟩,
  ⟨"C9-3-11", (1, 3, 11), data125, ok125⟩,
  ⟨"C9-3-12", (1, 3, 12), data126, ok126⟩,
  ⟨"C9-3-13", (1, 3, 13), data127, ok127⟩,
  ⟨"C9-3-2", (1, 3, 2), data128, ok128⟩,
  ⟨"C9-3-3", (1, 3, 3), data129, ok129⟩,
  ⟨"C9-3-4", (1, 3, 4), data130, ok130⟩,
  ⟨"C9-3-5", (1, 3, 5), data131, ok131⟩,
  ⟨"C9-3-6", (1, 3, 6), data132, ok132⟩,
  ⟨"C9-3-7", (1, 3, 7), data133, ok133⟩,
  ⟨"C9-3-8", (1, 3, 8), data134, ok134⟩,
  ⟨"C9-3-9", (1, 3, 9), data135, ok135⟩,
  ⟨"C9-4-0", (1, 4, 0), data136, ok136⟩,
  ⟨"C9-4-1", (1, 4, 1), data137, ok137⟩,
  ⟨"C9-4-10", (1, 4, 10), data138, ok138⟩,
  ⟨"C9-4-11", (1, 4, 11), data139, ok139⟩,
  ⟨"C9-4-12", (1, 4, 12), data140, ok140⟩,
  ⟨"C9-4-13", (1, 4, 13), data141, ok141⟩,
  ⟨"C9-4-2", (1, 4, 2), data142, ok142⟩,
  ⟨"C9-4-3", (1, 4, 3), data143, ok143⟩,
  ⟨"C9-4-4", (1, 4, 4), data144, ok144⟩,
  ⟨"C9-4-5", (1, 4, 5), data145, ok145⟩,
  ⟨"C9-4-6", (1, 4, 6), data146, ok146⟩,
  ⟨"C9-4-7", (1, 4, 7), data147, ok147⟩,
  ⟨"C9-4-8", (1, 4, 8), data148, ok148⟩,
  ⟨"C9-4-9", (1, 4, 9), data149, ok149⟩
]
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem atlasLength : atlas.length = 150 := by decide
theorem atlasNodeCount : (atlas.map fun C => C.D.size).sum = 11579 := by decide

def decimalOrder : List Nat :=
  [0,1,10,11,12,13,14,15,16,17,18,19,2,20,3,4,5,6,7,8,9]

def familyIDs (tag j : Nat) : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | c :: cs => ((decimalOrder.filter (fun k => k < c)).map (fun k => (tag,j,k)))
      ++ familyIDs tag (j+1) cs

def expectedIDs : List (Nat × Nat × Nat) :=
  familyIDs 0 0 [21,9,9,9,14,14,4] ++ familyIDs 1 0 [14,14,14,14,14]

theorem decimalOrderCoverage : ∀ k : Fin 21, k.val ∈ decimalOrder := by decide

theorem atlasIDsExact : atlas.map VerifiedChart.id = expectedIDs := by decide

theorem atlasIDsDistinct :
    (atlas.map VerifiedChart.id).eraseDups = atlas.map VerifiedChart.id := by
  rw [atlasIDsExact]
  decide

theorem atlasForkCount :
    (atlas.map fun C => (C.D.toList.filter fun n => n.profile.isSome).length).sum = 647 :=
  by decide +kernel

theorem atlasSlotCount :
    (atlas.map fun C => (C.D.toList.map fun n => n.kids.length).sum).sum = 15106 :=
  by decide +kernel

theorem atlasIDCoverage (r : Nat × Nat × Nat) :
    r ∈ expectedIDs ↔ ∃ C ∈ atlas, C.id = r := by
  rw [← atlasIDsExact]
  exact List.mem_map

theorem actualReach (C : VerifiedChart) (i : Nat) :
    Reach C.D i ↔ i < C.D.size := reach_iff C.checked i

theorem actualBranches (C : VerifiedChart) {i : Nat} {n : Node} (hn : C.D[i]? = some n)
    {P : Profile} (hp : n.profile = some P) (r : Row) :
    r ∈ sameSiteRows P ↔
    ∃ (k j : Nat) (target : Node), P.keys[k]? = some r ∧ n.kids[k]? = some j ∧
      C.D[j]? = some target ∧ n.rank < target.rank := branchSound C.checked hn hp r

#print axioms atlasLength
#print axioms atlasNodeCount
#print axioms atlasIDsExact
#print axioms atlasIDsDistinct
#print axioms atlasIDCoverage
#print axioms atlasForkCount
#print axioms atlasSlotCount
#print axioms actualReach
#print axioms actualBranches
end NineDag
