import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk108 : List (Fin 1291) := [1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089]
theorem keyChunk108_pass : keyChunk108.all keyCheck=true := by decide
#print axioms keyChunk108_pass
end Stencil90
