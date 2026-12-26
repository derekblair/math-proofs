import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk112 : List (Fin 1291) := [1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129]
theorem keyChunk112_pass : keyChunk112.all keyCheck=true := by decide
#print axioms keyChunk112_pass
end Stencil90
