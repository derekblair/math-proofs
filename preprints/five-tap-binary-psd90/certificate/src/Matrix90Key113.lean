import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk113 : List (Fin 1291) := [1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139]
theorem keyChunk113_pass : keyChunk113.all keyCheck=true := by decide
#print axioms keyChunk113_pass
end Stencil90
