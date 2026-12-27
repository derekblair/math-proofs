import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk116 : List (Fin 1291) := [1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169]
theorem keyChunk116_pass : keyChunk116.all keyCheck=true := by decide
#print axioms keyChunk116_pass
end Stencil90
