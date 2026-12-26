import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk127 : List (Fin 1291) := [1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279]
theorem keyChunk127_pass : keyChunk127.all keyCheck=true := by decide
#print axioms keyChunk127_pass
end Stencil90
