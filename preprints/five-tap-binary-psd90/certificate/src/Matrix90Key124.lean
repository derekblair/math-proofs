import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk124 : List (Fin 1291) := [1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1248, 1249]
theorem keyChunk124_pass : keyChunk124.all keyCheck=true := by decide
#print axioms keyChunk124_pass
end Stencil90
