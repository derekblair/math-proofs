import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk122 : List (Fin 1291) := [1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229]
theorem keyChunk122_pass : keyChunk122.all keyCheck=true := by decide
#print axioms keyChunk122_pass
end Stencil90
